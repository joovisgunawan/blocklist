// Builds a compressed (format 2) blocklist bundle for the DNS proxy, v3: smaller lists.
// Rust port of tools/make_blocklist_v3.py. The output file is byte-for-byte the same format.
//
//   rustc -O tools/make_blocklist_v3.rs -o tools/make_blocklist_v3
//
//   tools/make_blocklist_v3 -o blocklist.bin list1.txt [list2.txt ...]
//   tools/make_blocklist_v3 -o blocklist.bin --max-bytes 1638400 big.txt
//   tools/make_blocklist_v3 -o blocklist.bin --keep-subdomains list.txt
//   tools/make_blocklist_v3 -o blocklist.bin --hash-bits 36 list1.txt list2.txt
//   ../tools/make_blocklist_v3-o blocklist.bin dyndns-onlydomains.txt pro-onlydomains.txt nsfw-onlydomains.txt doh-vpn-proxy-bypass-onlydomains.txt gambling.medium-onlydomains.txt

// 1. exact duplicates are removed (same name in one or several lists, any letter case);
// 2. a subdomain is dropped when a parent domain (2+ labels) is also listed, because the firmware
//    blocks every subdomain of a listed domain. --keep-subdomains switches this off;
// 3. --hash-bits N (24..40, default 40) keeps only the low N bits of each 40-bit hash. Every bit less saves
//    0.125 bytes per domain but doubles the chance that an unlisted name is blocked by mistake
//    (about domains / 2^N per name looked up). Files with N < 40 need firmware that reads header pad[3];
//    older firmware would accept the file and then block nothing.
// 4. no 2 MB limit: a bigger list gets 4-byte directory entries (header pad[2] = 4). Files under
//    2 MB are written with 3-byte entries and load on any firmware. --max-bytes only WARNS.
//
// Reads hosts files, AdGuard/ABP "||domain^" lines, dnsmasq "address=/x/" lines and plain domain
// lists (same rules as the firmware's domain_parser.h). Every domain is hashed with FNV-1a 64
// truncated to 40 bits; the hashes are sorted, de-duplicated and Golomb-Rice packed.
// Format: see components/dns_filters/include/bundle_format.h

use std::collections::HashSet;
use std::env;
use std::fs;
use std::process;

const MAX_LINE: usize = 512;
const MAX_NAME: usize = 253;
const TAIL: usize = 8;
const MAX_RICE: u32 = 25;

// ---------------------------------------------------------------------------------------------
// SHA-256 (so the tool needs no crates and builds offline)
// ---------------------------------------------------------------------------------------------

const K256: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

const H256: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

fn sha256(data: &[u8]) -> [u8; 32] {
    let mut h = H256;
    let mut msg = data.to_vec();
    let bit_len = (data.len() as u64).wrapping_mul(8);
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in msg.chunks(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([chunk[4 * i], chunk[4 * i + 1], chunk[4 * i + 2], chunk[4 * i + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let mut a = h[0];
        let mut b = h[1];
        let mut c = h[2];
        let mut d = h[3];
        let mut e = h[4];
        let mut f = h[5];
        let mut g = h[6];
        let mut hh = h[7];
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K256[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
    let mut out = [0u8; 32];
    for i in 0..8 {
        out[4 * i..4 * i + 4].copy_from_slice(&h[i].to_be_bytes());
    }
    out
}

// ---------------------------------------------------------------------------------------------
// Parsing (same rules as DomainParser::parseLine / the Python script)
// ---------------------------------------------------------------------------------------------

fn is_ipv4(s: &str) -> bool {
    let parts: Vec<&str> = s.split('.').collect();
    parts.len() == 4
        && parts
            .iter()
            .all(|x| !x.is_empty() && x.len() <= 3 && x.bytes().all(|c| c.is_ascii_digit()))
}

fn valid_domain(s: &str) -> bool {
    let b = s.as_bytes();
    if b.is_empty() || b.len() > MAX_NAME {
        return false;
    }
    let mut ln = 0usize;
    let mut labels = 0usize;
    for i in 0..b.len() {
        let c = b[i];
        if c == b'.' {
            if ln == 0 || b[i - 1] == b'-' {
                return false;
            }
            labels += 1;
            ln = 0;
            continue;
        }
        let alnum = c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'_';
        if !alnum && !(c == b'-' && ln > 0) {
            return false;
        }
        ln += 1;
        if ln > 63 {
            return false;
        }
    }
    if ln == 0 || b[b.len() - 1] == b'-' {
        return false;
    }
    labels += 1;
    labels >= 2 && !is_ipv4(s)
}

fn try_name(s: &str, out: &mut Vec<String>) {
    let s = s.trim_end_matches('.');
    if valid_domain(s) {
        out.push(s.to_string());
    }
}

// Python's str.split() also treats \x1c-\x1f as whitespace; Rust's is_whitespace does not.
fn py_space(c: char) -> bool {
    c.is_whitespace() || ('\x1c'..='\x1f').contains(&c)
}

fn is_sink(s: &str) -> bool {
    s == "0.0.0.0" || s == "127.0.0.1" || s == "::" || s == "::1"
}

/// Returns (names, skipped). `raw_len` is the line length in characters including its newline.
fn parse_line(raw: &str, raw_len: usize) -> (Vec<String>, bool) {
    if raw_len > MAX_LINE {
        return (Vec::new(), true);
    }
    let stripped = raw.trim_matches(|c: char| matches!(c, ' ' | '\t' | '\r' | '\n' | '\x0b' | '\x0c'));
    let b = stripped.to_ascii_lowercase();
    let bb = b.as_bytes();
    if bb.is_empty() || matches!(bb[0], b'#' | b'!' | b'[') {
        return (Vec::new(), false);
    }
    let mut out: Vec<String> = Vec::new();

    if b.starts_with("||") {
        let mut i = 2usize;
        while i < bb.len() && !matches!(bb[i], b'^' | b'/' | b'$' | b'*' | b'|') {
            i += 1;
        }
        let n = bb.len();
        if i > 2 && i < n && bb[i] == b'^' && (i + 1 == n || (i + 2 == n && bb[i + 1] == b'|')) {
            try_name(&b[2..i], &mut out);
        }
    } else if b.starts_with("address=/") || b.starts_with("server=/") || b.starts_with("local=/") {
        if let (Some(f), Some(l)) = (b.find('/'), b.rfind('/')) {
            if l > f {
                for p in b[f + 1..l].split('/') {
                    try_name(p, &mut out);
                }
            }
        }
    } else {
        let mut s: &str = &b;
        if let Some(h) = s.find('#') {
            s = &s[..h];
        }
        let parts: Vec<&str> = s.split(py_space).filter(|x| !x.is_empty()).take(16).collect();
        if parts.len() > 1 && is_sink(parts[0]) {
            for p in &parts[1..] {
                try_name(p, &mut out);
            }
        } else if parts.len() == 1 {
            let p = parts[0];
            let q = if p.starts_with("*.") { &p[2..] } else { p };
            try_name(q, &mut out);
        }
    }
    let skipped = out.is_empty();
    (out, skipped)
}

/// Splits like Python's text-mode file iteration: "\n", "\r\n" and a lone "\r" end a line.
/// The callback gets the line (without terminator) and its length in chars including the newline.
fn for_each_line<F: FnMut(&str, usize)>(text: &str, mut f: F) {
    let mut line = String::new();
    let mut len = 0usize;
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\n' || c == '\r' {
            if c == '\r' && chars.peek() == Some(&'\n') {
                chars.next();
            }
            f(line.as_str(), len + 1);
            line.clear();
            len = 0;
        } else {
            line.push(c);
            len += 1;
        }
    }
    if len > 0 {
        f(line.as_str(), len);
    }
}

// ---------------------------------------------------------------------------------------------
// Hashing and Golomb-Rice packing
// ---------------------------------------------------------------------------------------------

const FULL_BITS: u32 = 40;

fn hash40(name: &str) -> u64 {
    let mut h: u64 = 14695981039346656037;
    for &c in name.as_bytes() {
        h ^= c as u64;
        h = h.wrapping_mul(1099511628211);
    }
    h & 0xFF_FFFF_FFFF
}

struct BitWriter {
    buf: Vec<u8>,
    acc: u64,
    n: u32,
    total: u64,
}

impl BitWriter {
    fn new() -> Self {
        BitWriter { buf: Vec::new(), acc: 0, n: 0, total: 0 }
    }

    // LSB first
    fn put(&mut self, value: u64, nbits: u32) {
        self.acc |= value << self.n;
        self.n += nbits;
        self.total += nbits as u64;
        while self.n >= 8 {
            self.buf.push((self.acc & 0xFF) as u8);
            self.acc >>= 8;
            self.n -= 8;
        }
    }

    fn unary_rice(&mut self, g: u64, k: u32) {
        let mut q = g >> k;
        // q ones, one zero, then k low bits
        while q > 0 {
            let step = if q < 32 { q } else { 32 };
            self.put((1u64 << step) - 1, step as u32);
            q -= step;
        }
        self.put(0, 1);
        if k > 0 {
            self.put(g & ((1u64 << k) - 1), k);
        }
    }

    fn finish(mut self) -> Vec<u8> {
        if self.n > 0 {
            self.buf.push((self.acc & 0xFF) as u8);
        }
        self.buf
    }
}

// Python's round(): halves go to the even neighbour.
fn round_half_even(x: f64) -> i64 {
    let fl = x.floor();
    let d = x - fl;
    let f = fl as i64;
    if d < 0.5 {
        f
    } else if d > 0.5 {
        f + 1
    } else if f % 2 == 0 {
        f
    } else {
        f + 1
    }
}

/// Returns (m, k, directory entry size, payload). `bits` is the hash width (24..=40).
fn build(hashes: &[u64], bits: u32) -> Result<(u32, u32, usize, Vec<u8>), String> {
    let n = hashes.len();
    let ratio = (if n > 1 { n } else { 1 }) as f64 / 32.0;
    let m = round_half_even(ratio.log2()).min(20).max(10) as u32;
    let low_bits = bits - m;
    let mask: u64 = (1u64 << low_bits) - 1;

    let mut gaps: Vec<u64> = Vec::with_capacity(n);
    let mut bucket_of: Vec<u64> = Vec::with_capacity(n);
    let mut prev_b: i64 = -1;
    let mut prev_low: u64 = 0;
    for &h in hashes {
        let b = (h >> low_bits) as i64;
        let low = h & mask;
        if b != prev_b {
            gaps.push(low);
        } else {
            gaps.push(low - prev_low - 1);
        }
        bucket_of.push(b as u64);
        prev_b = b;
        prev_low = low;
    }

    // best Rice parameter
    let sum: u64 = gaps.iter().sum();
    let cnt = if gaps.is_empty() { 1 } else { gaps.len() };
    let mean = (sum as f64 / cnt as f64).max(1.0);
    let k0 = mean.log2() as u32;
    let lo = MAX_RICE.min(k0.saturating_sub(3));
    let hi = MAX_RICE.min(k0 + 3);
    let mut best_k = 0u32;
    let mut best_bits: Option<u64> = None;
    for k in lo..=hi {
        let bits: u64 = gaps.iter().map(|&g| (k as u64) + 1 + (g >> k)).sum();
        if best_bits.is_none() || bits < best_bits.unwrap() {
            best_k = k;
            best_bits = Some(bits);
        }
    }
    let k = best_k;

    let mut bw = BitWriter::new();
    let bucket_count: usize = 1usize << m;
    let mut dirs: Vec<u64> = Vec::with_capacity(bucket_count + 1);
    let mut idx = 0usize;
    for b in 0..bucket_count {
        dirs.push(bw.total);
        while idx < n && bucket_of[idx] == b as u64 {
            bw.unary_rice(gaps[idx], k);
            idx += 1;
        }
    }
    dirs.push(bw.total);

    // Directory entries are 3 bytes while the bit stream stays under 2 MB (those files also load on
    // older firmware). Bigger streams use 4-byte entries.
    if bw.total >= (1u64 << 32) {
        return Err(format!(
            "error: bit stream is {} bits; more than a 4-byte directory can address",
            bw.total
        ));
    }
    let entry: usize = if bw.total < (1u64 << 24) { 3 } else { 4 };
    let stream = bw.finish();

    let mut payload: Vec<u8> = Vec::with_capacity(dirs.len() * entry + stream.len() + TAIL);
    for d in &dirs {
        let le = (*d as u32).to_le_bytes();
        payload.extend_from_slice(&le[..entry]);
    }
    payload.extend_from_slice(&stream);
    payload.extend_from_slice(&[0u8; TAIL]);
    Ok((m, k, entry, payload))
}

// ---------------------------------------------------------------------------------------------
// Command line
// ---------------------------------------------------------------------------------------------

const USAGE: &str = "usage: make_blocklist_v3 -o OUTPUT [--keep-subdomains] [--max-bytes N] [--hash-bits N] INPUT [INPUT ...]";

fn die(msg: &str) -> ! {
    eprintln!("{}", msg);
    process::exit(1);
}

fn usage_error(msg: &str) -> ! {
    eprintln!("{}\nerror: {}", USAGE, msg);
    process::exit(2);
}

fn main() {
    let argv: Vec<String> = env::args().skip(1).collect();
    let mut inputs: Vec<String> = Vec::new();
    let mut output: Option<String> = None;
    let mut keep_subdomains = false;
    let mut max_bytes: u64 = 0;
    let mut bits: u32 = FULL_BITS;

    let mut i = 0usize;
    while i < argv.len() {
        let a = argv[i].as_str();
        if a == "-h" || a == "--help" {
            println!("{}", USAGE);
            println!("  --keep-subdomains  do not drop subdomains whose parent domain is already listed");
            println!("  --max-bytes N      only WARN if the finished file is larger than N bytes");
            println!("  --hash-bits N      24..40 (default 40). Fewer bits = smaller file, more wrongly blocked names");
            return;
        } else if a == "--keep-subdomains" {
            keep_subdomains = true;
        } else if a == "-o" || a == "--output" {
            i += 1;
            match argv.get(i) {
                Some(v) => output = Some(v.clone()),
                None => usage_error("argument -o/--output: expected one argument"),
            }
        } else if let Some(v) = a.strip_prefix("--output=") {
            output = Some(v.to_string());
        } else if a == "--max-bytes" {
            i += 1;
            match argv.get(i).map(|v| v.parse::<u64>()) {
                Some(Ok(v)) => max_bytes = v,
                _ => usage_error("argument --max-bytes: expected an integer"),
            }
        } else if let Some(v) = a.strip_prefix("--max-bytes=") {
            match v.parse::<u64>() {
                Ok(v) => max_bytes = v,
                Err(_) => usage_error("argument --max-bytes: expected an integer"),
            }
        } else if a == "--hash-bits" {
            i += 1;
            match argv.get(i).map(|v| v.parse::<u32>()) {
                Some(Ok(v)) if (24..=40).contains(&v) => bits = v,
                _ => usage_error("argument --hash-bits: expected an integer from 24 to 40"),
            }
        } else if let Some(v) = a.strip_prefix("--hash-bits=") {
            match v.parse::<u32>() {
                Ok(v) if (24..=40).contains(&v) => bits = v,
                _ => usage_error("argument --hash-bits: expected an integer from 24 to 40"),
            }
        } else if a.starts_with('-') && a.len() > 1 {
            usage_error(&format!("unrecognized argument: {}", a));
        } else {
            inputs.push(a.to_string());
        }
        i += 1;
    }
    if inputs.is_empty() {
        usage_error("the following arguments are required: inputs");
    }
    let output = match output {
        Some(o) => o,
        None => usage_error("the following arguments are required: -o/--output"),
    };

    let mut names_seen: HashSet<String> = HashSet::new();
    let mut skipped = 0usize;
    let mut lines = 0usize;
    let mut parsed = 0usize;
    let mut per_file: Vec<(String, usize, usize, usize)> = Vec::new();

    for path in &inputs {
        let before = names_seen.len();
        let mut f_parsed = 0usize;
        let mut f_skipped = 0usize;
        let bytes = match fs::read(path) {
            Ok(b) => b,
            Err(e) => die(&format!("error: cannot read {}: {}", path, e)),
        };
        let text = String::from_utf8_lossy(&bytes);
        for_each_line(&text, |line, raw_len| {
            lines += 1;
            let (names, skip) = parse_line(line, raw_len);
            if skip {
                skipped += 1;
                f_skipped += 1;
            }
            for nm in names {
                parsed += 1;
                f_parsed += 1;
                names_seen.insert(nm);
            }
        });
        per_file.push((path.clone(), f_parsed, names_seen.len() - before, f_skipped));
    }
    if names_seen.is_empty() {
        die("error: no domains found");
    }
    let duplicates = parsed - names_seen.len();

    println!("{:<52} {:>9} {:>9} {:>8}", "list (in the order given)", "names", "new", "skipped");
    for (path, n_parsed, n_new, n_skip) in &per_file {
        let chars: Vec<char> = path.chars().collect();
        let start = chars.len().saturating_sub(52);
        let shown: String = chars[start..].iter().collect();
        println!("{:<52} {:>9} {:>9} {:>8}", shown, n_parsed, n_new, n_skip);
    }
    println!("  'new' = names this list adds that the lists before it did not already have\n");

    let mut covered = 0usize;
    let mut kept: Vec<&String> = Vec::with_capacity(names_seen.len());
    if keep_subdomains {
        kept.extend(names_seen.iter());
    } else {
        for nm in &names_seen {
            let mut p: &str = nm.as_str();
            let mut drop = false;
            loop {
                // same walk as DomainBlockListFilter::isBlocked
                match p.find('.') {
                    None => break,
                    Some(i) => {
                        p = &p[i + 1..];
                        if !p.contains('.') {
                            break; // a bare TLD is never matched
                        }
                        if names_seen.contains(p) {
                            drop = true;
                            break;
                        }
                    }
                }
            }
            if drop {
                covered += 1;
            } else {
                kept.push(nm);
            }
        }
    }
    let kept_len = kept.len();
    let hash_mask: u64 = (1u64 << bits) - 1;
    let mut hashes: Vec<u64> = kept.iter().map(|nm| hash40(nm) & hash_mask).collect();
    hashes.sort_unstable();
    hashes.dedup();
    let collisions = kept_len - hashes.len();
    println!(
        "unique names   : {}  ({} duplicates, {} covered subdomains removed)",
        hashes.len(),
        duplicates,
        covered
    );

    let (m, k, entry, payload) = match build(&hashes, bits) {
        Ok(r) => r,
        Err(e) => die(&e),
    };

    let mut data: Vec<u8> = Vec::with_capacity(64 + payload.len());
    data.extend_from_slice(b"DNSB");
    data.extend_from_slice(&2u32.to_le_bytes());
    data.extend_from_slice(&(hashes.len() as u32).to_le_bytes());
    data.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    data.extend_from_slice(&sha256(&payload));
    // pad[3] = hash width; 0 means 40 so a 40-bit file is identical to what older firmware expects.
    data.extend_from_slice(&[m as u8, k as u8, entry as u8, if bits == FULL_BITS { 0 } else { bits as u8 }]);
    data.extend_from_slice(&[0u8; 12]);
    assert_eq!(data.len(), 64);
    data.extend_from_slice(&payload);

    let too_big = max_bytes > 0 && (data.len() as u64) > max_bytes;
    if let Err(e) = fs::write(&output, &data) {
        die(&format!("error: cannot write {}: {}", output, e));
    }

    println!("lines read     : {} ({} skipped)", lines, skipped);
    println!("names parsed   : {}", parsed);
    println!("duplicates     : {} removed", duplicates);
    println!(
        "subdomains     : {} removed (parent already listed){}",
        covered,
        if keep_subdomains { " [skipped: --keep-subdomains]" } else { "" }
    );
    if collisions > 0 {
        println!("hash clashes   : {} (different names, same {}-bit hash, stored once)", collisions, bits);
    }
    println!("unique domains : {}", hashes.len());
    let fp = hashes.len() as f64 / (1u64 << bits) as f64;
    println!(
        "hash width     : {} bits; an unlisted name is blocked by mistake about 1 time in {:.0} (per name looked up)",
        bits,
        1.0 / fp
    );
    if bits < FULL_BITS {
        println!("NOTE           : needs firmware that reads the hash width (header byte 51); older firmware would block nothing");
    }
    println!(
        "file size      : {} bytes ({:.2} bytes/domain), m={} k={}, directory entries {} bytes",
        data.len(),
        data.len() as f64 / hashes.len() as f64,
        m,
        k,
        entry
    );
    if too_big {
        let over = data.len() as u64 - max_bytes;
        println!(
            "WARNING        : the file is {} bytes, {} bytes ({:.0}%) over --max-bytes {}. The device will reject it unless its blocklist partition is at least {} bytes.",
            data.len(),
            over,
            100.0 * over as f64 / max_bytes as f64,
            max_bytes,
            data.len()
        );
    }
}
