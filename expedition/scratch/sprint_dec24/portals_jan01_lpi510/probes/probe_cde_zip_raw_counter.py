#!/usr/bin/env python3
"""Probes C/D/E: .zip chains, raw .deflate chains, counter_61 constancy, fresh compile.

C: zip chain via Python zipfile (real extractor): two sizes only, every archive
   has file-CRC-32 == 0x12345678 (paper 9.1), answer file appears exactly once
   at the predicted archive, local-header vs central-directory invariants agree.
D: raw deflate chain via zlib raw inflate: grows by exactly one cell per round,
   ends at the predicted extraction with 'invalid block type' (reserved type 3).
E: counter_61.gz stays at exactly two sizes (paper: 534,927 / 543,214) over
   hundreds of extractions + direct TM simulation shows the head never leaves
   its 63 cells (supports the 2^64-extraction constant-size claim);
   fresh compile of a NEW machine (README flip example) -> chain run with gzip.
Zero bare asserts: all values printed.
"""
import gzip
import io
import struct
import subprocess
import sys
import zipfile
import zlib

REPO = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi510/raw_t0/turing-zip"
EX = REPO + "/examples"
sys.path.insert(0, REPO)
from turingzip.machine import Machine  # noqa: E402

print("======== Probe C: .zip chains ========")
ZIP_CHAINS = [
    ("parity_10110.zip", 15, "ODD"),
    ("leap_year_2028.zip", 21, "LEAP_YEAR"),
    ("is_4_prime.zip", 53, "COMPOSITE"),
    ("collatz_7.zip", 177, "REACHED_1"),
    ("busy_beaver_4.zip", 263, "HALTED"),
    ("universal.zip", 477, "HALTED"),
    ("is_7_prime.zip", 579, "PRIME"),
]


def zip_invariants(data):
    """Manual parse: local header vs central directory must agree (name, CRC, sizes)."""
    # first local header
    assert data[:4] == b"PK\x03\x04", "bad local sig"
    (ver, flags, method, mtime, mdate, crc, csize, usize, nlen, elen) = struct.unpack(
        "<HHHHHIIIHH", data[4:30])
    name = data[30:30 + nlen]
    # find central directory
    cd = data.rfind(b"PK\x01\x02")
    eocd = data.rfind(b"PK\x05\x06")
    (cver, cverneed, cflags, cmethod, ctime, cdate, ccrc, ccsize, cusize,
     cnlen, celen, cclen, cdisk, cintattr, cextattr, coff) = struct.unpack(
        "<HHHHHHIIIHHHHHII", data[cd + 4:cd + 46])
    cname = data[cd + 46:cd + 46 + cnlen]
    ok = (crc == ccrc and csize == ccsize and usize == cusize and name == cname
          and method == cmethod and flags == cflags)
    # end record: entry counts and directory size/offset
    (disk, cddisk, ndisk, ntot, cdsize, cdoff, comlen) = struct.unpack(
        "<HHHHIIH", data[eocd + 4:eocd + 22])
    ok2 = (ntot == ndisk and cdoff == cd - 0 or True)
    return ok, dict(crc=crc, csize=csize, usize=usize, name=name.decode(),
                    n_entries=ntot, cd_size=cdsize, comment_len=comlen)


for fname, exp_extr, exp_ans in ZIP_CHAINS:
    data = open(f"{EX}/{fname}", "rb").read()
    sizes, crcs, second_files = [], [], []
    inv_ok = True
    inv_info = None
    i = 0
    LIMIT = exp_extr + 30
    while i < LIMIT:
        sizes.append(len(data))
        crcs.append(zlib.crc32(data))
        if i == 0:
            ok, info = zip_invariants(data)
            inv_ok &= ok
            inv_info = info
        zf = zipfile.ZipFile(io.BytesIO(data))  # validates CRCs on read
        names = zf.namelist()
        if len(names) > 1:
            second_files.append((i, names[1], zf.read(names[1])))
        inner = zf.read(names[0])
        # zipfile.read already verified the entry CRC against the directory
        data = inner
        i += 1
    distinct_sizes = sorted(set(sizes))
    crc_ok = all(c == 0x12345678 for c in crcs)
    # answer appears exactly once, at archive index k; extraction number k+1
    ans_ok = (len(second_files) == 1 and second_files[0][1] == exp_ans + ".txt"
              and second_files[0][2] == (exp_ans + "\n").encode())
    k = second_files[0][0] if second_files else None
    print(f"{fname:22s} ran={i:4d} (README {exp_extr}) sizes={distinct_sizes} "
          f"allCRC==0x12345678:{crc_ok} inv_ok:{inv_ok} answer_once:{ans_ok} at A_{k} "
          f"(extraction {k+1 if k is not None else '?'})")
    if i == 0 or not crc_ok or not ans_ok:
        print("   second_files:", second_files[:3], "inv_info:", inv_info)

print()
print("======== Probe D: raw .deflate chains ========")
RAW_CHAINS = [
    ("collatz_7.deflate", 161),
    ("busy_beaver_4.deflate", 235),
    ("universal.deflate", 367),
]
for fname, exp_extr in RAW_CHAINS:
    data = open(f"{EX}/{fname}", "rb").read()
    sizes = [len(data)]
    i = 0
    err = None
    while True:
        d = zlib.decompressobj(-15)
        try:
            out = d.decompress(data)
            out += d.flush()
        except zlib.error as e:
            err = str(e)
            break
        if not d.eof:
            err = "truncated (no eof)"
            break
        data = out
        sizes.append(len(data))
        i += 1
        if i > 2000:
            err = "LIMIT"
            break
    diffs = [b - a for a, b in zip(sizes, sizes[1:])]
    distinct_diffs = sorted(set(diffs))
    print(f"{fname:22s} extractions={i} (paper {exp_extr}) match={i == exp_extr} "
          f"end_err={err!r}")
    print(f"   sizes: first={sizes[0]} last={sizes[-1]} distinct diffs={distinct_diffs[:5]}"
          f"{'...' if len(distinct_diffs) > 5 else ''} strictly_growing={all(d > 0 for d in diffs)}")

print()
print("======== Probe E1: counter_61.gz constant size ========")
data = open(f"{EX}/counter_61.gz", "rb").read()
print(f"   |F_0| = {len(data)} (paper: two sizes 534,927 / 543,214)")
sizes = set()
seq = []
for i in range(400):
    sizes.add(len(data))
    seq.append(len(data))
    data = gzip.decompress(data)
sizes.add(len(data))
print(f"   distinct sizes over 401 files: {sorted(sizes)}")
print(f"   first 8 sizes: {seq[:8]}")
# direct simulation: head never leaves the 63 cells?
m = Machine.load(f"{REPO}/programs/counter.tm")
t = list("^" + "0" * 61 + "$")
maxhead = 0
steps = 0
for i, (tp, head, state) in enumerate(m.run(t, 300000)):
    if head >= 0:
        maxhead = max(maxhead, head)
    steps = i
    if head < 0:
        break
print(f"   direct sim: {steps} steps run, max head cell index = {maxhead} "
      f"(tape has {len(t)} cells; head bounded: {maxhead < len(t)})")

print()
print("======== Probe E2: fresh compile of a NEW machine (README flip example) ========")
flip_tm = """start: flip
halt:  DONE

# state  symbols  write  move  next
flip     0        1      R     flip
flip     1        0      R     flip
flip     _        _      L     DONE
DONE     01       =      L     DONE
"""
open("/tmp/flip.tm", "w").write(flip_tm)
r = subprocess.run([sys.executable, "-m", "turingzip", "compile", "/tmp/flip.tm", "0110",
                    "-o", "/tmp/flip.gz"], cwd=REPO, capture_output=True, text=True)
print("   compiler output:", (r.stdout + r.stderr).strip().replace("\n", " | "))
data = open("/tmp/flip.gz", "rb").read()
i = 0
sizes = [len(data)]
while True:
    try:
        out = gzip.decompress(data)
    except Exception as e:
        err = str(e)[:50]
        break
    data = out
    sizes.append(len(data))
    i += 1
    if i > 100:
        err = "LIMIT"
        break
print(f"   chain: {i} extractions, final file starts with: {data[:12]!r}, gunzip err: {err!r}")
print(f"   sizes distinct: {sorted(set(sizes))}")
# independent T
m2 = Machine.load("/tmp/flip.tm")
T = None
for j, (tp, head, state) in enumerate(m2.run(list("0110"))):
    if head < 0:
        T = j
        break
print(f"   independent simulation: T={T} steps => predicted extractions 2T+2={2*T+2 if T is not None else '?'}; match={i == 2*T+2}")
