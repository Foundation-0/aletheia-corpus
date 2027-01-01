#!/usr/bin/env python3
"""Probe F: adversarial junk-mutation test (paper Lemma 1 + condition V0).

Claim under test: a cell's first J bytes (junk) lie inside the skipped extra
field of the preceding header, so ARBITRARY junk bytes must not change what
the file extracts to (Lemma 1: (V1)-(V3) remain true for any cell of state x).
We mutate every cell's junk (and Z's junk) in parity_10110.gz's F_0 with random
bytes and with 0xFF, then check with REAL gzip that:
  (a) Ext(mutated F_0) == Ext(F_0) byte-for-byte;
  (b) the entire 24-extraction chain is byte-identical from F_1 on.
Also catalogs what lean/TuringZip/Spec.lean rejects that RFC 1952 allows.
Zero bare asserts: all values printed.
"""
import gzip
import random
import sys

REPO = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi510/raw_t0/turing-zip"
EX = REPO + "/examples"
sys.path.insert(0, REPO)
from turingzip.machine import Machine  # noqa: E402
from turingzip.gz.compiler import GzCompiler  # noqa: E402

machine = Machine.load(f"{REPO}/programs/parity.tm")
comp = GzCompiler(machine)
J = comp.junk_size
CELL = comp.cell_size
Z = len(comp.last_cell)
U = CELL + 20
tape = list("10110")
n = len(tape)

orig = open(f"{EX}/parity_10110.gz", "rb").read()
expected_len = 48 + n * U + Z
print(f"junk J={J}, cell={CELL}, u={U}, |Z|={Z}, n={n}")
print(f"|F_0|={len(orig)} expected 48+n*u+|Z|={expected_len} match={len(orig) == expected_len}")


def mutate(data, fill):
    """Randomize the junk of every cell and of Z; keep all lengths/headers."""
    d = bytearray(data)
    rng = random.Random(479)
    # cells start at offset 48; cell k occupies [48+k*U, 48+k*U+CELL), then 20-byte header
    for k in range(n):
        off = 48 + k * U
        for j in range(J):
            d[off + j] = fill(rng) if callable(fill) else fill
    zoff = 48 + n * U
    for j in range(J):
        d[zoff + j] = fill(rng) if callable(fill) else fill
    return bytes(d)


def run_chain(data, limit=30):
    files = [data]
    i = 0
    while i < limit:
        try:
            out = gzip.decompress(data)
        except Exception:
            break
        files.append(out)
        data = out
        i += 1
    return files


base_chain = run_chain(orig)
print(f"original chain: {len(base_chain) - 1} extractions")

for label, fill in [("random bytes", lambda rng: rng.randrange(256)), ("all 0xFF", 0xFF), ("all 0x00", 0x00)]:
    mut = mutate(orig, fill)
    same_ext = gzip.decompress(mut) == gzip.decompress(orig)
    mut_chain = run_chain(mut)
    # F_0 differs (junk), everything from F_1 on must be identical
    identical_from_F1 = (len(mut_chain) == len(base_chain)
                         and all(a == b for a, b in zip(mut_chain[1:], base_chain[1:])))
    print(f"mutation {label:14s}: Ext(F_0) identical: {same_ext}; "
          f"chain identical from F_1 on: {identical_from_F1}; "
          f"chain length: {len(mut_chain) - 1} (orig {len(base_chain) - 1})")

# also: mutate junk in a MID-CHAIN file (F_10) and check the rest of the chain
mid = base_chain[10]
# F_10 is an ACT file with skip: layout = name(28) + skip(16) + c_0(cell) + H(20) + cells...
# c_0 occupies [44, 44+CELL), then header 20, then real cells each U bytes, then Z
n_cells = (len(mid) - 44 - Z) // U - 1
print(f"\nF_10: |F|={len(mid)}, derived real cells n={n_cells} (sim says 6)")
d = bytearray(mid)
rng = random.Random(12)
# junk of c_0 at offset 44, then each real cell at 44 + CELL + 20 + k*U
offsets = [44] + [44 + CELL + 20 + k * U for k in range(n_cells)]
zoff = len(mid) - Z
offsets.append(zoff)
for off in offsets:
    for j in range(J):
        d[off + j] = rng.randrange(256)
mut_mid = bytes(d)
same = gzip.decompress(mut_mid) == gzip.decompress(mid)
print(f"mid-chain junk mutation: Ext(F_10) identical: {same}")

print("\n======== Spec.lean strictness catalog (what Lean rejects that RFC 1952 allows) ========")
spec = open(f"{REPO}/lean/TuringZip/Spec.lean").read()
import re
for kw in ["dynamic", "comment", "FHCRC", "FTEXT", "header checksum", "extra"]:
    hits = [l.strip() for l in spec.splitlines() if kw.lower() in l.lower()][:3]
    if hits:
        print(f"  {kw}: {hits}")
print("  (lean/README.md states: Spec.lean rejects dynamic Huffman codes, comments,")
print("   header checksums, the text flag, and extra fields with labels other than TM;)")
