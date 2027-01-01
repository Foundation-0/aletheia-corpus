#!/usr/bin/env python3
"""Probe B (final): end-to-end .gz chains with REAL gzip (zlib), exact size law.

Validates per chain:
  (1) every extraction succeeds under real gzip (=> every member CRC-32 + ISIZE
      in every intermediate file is correct -- this is the CRC-forge check);
  (2) extraction count == 2T+2 with T from an independent direct TM simulation;
  (3) stored names alternate tock.gz/tick.gz and the last stored name == answer;
  (4) the EXACT size law of paper Section 5.5:
        F_0, SHIFT files:      |F| = 48 + n*u + |Z|
        ACT files with skip:   |F| = 28 + 16 + (n+1)*u + |Z|
        F_{2T+1} (name q):     |F| = (21+len(q)) + 20 + n*u + |Z|
      with u = |C(x)H(x)|, |Z|, |C(x)| taken from the repo's own GzCompiler,
      and n cross-checked against the simulated tape cells in use;
  (5) Theorem 1.4 bound: max|F_i| <= c * m with m = tape cells visited.
Zero bare asserts: all values printed.
"""
import gzip
import sys

REPO = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_jan01_lpi510/raw_t0/turing-zip"
sys.path.insert(0, REPO)
from turingzip.machine import Machine  # noqa: E402
from turingzip.gz.compiler import GzCompiler  # noqa: E402

EX = REPO + "/examples"
BS = chr(92)
PAT = BS + "{([^{}]+|[{}])" + BS + "*(" + BS + "d+)" + BS + "}"

import re  # noqa: E402


def expand(tape):
    return re.sub(PAT, lambda m: m[1] * int(m[2]), tape)


CHAINS = [
    ("parity_10110.gz", "parity", "10110", 24, "ODD"),
    ("leap_year_2028.gz", "leap_year", "2028", 20, "LEAP_YEAR"),
    ("brackets.gz", "brackets", "^(()())", 60, "BALANCED"),
    ("palindrome.gz", "palindrome", "racecar", 80, "PALINDROME"),
    ("is_4_prime.gz", "prime", "^{1*4}|AA", 124, "COMPOSITE"),
    ("collatz_7.gz", "collatz", "_111", 188, "REACHED_1"),
    ("busy_beaver_4.gz", "busy_beaver", "0000000000s", 236, "HALTED"),
    ("universal.gz", "universal", "_;10;;1;x101", 384, "HALTED"),
    ("coprime_4_9.gz", "coprime", "^{1*4}:{1*9}", 832, "COPRIME"),
    ("is_7_prime.gz", "prime", "^{1*7}|AA", 1796, "PRIME"),
]


def stored_name(data):
    if len(data) < 10 or data[:3] != b"\x1f\x8b\x08":
        return None
    flags = data[3]
    at = 10
    if flags & 4:
        xlen = int.from_bytes(data[at:at + 2], "little")
        at += 2 + xlen
    if flags & 8:
        end = data.index(b"\0", at)
        return data[at:end].decode("latin-1")
    return None


def simulate(program, tape):
    """Direct TM run. Returns (T, n_s, tlen, machine) with n_s[s] = tape cells
    in use after s steps, for s = 0..T."""
    m = Machine.load(f"{REPO}/programs/{program}.tm")
    t = list(expand(tape))
    tlen = len(t)
    maxhead = 0
    n_s = []
    T = None
    for i, (tp, head, state) in enumerate(m.run(t)):
        if head >= 0:
            maxhead = max(maxhead, head)
        n_s.append(max(tlen, maxhead + 1))  # n_s[i] = cells after i steps
        if head < 0:
            T = i
            break
    return T, n_s, tlen, m


print(f"{'file':20s} {'extr':>5s} {'2T+2':>5s} {'ans':5s} {'names':5s} {'sizelaw':7s} {'n==sim':6s} {'max|F|':>8s} {'m':>4s} {'max|F|/m':>9s} {'u':>7s}")
all_ok = True
for fname, prog, tape, exp_extr, exp_ans in CHAINS:
    T, n_s, tlen, machine = simulate(prog, tape)
    comp = GzCompiler(machine)
    u = comp.cell_size + 20          # |C(x) H(x)|
    Z = len(comp.last_cell)          # |Z|
    C = comp.cell_size                # |C(x)|

    data = open(f"{EX}/{fname}", "rb").read()
    sizes = [len(data)]
    names = [stored_name(data)]
    i = 0
    err = None
    while True:
        try:
            out = gzip.decompress(data)
        except Exception as e:
            err = str(e)[:50]
            break
        data = out
        sizes.append(len(data))
        names.append(stored_name(data))
        i += 1
        if i > 6000:
            err = "LIMIT"
            break
    extr = i
    last = data  # first non-gzip file

    # (2) count
    count_ok = (extr == exp_extr) and (T is not None and extr == 2 * T + 2)
    # (3) names
    ans_ok = last.startswith(exp_ans.encode() + b"\n")
    alt_ok = all(names[j] == ("tock.gz" if j % 2 == 0 else "tick.gz")
                 for j in range(extr - 1)) if extr >= 2 else False
    final_name_ok = (names[extr - 1] == exp_ans) if extr >= 1 else False
    names_ok = alt_ok and final_name_ok and ans_ok

    # (4) exact size law for every valid gzip file F_0..F_{extr-1}
    law_ok = True
    n_match = True
    law_msgs = []
    for j in range(extr):  # F_j, all valid gzip
        sz = sizes[j]
        if j == 0:
            num = sz - 48 - Z
            n = num / u if num % u == 0 else None
            kind = "F0"
        elif j == extr - 1:  # F_{2T+1}: SHIFT file with name(q)
            prefix = 21 + len(exp_ans) + 20
            num = sz - prefix - Z
            n = num / u if num % u == 0 else None
            kind = "last-shift"
        elif j % 2 == 1:  # SHIFT file
            num = sz - 48 - Z
            n = num / u if num % u == 0 else None
            kind = "shift"
        else:  # ACT file with skip: 28 + 16 + (n+1)*u + Z
            num = sz - 44 - Z
            n = (num / u - 1) if num % u == 0 else None
            kind = "act-skip"
        if n is None or n < 1 or n != int(n):
            law_ok = False
            law_msgs.append(f"F_{j}({kind}) size={sz} not on law (u={u},Z={Z})")
            continue
        n = int(n)
        # cross-check n against simulation
        s = j // 2
        if j % 2 == 0:  # ACT file F_{2s}: real cells = n_s
            if s < len(n_s) and n != n_s[s]:
                n_match = False
                law_msgs.append(f"F_{j} n={n} != sim n_s={n_s[s] if s < len(n_s) else '?'}")
        else:  # SHIFT file F_{2s+1}: n in {n_s, n_s+1}
            if s < len(n_s) and n not in (n_s[s], n_s[s] + 1):
                n_match = False
                law_msgs.append(f"F_{j} n={n} not in {{n_s={n_s[s]}, n_s+1}}")

    # (5) Theorem 1.4: max|F| <= c*m
    m_max = max(n_s) if n_s else tlen
    maxF = max(sizes[:extr])
    ratio = maxF / m_max

    ok = count_ok and names_ok and law_ok and n_match
    all_ok &= ok
    print(f"{fname:20s} {extr:5d} {2*T+2 if T is not None else -1:5d} {str(ans_ok):5s} "
          f"{str(names_ok):5s} {str(law_ok):7s} {str(n_match):6s} {maxF:8d} {m_max:4d} {ratio:9.1f} {u:7d}")
    if not ok:
        for msg in law_msgs[:6]:
            print("    ", msg)
        print(f"     count_ok={count_ok} (README={exp_extr}, 2T+2={2*T+2 if T is not None else '?'}), "
              f"alt_ok={alt_ok}, final_name_ok={final_name_ok}, err={err!r}")

print()
print("ALL CHAINS FULLY VERIFIED:", all_ok)
