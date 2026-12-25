"""Exact re-checks made by the retro audit. Reads the portal capture as text only.
Run: python3 -I -B retro_checks.py   (prints one line per check, exits 1 on any FAIL)."""
import datetime, itertools, math, re, sys
from decimal import Decimal, getcontext
from pathlib import Path

getcontext().prec = 80
ROOT = Path(__file__).resolve().parent.parent
RAW = (ROOT / "eim1_portal_raw.md").read_text(encoding="utf-8").split("\n")
FAILS = []


def check(name, ok, detail=""):
    if not ok:
        FAILS.append(name)
    print(("PASS" if ok else "FAIL"), name, detail)


# ---- vow: decode both messages from the posted poem and parity sets
words = re.findall(r"[\w’]+", " ".join(RAW[2416:2437]))
check("vow.word_count_77", len(words) == 77, f"{len(words)} words")
SETS = [(1, 3, 4, 5), (2, 4, 5, 6), (3, 5, 6, 7)]          # raw L2366-2386
BOOK = dict(zip("ADEFILMNOPQRSTUV",
                "EEEE EEEY EEYE EEYY EYEE EYEY EYYE EYYY YEEE YEEY YEYE YEYY YYEE YYEY YYYE YYYY".split()))
INV = {v: k for k, v in BOOK.items()}
primary, positions = "", []
for i in range(11):
    line = ["Y" if w[0] in "Yy" else "E" for w in words[7 * i:7 * i + 7]]
    syn = tuple(sum(line[p - 1] == "Y" for p in s) % 2 for s in SETS)
    col = {p: tuple(int(p in s) for s in SETS) for p in range(1, 8)}
    pos = next((p for p in col if col[p] == syn), 0)
    if pos:
        line[pos - 1] = "E" if line[pos - 1] == "Y" else "Y"
    positions.append(pos)
    primary += INV.get("".join(line[:4]), "?")
check("vow.primary_IDOOURSLEAR", primary == "IDOOURSLEAR", primary)
ABC = "ABCDEFGHIJKLMNOPQRSTUVWXYZ ."
n = 0
for ch in "YOURS.":
    n = n * 28 + ABC.index(ch)
digs, m = "", n
while m:
    digs, m = str(m % 7) + digs, m // 7
digs = digs.rjust(11, "0")
pos_s = "".join(map(str, positions))
check("vow.error_positions_are_base7_plus_1", pos_s == "".join(str(int(d) + 1) for d in digs),
      f"n={n} base7={digs} positions={pos_s}")
check("vow.comment_24424675367_equals_positions", pos_s == "24424675367", pos_s)
check("vow.comment_in_capture", any("24424675367" in line for line in RAW[2406:2409]))

# ---- golden-ratio clock letters
PHI = (1 + Decimal(5).sqrt()) / 2


def interval(word):
    lo, hi = Decimal(0), Decimal(1)
    for ch in reversed(word):
        if ch == "早":
            lo, hi = lo / PHI, hi / PHI
        else:
            lo, hi = (lo + PHI) / PHI ** 2, (hi + PHI) / PHI ** 2
    return lo, hi


def years(word):
    return sum(1 if c == "早" else 2 for c in word)


russell = re.search(r"([早晚]{20,})", RAW[3604]).group(1)
hooke = re.search(r"([早晚]{15,})", RAW[2232]).group(1)
for who, word, frac, y, chars in (("russell", russell, Decimal(13) / 16, 44, 30),
                                  ("hooke", hooke, Decimal(137) / 144, 32, 21)):
    lo, hi = interval(word)
    check(f"clock.{who}_letter", len(word) == chars and years(word) == y and lo <= frac < hi
          and abs((hi - lo) - PHI ** -y) < Decimal("1e-60"),
          f"len={len(word)} years={years(word)} width_s={float(86400 * (hi - lo)):.6g}")
check("clock.55us", abs(float(86400 * PHI ** -44) * 1e6 - 55.088) < 0.001,
      f"{float(86400 * PHI ** -44) * 1e6:.4f} us")


def pisano(q):
    a, b, k = 0, 1 % q, 0
    while True:
        a, b, k = b, (a + b) % q, k + 1
        if (a, b) == (0, 1 % q):
            return k


check("clock.pisano_16_144", pisano(16) == pisano(144) == 24)
F = [0, 1]
for _ in range(130):
    F.append(F[-1] + F[-2])
L = lambda k: F[k - 1] + F[k + 1]
check("clock.return_grid_gcd", all(math.gcd(F[4 * j], F[4 * j - 1] - 1) == F[2 * j]
      and math.gcd(F[4 * j - 2], F[4 * j - 3] - 1) == L(2 * j - 1) for j in range(1, 31)))

# ---- dyed-wool example (raw L2455-2459)
sent = re.sub(r"^\d+: ", "", RAW[2456])
bits = "".join(str(len(w) % 2) for w in re.findall(r"[A-Za-z]+", sent))
check("dye.word_length_parity_1011100", bits == "1011100", f"{sent!r} -> {bits}")


# ---- FIFO side-information rate R_B
def rate(B):
    g = lambda x: sum(x ** i for i in range(1, B + 1)) / (x - 1)
    lo, hi = 1.0 + 1e-9, 4.0
    for _ in range(300):
        a, b = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        lo, hi = (lo, b) if g(a) < g(b) else (a, hi)
    return math.log2(g(lo))


want = {2: math.log2(3 + 2 * math.sqrt(2)), 3: 3.7615, 4: 4.6073, 8: 6.6220, 16: 8.6256}
check("fifo.R_B_table", all(abs(rate(B) - v) < 1e-4 for B, v in want.items()),
      " ".join(f"B={B}:{rate(B):.4f}" for B in want))

# ---- byte witness for the Gini bound
win = [[9] * 5 + [4] * 3] * 22 + [[9] * 6 + [4] * 2] * 3
N = sum((h + 7) // 8 for w in win for h in w)
OPT = sum(max(len(w), (sum(w) + 7) // 8) for w in win)
g = sum(h * h for w in win for h in w) / sum(map(sum, win))
check("waves.gini_witness_41_25", (N, OPT, g) == (328, 200, 8.0) and N * 25 == OPT * 41
      and abs(1 + (g / (18 - g)) ** 2 - 41 / 25) < 1e-12, f"N={N} OPT={OPT} g={g}")


# ---- dials: number of fastest rhythms
def cuts(n, k):
    return [[]] if n == 0 else [[p] + r for p in range(1, min(n, k) + 1) for r in cuts(n - p, k)]


ok = True
for nn in range(1, 13):
    for k in range(1, nn + 1):
        cs = cuts(nn, k)
        r = -(-nn // k)
        ok &= sum(len(c) == r for c in cs) == math.comb(k * r - nn + r - 1, r - 1)
check("dials.fastest_count_formula_n_le_12", ok)
# the 1, 8, 8 programs depend on the source's buffer order; only the two free programs are recounted
check("dials.census_159_b2_b4", (len(cuts(8, 2)), len(cuts(8, 4))) == (34, 108) and 1 + 8 + 8 + 34 + 108 == 159,
      f"b2={len(cuts(8, 2))} b4={len(cuts(8, 4))}; 1,8,8 taken from the source")

# ---- Singing Lear: every line of a 4x4x4 bit cube has even parity
rows, rank = [], 0
for axis in range(3):
    for u, v in itertools.product(range(4), repeat=2):
        m = 0
        for t in range(4):
            c = [u, v]
            c.insert(axis, t)
            m |= 1 << (16 * c[0] + 4 * c[1] + c[2])
        rows.append(m)
while rows:
    m = rows.pop()
    if m:
        rank += 1
        low = m & -m
        rows = [r ^ m if r & low else r for r in rows]
check("lear.parity_rank_37_dim_27", (len(range(48)), rank, 64 - rank) == (48, 37, 27),
      f"rank={rank}; distance 8 follows from the product-code theorem, not recomputed")

# ---- vow code: 16 unused codewords tile F_2^7
H = [tuple(int(p in s) for s in SETS) for p in range(1, 8)]
code = [w for w in itertools.product((0, 1), repeat=7)
        if all(sum(w[i] * H[i][r] for i in range(7)) % 2 == 0 for r in range(3))]
det = sum(tuple(b ^ (i == j) for j, b in enumerate(w)) in set(code)
          for w in itertools.product((0, 1), repeat=7) if w not in set(code) for i in range(7))
check("vow.detect_112_of_784", len(code) == 16 and det == 112, f"{det}/{112 * 7}")

# ---- portal counts
check("rings.pair_partition", 45 + 7 + 26 + 58 == math.comb(17, 2), "71 ringed of 136")
rows_t = [419, 300, 250, 179, 164, 154, 94, 32, 27, 20, 20, 16, 14]
roll = [300169, 135613, 116558, 115076, 94324, 93969, 63174, 36697, 23551, 21028, 18311, 10563, 7916, 6136, 5491]
check("daughter.theme_tables_sum", sum(rows_t) == 1689 and sum(roll) == 2 ** 20, f"{sum(rows_t)} {sum(roll)}")
# ---- vow capacity: why eleven lines
check("vow.eleven_lines_is_minimal", 7 ** 10 < 28 ** 6 <= 7 ** 11 and 16 * 7 == 112 and len("YOURS.") == 6,
      f"7^10={7 ** 10} < 28^6={28 ** 6} <= 7^11={7 ** 11}")

# ---- Darwin's square (raw L2100)
sq = re.findall(r"Line[1-8]([\u4e00-\u9fff]{8})", RAW[2099])[:8]
d1 = "".join(sq[i][i] for i in range(8))
d2 = "".join(sq[i][7 - i] for i in range(8))
check("darwin.diagonals", len(sq) == 8 and (d1, d2) == ("一生春衣渡雪春時", "衣春梳秋雪成將春"), f"{d1} / {d2}")
final = re.findall(r"[\u4e00-\u9fff]{8}", RAW[2107])
check("darwin.announced_copy_differs_in_one_char", len(final) == 2 and final[0] == d1
      and sum(a != b for a, b in zip(final[1], d2)) == 1, f"announced {final[-1]}")

# ---- daughter: training themes against self-conversation themes (raw L1312, L1322)
train = dict(zip("time nature song speech love coming objects youme dreams numbers gifts presence names".split(), rows_t))
gen = dict(zip("time song love nature speech coming blank objects numbers youme names presence function gifts dreams".split(), roll))
P = {k: v / 1689 for k, v in train.items()}
Q = {k: v / 2 ** 20 for k, v in gen.items()}
tv = sum(abs(P.get(k, 0) - Q.get(k, 0)) for k in set(P) | set(Q)) / 2
check("daughter.theme_total_variation", 0 < tv < 1, f"TV={tv:.4f}")

print("INFO game.marry_number_as_unix_us",
      datetime.datetime.fromtimestamp(1797659605.644434, datetime.timezone.utc))

print(f"{len(FAILS)} failed")
sys.exit(1 if FAILS else 0)
