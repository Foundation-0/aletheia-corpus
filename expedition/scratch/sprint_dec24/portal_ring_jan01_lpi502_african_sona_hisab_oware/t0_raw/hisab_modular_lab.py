#!/usr/bin/env python3
"""LPI-502 phase-1 lab: modular awfaq walks, 32-bank swizzle, Bahire Hasab, Swahili probes.

Law-5 boundary
--------------
The gcd criteria below are modern arithmetic of the uniform-step / Latin-product
family. They are not a transcription of a Katsina folio. Attested for
Muhammad ibn Muhammad al-Fullani al-Kishnawi is that he wrote on awfaq (magic
squares), including Bahjat al-afaq in Cairo in the early 1730s, with procedures
through order 11. The ordinary magic constant n*(n*n+1)/2 is the standard one
secondary sources attribute to that work. Even-order bordered constructions are
a different family from a single torus walk.

Bahire Hasab formulas follow the church-school arithmetic recorded for the
Alexandrian computus in Ge'ez / Amharic teaching (Wenber, Abekte, Metqi,
Tinte Qemer = (A + floor(A/4)) mod 7, 532 = 19*28). No Sankore manuscript was
opened in this session, so no Timbuktu operator is claimed.

Swahili probes are a frozen grammar-book lexicon (kitabu/vitabu, mwalimu/walimu,
darasa/madarasa, wakati/nyakati, hesabu, saa, and the 6/7/9 numeral split).
They are a test design for a held-out `sw` eval, not a scored bayt-al-hikma run.
"""

from __future__ import annotations

import math
from math import gcd


def egcd(a: int, b: int) -> tuple[int, int, int]:
    if b == 0:
        return a, 1, 0
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def modinv(a: int, m: int) -> int:
    g, x, _ = egcd(a % m, m)
    if g != 1:
        raise ValueError(f"no inverse of {a} mod {m}")
    return x % m


# ---------------------------------------------------------------------------
# 1. Affine placement walk
# (r, c) = (r0 + a*t + u*floor(t/n), c0 + b*t + v*floor(t/n)) mod n
# With t = i*n + j this is the linear map (i, j) -> (u*i + a*j, v*i + b*j).
# ---------------------------------------------------------------------------

def placement(n: int, a: int, b: int, u: int, v: int, r0: int = 0, c0: int = 0):
    S = [[None] * n for _ in range(n)]
    for t in range(n * n):
        r = (r0 + a * t + u * (t // n)) % n
        c = (c0 + b * t + v * (t // n)) % n
        if S[r][c] is not None:
            return None
        S[r][c] = t
    return S


def sums_of(S):
    n = len(S)
    rows = [sum(S[r]) for r in range(n)]
    cols = [sum(S[r][c] for r in range(n)) for c in range(n)]
    main = sum(S[i][i] for i in range(n))
    anti = sum(S[i][n - 1 - i] for i in range(n))
    return rows, cols, main, anti


def is_semi(S) -> bool:
    rows, cols, _, _ = sums_of(S)
    return len(set(rows)) == 1 and len(set(cols)) == 1


def is_magic(S) -> bool:
    rows, cols, main, anti = sums_of(S)
    target = rows[0]
    return len(set(rows)) == 1 and len(set(cols)) == 1 and main == target and anti == target


def is_pan(S) -> bool:
    if S is None or not is_magic(S):
        return False
    n = len(S)
    target = sum(S[0])
    for k in range(n):
        if sum(S[i][(i + k) % n] for i in range(n)) != target:
            return False
        if sum(S[i][(k - i) % n] for i in range(n)) != target:
            return False
    return True


def brief_cond(n, a, b, u, v) -> bool:
    """Slogan in the portal brief: gcd(a,n)=gcd(b,n)=gcd(av-bu,n)=1."""
    return gcd(a, n) == 1 and gcd(b, n) == 1 and gcd(a * v - b * u, n) == 1


def det_cond(n, a, b, u, v) -> bool:
    return gcd(u * b - a * v, n) == 1


def semi_cond(n, a, b, u, v) -> bool:
    return (
        det_cond(n, a, b, u, v)
        and gcd(a, n) == 1
        and gcd(b, n) == 1
        and gcd(u, n) == 1
        and gcd(v, n) == 1
    )


def pan_cond(n, a, b, u, v) -> bool:
    return (
        semi_cond(n, a, b, u, v)
        and gcd(a - b, n) == 1
        and gcd(a + b, n) == 1
        and gcd(u - v, n) == 1
        and gcd(u + v, n) == 1
    )


def scan_orders(orders: list[int]) -> dict:
    """Exhaustive check of the corrected iff statements on each order."""
    report = {}
    for n in orders:
        n_bij = n_brief = n_semi = n_magic = n_pan = 0
        bij_ne_det = brief_fp = brief_fn = 0
        semi_ne = pan_ne = magic_without_pancond = 0
        for a in range(n):
            for b in range(n):
                for u in range(n):
                    for v in range(n):
                        S = placement(n, a, b, u, v)
                        bij = S is not None
                        det = det_cond(n, a, b, u, v)
                        if bij != det:
                            bij_ne_det += 1
                        if not bij:
                            continue
                        n_bij += 1
                        br = brief_cond(n, a, b, u, v)
                        sm = is_semi(S)
                        mg = is_magic(S)
                        pn = is_pan(S)
                        sc = semi_cond(n, a, b, u, v)
                        pc = pan_cond(n, a, b, u, v)
                        if br:
                            n_brief += 1
                        if sm:
                            n_semi += 1
                        if mg:
                            n_magic += 1
                        if pn:
                            n_pan += 1
                        if br and not sm:
                            brief_fp += 1
                        if sm and not br:
                            brief_fn += 1
                        if sm != sc:
                            semi_ne += 1
                        if pn != pc:
                            pan_ne += 1
                        if mg and not pc:
                            magic_without_pancond += 1
        report[n] = {
            "bijective": n_bij,
            "brief_gcd3": n_brief,
            "semimagic": n_semi,
            "magic": n_magic,
            "pandiagonal": n_pan,
            "bij_iff_det_failures": bij_ne_det,
            "brief_false_positives": brief_fp,
            "brief_false_negatives": brief_fn,
            "semi_iff_failures": semi_ne,
            "pan_iff_failures": pan_ne,
            "magic_outside_pan_cond": magic_without_pancond,
        }
    return report


def exists_four_axis(n: int) -> bool:
    """Linear bank (r,c) -> a*r + b*c is 1-way on row, col, diag, antidiag."""
    for a in range(n):
        if gcd(a, n) != 1:
            continue
        for b in range(n):
            if gcd(b, n) == 1 and gcd(a + b, n) == 1 and gcd(a - b, n) == 1:
                return True
    return False


# ---------------------------------------------------------------------------
# 2. Shared-memory banks
# ---------------------------------------------------------------------------

def axis_conflict(n: int, step: int) -> int:
    return gcd(step, n)


def count_ways(coords, bank, n: int) -> int:
    counts = [0] * n
    for r, c in coords:
        counts[bank(r, c) % n] += 1
    return max(counts)


def four_axes(n: int, bank) -> tuple[int, int, int, int]:
    row = count_ways([(0, c) for c in range(n)], bank, n)
    col = count_ways([(r, 0) for r in range(n)], bank, n)
    diag = count_ways([(k, k) for k in range(n)], bank, n)
    anti = count_ways([(k, (n - 1 - k) % n) for k in range(n)], bank, n)
    return row, col, diag, anti


def b1_parity_census(n: int = 32) -> dict:
    """Family bank = (c + a*r) mod n, a odd. Neon stdout called a=3 '2-way on both diags'."""
    counts = {}
    for a in range(1, n, 2):
        diag = gcd(a + 1, n)
        anti = gcd(a - 1, n)

        def v2(x: int) -> int:
            x = abs(x)
            if x == 0:
                return 99
            k = 0
            while x % 2 == 0:
                x //= 2
                k += 1
            return k

        if not (sorted((v2(a + 1), v2(a - 1)))[0] == 1 and sorted((v2(a + 1), v2(a - 1)))[1] >= 2):
            raise AssertionError((a, diag, anti))
        key = (1, 1, diag, anti)
        counts[key] = counts.get(key, 0) + 1
    return counts


def linear_pareto(n: int) -> dict:
    best = None
    winners = []
    clean = 0
    for a in range(n):
        for b in range(n):
            row = axis_conflict(n, b)
            col = axis_conflict(n, a)
            diag = axis_conflict(n, a + b)
            anti = axis_conflict(n, a - b)
            if row != 1 or col != 1:
                continue
            clean += 1
            worse = max(diag, anti)
            rec = (worse, diag, anti, a, b)
            if best is None or worse < best[0]:
                best = rec
                winners = [(a, b, diag, anti)]
            elif worse == best[0]:
                winners.append((a, b, diag, anti))
    return {"clean_row_col": clean, "best": best, "n_winners": len(winners), "sample": winners[:8]}


def tile_worst(n: int, bank, th: int, tw: int) -> int:
    worst = 1
    for r0 in range(n):
        for c0 in range(n):
            counts = [0] * n
            for y in range(th):
                for x in range(tw):
                    counts[bank((r0 + y) % n, (c0 + x) % n) % n] += 1
            worst = max(worst, max(counts))
    return worst


def search_xor_family(n: int = 32) -> list:
    """bank(r,c) = c XOR ((a*r) mod n). Rows are free. Columns need a odd."""
    hits = []
    for a in range(1, n, 2):
        f = [(a * r) % n for r in range(n)]
        if len(set(f)) != n:
            continue
        diag = [r ^ f[r] for r in range(n)]
        anti = [((n - 1 - r) ^ f[r]) for r in range(n)]
        if len(set(diag)) == n and len(set(anti)) == n:
            hits.append(a)
    return hits


def search_quadratic(n: int = 32) -> list:
    """bank = b*c + a*r + d*r*r mod n, gcd(b,n)=1, a odd so rows/cols can work."""
    hits = []
    for b in range(1, n, 2):
        for a in range(n):
            for d in range(1, n):  # d=0 is the linear family, already settled
                col = [(a * r + d * r * r) % n for r in range(n)]
                if len(set(col)) != n:
                    continue
                diag = [(b * r + a * r + d * r * r) % n for r in range(n)]
                anti = [(b * ((n - 1 - r) % n) + a * r + d * r * r) % n for r in range(n)]
                if len(set(diag)) == n and len(set(anti)) == n:
                    hits.append((a, b, d))
                    return hits
    return hits


# ---------------------------------------------------------------------------
# 3. Bahire Hasab, Dayan, kuttaka, Ethiopian multiplication
# ---------------------------------------------------------------------------

def wenber(A: int) -> int:
    return (A - 1) % 19


def abekte(w: int) -> int:
    return (11 * w) % 30


def metqi_residue(w: int) -> int:
    return (19 * w) % 30


def metqi_lifted(w: int) -> int:
    """Church-school representative: residue 0 is written 30, so Abekte+Metqi=30."""
    m = metqi_residue(w)
    return 30 if m == 0 else m


def tinte_qemer(A: int) -> int:
    """Weekday remainder of Meskerem 1: (A + floor(A/4)) mod 7.

    The addend in worked examples is floor(A/4) for that year (Metene Rabiet),
    not a universal constant.
    """
    return (A + A // 4) % 7


# Wikipedia / church table. Metqi month: >14 Meskerem else Tikimt.
GOLD_LUNAR = {
    0: (0, 30, "Meskerem"),
    1: (11, 19, "Meskerem"),
    2: (22, 8, "Tikimt"),
    3: (3, 27, "Meskerem"),
    4: (14, 16, "Meskerem"),
    5: (25, 5, "Tikimt"),
    6: (6, 24, "Meskerem"),
    7: (17, 13, "Tikimt"),
    8: (28, 2, "Tikimt"),
    9: (9, 21, "Meskerem"),
    10: (20, 10, "Tikimt"),
    11: (1, 29, "Meskerem"),
    12: (12, 18, "Meskerem"),
    13: (23, 7, "Tikimt"),
    14: (4, 26, "Meskerem"),
    15: (15, 15, "Meskerem"),
    16: (26, 4, "Tikimt"),
    17: (7, 23, "Meskerem"),
    18: (18, 12, "Tikimt"),
}

# Traditional statement of unreachable Metqi values (Dechie / church notes).
FORBIDDEN_METQI_CLAIM = {1, 3, 6, 9, 11, 14, 17, 20, 22, 25, 28}


def dayan_pair(a1: int, m1: int, a2: int, m2: int) -> int:
    """Qin Jiushao style CRT for two coprime moduli. Returns x mod m1*m2."""
    if gcd(m1, m2) != 1:
        raise ValueError("Dayan here expects coprime moduli")
    M = m1 * m2
    y1 = modinv(m2, m1)
    y2 = modinv(m1, m2)
    return (a1 * m2 * y1 + a2 * m1 * y2) % M


def kuttaka(a: int, c: int, m: int) -> int:
    """Least nonnegative x with a*x ≡ c (mod m).

    Euclidean reduction, the kuṭṭaka step inside Dayan's qiu yi. Evaluation of
    Abekte = 11*Wenber mod 30 does not call this. Inverting that rule does.
    """
    g = gcd(a, m)
    if c % g != 0:
        raise ValueError("kuttaka: no solution")
    a1, c1, m1 = a // g, c // g, m // g
    return (modinv(a1, m1) * (c1 % m1)) % m1


def ethiopian_mul(x: int, y: int) -> tuple[int, list]:
    """Halve/double multiplication. Rows with even left entry are struck out.

    Returns (product, kept right-hand entries). Same selected doubles as the
    binary expansion of x, which is also the Egyptian duplation subset.
    """
    kept = []
    struck = []
    xx, yy = x, y
    while xx > 0:
        if xx % 2 == 1:
            kept.append(yy)
        else:
            struck.append(yy)
        xx //= 2
        yy *= 2
    return sum(kept), kept


def egyptian_duplation(x: int, y: int) -> int:
    """Rhind-style: double y until the weights exceed x, then pick the subset.

    Algorithm identity with ethiopian_mul, not a transmission proof.
    """
    doubles = [y]
    weights = [1]
    while weights[-1] * 2 <= x:
        weights.append(weights[-1] * 2)
        doubles.append(doubles[-1] * 2)
    acc = 0
    rest = x
    for w, d in reversed(list(zip(weights, doubles))):
        if w <= rest:
            acc += d
            rest -= w
    return acc


def bahire_audit() -> dict:
    table_ok = True
    lift_sums = []
    residue_sums = []
    for w in range(19):
        ab = abekte(w)
        mq = metqi_lifted(w)
        month = "Meskerem" if mq > 14 else "Tikimt"
        gold = GOLD_LUNAR[w]
        if (ab, mq, month) != gold:
            table_ok = False
        lift_sums.append(ab + mq)
        residue_sums.append(abekte(w) + metqi_residue(w))
    reached = {metqi_lifted(w) for w in range(19)}
    forbidden = {m for m in range(1, 31) if m not in reached}
    # 532-cycle: (A mod 19, A mod 28) bijective on 0..531, and the church
    # state (wenber, A%28, abekte, metqi, tinte) has image size 532.
    pairs = {(A % 19, A % 28) for A in range(532)}
    states = {
        (wenber(A), A % 28, abekte(wenber(A)), metqi_lifted(wenber(A)), tinte_qemer(A))
        for A in range(532)
    }
    # Weekday is a function of A mod 28.
    wd_by_res = {}
    wd_functional = True
    for A in range(532):
        r = A % 28
        d = tinte_qemer(A)
        if r in wd_by_res and wd_by_res[r] != d:
            wd_functional = False
        wd_by_res[r] = d
    # Leap recurrence: crossing a Luke year (A % 4 == 3) advances the weekday by 2.
    leap_ok = all(
        (tinte_qemer(A + 1) - tinte_qemer(A)) % 7 == (2 if A % 4 == 3 else 1)
        for A in range(2000)
    )
    # Dayan glues (A mod 19, A mod 28) back to A mod 532.
    dayan_ok = all(
        dayan_pair(A % 19, 19, A % 28, 28) == A % 532 for A in range(532)
    )
    # Published Wenber is (A-1) mod 19, so the lunar residue is not A mod 19.
    # One kuttaka inverse recovers the year from (wenber, solar).
    inv19_mod28 = modinv(19, 28)
    inv28_mod19 = modinv(28, 19)
    glue_ok = True
    for A in range(532):
        w = wenber(A)
        s = A % 28
        # A ≡ 1+w (mod 19), A ≡ s (mod 28).
        recovered = dayan_pair((1 + w) % 19, 19, s, 28)
        if recovered != A % 532:
            glue_ok = False
    mul_ok = all(
        ethiopian_mul(x, y)[0] == x * y == egyptian_duplation(x, y)
        for x in range(0, 81)
        for y in range(0, 41)
    )
    return {
        "table_matches_church_19": table_ok,
        "lifted_sums": sorted(set(lift_sums)),
        "residue_sums": sorted(set(residue_sums)),
        "forbidden_metqi": forbidden,
        "forbidden_claim_ok": forbidden == FORBIDDEN_METQI_CLAIM,
        "pair_image": len(pairs),
        "state_image": len(states),
        "weekday_function_of_mod28": wd_functional,
        "n_weekdays_over_mod28": len(set(wd_by_res.values())),
        "leap_recurrence_ok": leap_ok,
        "dayan_ok": dayan_ok,
        "wenber_glue_ok": glue_ok,
        "inv_19_mod_28": inv19_mod28,
        "inv_28_mod_19": inv28_mod19,
        "mul_ok": mul_ok,
        "free_product_19_28_30_7": 19 * 28 * 30 * 7,
    }


# ---------------------------------------------------------------------------
# 4. Swahili probes (frozen grammar-book items)
# ---------------------------------------------------------------------------

DECADE = {
    "ishirini": 20,
    "thelathini": 30,
    "arobaini": 40,
    "hamsini": 50,
    "sitini": 60,
    "sabini": 70,
    "themanini": 80,
    "tisini": 90,
}
UNIT = {
    "moja": 1,
    "mbili": 2,
    "tatu": 3,
    "nne": 4,
    "tano": 5,
    "sita": 6,
    "saba": 7,
    "nane": 8,
    "tisa": 9,
}
HEAD = {"mia": 100, "elfu": 1000}

# Class 8 (vi-) and class 2 (wa-) numeral attribution for 2..10.
# Agreeing stems take the class prefix. sita/saba/tisa are Arabic loans and
# bare. kumi is Bantu and also bare: etymology does not predict the split.
CLASS_NUM = {
    "vi": {
        2: "viwili",
        3: "vitatu",
        4: "vinne",
        5: "vitano",
        6: "sita",
        7: "saba",
        8: "vinane",
        9: "tisa",
        10: "kumi",
    },
    "wa": {
        2: "wawili",
        3: "watatu",
        4: "wanne",
        5: "watano",
        6: "sita",
        7: "saba",
        8: "wanane",
        9: "tisa",
        10: "kumi",
    },
}
AGREE = {2, 3, 4, 5, 8}
ARABIC_BARE = {6, 7, 9}
BANTU_BARE = {10}


def bantu_na_value(phrase: str):
    p = phrase.split()
    if len(p) == 3 and p[1] == "na" and p[0] in DECADE and p[2] in UNIT:
        return DECADE[p[0]] + UNIT[p[2]]
    if len(p) == 2 and p[0] in HEAD and p[1] in UNIT:
        return HEAD[p[0]] * UNIT[p[1]]
    return None


def arabic_unit_first_value(phrase: str):
    """Arabic numeral syntax: unit wa decade, gender on the unit. Rejects `na`."""
    p = phrase.split()
    if "na" in p:
        return None
    if len(p) == 3 and p[1] == "wa" and p[2] in DECADE and p[0] in UNIT:
        return DECADE[p[2]] + UNIT[p[0]]
    return None


def juxtaposition_value(phrase: str):
    """Vietnamese / Turkish style: decade immediately followed by the unit, no na."""
    p = phrase.split()
    if len(p) == 2 and p[0] in DECADE and p[1] in UNIT:
        return DECADE[p[0]] + UNIT[p[1]]
    return None


# singular, plural, sg demonstrative, pl demonstrative, class pair, arabic-looking plural
LOAN_GOLD = [
    ("kitabu", "vitabu", "hiki", "hivi", "7/8", "kutub"),
    ("mwalimu", "walimu", "huyu", "hawa", "1/2", "mualimun"),
    ("darasa", "madarasa", "hili", "haya", "5/6", "madaris"),
    ("wakati", "nyakati", "huu", "hizi", "11/10", "awqat"),
    ("hesabu", "hesabu", "hii", "hizi", "9/10", "hisabat"),
    ("saa", "saa", "hii", "hizi", "9/10", "saat"),
]


def swahili_audit() -> dict:
    phrases = []
    gold = []
    for dec, dv in DECADE.items():
        for un, uv in UNIT.items():
            phrases.append(f"{dec} na {un}")
            gold.append(dv + uv)
    for head, hv in HEAD.items():
        for un, uv in UNIT.items():
            phrases.append(f"{head} {un}")
            gold.append(hv * uv)
    bantu_hits = sum(bantu_na_value(p) == g for p, g in zip(phrases, gold))
    arabic_hits = sum(arabic_unit_first_value(p) == g for p, g in zip(phrases, gold))
    juxta_hits = sum(juxtaposition_value(p) == g for p, g in zip(phrases, gold))

    # Numeral concord on two classes, integers 2..10.
    lex_ok = ety_ok = allprefix_ok = 0
    total = 0
    ety_errors = []
    for pref, table in CLASS_NUM.items():
        for n, surface in table.items():
            total += 1
            stem = {
                2: "wili",
                3: "tatu",
                4: "nne",
                5: "tano",
                6: "sita",
                7: "saba",
                8: "nane",
                9: "tisa",
                10: "kumi",
            }[n]
            # Gold for 2 is wawili/viwili, not wa+wili. Stems 3,4,5,8 concatenate.
            if n == 2:
                lexical = "wawili" if pref == "wa" else "viwili"
            elif n in AGREE:
                lexical = pref + stem
            else:
                lexical = stem
            # Etymology rule: bare iff the stem is an Arabic loan. kumi is Bantu,
            # so this rule prefixes it and is wrong.
            if n in ARABIC_BARE:
                etymological = stem
            elif n == 2:
                etymological = lexical
            else:
                etymological = pref + stem
            allpref = lexical if n == 2 else pref + stem
            if lexical == surface:
                lex_ok += 1
            if etymological == surface:
                ety_ok += 1
            else:
                ety_errors.append((pref, n, etymological, surface))
            if allpref == surface:
                allprefix_ok += 1

    class9_prior = 0
    templatic = 0
    for sg, pl, dsg, dpl, pair, arab_pl in LOAN_GOLD:
        # Uniform inanimate-loan prior: class 9/10, unchanged plural, hii/hizi.
        if pl == sg and dsg == "hii" and dpl == "hizi":
            class9_prior += 1
        if arab_pl == pl:
            templatic += 1
    return {
        "na_phrases": len(phrases),
        "bantu_na": bantu_hits,
        "arabic_wa_order": arabic_hits,
        "juxtaposition": juxta_hits,
        "numeral_slots": total,
        "lexical_concord": lex_ok,
        "etymology_concord": ety_ok,
        "prefix_all_concord": allprefix_ok,
        "etymology_errors": ety_errors,
        "loan_items": len(LOAN_GOLD),
        "class9_prior": class9_prior,
        "templatic_plural": templatic,
    }


def sona_vs_walk(orders: list[int]) -> list:
    rows = []
    for n in orders:
        rows.append(
            {
                "n": n,
                "sona_loops_nxn": gcd(n, n),
                "sona_one_orbit": gcd(n, n) == 1,
                "four_axis_linear": exists_four_axis(n),
                "gcd_n_6": gcd(n, 6),
            }
        )
    return rows


def main() -> None:
    orders = [3, 4, 5, 6, 7, 8, 9, 11, 15]
    print("== affine walk exhaustive ==")
    report = scan_orders(orders)
    for n, rec in report.items():
        print(
            f"n={n:2d} bij={rec['bijective']:6d} brief3={rec['brief_gcd3']:6d} "
            f"semi={rec['semimagic']:5d} magic={rec['magic']:5d} pan={rec['pandiagonal']:5d} "
            f"bij_fail={rec['bij_iff_det_failures']} brief_fp={rec['brief_false_positives']} "
            f"brief_fn={rec['brief_false_negatives']} semi_fail={rec['semi_iff_failures']} "
            f"pan_fail={rec['pan_iff_failures']} magic_out={rec['magic_outside_pan_cond']}"
        )

    # Witness that the brief's three gcds do not force equal row sums.
    Sbad = placement(5, 1, 1, 0, 1)
    rows, cols, main, anti = sums_of(Sbad)
    print("witness n=5 (a,b,u,v)=(1,1,0,1)", "brief", brief_cond(5, 1, 1, 0, 1), "rows", rows, "cols", cols)

    Span = placement(5, 2, 1, 3, 1)
    print("pan witness n=5 (a,b,u,v)=(2,1,3,1)", "pan_cond", pan_cond(5, 2, 1, 3, 1), "is_pan", is_pan(Span))
    if Span is not None:
        for row in Span:
            print(" ", [x + 1 for x in row])

    print("== four-axis existence (gcd(n,6)==1) ==")
    axis_rows = sona_vs_walk([3, 4, 5, 7, 8, 9, 11, 15, 16, 21, 25, 31, 32, 35])
    for row in axis_rows:
        ok = row["four_axis_linear"] == (row["gcd_n_6"] == 1)
        print(row, "iff_holds" if ok else "IFF BROKEN")

    print("== banks ==")
    xor32 = four_axes(32, lambda r, c: c ^ r)
    aff_1 = four_axes(32, lambda r, c: (c + 1 * r) % 32)
    aff_3 = four_axes(32, lambda r, c: (c + 3 * r) % 32)
    aff_5 = four_axes(32, lambda r, c: (c + 5 * r) % 32)
    pad33 = four_axes(32, lambda r, c: (r * 33 + c) % 32)
    odd31 = four_axes(31, lambda r, c: (c + 2 * r) % 31)
    print("xor32", xor32)
    print("affine +1", aff_1)
    print("affine +3", aff_3)
    print("affine +5", aff_5)
    print("pad stride 33", pad33)
    print("mod 31 step 2", odd31)
    pareto = linear_pareto(32)
    print("pareto32", {k: pareto[k] for k in ("clean_row_col", "best", "n_winners")})
    print("xor-family 4-axis hits", search_xor_family(32))
    print("quadratic 4-axis hits (first)", search_quadratic(32))
    # Tile conflicts for the two maps a kernel actually uses.
    print(
        "tile 8x4 xor",
        tile_worst(32, lambda r, c: c ^ r, 4, 8),
        "affine+3",
        tile_worst(32, lambda r, c: (c + 3 * r) % 32, 4, 8),
    )
    print(
        "tile 4x8 xor",
        tile_worst(32, lambda r, c: c ^ r, 8, 4),
        "affine+3",
        tile_worst(32, lambda r, c: (c + 3 * r) % 32, 8, 4),
    )

    print("== bahire hasab ==")
    audit = bahire_audit()
    for k, v in audit.items():
        print(f"  {k}: {v}")

    print("== swahili ==")
    sw = swahili_audit()
    for k, v in sw.items():
        print(f"  {k}: {v}")

    # Hard asserts. A failed run is a failed discovery claim.
    for n, rec in report.items():
        assert rec["bij_iff_det_failures"] == 0, n
        assert rec["semi_iff_failures"] == 0, n
        assert rec["pan_iff_failures"] == 0, n
        if n % 2 == 0:
            assert rec["semimagic"] == 0, n
            assert rec["brief_false_positives"] == rec["brief_gcd3"] or rec["brief_gcd3"] == 0
        if gcd(n, 6) != 1:
            assert rec["pandiagonal"] == 0, n
    assert brief_cond(5, 1, 1, 0, 1) and not is_semi(Sbad)
    assert is_pan(Span)
    for row in axis_rows:
        assert row["four_axis_linear"] == (row["gcd_n_6"] == 1)
        assert row["sona_one_orbit"] is False  # gcd(n,n)=n≠1 for these n>1
    assert xor32 == (1, 1, 32, 32)
    assert aff_3 == (1, 1, 4, 2)
    assert aff_5 == (1, 1, 2, 4)
    assert odd31 == (1, 1, 1, 1)
    assert pareto["best"][0] == 4
    census = b1_parity_census(32)
    assert census[(1, 1, 4, 2)] == 4
    assert census[(1, 1, 2, 4)] == 4
    assert census[(1, 1, 8, 2)] == 2
    assert sum(census.values()) == 16
    assert four_axes(31, lambda r, c: (c + 1 * r) % 31) == (1, 1, 1, 31)
    assert search_xor_family(32) == []
    assert audit["table_matches_church_19"]
    assert audit["lifted_sums"] == [30]
    assert audit["residue_sums"] == [0, 30]
    assert audit["forbidden_claim_ok"]
    assert audit["pair_image"] == 532 and audit["state_image"] == 532
    assert audit["weekday_function_of_mod28"] and audit["leap_recurrence_ok"]
    assert audit["dayan_ok"] and audit["wenber_glue_ok"] and audit["mul_ok"]
    assert audit["inv_19_mod_28"] == 3 and audit["inv_28_mod_19"] == 17
    assert sw["bantu_na"] == sw["na_phrases"] == 90
    assert sw["arabic_wa_order"] == 0 and sw["juxtaposition"] == 0
    assert sw["lexical_concord"] == sw["numeral_slots"] == 18
    assert sw["class9_prior"] == 2 and sw["templatic_plural"] == 0
    assert sw["etymology_errors"] == [("vi", 10, "vikumi", "kumi"), ("wa", 10, "wakumi", "kumi")]
    # Lo Shu is in the family only after a nonzero offset, and it is not pandiagonal.
    loshu = placement(3, 1, 1, 2, 1, 1, 2)
    assert [[x + 1 for x in row] for row in loshu] == [[4, 3, 8], [9, 5, 1], [2, 7, 6]]
    assert is_magic(loshu) and not is_pan(loshu)
    assert kuttaka(19, 1, 28) == 3 and kuttaka(28, 1, 19) == 17
    assert all(kuttaka(11, abekte(w), 30) == w for w in range(19))
    assert pow(11, 2, 30) == 1 and pow(19, 2, 30) == 1
    print("ALL ASSERTS HELD")


if __name__ == "__main__":
    main()
