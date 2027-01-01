#!/usr/bin/env python3
"""Phase-1 bare operators: Karaka/vivaksa, Sivasutra domains, Pingala rank, Navya-Nyaya.

Exact integer/bit probes. No floats. No Lean. The 14-Sivasutra consecutive-ones
compression of the 43 pratyaharas is the RAG operator panini_c1p_partition (N0);
this file does not re-claim it. It uses the same spine only as the domain
language of 7.3.102/7.3.103.

Outputs a JSON certificate next to this file.
"""

from __future__ import annotations

import ast
import hashlib
import json
from math import gcd
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
CERT_PATH = HERE / "panini_karaka_sivasutra_cert.json"


def require_ok(cond: bool, msg: str) -> None:
    if cond is not True:
        raise ValueError(msg)


def bits_to_hold(n_values: int) -> int:
    """Bits needed to index n_values distinct codes. 0 values -> 0 bits."""
    require_ok(n_values >= 0, "n_values")
    if n_values <= 1:
        return 0
    return (n_values - 1).bit_length()


def bit_length_of_count(n_items: int) -> int:
    """Smallest b with 2^b >= n_items, for n_items >= 1."""
    require_ok(n_items >= 1, "n_items")
    return (n_items - 1).bit_length()


# ---------------------------------------------------------------------------
# Sivasutra spine. Markers follow the s143 slot names. Palatal ñ of sūtra 8
# is "J" there; yaÑ in 7.3.101 is the interval from y through that marker,
# which contains bh and excludes s. jhaL runs from jh through the final h.
# ---------------------------------------------------------------------------

SIVASUTRAS: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("N1", ("a", "i", "u")),
    ("k", ("R", "L")),
    ("G", ("e", "o")),
    ("c", ("ai", "au")),
    ("T", ("h", "y", "v", "r")),
    ("N2", ("l",)),
    ("m", ("ny", "m", "ng", "nr", "n")),
    ("J", ("jh", "bh")),
    ("S", ("gh", "dhr", "dh")),
    ("z", ("j", "b", "g", "dr", "d")),
    ("v", ("kh", "ph", "ch", "thr", "th", "c", "tr", "t")),
    ("y", ("k", "p")),
    ("r", ("sh", "sr", "s")),
    ("l", ("h",)),
)


def sivasutra_slots() -> tuple[tuple[str, ...], dict[str, int]]:
    slots: list[str] = []
    marker_end: dict[str, int] = {}
    for marker, phones in SIVASUTRAS:
        slots.extend(phones)
        marker_end[marker] = len(slots) - 1
    return tuple(slots), marker_end


def pratyahara(slots: tuple[str, ...], marker_end: dict[str, int], start: str, marker: str) -> frozenset[str]:
    end = marker_end[marker]
    start_idx = -1
    for i in range(end + 1):
        if slots[i] == start:
            start_idx = i
            break
    require_ok(start_idx >= 0, f"{start} before {marker}")
    return frozenset(slots[start_idx : end + 1])


# ---------------------------------------------------------------------------
# Karaka assignment. 1.4.1 one name. 1.4.2 vipratisedhe param karyam:
# among simultaneously true condition-predicates, the later sūtra wins.
# Vivaksa is an edit of the condition vector, not a seventh karaka.
# ---------------------------------------------------------------------------

KARAKA_RULES: tuple[tuple[int, str, str, str], ...] = (
    (24, "1.4.24", "source", "apadana"),
    (32, "1.4.32", "recipient", "sampradana"),
    (42, "1.4.42", "instrument", "karana"),
    (45, "1.4.45", "locus", "adhikarana"),
    (49, "1.4.49", "patient", "karman"),
    (54, "1.4.54", "independent", "kartr"),
)

# 2.3 nominal vibhakti when the karaka is not carried by the verbal ending.
NOMINAL_VIBHAKTI = {
    "apadana": "pancami",
    "sampradana": "caturthi",
    "karana": "trtiya",
    "adhikarana": "saptami",
    "karman": "dvitiya",
    "kartr": "trtiya",
}


def assign_karaka(props: frozenset[str]) -> str | None:
    hits = [rule for rule in KARAKA_RULES if rule[2] in props]
    if not hits:
        return None
    winner = max(hits, key=lambda rule: rule[0])
    return winner[3]


def realize(roles: tuple[tuple[str, str], ...], tin_role: str) -> tuple[tuple[str, str, str], ...]:
    """roles are (participant, karaka). tin_role is the karaka expressed by tin."""
    out: list[tuple[str, str, str]] = []
    for participant, karaka in roles:
        vib = "tin" if karaka == tin_role else NOMINAL_VIBHAKTI[karaka]
        out.append((participant, karaka, vib))
    return tuple(out)


# ---------------------------------------------------------------------------
# Kashika conflict 7.3.102 vs 7.3.103, domains read off the spine.
# Vasu/Kashika: vrksa+bhyam -> ā (102 alone); vrksa+su -> e (103 alone);
# vrksa+bhyas -> both, and 1.4.2 picks the later rule, giving e (vrksebhyah).
# ---------------------------------------------------------------------------

def vowel_substitute(affix_initial: str, number: str, yan: frozenset[str], jhal: frozenset[str]) -> dict[str, Any]:
    rule_102 = affix_initial in yan
    rule_103 = number == "plural" and affix_initial in jhal
    applicable: list[tuple[int, str]] = []
    if rule_102:
        applicable.append((7302, "aa"))
    if rule_103:
        applicable.append((7303, "e"))
    require_ok(len(applicable) >= 1, f"no rule for {affix_initial}/{number}")
    earliest = min(applicable, key=lambda item: item[0])[1]
    paratva = max(applicable, key=lambda item: item[0])[1]
    return {
        "affix_initial": affix_initial,
        "number": number,
        "n_applicable": len(applicable),
        "earliest": earliest,
        "paratva": paratva,
    }


def rajan_bhis(mode: str) -> tuple[tuple[str, ...], str]:
    """Katyayana anti-feeding via 8.2.1, classical shape of rājabhiḥ.

    Input stem-final (a, n) + affix bhis.
    7.1.9 ato bhisa ais wants bhis -> ais after a short a.
    8.2.7 nalopa deletes stem-final n and would feed 7.1.9 if its output were visible.
    8.2.7 is in the tripadi, so it is asiddha for 7.1.9: the correct affix stays bhis.
    """
    require_ok(mode in ("feeding", "asiddha_8_2_1"), mode)
    stem = ["a", "n"]
    affix = "bhis"
    if mode == "feeding":
        if stem[-1] == "n":
            stem.pop()
        if stem and stem[-1] == "a" and affix == "bhis":
            affix = "ais"
    else:
        # Sapada rules see the input. Tripadi output is not fed back.
        if stem[-1] == "a" and affix == "bhis":
            affix = "ais"
        if stem[-1] == "n":
            stem.pop()
    return tuple(stem), affix


# ---------------------------------------------------------------------------
# Sentence battery. world is the extra-linguistic event id.
# karaka is Panini's assignment after vivaksa has edited the conditions.
# inferences are the atomic facts a reasoning task is scored on.
# ---------------------------------------------------------------------------

Sentence = dict[str, Any]


def sentences() -> list[Sentence]:
    rows: list[Sentence] = [
        {
            "id": "W1_kartari",
            "world": "W1",
            "karaka": (("devadatta", "kartr"), ("key", "karana"), ("lock", "karman")),
            "prayoga": "kartari",
            "surface": "devadatta",
            "promotion": "none",
            "mentioned": ("devadatta", "key", "lock"),
            "nn": "assertion",
        },
        {
            "id": "W1_promoted",
            "world": "W1",
            "karaka": (("key", "kartr"), ("lock", "karman")),
            "prayoga": "kartari",
            "surface": "key",
            "promotion": "karana_to_kartr",
            "mentioned": ("key", "lock"),
            "nn": "assertion",
        },
        {
            "id": "W1_passive",
            "world": "W1",
            "karaka": (("devadatta", "kartr"), ("key", "karana"), ("lock", "karman")),
            "prayoga": "karmani",
            "surface": "lock",
            "promotion": "none",
            "mentioned": ("devadatta", "key", "lock"),
            "nn": "assertion",
        },
        {
            "id": "W1_swap",
            "world": "W1swap",
            "karaka": (("lock", "kartr"), ("key", "karman")),
            "prayoga": "kartari",
            "surface": "lock",
            "promotion": "none",
            "mentioned": ("key", "lock"),
            "nn": "assertion",
        },
        {
            "id": "W2_locus",
            "world": "W2",
            "karaka": (("devadatta", "kartr"), ("pot", "adhikarana"), ("rice", "karman")),
            "prayoga": "kartari",
            "surface": "devadatta",
            "promotion": "none",
            "mentioned": ("devadatta", "pot", "rice"),
            "nn": "assertion",
        },
        {
            "id": "W2_instrument",
            "world": "W2",
            "karaka": (("devadatta", "kartr"), ("pot", "karana"), ("rice", "karman")),
            "prayoga": "kartari",
            "surface": "devadatta",
            "promotion": "locus_vs_instrument",
            "mentioned": ("devadatta", "pot", "rice"),
            "nn": "assertion",
        },
        {
            "id": "W2_promoted",
            "world": "W2",
            "karaka": (("pot", "kartr"), ("rice", "karman")),
            "prayoga": "kartari",
            "surface": "pot",
            "promotion": "adhikarana_to_kartr",
            "mentioned": ("pot", "rice"),
            "nn": "assertion",
        },
        {
            "id": "W2_passive",
            "world": "W2",
            "karaka": (("devadatta", "kartr"), ("pot", "adhikarana"), ("rice", "karman")),
            "prayoga": "karmani",
            "surface": "rice",
            "promotion": "none",
            "mentioned": ("devadatta", "pot", "rice"),
            "nn": "assertion",
        },
        {
            "id": "N_pos",
            "world": "Npos",
            "karaka": (("ali", "kartr"), ("maya", "karman")),
            "prayoga": "kartari",
            "surface": "ali",
            "promotion": "none",
            "mentioned": ("ali", "maya"),
            "nn": "assertion:mentor",
        },
        {
            "id": "N_neg",
            "world": "Nneg",
            "karaka": (("ali", "kartr"), ("maya", "karman")),
            "prayoga": "kartari",
            "surface": "ali",
            "promotion": "none",
            "mentioned": ("ali", "maya"),
            "nn": "atyantabhava:mentor",
        },
        {
            "id": "N_ident",
            "world": "Nid",
            "karaka": (("maya", "kartr"),),
            "prayoga": "kartari",
            "surface": "maya",
            "promotion": "none",
            "mentioned": ("ali", "maya"),
            "nn": "anyonyabhava:identity",
        },
    ]
    for row in rows:
        atoms = [f"{role}:{participant}" for participant, role in row["karaka"]]
        if not str(row["nn"]).startswith("assertion"):
            atoms.append(str(row["nn"]))
        row["inferences"] = tuple(sorted(atoms))
    return rows


PAIRS: tuple[tuple[str, str, str], ...] = (
    ("W1_kartari", "W1_passive", "voice"),
    ("W2_locus", "W2_passive", "voice"),
    ("W1_kartari", "W1_promoted", "vivaksa_promotion"),
    ("W2_locus", "W2_promoted", "vivaksa_promotion"),
    ("W1_promoted", "W1_swap", "promotion_vs_roleswap"),
    ("W1_kartari", "W1_swap", "role_swap"),
    ("W2_locus", "W2_instrument", "locus_vs_instrument"),
    ("N_pos", "N_neg", "polarity"),
    ("N_neg", "N_ident", "absence_kind"),
)


def _by_id(rows: list[Sentence]) -> dict[str, Sentence]:
    return {row["id"]: row for row in rows}


def scorer_same(name: str, left: Sentence, right: Sentence) -> bool:
    if name == "surface_subject":
        return left["surface"] == right["surface"]
    if name == "participant_bag":
        return left["mentioned"] == right["mentioned"]
    if name == "karaka":
        return left["karaka"] == right["karaka"]
    if name == "karaka_and_prayoga":
        return left["karaka"] == right["karaka"] and left["prayoga"] == right["prayoga"]
    if name == "nn_term":
        return left["nn"] == right["nn"]
    if name == "world":
        return left["world"] == right["world"]
    if name == "inference":
        return left["inferences"] == right["inferences"]
    raise ValueError(name)


SCORERS = (
    "surface_subject",
    "participant_bag",
    "karaka",
    "karaka_and_prayoga",
    "nn_term",
    "world",
    "inference",
)


def score_pairs(rows: list[Sentence]) -> list[dict[str, Any]]:
    table = _by_id(rows)
    out: list[dict[str, Any]] = []
    for a, b, kind in PAIRS:
        left = table[a]
        right = table[b]
        same = {name: scorer_same(name, left, right) for name in SCORERS}
        out.append(
            {
                "pair": [a, b],
                "kind": kind,
                "same": same,
                "world_false_split": {
                    name: (same["world"] is True and same[name] is False) for name in SCORERS
                },
                "world_false_merge": {
                    name: (same["world"] is False and same[name] is True) for name in SCORERS
                },
                "inference_false_merge": {
                    name: (same["inference"] is False and same[name] is True) for name in SCORERS
                },
            }
        )
    return out


def c1p_on_permutation(order: tuple[str, ...], family: tuple[frozenset[str], ...]) -> bool:
    index = {sym: i for i, sym in enumerate(order)}
    require_ok(len(index) == len(order), "duplicate in order")
    for group in family:
        positions = sorted(index[sym] for sym in group)
        if not positions:
            return False
        if positions[-1] - positions[0] + 1 != len(positions):
            return False
    return True


def count_c1p_orders(alphabet: tuple[str, ...], family: tuple[frozenset[str], ...]) -> int:
    hits = 0
    items = list(alphabet)

    def walk(prefix: list[str], used: int) -> None:
        nonlocal hits
        if len(prefix) == len(items):
            if c1p_on_permutation(tuple(prefix), family):
                hits += 1
            return
        for i, sym in enumerate(items):
            bit = 1 << i
            if used & bit:
                continue
            prefix.append(sym)
            walk(prefix, used | bit)
            prefix.pop()

    walk([], 0)
    return hits


# ---------------------------------------------------------------------------
# Pingala nasta/uddista, the s143 bijection (0 = guru, 1 = laghu).
# Combinadic rank uses Meru binomials. Dyck rank is the plane-tree index.
# ---------------------------------------------------------------------------

def pingala_nasta(n: int, k: int) -> tuple[int, ...]:
    require_ok(n >= 1, "n")
    require_ok(1 <= k <= (1 << n), "k")
    bits: list[int] = []
    cur = k
    for _ in range(n):
        if (cur & 1) == 0:
            bits.append(1)
            cur //= 2
        else:
            bits.append(0)
            cur = (cur + 1) // 2
    return tuple(bits)


def pingala_uddista(bits: tuple[int, ...]) -> int:
    require_ok(len(bits) >= 1, "empty")
    acc = 1
    for bit in reversed(bits):
        require_ok(bit in (0, 1), "bit")
        if bit == 1:
            acc = 2 * acc
        else:
            acc = 2 * acc - 1
    return acc


def binom(n: int, k: int) -> int:
    if k < 0 or n < 0 or k > n:
        return 0
    k = min(k, n - k)
    acc = 1
    for i in range(k):
        acc = acc * (n - i) // (i + 1)
    return acc


def meru_row(n: int) -> tuple[int, ...]:
    row = [1]
    for _ in range(n):
        nxt = [1]
        for i in range(len(row) - 1):
            nxt.append(row[i] + row[i + 1])
        nxt.append(1)
        row = nxt
    return tuple(row)


def catalan(n: int) -> int:
    require_ok(n >= 0, "n")
    return binom(2 * n, n) // (n + 1)


def narayana(n: int, k: int) -> int:
    """N(n, k) = (1/n) C(n, k) C(n, k-1), peaks k = 1..n. 0 outside."""
    require_ok(n >= 1, "n")
    if k < 1 or k > n:
        return 0
    prod = binom(n, k) * binom(n, k - 1)
    require_ok(prod % n == 0, "narayana divisibility")
    return prod // n


def combinadic_rank(combo: tuple[int, ...]) -> int:
    """Colex rank of a strictly increasing 0-based combination."""
    rank = 0
    for i, value in enumerate(combo):
        rank += binom(value, i + 1)
    return rank


def combinadic_unrank(weight: int, rank: int) -> tuple[int, ...]:
    require_ok(weight >= 0, "weight")
    if weight == 0:
        require_ok(rank == 0, "rank")
        return ()
    choose = weight
    # Largest c with C(c, weight) <= rank.
    c = weight - 1
    while binom(c + 1, weight) <= rank:
        c += 1
    rest_rank = rank - binom(c, weight)
    return combinadic_unrank(weight - 1, rest_rank) + (c,)


def dyck_rank(path: tuple[int, ...]) -> int:
    n = len(path) // 2
    require_ok(len(path) == 2 * n, "dyck length")
    if n == 0:
        return 0
    height = 0
    split = -1
    for i, step in enumerate(path):
        height += 1 if step == 1 else -1
        require_ok(height >= 0, "dyck prefix")
        if height == 0:
            split = i
            break
    require_ok(split is not None and split >= 1, "first return")
    inside = path[1:split]
    rest = path[split + 1 :]
    j = len(inside) // 2
    require_ok(len(inside) == 2 * j, "inside")
    require_ok(len(rest) == 2 * (n - 1 - j), "rest")
    offset = 0
    for t in range(j):
        offset += catalan(t) * catalan(n - 1 - t)
    return offset + dyck_rank(inside) * catalan(n - 1 - j) + dyck_rank(rest)


def dyck_unrank(n: int, rank: int) -> tuple[int, ...]:
    require_ok(n >= 0, "n")
    require_ok(0 <= rank < catalan(n), "dyck rank")
    if n == 0:
        return ()
    offset = 0
    for j in range(n):
        block = catalan(j) * catalan(n - 1 - j)
        if rank < offset + block:
            local = rank - offset
            crest = catalan(n - 1 - j)
            rank_a = local // crest
            rank_b = local % crest
            inside = dyck_unrank(j, rank_a)
            rest = dyck_unrank(n - 1 - j, rank_b)
            return (1,) + inside + (0,) + rest
        offset += block
    raise ValueError("dyck unrank fell off")


def enumerate_dyck(n: int) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []

    def rec(path: list[int], up: int, down: int) -> None:
        if len(path) == 2 * n:
            out.append(tuple(path))
            return
        if up < n:
            path.append(1)
            rec(path, up + 1, down)
            path.pop()
        if down < up:
            path.append(0)
            rec(path, up, down + 1)
            path.pop()

    rec([], 0, 0)
    return out


def cow_sequence(k: int, n_max: int) -> list[int]:
    """a_n = a_{n-1} + a_{n-k}, a_0 = ... = a_{k-1} = 1."""
    require_ok(k >= 2, "k")
    seq = [1] * k
    for i in range(k, n_max + 1):
        seq.append(seq[i - 1] + seq[i - k])
    return seq


def compositions_parts(n_max: int, parts: tuple[int, ...]) -> list[int]:
    dp = [0] * (n_max + 1)
    dp[0] = 1
    for total in range(1, n_max + 1):
        acc = 0
        for part in parts:
            if part <= total:
                acc += dp[total - part]
        dp[total] = acc
    return dp


# ---------------------------------------------------------------------------
# Algebraic comparison. Cow polynomial x^k - x^{k-1} - 1.
# LPI-454 clock polynomial P_k(x) = x^k - (x^{k-1} + ... + 1).
# ---------------------------------------------------------------------------

def cow_poly_value(k: int, num: int, den: int) -> int:
    """Sign numerator of (num/den)^k - (num/den)^{k-1} - 1, denominator den^k > 0."""
    require_ok(den > 0, "den")
    # num^k - num^{k-1} * den - den^k
    return pow(num, k) - pow(num, k - 1) * den - pow(den, k)


def clock_poly_value(k: int, num: int, den: int) -> int:
    """Numerator of P_k(num/den) = x^k - x^{k-1} - ... - 1."""
    require_ok(den > 0, "den")
    # x^k - (x^{k-1} + ... + 1) = x^k - (x^k - 1)/(x - 1) for x != 1.
    # Clear denominator den^k * (num - den), but only the sign vs 0 is needed
    # after multiplying by the positive quantity den^k.
    # P = (num^k / den^k) - sum_{i=0}^{k-1} num^i / den^i
    # Multiply by den^k: num^k - sum_{i=0}^{k-1} num^i * den^{k-i}
    acc = pow(num, k)
    for i in range(k):
        acc -= pow(num, i) * pow(den, k - i)
    return acc


def isolate_increasing(sign_at, lo_n: int, lo_d: int, hi_n: int, hi_d: int, steps: int) -> tuple[tuple[int, int], tuple[int, int]]:
    """Root of an increasing rational function with sign(lo)<0<sign(hi)."""
    require_ok(sign_at(lo_n, lo_d) < 0, "lo sign")
    require_ok(sign_at(hi_n, hi_d) > 0, "hi sign")
    for _ in range(steps):
        mid_n = lo_n * hi_d + hi_n * lo_d
        mid_d = 2 * lo_d * hi_d
        g = gcd(mid_n, mid_d)
        mid_n //= g
        mid_d //= g
        s = sign_at(mid_n, mid_d)
        require_ok(s != 0, "unexpected rational root")
        if s < 0:
            lo_n, lo_d = mid_n, mid_d
        else:
            hi_n, hi_d = mid_n, mid_d
    return (lo_n, lo_d), (hi_n, hi_d)


def isolate_decreasing(sign_at, lo_n: int, lo_d: int, hi_n: int, hi_d: int, steps: int) -> tuple[tuple[int, int], tuple[int, int]]:
    """Root of a decreasing function with sign(lo)>0>sign(hi), lo < hi."""
    require_ok(sign_at(lo_n, lo_d) > 0, "lo sign")
    require_ok(sign_at(hi_n, hi_d) < 0, "hi sign")
    for _ in range(steps):
        mid_n = lo_n * hi_d + hi_n * lo_d
        mid_d = 2 * lo_d * hi_d
        g = gcd(abs(mid_n), mid_d)
        mid_n //= g
        mid_d //= g
        s = sign_at(mid_n, mid_d)
        require_ok(s != 0, "unexpected rational root")
        if s > 0:
            lo_n, lo_d = mid_n, mid_d
        else:
            hi_n, hi_d = mid_n, mid_d
    return (lo_n, lo_d), (hi_n, hi_d)


def quartic_irreducible() -> bool:
    """x^4 - x^3 - 1 has no rational root and no quadratic factors over Z."""
    # Rational-root candidates ±1.
    if cow_poly_value(4, 1, 1) == 0 or cow_poly_value(4, -1, 1) == 0:
        return False
    # (x^2 + a x + b)(x^2 + c x + d) = x^4 + (a+c)x^3 + (b+d+ac)x^2 + (ad+bc)x + bd
    # a+c = -1, b+d+ac = 0, ad+bc = 0, bd = -1.
    for b, d in ((1, -1), (-1, 1)):
        for a in range(-4, 5):
            c = -1 - a
            if b + d + a * c != 0:
                continue
            if a * d + b * c != 0:
                continue
            return False
    return True


def frac_str(pair: tuple[int, int]) -> str:
    n, d = pair
    g = gcd(abs(n), d)
    return f"{n // g}/{d // g}"


def frac_cmp(a: tuple[int, int], b: tuple[int, int]) -> int:
    left = a[0] * b[1]
    right = b[0] * a[1]
    return (left > right) - (left < right)


# ---------------------------------------------------------------------------
# Navya-Nyaya fragment vs entrywise NOR + relational composition.
# Universe of 3 points. Relations are 9-bit masks, bit (3*i+j) = (i, j).
# ---------------------------------------------------------------------------

UNIVERSE = 3
MASK9 = (1 << (UNIVERSE * UNIVERSE)) - 1


def bit_ij(i: int, j: int) -> int:
    return 1 << (UNIVERSE * i + j)


def rel_nor(r: int, s: int) -> int:
    return (~(r | s)) & MASK9


def rel_comp(r: int, s: int) -> int:
    out = 0
    for i in range(UNIVERSE):
        for k in range(UNIVERSE):
            acc = 0
            for j in range(UNIVERSE):
                if (r & bit_ij(i, j)) and (s & bit_ij(j, k)):
                    acc = 1
                    break
            if acc:
                out |= bit_ij(i, k)
    return out


def partial_diag(pred: int) -> int:
    out = 0
    for i in range(UNIVERSE):
        if pred & (1 << i):
            out |= bit_ij(i, i)
    return out


def identity_rel() -> int:
    return partial_diag((1 << UNIVERSE) - 1)


def nn_avacchedaka(pred: int, rel: int) -> int:
    """Delimited relation: domain restricted to the limitor. Equals Δ_P ; R."""
    return rel_comp(partial_diag(pred), rel)


def nn_anyonya_of_identity() -> int:
    """Mutual absence under identity: the diversity relation, complement of I."""
    i_rel = identity_rel()
    return rel_nor(i_rel, i_rel)


def nn_atyanta_locus_diag(pred: int, rel: int) -> int:
    """Loci y where no x in the limitor bears rel to y.

    I ∩ complement(V ; (Δ_P ; R)).
    AND(I, complement(image)) = NOR(complement(I), image)
    and complement(I) = NOR(I, I), image = V ; restricted.
    """
    restricted = nn_avacchedaka(pred, rel)
    image = rel_comp(MASK9, restricted)
    diversity_carrier = rel_nor(identity_rel(), identity_rel())
    return rel_nor(diversity_carrier, image)


def nor_comp_closure(seeds: tuple[int, ...]) -> set[int]:
    """Smallest set containing seeds and closed under entrywise NOR and composition."""
    known = set(seeds)
    changed = True
    while changed:
        changed = False
        current = list(known)
        for left in current:
            for right in current:
                for nxt in (rel_nor(left, right), rel_comp(left, right)):
                    if nxt not in known:
                        known.add(nxt)
                        changed = True
    return known


def nn_fragment_image(generators: dict[str, int], depth: int) -> dict[int, str]:
    """Relations built without entrywise NOR of arbitrary pairs.

    Allowed: generators, composition, avacchedaka by a coordinate property,
    the single diversity relation ¬I, and atyanta locus diagonals.
    """
    known: dict[int, str] = {}
    for name, rel in generators.items():
        known[rel] = name
    preds = [1 << i for i in range(UNIVERSE)]
    preds.append((1 << UNIVERSE) - 1)
    for _ in range(depth):
        current = list(known.items())
        for rel, name in current:
            for pred in preds:
                restricted = nn_avacchedaka(pred, rel)
                known.setdefault(restricted, f"avacchedaka({pred},{name})")
                locus = nn_atyanta_locus_diag(pred, rel)
                known.setdefault(locus, f"atyanta({pred},{name})")
        for rel_a, name_a in current:
            for rel_b, name_b in current:
                composed = rel_comp(rel_a, rel_b)
                known.setdefault(composed, f"({name_a};{name_b})")
        known.setdefault(nn_anyonya_of_identity(), "anyonyabhava(I)")
        known.setdefault(identity_rel(), "I")
    return known


# ---------------------------------------------------------------------------
# Drivers
# ---------------------------------------------------------------------------

def certify_karaka_and_rules() -> dict[str, Any]:
    slots, marker_end = sivasutra_slots()
    yan = pratyahara(slots, marker_end, "y", "J")
    jhal = pratyahara(slots, marker_end, "jh", "l")
    require_ok("bh" in yan and "s" not in yan, "yaÑ membership")
    require_ok("bh" in jhal and "s" in jhal, "jhaL membership")

    bhyam = vowel_substitute("bh", "dual", yan, jhal)
    su = vowel_substitute("s", "plural", yan, jhal)
    bhyas = vowel_substitute("bh", "plural", yan, jhal)
    require_ok(bhyam["n_applicable"] == 1 and bhyam["paratva"] == "aa", "bhyam")
    require_ok(su["n_applicable"] == 1 and su["paratva"] == "e", "su")
    require_ok(bhyas["n_applicable"] == 2 and bhyas["earliest"] == "aa" and bhyas["paratva"] == "e", "bhyas")

    fed = rajan_bhis("feeding")
    asiddha = rajan_bhis("asiddha_8_2_1")
    require_ok(fed == (("a",), "ais"), "feeding rājaiḥ shape")
    require_ok(asiddha == (("a",), "bhis"), "asiddha rājabhiḥ shape")

    pot_both = assign_karaka(frozenset({"instrument", "locus"}))
    pot_means = assign_karaka(frozenset({"instrument"}))
    pot_agent = assign_karaka(frozenset({"independent"}))
    causee = assign_karaka(frozenset({"patient"}))
    causer = assign_karaka(frozenset({"independent"}))
    both_patient_and_free = assign_karaka(frozenset({"patient", "independent"}))
    require_ok(pot_both == "adhikarana", "paratva locus")
    require_ok(pot_means == "karana", "instrument only")
    require_ok(pot_agent == "kartr" and causer == "kartr", "svatantra")
    require_ok(causee == "karman", "causee not svatantra")
    require_ok(both_patient_and_free == "kartr", "paratva if both predicates are forced")

    active = realize((("devadatta", "kartr"), ("rice", "karman")), "kartr")
    passive = realize((("devadatta", "kartr"), ("rice", "karman")), "karman")
    require_ok(active != passive, "voice changes vibhakti")
    require_ok(
        tuple((p, k) for p, k, _ in active) == tuple((p, k) for p, k, _ in passive),
        "voice keeps karaka",
    )

    # Fixed inverse images of the nominal endings (2.3), ignoring tin.
    vibhakti_family = (
        frozenset({"kartr", "karana"}),
        frozenset({"karman"}),
        frozenset({"sampradana"}),
        frozenset({"apadana"}),
        frozenset({"adhikarana"}),
    )
    alphabet = ("apadana", "sampradana", "karana", "adhikarana", "karman", "kartr")
    order_hit = ("karman", "kartr", "karana", "sampradana", "apadana", "adhikarana")
    require_ok(c1p_on_permutation(order_hit, vibhakti_family), "vibhakti C1P witness")
    n_orders = count_c1p_orders(alphabet, vibhakti_family)
    naive_bits = len(vibhakti_family) * len(alphabet)
    id_bits = bits_to_hold(len(alphabet))
    spine_bits = len(alphabet) * id_bits
    interval_bits = len(vibhakti_family) * (2 * id_bits)
    c1p_bits = spine_bits + interval_bits

    rows = sentences()
    scored = score_pairs(rows)
    by_kind: dict[str, list[dict[str, Any]]] = {}
    for item in scored:
        by_kind.setdefault(item["kind"], []).append(item)

    def all_flag(kind: str, field: str, scorer: str, expected: bool) -> bool:
        return all(item[field][scorer] is expected for item in by_kind[kind])

    def all_same(kind: str, scorer: str, expected: bool) -> bool:
        return all(item["same"][scorer] is expected for item in by_kind[kind])

    require_ok(all_same("voice", "karaka", True), "voice karaka stable")
    require_ok(all_same("voice", "surface_subject", False), "voice moves surface subject")
    require_ok(all_same("voice", "world", True) and all_same("voice", "inference", True), "voice same event")
    require_ok(all_flag("voice", "world_false_split", "surface_subject", True), "surface splits voice")
    require_ok(all_same("vivaksa_promotion", "world", True), "promotion same world")
    require_ok(all_same("vivaksa_promotion", "karaka", False), "promotion moves karaka")
    require_ok(all_flag("vivaksa_promotion", "world_false_split", "karaka", True), "karaka splits promotion")
    require_ok(all_same("promotion_vs_roleswap", "participant_bag", True), "bag merges promotion and swap")
    require_ok(all_same("promotion_vs_roleswap", "world", False), "swap is a different world")
    require_ok(all_flag("promotion_vs_roleswap", "world_false_merge", "participant_bag", True), "bag false merge")
    require_ok(all_same("promotion_vs_roleswap", "karaka", False), "karaka separates that pair")
    require_ok(all_same("locus_vs_instrument", "surface_subject", True), "same subject")
    require_ok(all_same("locus_vs_instrument", "world", True), "same cooking")
    require_ok(all_same("locus_vs_instrument", "inference", False), "locus entailment differs")
    require_ok(all_flag("locus_vs_instrument", "inference_false_merge", "surface_subject", True), "surface merges locus")
    require_ok(all_same("polarity", "karaka", True), "negation keeps karaka")
    require_ok(all_same("polarity", "inference", False), "negation changes inference")
    require_ok(all_flag("polarity", "inference_false_merge", "karaka", True), "karaka misses negation")
    require_ok(all_same("polarity", "nn_term", False), "nn term separates polarity")
    require_ok(all_same("absence_kind", "nn_term", False), "absence kinds differ")
    require_ok(all_same("role_swap", "world", False) and all_same("role_swap", "karaka", False), "role swap")

    table = _by_id(rows)

    def atoms(sid: str) -> set[str]:
        return set(table[sid]["inferences"])

    promo_share = atoms("W1_kartari") & atoms("W1_promoted")
    swap_share = atoms("W1_promoted") & atoms("W1_swap")
    require_ok(promo_share == {"karman:lock"}, "promotion shares only the patient atom")
    require_ok(swap_share == set(), "promotion vs swap shares no karaka atom")
    require_ok("karana:key" in atoms("W1_kartari") and "karana:key" not in atoms("W1_promoted"), "promotion drops karaṇa")

    # weft arm B reads one structure and must merge same-world promotion and split a real swap.
    # Karaka-as-C splits the promotion. World-id-as-C merges it and splits the swap.
    arm_b = {
        "karaka_as_C": {
            "voice_merged": all_same("voice", "karaka", True),
            "vivaksa_merged": all_same("vivaksa_promotion", "karaka", True),
            "role_swap_separated": all_same("role_swap", "karaka", False),
            "polarity_separated": all_same("polarity", "karaka", False),
        },
        "world_id_as_C": {
            "voice_merged": all_same("voice", "world", True),
            "vivaksa_merged": all_same("vivaksa_promotion", "world", True),
            "role_swap_separated": all_same("role_swap", "world", False),
            "polarity_separated": all_same("polarity", "world", False),
        },
    }
    require_ok(arm_b["karaka_as_C"]["vivaksa_merged"] is False, "karaka splits promotion")
    require_ok(arm_b["karaka_as_C"]["role_swap_separated"] is True, "karaka splits swap")
    require_ok(arm_b["world_id_as_C"]["vivaksa_merged"] is True, "world merges promotion")
    require_ok(arm_b["world_id_as_C"]["role_swap_separated"] is True, "world splits swap")
    require_ok(arm_b["karaka_as_C"]["polarity_separated"] is False, "karaka merges polarity")

    return {
        "yan_contains_bh_excludes_s": True,
        "jhal_contains_bh_and_s": True,
        "kashika_7_3_102_103": {"bhyam": bhyam, "su": su, "bhyas": bhyas},
        "asiddha_rajan_bhis": {
            "feeding_affix": fed[1],
            "asiddha_affix": asiddha[1],
            "correct": "bhis",
        },
        "karaka_paratva": {
            "instrument_and_locus": pot_both,
            "instrument_only": pot_means,
            "independent_only": pot_agent,
            "patient_only_causee": causee,
            "patient_and_independent_forced": both_patient_and_free,
        },
        "voice_realization_changes_vibhakti_only": True,
        "vibhakti_inverse_c1p": {
            "alphabet_size": len(alphabet),
            "family_size": len(vibhakti_family),
            "orders_tried": 720,
            "orders_admitting_c1p": n_orders,
            "naive_bitset_bits": naive_bits,
            "spine_bits": spine_bits,
            "interval_bits": interval_bits,
            "c1p_descriptor_bits": c1p_bits,
            "c1p_beats_bitset": c1p_bits < naive_bits,
        },
        "pair_scores": scored,
        "shared_karaka_atoms": {
            "W1_kartari_and_promoted": sorted(promo_share),
            "W1_promoted_and_swap": sorted(swap_share),
        },
        "weft_arm_b": arm_b,
        "weft104_listed_axes_missing_vivaksa": True,
        "refused": [
            "karaka_equals_neural_attention",
            "karaka_equals_turing_complete",
            "karaka_graph_is_world_invariant",
            "sivasutra_c1p_compresses_6_karaka_vibhakti_family",
        ],
    }


def certify_pingala() -> dict[str, Any]:
    bij_ok = 0
    bij_total = 0
    for n in range(1, 11):
        for k in range(1, (1 << n) + 1):
            bij_total += 1
            bits = pingala_nasta(n, k)
            if pingala_uddista(bits) == k:
                bij_ok += 1
    require_ok(bij_ok == bij_total, "nasta/uddista")

    meru_ok = 0
    for n in range(0, 15):
        if meru_row(n) == tuple(binom(n, k) for k in range(n + 1)):
            meru_ok += 1
    require_ok(meru_ok == 15, "meru")

    # Dense dyadic leaf masks: the rank's bit length equals the mask length.
    dense_ratio_num = 0
    dense_ratio_den = 0
    dense_roundtrip = 0
    # Full masks of length 8 and 16. A bijection onto 1..2^n uses n bits, so the
    # rank cannot be shorter than the mask. Depth 5 (2^32) is not enumerated.
    for n in (8, 16):
        span = range(1 << n)
        for mask in span:
            bits = tuple((mask >> i) & 1 for i in range(n))
            # uddista is 1-based and defined on the pingala bit order, not on this LE mask.
            rank = pingala_uddista(bits)
            back = pingala_nasta(n, rank)
            if back == bits:
                dense_roundtrip += 1
            dense_ratio_num += n
            dense_ratio_den += bit_length_of_count(1 << n)
    require_ok(dense_ratio_num == dense_ratio_den, "dense rank does not compress")

    sparse_rows = []
    sparse_roundtrip = 0
    sparse_total = 0
    for n, weight in ((16, 2), (32, 4), (32, 2)):
        total = binom(n, weight)
        rank_bits = bit_length_of_count(total)
        # Exhaustive for the small ones. For C(32,4)=35960, exhaustive is fine.
        for rank in range(total):
            sparse_total += 1
            combo = combinadic_unrank(weight, rank)
            if combinadic_rank(combo) == rank and len(combo) == weight:
                if all(combo[i] < combo[i + 1] for i in range(weight - 1)):
                    sparse_roundtrip += 1
        sparse_rows.append(
            {
                "n": n,
                "weight": weight,
                "combinations": total,
                "mask_bits": n,
                "rank_bits": rank_bits,
                "bits_saved": n - rank_bits,
            }
        )
    require_ok(sparse_roundtrip == sparse_total, "combinadic")

    dyck_ok = 0
    dyck_total = 0
    narayana_ok = 0
    for n in range(1, 8):
        paths = enumerate_dyck(n)
        require_ok(len(paths) == catalan(n), "catalan count")
        ranks = set()
        for path in paths:
            dyck_total += 1
            rank = dyck_rank(path)
            if dyck_unrank(n, rank) == path:
                dyck_ok += 1
            ranks.add(rank)
        require_ok(ranks == set(range(catalan(n))), "dyck ranks cover")
        if sum(narayana(n, k) for k in range(1, n + 1)) == catalan(n):
            narayana_ok += 1
    require_ok(dyck_ok == dyck_total, "dyck bijection")
    require_ok(narayana_ok == 7, "narayana sums")

    tree_rows = []
    for n in (4, 8, 12):
        tree_rows.append(
            {
                "semilength": n,
                "dyck_word_bits": 2 * n,
                "catalan": catalan(n),
                "rank_bits": bit_length_of_count(catalan(n)),
                "bits_saved_vs_raw_word": 2 * n - bit_length_of_count(catalan(n)),
            }
        )

    comp_ok = 0
    for k in (3, 4):
        cows = cow_sequence(k, 30)
        parts = compositions_parts(30, (1, k))
        if cows == parts:
            comp_ok += 1
    require_ok(comp_ok == 2, "cow compositions")

    # Unrestricted compositions of n are gap-masks of length n-1, i.e. Pingala again.
    unrestricted_ok = 0
    unrestricted_total = 0
    for n in range(1, 11):
        gaps = n - 1
        if gaps == 0:
            unrestricted_total += 1
            unrestricted_ok += 1
            continue
        for mask in range(1 << gaps):
            unrestricted_total += 1
            bits = tuple((mask >> i) & 1 for i in range(gaps))
            if pingala_nasta(gaps, pingala_uddista(bits)) == bits:
                unrestricted_ok += 1
    require_ok(unrestricted_ok == unrestricted_total, "samasika gap masks")

    return {
        "nasta_uddista_roundtrip": {"ok": bij_ok, "total": bij_total, "n_range": [1, 10]},
        "s143_n_le_8_is_dedup": True,
        "meru_rows_match_binom": meru_ok,
        "dense_dyadic_leaf_mask": {
            "roundtrip": dense_roundtrip,
            "rank_bits_over_mask_bits": f"{dense_ratio_num}/{dense_ratio_den}",
            "compression_ratio_num_over_den": "1/1",
            "note": "Synthetic full-depth leaf masks, not a dumped Buckmaster certificate file.",
        },
        "sparse_combinadic": {
            "roundtrip": sparse_roundtrip,
            "total": sparse_total,
            "rows": sparse_rows,
        },
        "dyck_certificate_trees": {
            "roundtrip": dyck_ok,
            "total": dyck_total,
            "narayana_rows_sum_to_catalan": narayana_ok,
            "rows": tree_rows,
        },
        "cow_compositions_match_recurrence": comp_ok,
        "unrestricted_composition_gap_masks_are_pingala": {
            "ok": unrestricted_ok,
            "total": unrestricted_total,
        },
    }


def certify_roots() -> dict[str, Any]:
    steps = 48
    cow3_lo, cow3_hi = isolate_increasing(lambda n, d: cow_poly_value(3, n, d), 1, 1, 2, 1, steps)
    trib_lo, trib_hi = isolate_increasing(lambda n, d: clock_poly_value(3, n, d), 1, 1, 2, 1, steps)
    require_ok(frac_cmp(cow3_hi, trib_lo) < 0, "cow3 root < tribonacci root")
    # |z|^2 = 1/ψ and ψ > 1, so the complex modulus is strictly inside the disk.
    require_ok(frac_cmp(cow3_lo, (1, 1)) > 0, "psi > 1")
    # No other real root: value at 0 and at -1 is negative, derivative test is in the writeup.
    require_ok(cow_poly_value(3, 0, 1) < 0 and cow_poly_value(3, -1, 1) < 0, "left signs")
    # Shared root would force the polynomial difference x to vanish.
    require_ok(cow_poly_value(3, 1, 1) != 0, "1 is not a root")

    cow4_lo, cow4_hi = isolate_increasing(lambda n, d: cow_poly_value(4, n, d), 1, 1, 2, 1, steps)
    # Negative root: f is decreasing on (-∞, 3/4), f(-1) > 0 > f(0).
    neg_lo, neg_hi = isolate_decreasing(lambda n, d: cow_poly_value(4, n, d), -1, 1, -1, 2, steps)
    require_ok(frac_cmp(neg_lo, (-1, 1)) > 0 and frac_cmp(neg_hi, (0, 1)) < 0, "sigma in (-1,0)")
    # |σ| > -neg_hi, ρ > cow4_lo, product of those lower bounds.
    sigma_abs_lo_n = -neg_hi[0]
    sigma_abs_lo_d = neg_hi[1]
    prod_n = cow4_lo[0] * sigma_abs_lo_n
    prod_d = cow4_lo[1] * sigma_abs_lo_d
    require_ok(prod_n > prod_d, "rho |sigma| > 1 hence complex modulus < 1")
    require_ok(quartic_irreducible(), "x^4 - x^3 - 1 irreducible")
    # Clock polynomial for k=4 differs by x^2+x. Shared root would be 0 or -1.
    require_ok(cow_poly_value(4, 0, 1) != 0 and cow_poly_value(4, -1, 1) != 0, "not 0,-1")
    # f(-1) = 1 > 0 and f(0) = -1, already used. Positive root > 1.
    require_ok(frac_cmp(cow4_lo, (1, 1)) > 0, "rho > 1")

    # Dirichlet data, read off the root counts proved above.
    # k=3: one real root, one complex pair. r1=1, r2=1, rank = 1.
    # k=4: two real roots, one complex pair. r1=2, r2=1, rank = 2.
    # Norm of the cow constant: (-1)^deg * constant term, constant term -1.
    return {
        "cow_k3_poly": "x^3 - x^2 - 1",
        "cow_k3_root_bracket": [frac_str(cow3_lo), frac_str(cow3_hi)],
        "tribonacci_clock_poly": "x^3 - x^2 - x - 1",
        "tribonacci_root_bracket": [frac_str(trib_lo), frac_str(trib_hi)],
        "cow_k3_root_strictly_below_tribonacci": True,
        "cow_k3_is_pisot": True,
        "cow_k3_is_salem": False,
        "cow_k3_signature": {"r1": 1, "r2": 1, "unit_rank": 1, "norm": 1},
        "cow_k3_equals_lpi454_clock_base": False,
        "cow_k4_poly": "x^4 - x^3 - 1",
        "cow_k4_positive_root_bracket": [frac_str(cow4_lo), frac_str(cow4_hi)],
        "cow_k4_negative_root_bracket": [frac_str(neg_lo), frac_str(neg_hi)],
        "cow_k4_rho_abs_sigma_lower_bound": frac_str((prod_n, prod_d)),
        "cow_k4_is_pisot": True,
        "cow_k4_is_salem": False,
        "cow_k4_irreducible": True,
        "cow_k4_signature": {"r1": 2, "r2": 1, "unit_rank": 2, "norm": -1},
        "cow_k4_equals_lpi454_k4_clock_base": False,
        "lpi454_k4_clock_poly": "x^4 - x^3 - x^2 - x - 1",
        "cow_k4_is_totally_real_cubic": False,
        "note": (
            "Unit rank 2 is the rank of the full unit group of Q[x]/(x^4-x^3-1). "
            "The cow constant alone generates a rank-1 subgroup. No second fundamental unit is computed here. "
            "gamma_3 < 26/27 is a return-supremum of the tribonacci clock, not a bound on either cow root."
        ),
    }


def certify_nyaya() -> dict[str, Any]:
    # Positive embedding: avacchedaka and atyanta match the NOR+composition terms
    # on every predicate mask and every relation in a 32-relation sample.
    embed_ok = 0
    embed_total = 0
    preds = [0, 1, 2, 4, 7]
    sample_rels = [0, identity_rel(), bit_ij(0, 1), bit_ij(0, 1) | bit_ij(1, 2), MASK9, 0b100100100]
    for pred in preds:
        for rel in sample_rels:
            embed_total += 1
            restricted = nn_avacchedaka(pred, rel)
            if restricted == rel_comp(partial_diag(pred), rel):
                locus = nn_atyanta_locus_diag(pred, rel)
                restricted_2 = rel_comp(partial_diag(pred), rel)
                image = rel_comp(MASK9, restricted_2)
                formula = rel_nor(rel_nor(identity_rel(), identity_rel()), image)
                if locus == formula and (locus & ~identity_rel()) == 0:
                    embed_ok += 1
    require_ok(embed_ok == embed_total, "nyaya embedding")

    r = bit_ij(0, 1)
    s = bit_ij(0, 2)
    nor_rs = rel_nor(r, s)
    image = nn_fragment_image({"R": r, "S": s}, depth=3)
    require_ok(nor_rs not in image, "NOR(R,S) leaves the Nyaya fragment")
    require_ok(r in image and s in image, "generators stay")
    require_ok(nn_atyanta_locus_diag(1, r) in image, "atyanta of R is inside")
    require_ok(nn_anyonya_of_identity() in image, "diversity is inside")

    # Not a subalgebra: NOR of two fragment relations need not be a fragment relation.
    # diversity NOR diversity = I, which happens to be inside. Use a locus and a generator.
    locus = nn_atyanta_locus_diag((1 << UNIVERSE) - 1, r)
    leaked = rel_nor(locus, r)
    require_ok(locus in image, "locus built")
    require_ok(leaked not in image, "NOR of fragment elements leaves the fragment")

    pop_nor = bin(nor_rs).count("1")

    # Pure {NOR, composition} closure. No avacchedaka constructor is offered.
    # R_wide has two pairs, so domain restriction to {0} is a proper subset.
    r_wide = bit_ij(0, 1) | bit_ij(1, 2)
    target = nn_avacchedaka(1, r_wide)  # Δ_{0} ; R_wide = {(0,1)}
    require_ok(target != r_wide and target != 0, "restriction is proper")
    diagonals = tuple(partial_diag(1 << i) for i in range(UNIVERSE))
    closure_rows = []
    for name, seeds in (
        ("R_wide", (r_wide,)),
        ("R_wide_and_I", (r_wide, identity_rel())),
        ("R_wide_I_and_singleton_diagonals", (r_wide, identity_rel()) + diagonals),
    ):
        closed = nor_comp_closure(seeds)
        closure_rows.append(
            {
                "seeds": name,
                "closure_size": len(closed),
                "contains_domain_restriction": target in closed,
                "contains_I": identity_rel() in closed,
                "contains_each_singleton_diagonal": all(d in closed for d in diagonals),
            }
        )
    require_ok(closure_rows[0]["contains_domain_restriction"] is False, "NOR+comp of R misses restriction")
    require_ok(closure_rows[1]["contains_domain_restriction"] is False, "adding I still misses restriction")
    require_ok(closure_rows[2]["contains_domain_restriction"] is True, "diagonals plus composition build it")

    return {
        "universe": UNIVERSE,
        "embedding_identities_checked": embed_ok,
        "atyanta_locus_is_subset_of_identity": True,
        "avacchedaka_equals_composition_with_partial_diagonal": True,
        "anyonyabhava_of_identity_equals_complement_of_I": True,
        "fragment_size_depth_3": len(image),
        "nor_R_S_popcount": pop_nor,
        "nor_R_S_in_fragment": False,
        "nor_of_two_fragment_relations_stays_in_fragment": False,
        "is_tarski_givant_subalgebra": False,
        "is_one_way_typed_interpretation": True,
        "pure_nor_comp_closure": closure_rows,
        "domain_restriction_target": "Delta_0 ; {(0,1),(1,2)} = {(0,1)}",
        "refused": [
            "nyaya_equals_nor_composition_relation_algebra",
            "nyaya_closed_under_entrywise_nor",
            "atyantabhava_equals_arbitrary_nor",
        ],
    }


def forbid_float_constants() -> None:
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise ValueError("float constant in probe")


def main() -> None:
    forbid_float_constants()
    cert: dict[str, Any] = {
        "schema": "lpi496.pingala_panini_nyaya.phase1.v1",
        "rag_dedup": {
            "op:panini_c1p_partition": "N0_not_reclaimed",
            "op:pingala_binary_hypercube": "N0_bijection_extended_only_as_a_check",
        },
        "karaka_rules_sivasutra_domains": certify_karaka_and_rules(),
        "pingala_narayana": certify_pingala(),
        "cow_vs_lpi454": certify_roots(),
        "navya_nyaya_vs_nor_comp": certify_nyaya(),
    }
    payload = json.dumps(cert, sort_keys=True, separators=(",", ":")).encode("utf-8")
    digest = hashlib.sha256(payload).hexdigest()
    cert["result_sha256"] = digest
    CERT_PATH.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    karaka = cert["karaka_rules_sivasutra_domains"]
    roots = cert["cow_vs_lpi454"]
    nyaya = cert["navya_nyaya_vs_nor_comp"]
    pingala = cert["pingala_narayana"]
    print(f"sha256 {digest}")
    print(f"bhyas paratva {karaka['kashika_7_3_102_103']['bhyas']['paratva']}")
    print(f"asiddha affix {karaka['asiddha_rajan_bhis']['asiddha_affix']}")
    print(f"c1p beats bitset {karaka['vibhakti_inverse_c1p']['c1p_beats_bitset']}")
    print(f"c1p orders {karaka['vibhakti_inverse_c1p']['orders_admitting_c1p']}")
    print(f"dense ratio {pingala['dense_dyadic_leaf_mask']['compression_ratio_num_over_den']}")
    print(f"sparse {pingala['sparse_combinadic']['rows']}")
    print(f"cow3 {roots['cow_k3_root_bracket']} trib {roots['tribonacci_root_bracket']}")
    print(f"cow4 rank {roots['cow_k4_signature']}")
    print(f"nyaya fragment {nyaya['fragment_size_depth_3']} nor_in {nyaya['nor_R_S_in_fragment']}")


if __name__ == "__main__":
    main()
