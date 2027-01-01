#!/usr/bin/env python3
"""Exact khipu sum-tree operator. Phase-1 probe only.

Attested arithmetic (Locke 1923; Ascher & Ascher 1981; Ascher 2005):
  decimal knot places, explicit empty-position zero, figure-eight = units 1,
  long knot = units 2..9, single knots = higher digits 1..9.
  Sum relations are the Ascher classes: pendant-span, color, subsidiary,
  and (minority) top-cord sums, including the attested double-sum variant
  stored_value = 2 * sum(group).

Attested hierarchy, not a Hamming code:
  Urton & Brezine, Science 309 (2005), Puruchuco: 7 of 21 khipu in three
  levels, with same-level near-copies and cross-level color/span sums.
  Medrano & Khosla, Latin American Antiquity (2025): Ascher formulae on
  >=74% of a 650-khipu corpus; summing top cords are a small minority of
  sum relations. This probe uses those facts as constraints. It does not
  claim the Inka built a Hamming code, and it does not decipher narrative
  khipu (Hyland / Collata remains open).

Modern measurements, labeled as such in the receipt:
  single-knot localization, d_min, Hamming bound, tree-vs-flat cost.
"""

from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations


class KnotCodecError(ValueError):
    pass


def encode_knots(value: int, places: int = 6) -> tuple[tuple[str, int], ...]:
    """Places from the units upward.

    Physical order on a pendant is the reverse: the highest occupied place
    sits nearest the primary cord, units nearest the free end (Locke / Ascher).
    A returned ('empty', 0) between nonzero places is an explicit positional zero.
    A value of 0 is a knotless cord: one empty units position, not an omitted cord.
    """
    if not isinstance(value, int) or isinstance(value, bool):
        raise KnotCodecError("value must be an int")
    if value < 0:
        raise KnotCodecError("Locke decimal knot system has no negative sign")
    if places < 1:
        raise KnotCodecError("places must be positive")
    if value >= 10**places:
        raise KnotCodecError(f"{value} does not fit in {places} places")
    raw: list[tuple[str, int]] = []
    n = value
    for p in range(places):
        digit = n % 10
        n //= 10
        if digit == 0:
            raw.append(("empty", 0))
        elif p == 0 and digit == 1:
            raw.append(("E", 1))
        elif p == 0:
            raw.append(("L", digit))
        else:
            raw.append(("S", digit))
    if value == 0:
        return (raw[0],)
    last = 0
    for i, (kind, _) in enumerate(raw):
        if kind != "empty":
            last = i
    return tuple(raw[: last + 1])


def decode_knots(places_up: tuple[tuple[str, int], ...]) -> int:
    total = 0
    for p, (kind, count) in enumerate(places_up):
        if kind == "empty":
            if count != 0:
                raise KnotCodecError("empty place must have count 0")
            digit = 0
        elif kind == "E":
            if p != 0 or count != 1:
                raise KnotCodecError("figure-eight is units digit 1 only")
            digit = 1
        elif kind == "L":
            if p != 0 or not 2 <= count <= 9:
                raise KnotCodecError("long knot is units digits 2..9 only")
            digit = count
        elif kind == "S":
            if p == 0 or not 1 <= count <= 9:
                raise KnotCodecError("single-knot clusters are non-units digits 1..9")
            digit = count
        else:
            raise KnotCodecError(f"unknown knot kind {kind}")
        total += digit * (10**p)
    return total


def physical_order(places_up: tuple[tuple[str, int], ...]) -> tuple[tuple[str, int], ...]:
    """Highest place nearest the primary cord."""
    return tuple(reversed(places_up))


@dataclass(frozen=True)
class Attrs:
    """Cord-bound attributes.

    Spin, ply, and knot direction are often uniform across a whole khipu
    (Ascher 2005), so they are weak per-cord channels on most specimens.
    Color, attachment (recto/verso), and fiber are the attributes that
    actually vary cord-to-cord in the recorded corpora. Urton's 7 binary
    construction choices (Signs of the Inka Khipu, 2003) are a capacity
    argument, not a deciphered per-cord bitfield. Barber-pole is a color
    pattern, not a numeral.
    """

    spin: str = "Z"
    ply: str = "S"
    knot_chirality: str = "Z"
    attachment: str = "recto"
    material: str = "cotton"
    color: str = "W"
    barber_pole: bool = False

    def key(self) -> tuple:
        return (
            self.spin,
            self.ply,
            self.knot_chirality,
            self.attachment,
            self.material,
            self.color,
            int(self.barber_pole),
        )


@dataclass(frozen=True)
class Cord:
    cid: str
    role: str
    value: int
    parent: str | None
    depth: int
    attrs: Attrs
    khipu: str


@dataclass(frozen=True)
class SumRel:
    """stored(total_cid) == multiplier * sum(summand values).

    multiplier 2 is the attested double-sum top cord (Ascher), not an error.
    kind is one of: span, color, subsidiary, top, double_top, cross.
    """

    rid: str
    kind: str
    total_cid: str
    summand_ids: tuple[str, ...]
    multiplier: int = 1
    note: str = ""


@dataclass
class Specimen:
    name: str
    cords: dict[str, Cord]
    rels: list[SumRel]

    def values(self) -> dict[str, int]:
        return {c.cid: c.value for c in self.cords.values()}


def _cord(
    cid: str,
    role: str,
    value: int,
    parent: str | None,
    depth: int,
    khipu: str,
    attrs: Attrs,
) -> Cord:
    encode_knots(value)  # reject values the knot codec cannot tie
    if role == "primary":
        pass
    return Cord(cid, role, value, parent, depth, attrs, khipu)


def check_rel(values: dict[str, int], rel: SumRel) -> tuple[bool, int]:
    got = rel.multiplier * sum(values[i] for i in rel.summand_ids)
    delta = values[rel.total_cid] - got  # 0 iff reconciled
    return delta == 0, delta


def reconcile(spec: Specimen) -> list[tuple[str, int]]:
    """Return (rid, delta) for every relation that is not exact."""
    values = spec.values()
    bad = []
    for rel in spec.rels:
        ok, delta = check_rel(values, rel)
        if not ok:
            bad.append((rel.rid, delta))
    return bad


def gf2_rank(rows: list[list[int]]) -> int:
    """Rank over GF(2). Rows are lists of 0/1."""
    if not rows:
        return 0
    a = [row[:] for row in rows]
    n_cols = len(a[0])
    rank = 0
    col = 0
    while rank < len(a) and col < n_cols:
        pivot = None
        for i in range(rank, len(a)):
            if a[i][col] % 2 == 1:
                pivot = i
                break
        if pivot is None:
            col += 1
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        for i in range(len(a)):
            if i != rank and a[i][col] % 2 == 1:
                a[i] = [(x + y) % 2 for x, y in zip(a[i], a[rank])]
        rank += 1
        col += 1
    return rank


def incidence(spec: Specimen, data_ids: list[str]) -> list[list[int]]:
    index = {d: j for j, d in enumerate(data_ids)}
    rows = []
    for rel in spec.rels:
        row = [0] * len(data_ids)
        for s in rel.summand_ids:
            if s in index:
                row[index[s]] = (row[index[s]] + (rel.multiplier % 2)) % 2
        rows.append(row)
    return rows


def sibling_cells(spec: Specimen, data_ids: list[str]) -> dict[tuple[str, ...], list[str]]:
    """Two data cords are single-error-confusable when they sit in the same relations.

    Laminar band sums give identical columns inside a band. A sum-tree therefore
    localizes to the finest band, not to a sibling inside it.
    """
    mem: dict[str, list[str]] = {d: [] for d in data_ids}
    for rel in spec.rels:
        for s in rel.summand_ids:
            if s in mem:
                mem[s].append(rel.rid)
    cells: dict[tuple[str, ...], list[str]] = defaultdict(list)
    for d, rids in mem.items():
        cells[tuple(sorted(rids))].append(d)
    return dict(cells)


def localize_one(spec: Specimen, data_ids: list[str]) -> dict:
    """Decode under the hypothesis: exactly one data cord was altered by δ ≠ 0.

    Check cords are assumed intact. Canceling pairs (δ, −δ) inside one band
    produce the all-zero syndrome and are not detected. That is d_min = 2.
    """
    values = spec.values()
    deltas = []
    for rel in spec.rels:
        _, delta = check_rel(values, rel)
        deltas.append((rel, delta))
    if all(delta == 0 for _, delta in deltas):
        return {"status": "consistent", "hits": []}
    hits = []
    for c in data_ids:
        containing = [(rel, delta) for rel, delta in deltas if c in rel.summand_ids]
        if not containing:
            continue
        rel0, d0 = containing[0]
        if rel0.multiplier == 0 or d0 % rel0.multiplier != 0:
            continue
        # observed delta = stored - multiplier*(true_sum + δ) = -multiplier*δ
        delta_c = -d0 // rel0.multiplier
        if delta_c == 0:
            continue
        good = True
        for rel, delta in deltas:
            pred = -(rel.multiplier * delta_c) if c in rel.summand_ids else 0
            if delta != pred:
                good = False
                break
        if good:
            hits.append((c, delta_c))
    if len(hits) == 1:
        status = "localized"
    elif len(hits) == 0:
        status = "detected_unlocalized"
    else:
        status = "ambiguous"
    return {"status": status, "hits": hits}


def hamming_redundancy(n: int, q: int) -> int:
    """Minimum r = n-k with q^r >= 1 + n*(q-1). Single-error-correction Hamming bound."""
    if n < 1 or q < 2:
        raise ValueError("need n >= 1 and q >= 2")
    need = 1 + n * (q - 1)
    r = 0
    cap = 1
    while cap < need:
        r += 1
        cap *= q
        if r > 64:
            break
    return r


def min_distance_bound(spec: Specimen, data_ids: list[str]) -> dict:
    """Column-separation facts. These are not yet d_min.

    Two data cords are confusable under a single-error decoder when they lie
    in exactly the same relations. Laminar band sums give identical columns
    inside a band, so the syndrome names the band and the magnitude, not the
    sibling. Unique localization is a separate fact from d_min.
    """
    cells = sibling_cells(spec, data_ids)
    max_cell = max((len(v) for v in cells.values()), default=0)
    uncovered = [d for key, ds in cells.items() if key == () for d in ds]
    return {
        "max_sibling_cell": max_cell,
        "n_cells": len([k for k in cells if k != ()]),
        "n_uncovered": len(uncovered),
        "n_data": len(data_ids),
        "detects_every_single": len(uncovered) == 0 and all(
            any(d in rel.summand_ids for rel in spec.rels) for d in data_ids
        ),
        "unique_localization": max_cell == 1 and len(uncovered) == 0,
    }


def codeword_weight(data_ids: list[str], rels: list[SumRel], coeff: dict[str, int]) -> int:
    """Weight of (x, Hx) for the integer sum code. Zero vector returns 0."""
    data_wt = sum(1 for d in data_ids if coeff.get(d, 0) != 0)
    check_wt = 0
    for rel in rels:
        predicted = rel.multiplier * sum(coeff.get(s, 0) for s in rel.summand_ids)
        if predicted != 0:
            check_wt += 1
    return data_wt + check_wt


def exact_dmin_band(band_size: int = 6, with_copy: bool = False, with_top: bool = False) -> dict:
    """Exact minimum distance of one synthetic band, enumerating coeffs in {-1,0,1}.

    Laminar sum only: (+1, -1) on two leaves leaves every check at 0, so d_min = 2.
    Same band plus an aligned copy (one equality check per leaf): every nonzero
    leaf moves its copy-check, and a single leaf also moves the band sum, so
    d_min = 3. That meets the single-error-correction threshold. It is still not
    a Hamming code: the redundancy is one sum plus one full extra copy, not
    log_q(n) check symbols.
    """
    data_ids = [f"L{i}" for i in range(band_size)]
    rels = [SumRel("span", "span", "S", tuple(data_ids), 1)]
    if with_top:
        rels.append(SumRel("top", "top", "T", tuple(data_ids), 1))
    if with_copy:
        for d in data_ids:
            rels.append(SumRel(f"match{d}", "cross", f"B{d}", (d,), 1))
    best = None
    best_support = None
    # 3^band_size values; band_size is 6 (729).
    radix = 3
    total = radix**band_size
    for mask in range(total):
        coeff: dict[str, int] = {}
        m = mask
        nonzero = False
        for d in data_ids:
            raw = (m % radix) - 1  # -1, 0, +1
            m //= radix
            if raw != 0:
                nonzero = True
            coeff[d] = raw
        if not nonzero:
            continue
        wt = codeword_weight(data_ids, rels, coeff)
        if best is None or wt < best:
            best = wt
            best_support = {k: v for k, v in coeff.items() if v}
            if best == 1:
                break
    assert best is not None
    return {
        "band_size": band_size,
        "with_copy": with_copy,
        "with_top": with_top,
        "d_min": best,
        "example_support": best_support,
        "n_codewords_enumerated": total - 1,
    }


def apply_delta(spec: Specimen, cid: str, delta: int) -> Specimen:
    cords = dict(spec.cords)
    c = cords[cid]
    cords[cid] = Cord(
        c.cid, c.role, c.value + delta, c.parent, c.depth, c.attrs, c.khipu
    )
    # knot codec may reject a negative or a digit overflow; caller must avoid that
    encode_knots(cords[cid].value)
    return Specimen(spec.name, cords, spec.rels)


# ---------- serializers (tree vs 1D) ----------

ROLE_CODE = {
    "primary": 0,
    "pendant": 1,
    "subsidiary": 2,
    "subsubsidiary": 3,
    "top": 4,
    "sum_pendant": 5,
}


def tree_bytes(spec: Specimen) -> bytes:
    """Parent-pointer record. One cord, one record. Relations stored once.

    Layout per cord, 24 bytes:
      id_hash u32, parent_hash u32, role u8, depth u8, color_len u8, color utf-8
      is padded into a fixed 24-byte slot by storing color as a u16 code,
      value as i64, and the seven attribute fields as seven bytes.
    Relation record: multiplier i16, total hash u32, then one u32 per summand.
    """
    blobs = []
    for cid in sorted(spec.cords):
        c = spec.cords[cid]
        color_codes = {name: i for i, name in enumerate(sorted({x.attrs.color for x in spec.cords.values()}))}
        attach = 0 if c.attrs.attachment == "recto" else 1
        material = 0 if c.attrs.material == "cotton" else 1
        spin = 0 if c.attrs.spin == "S" else 1
        ply = 0 if c.attrs.ply == "S" else 1
        knot = 0 if c.attrs.knot_chirality == "S" else 1
        rec = bytearray(24)
        rec[0] = ROLE_CODE[c.role]
        rec[1] = c.depth & 0xFF
        rec[2] = color_codes[c.attrs.color] & 0xFF
        rec[3] = attach | (material << 1) | (spin << 2) | (ply << 3) | (knot << 4) | (int(c.attrs.barber_pole) << 5)
        rec[4:12] = int(c.value).to_bytes(8, "little", signed=True)
        parent = 0 if c.parent is None else _stable_id(c.parent)
        rec[12:16] = parent.to_bytes(4, "little")
        rec[16:20] = _stable_id(c.cid).to_bytes(4, "little")
        rec[20:22] = len(encode_knots(c.value)).to_bytes(2, "little")
        rec[22] = c.khipu.encode("ascii")[0]
        rec[23] = 0
        blobs.append(bytes(rec))
    rel_blob = bytearray()
    for rel in spec.rels:
        rel_blob += rel.multiplier.to_bytes(2, "little", signed=True)
        rel_blob += _stable_id(rel.total_cid).to_bytes(4, "little")
        rel_blob += len(rel.summand_ids).to_bytes(2, "little")
        for s in rel.summand_ids:
            rel_blob += _stable_id(s).to_bytes(4, "little")
    return b"".join(blobs) + bytes(rel_blob)


def _stable_id(text: str) -> int:
    acc = 2166136261
    for ch in text.encode("ascii"):
        acc ^= ch
        acc = (acc * 16777619) & 0xFFFFFFFF
    return acc


def flat_tokens(spec: Specimen, mode: str) -> list[str]:
    """Linearizations.

    values: integer tokens in cid sort order. Loses partition, color, parent.
    brackets: DFS with DOWN/UP. The brackets are the tree, written as tokens.
    full: brackets plus every attribute as its own token (Arm A inflation).
    """
    children: dict[str | None, list[str]] = defaultdict(list)
    for c in spec.cords.values():
        children[c.parent].append(c.cid)
    for key in children:
        children[key].sort()

    tokens: list[str] = []

    def emit(cid: str) -> None:
        c = spec.cords[cid]
        if mode == "values":
            tokens.append(str(c.value))
            for kid in children.get(cid, []):
                emit(kid)
            return
        tokens.append("DOWN")
        tokens.append(c.role)
        tokens.append(str(c.value))
        if mode == "full":
            a = c.attrs
            tokens.extend(
                [
                    f"spin:{a.spin}",
                    f"ply:{a.ply}",
                    f"knot:{a.knot_chirality}",
                    f"att:{a.attachment}",
                    f"mat:{a.material}",
                    f"col:{a.color}",
                    f"bp:{int(a.barber_pole)}",
                ]
            )
        for kid in children.get(cid, []):
            emit(kid)
        tokens.append("UP")

    roots = children[None]
    for rid in roots:
        emit(rid)
    if mode != "values":
        for rel in spec.rels:
            tokens.append(f"REL:{rel.kind}:{rel.multiplier}")
            tokens.append(rel.total_cid)
            tokens.extend(rel.summand_ids)
    return tokens


def verify_ops_tree(spec: Specimen) -> int:
    """One addition per summand occurrence, one comparison per relation."""
    return sum(len(rel.summand_ids) for rel in spec.rels) + len(spec.rels)


def subarray_search_ops(n: int) -> int:
    """Contiguous subarray sums. Θ(n^2) candidates once spans were erased."""
    return n * (n + 1) // 2


def subset_sums(values: list[int], target: int, size: int | None) -> int:
    n = len(values)
    count = 0
    if size is None:
        # 2^n, fine for n <= 16
        total = 0
        for mask in range(1, 1 << n):
            s = 0
            bit = mask
            i = 0
            while bit:
                if bit & 1:
                    s += values[i]
                bit >>= 1
                i += 1
            if s == target:
                count += 1
        return count
    for comb in combinations(range(n), size):
        if sum(values[i] for i in comb) == target:
            count += 1
    return count


# ---------- builders (synthetic, shaped like attested patterns) ----------

def build_banded_account() -> tuple[Specimen, list[str]]:
    """16 bands × 6 pendants. Band size 6 is the sum-top association Ascher noted.

    Sum locus used here is the common one: a sum pendant at the left of each
    band (right-handed span), plus one grand sum pendant. Top cords are added
    on only the first two bands, matching their minority status. One attested
    double-sum top is included and must reconcile at multiplier 2, not 1.

    Numbers are synthetic. They are not a reading of a named museum khipu.
    """
    cords: dict[str, Cord] = {}
    rels: list[SumRel] = []
    primary = _cord("P", "primary", 0, None, 0, "A", Attrs(color="primary"))
    cords["P"] = primary
    data_ids: list[str] = []
    band_totals = []
    # fixed pattern, no RNG
    leaf_cycle = [4, 11, 23, 8, 16, 42]
    colors = ["R", "Y", "W", "B", "G", "M", "K", "N"]
    for b in range(16):
        leaves = []
        for j in range(6):
            cid = f"A{b:02d}{j}"
            value = leaf_cycle[j] + b  # distinct across bands, collisions inside the digit range
            attrs = Attrs(
                spin="Z",  # uniform, Ascher-like
                ply="S",
                knot_chirality="Z",
                attachment="recto" if j % 2 == 0 else "verso",
                material="cotton",
                color=colors[b % len(colors)],
                barber_pole=(j == 0),
            )
            cords[cid] = _cord(cid, "pendant", value, "P", 1, "A", attrs)
            leaves.append(cid)
            data_ids.append(cid)
        total = sum(cords[i].value for i in leaves)
        band_totals.append(total)
        sum_id = f"S{b:02d}"
        cords[sum_id] = _cord(
            sum_id,
            "sum_pendant",
            total,
            "P",
            1,
            "A",
            Attrs(color="W", attachment="verso"),
        )
        rels.append(SumRel(f"span{b:02d}", "span", sum_id, tuple(leaves), 1, "right-handed span"))
        if b < 2:
            top_id = f"T{b:02d}"
            cords[top_id] = _cord(
                top_id,
                "top",
                total,
                "P",
                1,
                "A",
                Attrs(color=colors[b % len(colors)], attachment="recto"),
            )
            rels.append(SumRel(f"top{b:02d}", "top", top_id, tuple(leaves), 1, "minority top-cord locus"))
        if b == 2:
            # attested double-sum: stored = 2 × group, must not be scored as a broken checksum
            dbl = f"D{b:02d}"
            cords[dbl] = _cord(dbl, "top", 2 * total, "P", 1, "A", Attrs(color="W"))
            rels.append(SumRel(f"double{b:02d}", "double_top", dbl, tuple(leaves), 2, "Ascher double sum"))
    grand = sum(band_totals)
    cords["G"] = _cord("G", "sum_pendant", grand, "P", 1, "A", Attrs(color="K"))
    rels.append(
        SumRel("grand", "span", "G", tuple(f"S{b:02d}" for b in range(16)), 1, "sum of band sums")
    )
    # one subsidiary sum under the first leaf: 60 = 25 + 35, and the leaf is data, not this sum
    # separate small tree so it does not disturb band columns
    return Specimen("banded", cords, rels), data_ids


def build_subsidiary() -> Specimen:
    """Pendant equals sum of two subsidiaries (Ascher subsidiary-sum class)."""
    cords = {
        "P": _cord("P", "primary", 0, None, 0, "S", Attrs()),
        "H": _cord("H", "pendant", 60, "P", 1, "S", Attrs(color="R")),
        "H1": _cord("H1", "subsidiary", 25, "H", 2, "S", Attrs(color="R")),
        "H2": _cord("H2", "subsidiary", 35, "H", 2, "S", Attrs(color="R", attachment="verso")),
        "H1a": _cord("H1a", "subsubsidiary", 10, "H1", 3, "S", Attrs(color="Y")),
        "H1b": _cord("H1b", "subsubsidiary", 15, "H1", 3, "S", Attrs(color="Y")),
    }
    rels = [
        SumRel("sub", "subsidiary", "H", ("H1", "H2"), 1),
        SumRel("sub2", "subsidiary", "H1", ("H1a", "H1b"), 1),
    ]
    return Specimen("subsidiary", cords, rels)


def build_puruchuco_shape() -> tuple[Specimen, Specimen]:
    """Three levels, same-level second copy. Synthetic values.

    Level I band of 6 sums exactly to one level-II cord.
    Level II cords sum to one level-III cord.
    Copy B matches copy A except one leaf is off by 1.
    That residual is the Puruchuco situation as reported in secondary
    accounts of Urton & Brezine 2005 (the Science paper's hierarchy is
    real; the match is not always digit-exact). Exact ∂-style closure is
    the Ascher relation on copy A. The residual on copy B is a recorded
    difference, not automatically a knot error.
    """
    leaves = [20, 11, 8, 14, 5, 17]  # sum 75; 11 keeps a units figure-eight
    def level(khipu: str, leaf_vals: list[int]) -> tuple[dict[str, Cord], list[SumRel], list[str]]:
        cords: dict[str, Cord] = {}
        rels: list[SumRel] = []
        cords[f"{khipu}P"] = _cord(f"{khipu}P", "primary", 0, None, 0, khipu, Attrs())
        ids = []
        for i, v in enumerate(leaf_vals):
            cid = f"{khipu}L{i}"
            cords[cid] = _cord(
                cid,
                "pendant",
                v,
                f"{khipu}P",
                1,
                khipu,
                Attrs(color="R" if i < 3 else "Y", attachment="recto" if i % 2 == 0 else "verso"),
            )
            ids.append(cid)
        total = sum(leaf_vals)
        cords[f"{khipu}M"] = _cord(f"{khipu}M", "sum_pendant", total, f"{khipu}P", 1, khipu, Attrs(color="W"))
        rels.append(SumRel(f"{khipu}span", "span", f"{khipu}M", tuple(ids), 1))
        return cords, rels, ids

    a_cords, a_rels, a_ids = level("A", leaves)
    b_leaves = leaves[:]
    b_leaves[2] = leaves[2] + 1  # off-by-one residual on one cord
    b_cords, b_rels, b_ids = level("B", b_leaves)
    # level II and III live on specimen U (upper), exact against A, not against B
    a_sum = sum(leaves)
    b_sum = sum(b_leaves)
    u_cords: dict[str, Cord] = {
        "UP": _cord("UP", "primary", 0, None, 0, "U", Attrs()),
        "UII": _cord("UII", "pendant", a_sum, "UP", 1, "U", Attrs(color="R")),
        "UIIB": _cord("UIIB", "pendant", b_sum, "UP", 1, "U", Attrs(color="Y")),
        "UIII": _cord("UIII", "sum_pendant", a_sum + b_sum, "UP", 1, "U", Attrs(color="K")),
    }
    # cross-level: UII should equal A's span total; this is a cross relation stored on U
    # We put cross rels on a combined specimen below.
    spec_a = Specimen("levelI-A", a_cords, a_rels)
    spec_b = Specimen("levelI-B", b_cords, b_rels)
    spec_u_rels = [
        SumRel("III", "span", "UIII", ("UII", "UIIB"), 1, "upper sum of the two level-II cords"),
        SumRel("crossA", "cross", "UII", (f"AM",), 1, "level II cord equals level I-A total"),
        SumRel("crossB", "cross", "UIIB", (f"BM",), 1, "level II cord equals level I-B total"),
    ]
    # stitch into one specimen so cross relations can see every cord
    all_cords = {}
    all_cords.update(a_cords)
    all_cords.update(b_cords)
    all_cords.update(u_cords)
    spec = Specimen("puruchuco-shape", all_cords, a_rels + b_rels + spec_u_rels)
    return spec, spec_a


def delimiter_ambiguity(values: list[int], left_sum: int) -> list[int]:
    """Cuts i such that sum(values[:i]) == left_sum and the right side is the rest.

    A knotless delimiter cord is a structural cut. The integers alone can admit
    more than one cut with the same announced subtotal, because a 0 can sit
    on either side of the cut without changing either sum.
    """
    cuts = []
    running = 0
    for i in range(len(values) + 1):
        if running == left_sum:
            cuts.append(i)
        if i == len(values):
            break
        running += values[i]
    return cuts


def separator_vs_positional_zero() -> dict:
    """101 encodes as S(1), empty tens, E(1). The empty place is not a cord.

    A knotless pendant of value 0 is a different object: its own cord.
    """
    knots = encode_knots(101)
    assert knots == (("E", 1), ("empty", 0), ("S", 1))
    assert decode_knots(knots) == 101
    assert physical_order(knots)[0] == ("S", 1)  # hundreds nearest the primary cord
    knotless = encode_knots(0)
    assert knotless == (("empty", 0),)
    # values 1,2,3,0,4,5 with announced left sum 6
    # cut after index 3 (1+2+3) and after index 4 (1+2+3+0) both work
    cuts = delimiter_ambiguity([1, 2, 3, 0, 4, 5], 6)
    return {
        "encode_101": knots,
        "positional_zero_inside_cord": True,
        "knotless_cord_is_separate_record": True,
        "cuts_for_left_sum_6": cuts,
        "n_cuts": len(cuts),
    }


def chirality_null(spec: Specimen) -> dict:
    """Permuting knot chirality across cords does not change any sum.

    Painted-on parity (MODERN, not attested): knot_chirality = Z iff value odd.
    Ascher 2005 found knot direction uniform on most of a 59-khipu sample,
    which already says it is not functioning as a per-cord parity bit there.
    """
    values_before = reconcile(spec)
    cords = {}
    chiralities = [c.attrs.knot_chirality for c in spec.cords.values()]
    reversed_ch = list(reversed(chiralities))
    for (cid, c), new_ch in zip(sorted(spec.cords.items()), reversed_ch):
        a = c.attrs
        cords[cid] = Cord(
            c.cid,
            c.role,
            c.value,
            c.parent,
            c.depth,
            Attrs(a.spin, a.ply, new_ch, a.attachment, a.material, a.color, a.barber_pole),
            c.khipu,
        )
    permuted = Specimen(spec.name + "/chirality-permuted", cords, spec.rels)
    # painted parity
    painted = {}
    for cid, c in spec.cords.items():
        bit = "Z" if (c.value % 2 == 1) else "S"
        a = c.attrs
        painted[cid] = Cord(
            c.cid,
            c.role,
            c.value,
            c.parent,
            c.depth,
            Attrs(a.spin, a.ply, bit, a.attachment, a.material, a.color, a.barber_pole),
            c.khipu,
        )
    painted_spec = Specimen(spec.name + "/painted", painted, spec.rels)
    # reverse paint relative to values: assign the parity bits in reversed cid order
    ordered = sorted(painted)
    bits = [painted[c].attrs.knot_chirality for c in ordered]
    shift = max(1, len(bits) // 2)
    rotated_bits = bits[shift:] + bits[:shift]

    def with_bits(bit_list: list[str]) -> Specimen:
        out = {}
        for cid, bit in zip(ordered, bit_list):
            c = painted[cid]
            a = c.attrs
            out[cid] = Cord(
                c.cid, c.role, c.value, c.parent, c.depth,
                Attrs(a.spin, a.ply, bit, a.attachment, a.material, a.color, a.barber_pole),
                c.khipu,
            )
        return Specimen(spec.name + "/parity-moved", out, spec.rels)

    scrambled = with_bits(rotated_bits)
    def parity_hits(sp: Specimen) -> int:
        hit = 0
        for c in sp.cords.values():
            want = "Z" if c.value % 2 == 1 else "S"
            if c.attrs.knot_chirality == want:
                hit += 1
        return hit

    n = len(spec.cords)
    return {
        "sums_broken_before": len(values_before),
        "sums_broken_after_chirality_permutation": len(reconcile(permuted)),
        "painted_parity_hits": parity_hits(painted_spec),
        "scrambled_parity_hits": parity_hits(scrambled),
        "n_cords": n,
    }


def color_erasure_probe() -> dict:
    """Dropping color makes the attested color-sum a subset-sum search.

    n=12 is small enough to enumerate. False 6-subsets with the same sum are
    the bayt#43 false-merge analogue: coarsening collisions, not preservation.
    """
    # two colors, non-contiguous so a contiguous-span parser also fails
    values = [4, 5, 8, 7, 12, 9, 4, 5, 6, 8, 10, 6]
    colors = ["R", "Y", "R", "Y", "R", "Y", "R", "Y", "R", "Y", "R", "Y"]
    red = [v for v, col in zip(values, colors) if col == "R"]
    yel = [v for v, col in zip(values, colors) if col == "Y"]
    assert sum(red) == 44 and sum(yel) == 40
    size6_44 = subset_sums(values, 44, 6)
    any_44 = subset_sums(values, 44, None)
    # tree cost: one pass over the 6 red cords
    tree_ops = 6 + 1
    return {
        "red_values": red,
        "red_sum": 44,
        "yellow_sum": 40,
        "size6_subsets_summing_to_44": size6_44,
        "any_subsets_summing_to_44": any_44,
        "subset_search_ops_2n": 1 << len(values),
        "tree_color_ops": tree_ops,
        "contiguous_would_see_red": False,
    }


def flatten_report(spec: Specimen, data_ids: list[str]) -> dict:
    n = len(data_ids)
    modes = {}
    tb = tree_bytes(spec)
    for mode in ("values", "brackets", "full"):
        toks = flat_tokens(spec, mode)
        raw = " ".join(toks).encode("utf-8")
        modes[mode] = {
            "n_tokens": len(toks),
            "utf8_bytes": len(raw),
            "attention_proxy": len(toks) * len(toks),
        }
    tree_ops = verify_ops_tree(spec)
    return {
        "n_data": n,
        "n_cords": len(spec.cords),
        "n_rels": len(spec.rels),
        "tree_bytes": len(tb),
        "tree_verify_ops": tree_ops,
        "subarray_candidates": subarray_search_ops(n),
        "ops_ratio_subarray_over_tree": subarray_search_ops(n) / tree_ops,
        "modes": modes,
        "token_inflation_full_over_nodes": modes["full"]["n_tokens"] / len(spec.cords),
        "attention_ratio_full_over_tree_edges": modes["full"]["attention_proxy"] / max(tree_ops, 1),
    }


def codec_selftest() -> dict:
    failures = []
    for n in list(range(0, 300)) + [999, 1000, 1001, 1010, 1100, 2024, 999999]:
        enc = encode_knots(n)
        dec = decode_knots(enc)
        if dec != n:
            failures.append(n)
        # internal zero survives
    assert encode_knots(101)[1] == ("empty", 0)
    assert decode_knots((("E", 1), ("empty", 0), ("S", 1))) == 101
    # illegal knots
    illegal = 0
    for sample in (
        (("E", 1), ("E", 1)),  # figure-eight off the units place
        (("L", 1),),  # long knot of 1 is not used; units 1 is E
        (("S", 10),),
        (("L", 2), ("L", 3)),
    ):
        try:
            decode_knots(sample)
        except KnotCodecError:
            illegal += 1
    assert illegal == 4
    assert not failures
    return {"roundtrip_max": 999999, "n_checked": 300 + 7, "illegal_rejected": illegal}


def run() -> dict:
    codec = codec_selftest()
    spec, data_ids = build_banded_account()
    assert reconcile(spec) == []
    # single knot error: add one single-knot in the tens place of A000, value 4 -> 14
    # 4 is units long-knot of 4. Adding 10 changes the tens place from empty to one S.
    erred = apply_delta(spec, "A000", 10)
    loc = localize_one(erred, data_ids)
    # every sibling in band 0 shares the span relation, so the hit list is the whole band
    # plus nothing else. Grand sum's summands are the band-sum cords, not the leaves,
    # so the grand relation's delta is 0 (band-sum cord S00 was not edited).
    # The top cord on band 0 and the span on band 0 both include every leaf of the band.
    assert loc["status"] == "ambiguous"
    assert sorted(c for c, _ in loc["hits"]) == [f"A00{j}" for j in range(6)]
    assert all(delta == 10 for _, delta in loc["hits"])

    # canceling pair inside the band: undetected
    cancel = apply_delta(apply_delta(spec, "A000", 10), "A001", -10)
    # A001 value is 11-10=1, still encodable
    assert reconcile(cancel) == []
    assert localize_one(cancel, data_ids)["status"] == "consistent"

    # double-sum must not be judged by multiplier 1
    dbl = next(r for r in spec.rels if r.kind == "double_top")
    assert dbl.multiplier == 2
    naive = SumRel(dbl.rid, dbl.kind, dbl.total_cid, dbl.summand_ids, 1, "naive")
    ok_naive, delta_naive = check_rel(spec.values(), naive)
    assert not ok_naive and delta_naive == spec.values()[dbl.total_cid] // 2

    dist = min_distance_bound(spec, data_ids)
    assert dist["max_sibling_cell"] == 6
    assert dist["unique_localization"] is False
    assert dist["detects_every_single"] is True
    dmin_band = exact_dmin_band(6, with_copy=False, with_top=False)
    dmin_top = exact_dmin_band(6, with_copy=False, with_top=True)
    dmin_copy = exact_dmin_band(6, with_copy=True, with_top=False)
    dmin_both = exact_dmin_band(6, with_copy=True, with_top=True)
    # A second laminar total (top cord duplicating the span) does not raise d_min.
    # An aligned per-cord copy does: d_min goes 2 -> 3. Both together reach 4.
    assert dmin_band["d_min"] == 2
    assert dmin_top["d_min"] == 2
    assert dmin_copy["d_min"] == 3
    assert dmin_both["d_min"] == 4

    # cross-khipu identity checks separate siblings
    pair_rels = list(spec.rels)
    pair_cords = dict(spec.cords)
    for cid in data_ids:
        c = spec.cords[cid]
        mid = "B" + cid
        pair_cords[mid] = Cord(mid, c.role, c.value, None, c.depth, c.attrs, "B")
        pair_rels.append(SumRel(f"match{cid}", "cross", mid, (cid,), 1, "same-level copy"))
    paired = Specimen("paired", pair_cords, pair_rels)
    perr = apply_delta(paired, "A000", 10)
    # the copy B A000 still holds the old value, and match relation total is the copy
    ploc = localize_one(perr, data_ids)
    assert ploc["status"] == "localized"
    assert ploc["hits"] == [("A000", 10)]
    pdist = min_distance_bound(paired, data_ids)
    assert pdist["unique_localization"] is True
    # canceling pair is invisible to laminar sums and visible to the aligned copy
    pair_cancel = apply_delta(apply_delta(paired, "A000", 10), "A001", -10)
    assert reconcile(pair_cancel) != []

    rows = incidence(spec, data_ids)
    # mod-2 incidence rank: 16 disjoint bands, grand does not touch leaves, tops duplicate bands
    # double-sum multiplier 2 ≡ 0 (mod 2), so that row is zero and adds no rank
    rank = gf2_rank(rows)
    assert rank == 16

    q = 10  # one decimal digit alphabet, for the bound comparison
    # localizing a single digit inside 96 cords of up to 2 digits is a bigger code;
    # report the cord-level bound with q = 10**3 (values here fit in 3 digits)
    ham_q10 = hamming_redundancy(len(data_ids), 10)
    ham_q1000 = hamming_redundancy(len(data_ids), 1000)
    n_checks = len(spec.rels)
    n_data = len(data_ids)
    # independent integer constraints: 16 bands. Grand is dependent on band sums
    # only through the sum-pendant cords, which are not in data_ids, so grand is
    # not a constraint on the leaves. Tops duplicate the 2 band constraints.
    # Double-sum duplicates band 2. Rank over Q of leaf columns is 16.
    rate_with_stored_checks = n_data / (n_data + n_checks)
    rate_independent = n_data / (n_data + rank)

    sub = build_subsidiary()
    assert reconcile(sub) == []
    sub_err = apply_delta(sub, "H1a", 1)
    # H1a and H1b belong to the same subsidiary relation and to no other,
    # so the syndrome names the relation and the magnitude, not the sibling.
    sub_loc = localize_one(sub_err, ["H2", "H1a", "H1b"])

    pur, _ = build_puruchuco_shape()
    pur_bad = reconcile(pur)
    # B's internal span still holds (BM was built from the drifted leaves).
    # crossA exact, crossB exact, III exact. Nothing fails.
    assert pur_bad == []
    # closure residual of level II against the OTHER copy: UII (from A) vs BM (from B) is -1
    a_total = pur.values()["AM"]
    b_total = pur.values()["BM"]
    residual_across_copies = a_total - b_total

    zero_info = separator_vs_positional_zero()
    assert zero_info["n_cuts"] == 2

    null = chirality_null(spec)
    assert null["sums_broken_before"] == 0
    assert null["sums_broken_after_chirality_permutation"] == 0
    assert null["painted_parity_hits"] == null["n_cords"]
    assert null["scrambled_parity_hits"] < null["n_cords"]

    colors = color_erasure_probe()
    assert colors["size6_subsets_summing_to_44"] > 1

    flat = flatten_report(spec, data_ids)

    # corrected subsidiary localization expectation
    assert sub_loc["status"] == "ambiguous"
    assert sorted(c for c, _ in sub_loc["hits"]) == ["H1a", "H1b"]

    receipt = {
        "codec": codec,
        "banded": {
            "n_data": n_data,
            "n_rels": n_checks,
            "gf2_rank": rank,
            "d_min_one_band_laminar": dmin_band["d_min"],
            "d_min_duplicate_top_same_support": dmin_top["d_min"],
            "d_min_one_band_plus_aligned_copy": dmin_copy["d_min"],
            "d_min_copy_plus_duplicate_top": dmin_both["d_min"],
            "d_min_laminar_example": dmin_band["example_support"],
            "d_min_copy_example": dmin_copy["example_support"],
            "max_sibling_cell": dist["max_sibling_cell"],
            "detects_every_single_data_error": dist["detects_every_single"],
            "unique_leaf_localization_from_laminar_sums": dist["unique_localization"],
            "unique_leaf_localization_with_aligned_copy": pdist["unique_localization"],
            "single_error_hit_count": len(loc["hits"]),
            "single_error_delta": loc["hits"][0][1],
            "canceling_pair_detected": False,
            "double_sum_naive_delta": delta_naive,
            "rate_data_over_data_plus_stored_rels": rate_with_stored_checks,
            "rate_data_over_data_plus_gf2_rank": rate_independent,
            "hamming_r_q10": ham_q10,
            "hamming_r_q1000": ham_q1000,
            "stored_rel_count": n_checks,
            "independent_leaf_checks_gf2": rank,
        },
        "subsidiary_tree": {
            "depths": sorted({c.depth for c in sub.cords.values()}),
            "leaf_error_status": sub_loc["status"],
            "leaf_error_candidates": [c for c, _ in sub_loc["hits"]],
        },
        "puruchuco_shape": {
            "internal_rels_exact": pur_bad == [],
            "copy_A_total": a_total,
            "copy_B_total": b_total,
            "cross_copy_residual": residual_across_copies,
        },
        "zero": {
            "encode_101": [list(p) for p in zero_info["encode_101"]],
            "n_cuts_when_delimiter_unmarked": zero_info["n_cuts"],
        },
        "chirality_null": null,
        "color_erasure": colors,
        "flatten": flat,
    }
    return receipt


def replay_balanced_b4() -> dict:
    """Independent replay of a balanced 4-ary sum tree.

    64 leaves, checks at fan-in 4: 16 + 4 + 1 = 21 stored sums.
    This shape is a modern complete tree. It is not an attested khipu
    (Ascher bands are not a balanced 4-ary Merkle tree; top cords are the
    minority sum locus). The arithmetic is still exact, and it is the
    right object for checking the localization claim.
    """
    import random

    rng = random.Random(42)
    leaves = [rng.randint(1, 500) for _ in range(64)]
    lvl1 = [sum(leaves[4 * i : 4 * i + 4]) for i in range(16)]
    lvl2 = [sum(lvl1[4 * i : 4 * i + 4]) for i in range(4)]
    root = sum(lvl2)
    corrupted = list(leaves)
    corrupted[37] += 19
    checks = 0
    cur_lvl2 = [sum(corrupted[16 * i : 16 * i + 16]) for i in range(4)]
    bad_g2 = [i for i in range(4) if cur_lvl2[i] != lvl2[i]]
    checks += 4
    assert len(bad_g2) == 1
    g2 = bad_g2[0]
    cur_lvl1 = [
        sum(corrupted[16 * g2 + 4 * j : 16 * g2 + 4 * j + 4]) for j in range(4)
    ]
    bad_g1 = [j for j in range(4) if cur_lvl1[j] != lvl1[4 * g2 + j]]
    checks += 4
    assert len(bad_g1) == 1
    g1 = bad_g1[0]
    delta = cur_lvl1[g1] - lvl1[4 * g2 + g1]
    start = 16 * g2 + 4 * g1
    bundle = list(range(start, start + 4))
    syndromes = set()
    for i in bundle:
        trial = list(leaves)
        trial[i] += 19
        s2 = tuple(sum(trial[16 * a : 16 * a + 16]) - lvl2[a] for a in range(4))
        s1 = tuple(
            sum(trial[16 * g2 + 4 * j : 16 * g2 + 4 * j + 4]) - lvl1[4 * g2 + j]
            for j in range(4)
        )
        syndromes.add((s2, s1))
    grand_delta = sum(corrupted) - root
    assert delta == 19 and grand_delta == 19
    assert bundle == [36, 37, 38, 39]
    assert checks == 8
    assert len(syndromes) == 1  # sum-cords do not name the leaf inside the bundle
    return {
        "n_leaves": 64,
        "n_checks": 21,
        "overhead": 21 / 64,
        "delta": delta,
        "grand_delta": grand_delta,
        "bundle": bundle,
        "checks_to_bundle": checks,
        "b_log_b_N": 4 * 3,
        "syndromes_inside_bundle": len(syndromes),
        "leaf_named_by_sums": False,
    }


def yupana_mask_vs_integer() -> dict:
    """What the sum relation sees if a cord is fed a {1,2,3,5} 0/1 mask.

    Weights (1, 2, 3, 5), one bit each, are the modern 0/1 extraction.
    They are not a knot alphabet. Sixteen masks, twelve integers.
    Values 3, 5, 6, 8 each have two masks. A sum of decoded integers
    is unchanged by swapping masks. A sum of the raw four bits is not.
    Locke encoding of each of those integers is a single knot string.
    """
    weights = (1, 2, 3, 5)
    by_value: dict[int, list[tuple[int, int, int, int]]] = {}
    for mask in range(16):
        bits = tuple((mask >> i) & 1 for i in range(4))
        value = sum(b * w for b, w in zip(bits, weights))
        by_value.setdefault(value, []).append(bits)  # type: ignore[arg-type]
    aliases = {v: ms for v, ms in by_value.items() if len(ms) > 1}
    assert set(aliases) == {3, 5, 6, 8}
    assert sum(len(ms) for ms in by_value.values()) == 16
    assert len(by_value) == 12

    # One data cord and one sum cord. Value channel vs bit-sum channel.
    integer_silent = []
    bitsum_moves = []
    knot_strings = {}
    for value, masks in sorted(aliases.items()):
        a, b = masks
        integer_silent.append(sum(a[i] * weights[i] for i in range(4)) == sum(b[i] * weights[i] for i in range(4)) == value)
        bitsum_moves.append(sum(a) != sum(b))
        knot_strings[value] = encode_knots(value)
        # both masks decode through the integer to the same canonical knots
        assert encode_knots(sum(b[i] * weights[i] for i in range(4))) == knot_strings[value]
    assert all(integer_silent)
    assert bitsum_moves == [True, True, True, True]
    # canonical knots: units long-knot of the digit, no second spelling
    assert knot_strings == {
        3: (("L", 3),),
        5: (("L", 5),),
        6: (("L", 6),),
        8: (("L", 8),),
    }
    # integer checksum on a two-cord account stays exact across the swap
    base = 3
    other = 4  # unique mask, value 4 = 1+3
    rel = SumRel("span", "span", "S", ("A", "B"), 1)
    values_a = {"A": base, "B": other, "S": base + other}
    values_b = {"A": base, "B": other, "S": base + other}  # mask swap keeps 3
    assert check_rel(values_a, rel)[0] and check_rel(values_b, rel)[0]
    # leaving the alias (mask of 3 -> mask of 5) moves the integer checksum
    values_off = {"A": 5, "B": other, "S": base + other}
    ok_off, delta_off = check_rel(values_off, rel)
    assert not ok_off and delta_off == -2
    return {
        "n_masks": 16,
        "n_values": 12,
        "alias_values": sorted(aliases),
        "alias_masks": {v: [list(m) for m in ms] for v, ms in sorted(aliases.items())},
        "bit_sums_differ_on_every_alias": True,
        "integer_checksum_sees_alias_swap": False,
        "integer_checksum_delta_on_3_to_5": delta_off,
        "lock_knots": {v: [list(p) for p in ks] for v, ks in knot_strings.items()},
    }


def main() -> None:
    receipt = run()
    b4 = replay_balanced_b4()
    mask = yupana_mask_vs_integer()
    b = receipt["banded"]
    f = receipt["flatten"]
    c = receipt["color_erasure"]
    z = receipt["zero"]
    n = receipt["chirality_null"]
    p = receipt["puruchuco_shape"]
    lines = [
        f"codec_roundtrip_ok={receipt['codec']['n_checked']}",
        f"codec_illegal_rejected={receipt['codec']['illegal_rejected']}",
        f"data_cords={b['n_data']}",
        f"stored_relations={b['n_rels']}",
        f"gf2_rank={b['gf2_rank']}",
        f"d_min_laminar_band={b['d_min_one_band_laminar']}",
        f"d_min_duplicate_top={b['d_min_duplicate_top_same_support']}",
        f"d_min_band_plus_copy={b['d_min_one_band_plus_aligned_copy']}",
        f"d_min_copy_plus_top={b['d_min_copy_plus_duplicate_top']}",
        f"sibling_cell={b['max_sibling_cell']}",
        f"detects_single={b['detects_every_single_data_error']}",
        f"localizes_leaf={b['unique_leaf_localization_from_laminar_sums']}",
        f"localizes_leaf_with_copy={b['unique_leaf_localization_with_aligned_copy']}",
        f"single_error_ambiguous_hits={b['single_error_hit_count']}",
        f"single_error_delta={b['single_error_delta']}",
        f"canceling_pair_detected={b['canceling_pair_detected']}",
        f"double_sum_naive_delta={b['double_sum_naive_delta']}",
        f"rate_stored={b['rate_data_over_data_plus_stored_rels']:.6f}",
        f"rate_independent={b['rate_data_over_data_plus_gf2_rank']:.6f}",
        f"hamming_r_q10={b['hamming_r_q10']}",
        f"hamming_r_q1000={b['hamming_r_q1000']}",
        f"subsidiary_status={receipt['subsidiary_tree']['leaf_error_status']}",
        f"subsidiary_candidates={','.join(receipt['subsidiary_tree']['leaf_error_candidates'])}",
        f"puruchuco_internal_exact={p['internal_rels_exact']}",
        f"puruchuco_cross_copy_residual={p['cross_copy_residual']}",
        f"encode_101={z['encode_101']}",
        f"unmarked_delimiter_cuts={z['n_cuts_when_delimiter_unmarked']}",
        f"chirality_perm_breaks_sums={n['sums_broken_after_chirality_permutation']}",
        f"painted_parity_hits={n['painted_parity_hits']}/{n['n_cords']}",
        f"scrambled_parity_hits={n['scrambled_parity_hits']}/{n['n_cords']}",
        f"color_size6_collisions={c['size6_subsets_summing_to_44']}",
        f"color_any_subsets={c['any_subsets_summing_to_44']}",
        f"color_subset_ops={c['subset_search_ops_2n']}",
        f"color_tree_ops={c['tree_color_ops']}",
        f"tree_bytes={f['tree_bytes']}",
        f"tree_verify_ops={f['tree_verify_ops']}",
        f"subarray_candidates={f['subarray_candidates']}",
        f"ops_ratio_subarray_over_tree={f['ops_ratio_subarray_over_tree']:.4f}",
        f"tokens_values={f['modes']['values']['n_tokens']}",
        f"tokens_brackets={f['modes']['brackets']['n_tokens']}",
        f"tokens_full={f['modes']['full']['n_tokens']}",
        f"utf8_values={f['modes']['values']['utf8_bytes']}",
        f"utf8_brackets={f['modes']['brackets']['utf8_bytes']}",
        f"utf8_full={f['modes']['full']['utf8_bytes']}",
        f"attention_full={f['modes']['full']['attention_proxy']}",
        f"attention_ratio_full_over_tree_ops={f['attention_ratio_full_over_tree_edges']:.4f}",
        f"token_inflation_full_over_nodes={f['token_inflation_full_over_nodes']:.4f}",
        f"b4_overhead={b4['overhead']:.6f}",
        f"b4_delta={b4['delta']}",
        f"b4_grand_delta={b4['grand_delta']}",
        f"b4_bundle={b4['bundle']}",
        f"b4_checks_to_bundle={b4['checks_to_bundle']}",
        f"b4_b_log={b4['b_log_b_N']}",
        f"b4_syndromes_inside_bundle={b4['syndromes_inside_bundle']}",
        f"b4_leaf_named_by_sums={b4['leaf_named_by_sums']}",
        f"mask_aliases={mask['alias_values']}",
        f"mask_integer_checksum_sees_swap={mask['integer_checksum_sees_alias_swap']}",
        f"mask_3_to_5_delta={mask['integer_checksum_delta_on_3_to_5']}",
        f"mask_lock_knots={mask['lock_knots']}",
    ]
    print("\n".join(lines))


if __name__ == "__main__":
    main()
