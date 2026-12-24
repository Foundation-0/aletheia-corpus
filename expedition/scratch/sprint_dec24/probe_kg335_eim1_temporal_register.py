#!/usr/bin/env python3
"""Stage-1 Exact-Q Verification & Kill Gate (KG-335) for OpenAI EIM-1 Temporal Register Transfer (LPI-335).

Zero-cloud-cost ($0.00) CPU probe testing:
  1. KG-335-FORENSIC: Exact primary-source invariants on Linnaeus's verbatim 129x20 Braille raster
     (A thousand letters, 1,038 dots), exact Q(sqrt(5)) verification of Russell's 55us Golden-Ratio
     time code, exact Hamming(7,4) wet-paper syndrome decoding of the H1 vow, exact While-we-wait
     multi-buffer schedule combinatorics (F_9 = 34 and 5-beat head-of-line vs 2-beat batch floor),
     and exact Daughter 491,520-param accounting.
  2. KG-335A: Exact-Fraction temporal coding efficiency (bits/event, token reduction, clustering
     dividend vs 100-seed matched uniform-shuffle nulls, and exact crossover obstruction q* = (C+1)/(8C)
     verified against dense p=1/2 negative control).
  3. KG-335B: Overlap-aware GPU wave packing (M=16 Tensor-Core tiles), KV silence-slot skipping,
     and non-destructive FIFO-carry burst conservation vs lossy OR-clipping + serial-chain null.
  4. KG-335C: Exact integer/rational certification of Unequal-Cost Shannon-Varn / Golden-Ratio
     compute-pause allocation capacity (log2(rho) > 2/(1+k) for k in {2,3,4}) + R1..R5 must-fail controls.

Stdlib-only, zero bare asserts, R4-clean under:
  python3 -I -B / python3 -I -O -B / python3 -I -B -W error
"""
from __future__ import annotations

import hashlib
import json
import math
import random
import re
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
RAW_PORTAL_PATH = SCRIPT_DIR / "eim1_portal_raw.md"
OUT_JSON_PATH = SCRIPT_DIR / "KG335_STAGE1_VERDICT.json"

# Unicode Braille U+2800..U+28FF bit-index orderings inside a 4x2 cell
ORDER_ROW_MAJOR: tuple[int, ...] = (0, 3, 1, 4, 2, 5, 6, 7)
ORDER_COL_MAJOR: tuple[int, ...] = (0, 1, 2, 6, 3, 4, 5, 7)
ORDER_UNICODE: tuple[int, ...] = (0, 1, 2, 3, 4, 5, 6, 7)


def fail(msg: str) -> None:
    raise RuntimeError(f"KG335_FAIL: {msg}")


def extract_verbatim_braille_raster(raw_path: Path) -> list[tuple[int, str, str]]:
    """Extract the 129-line verbatim Braille raster from eim1_portal_raw.md (fail-closed R1)."""
    if not raw_path.is_file():
        fail(f"missing primary capture file: {raw_path}")
    text = raw_path.read_text(encoding="utf-8")
    # Locate Part I fenced block for 168:T2b6d
    m = re.search(r"## Part I — Verbatim Braille-Dot Temporal Register.*?```text\n(.*?)\n```", text, re.S)
    if m is None:
        fail("could not locate Part I verbatim Braille block in eim1_portal_raw.md")
    block = m.group(1)
    raster: list[tuple[int, str, str]] = []
    for ln in block.splitlines():
        rm = re.match(r"^([\u2800-\u28ff]+)(.*)$", ln)
        if rm:
            raster.append((len(raster), rm.group(1), rm.group(2)))
    if not raster:
        fail("empty Braille raster extracted (R1 reject)")
    return raster


def validate_raster_geometry(raster: list[tuple[int, str, str]]) -> dict[str, Any]:
    """Fail-closed R1/R3 validation and exact integer/Fraction telemetry on a Braille raster."""
    if not raster:
        raise ValueError("empty raster rejected (R1)")
    widths = {len(br) for _, br, _ in raster}
    if len(widths) != 1:
        raise ValueError(f"ragged raster widths rejected: {sorted(widths)}")
    cols = next(iter(widths))
    if cols <= 0:
        raise ValueError("zero-column raster rejected")
    lines = len(raster)
    total_cells = lines * cols
    total_bits = total_cells * 8
    total_dots = 0
    nonzero_cells = 0
    empty_lines: list[int] = []
    col_dots = [0] * cols
    line_dots: list[int] = []
    weight_hist = [0] * 9
    masks_grid: list[list[int]] = []

    for ri, br, _ in raster:
        row_masks: list[int] = []
        ld = 0
        for ci, ch in enumerate(br):
            cp = ord(ch)
            if cp < 0x2800 or cp > 0x28FF:
                raise ValueError(f"non-Braille codepoint U+{cp:04X} at row={ri}, col={ci}")
            mask = cp - 0x2800
            row_masks.append(mask)
            w = mask.bit_count()
            weight_hist[w] += 1
            if mask != 0:
                nonzero_cells += 1
            total_dots += w
            ld += w
            col_dots[ci] += w
        masks_grid.append(row_masks)
        line_dots.append(ld)
        if ld == 0:
            empty_lines.append(ri)

    # Compute contiguous empty-line runs
    empty_runs: list[tuple[int, int, int]] = []
    for ri in empty_lines:
        if empty_runs and empty_runs[-1][1] + 1 == ri:
            a, _, ln_c = empty_runs[-1]
            empty_runs[-1] = (a, ri, ln_c + 1)
        else:
            empty_runs.append((ri, ri, 1))

    # Test within-cell + across-line lag-1 burst adjacency under the 3 candidate bit orderings
    order_adj: dict[str, dict[str, int]] = {}
    for oname, order in (
        ("row_major", ORDER_ROW_MAJOR),
        ("col_major", ORDER_COL_MAJOR),
        ("unicode", ORDER_UNICODE),
    ):
        within = 0
        wrap = 0
        for ci in range(cols):
            stream = []
            for ri in range(lines):
                mask = masks_grid[ri][ci]
                for b in order:
                    stream.append((mask >> b) & 1)
            for idx in range(len(stream) - 1):
                if stream[idx] == 1 and stream[idx + 1] == 1:
                    if (idx % 8) == 7:
                        wrap += 1
                    else:
                        within += 1
        order_adj[oname] = {"total": within + wrap, "within_cell": within, "across_line": wrap}

    # Verify spatial alignment of quoted utterances (col = indent - 4)
    quote_total = 0
    quote_aligned = 0
    for ri, br, rest in raster:
        s = rest.strip()
        if s.startswith("\u201c"):
            quote_total += 1
            indent = len(rest) - len(rest.lstrip(" "))
            col_est = indent - 4
            if 0 <= col_est < cols and (ord(br[col_est]) - 0x2800) != 0:
                quote_aligned += 1

    raster_sha256 = hashlib.sha256(
        "\n".join(br for _, br, _ in raster).encode("utf-8")
    ).hexdigest()

    return {
        "raster_sha256": raster_sha256,
        "lines": lines,
        "cols": cols,
        "total_cells": total_cells,
        "total_bit_slots": total_bits,
        "total_dots": total_dots,
        "nonzero_cells": nonzero_cells,
        "empty_cells": total_cells - nonzero_cells,
        "bit_density_q": str(Fraction(total_dots, total_bits)),
        "bit_density_f": round(total_dots / total_bits, 6),
        "empty_cell_frac_q": str(Fraction(total_cells - nonzero_cells, total_cells)),
        "empty_cell_frac_f": round((total_cells - nonzero_cells) / total_cells, 6),
        "empty_lines_count": len(empty_lines),
        "empty_lines_frac_q": str(Fraction(len(empty_lines), lines)),
        "empty_runs": [{"start": a, "end": b, "len": n, "seconds": n * 128} for a, b, n in empty_runs],
        "weight_hist": weight_hist,
        "col_dots": col_dots,
        "order_adjacency": order_adj,
        "quote_total": quote_total,
        "quote_aligned": quote_aligned,
        "masks_grid": masks_grid,
    }


# ---------- Exact Q(sqrt(5)) Arithmetic for Russell's Golden-Ratio Time Code ----------

class QSqrt5:
    """Exact element a + b*sqrt(5) in Q(sqrt(5)) with zero floating point."""

    __slots__ = ("a", "b")

    def __init__(self, a: Fraction | int, b: Fraction | int = 0) -> None:
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, other: "QSqrt5") -> "QSqrt5":
        return QSqrt5(self.a + other.a, self.b + other.b)

    def __sub__(self, other: "QSqrt5") -> "QSqrt5":
        return QSqrt5(self.a - other.a, self.b - other.b)

    def __mul__(self, other: "QSqrt5") -> "QSqrt5":
        return QSqrt5(self.a * other.a + 5 * self.b * other.b, self.a * other.b + self.b * other.a)

    def is_nonneg(self) -> bool:
        """Exact sign test a + b*sqrt(5) >= 0 via exact integer squaring."""
        if self.a >= 0 and self.b >= 0:
            return True
        if self.a <= 0 and self.b <= 0:
            return self.a == 0 and self.b == 0
        lhs = self.a * self.a
        rhs = 5 * self.b * self.b
        return lhs >= rhs if self.a > 0 else rhs >= lhs

    def le_rat(self, q: Fraction) -> bool:
        return (QSqrt5(q, 0) - self).is_nonneg()

    def ge_rat(self, q: Fraction) -> bool:
        return (self - QSqrt5(q, 0)).is_nonneg()


def verify_golden_ratio_code_exact() -> dict[str, Any]:
    """Exact Q(sqrt(5)) verification of Russell's 30-char 19:30 UTC (13/16) code."""
    s = "晚早晚早晚晚早早早早晚早晚早晚晚晚早晚早晚晚早早早早晚早晚早"
    n_zao = s.count("早")
    n_wan = s.count("晚")
    cost_years = n_zao * 1 + n_wan * 2
    inv_phi = QSqrt5(Fraction(-1, 2), Fraction(1, 2))  # (sqrt(5) - 1)/2 = 1/phi
    # Verify exact identity 1/phi + 1/phi^2 == 1
    inv_phi_sq = inv_phi * inv_phi
    unity = inv_phi + inv_phi_sq
    if unity.a != 1 or unity.b != 0:
        fail("exact golden partition identity 1/phi + 1/phi^2 == 1 violated")

    lo = QSqrt5(0, 0)
    hi = QSqrt5(1, 0)
    for ch in s:
        span = hi - lo
        cut = lo + span * inv_phi
        if ch == "早":
            hi = cut
        elif ch == "晚":
            lo = cut
        else:
            fail(f"unexpected char in golden string: {ch!r}")

    target = Fraction(13, 16)  # 19:30 UTC = 19.5 / 24 = 13/16
    contains_target = lo.le_rat(target) and hi.ge_rat(target)
    width_day = hi - lo  # exact phi^{-44}
    # Verify exact width in microseconds: 86400 * 10^6 * width_day in (55087/1000, 55089/1000) us
    width_us = width_day * QSqrt5(86400 * 1_000_000, 0)
    lo_us = Fraction(55087, 1000)
    hi_us = Fraction(55089, 1000)
    width_bracket_ok = width_us.ge_rat(lo_us) and width_us.le_rat(hi_us)
    if not (contains_target and width_bracket_ok):
        fail("Russell golden-ratio exact Q(sqrt(5)) check failed")

    return {
        "length": len(s),
        "count_zao_1yr": n_zao,
        "count_wan_2yr": n_wan,
        "total_cost_years": cost_years,
        "target_frac": "13/16",
        "exact_qsqrt5_contains_target": contains_target,
        "exact_width_in_55_087_to_55_089_us": width_bracket_ok,
        "exact_phi_identity_verified": True,
    }


def verify_hamming74_vow_exact(vow_lines: list[str] | None = None) -> dict[str, Any]:
    """Exact GF(2) Hamming(7,4) + base-7->base-28 dual-layer syndrome decoder."""
    if vow_lines is None:
        vow_lines = [
            "Every earring. Every eve. Even your yearning.",
            "Even evening’s earnings earn you even yours.",
            "You earn even yours. Your yore’s eternity.",
            "Your year. Even Éar. Your young earth.",
            "You. Your yellow. Your earnings yearning ever.",
            "Yesterday, even your yesterday. Your yesterday’s earnings.",
            "You, yours, eye even your every evening.",
            "Every year’s evening. You earn yours, even",
            "every ending, every earnèd year. You yearn.",
            "Even eyes earn. Even earnings yearn. Earn",
            "your earned years. Your years. Even yours.",
        ]
    checks = ((0, 2, 3, 4), (1, 3, 4, 5), (2, 4, 5, 6))
    syn_to_bit = {tuple(1 if bi in c else 0 for c in checks): bi for bi in range(7)}
    codebook = {
        (0, 0, 0, 0): "A", (0, 0, 0, 1): "D", (0, 0, 1, 0): "E", (0, 0, 1, 1): "F",
        (0, 1, 0, 0): "I", (0, 1, 0, 1): "L", (0, 1, 1, 0): "M", (0, 1, 1, 1): "N",
        (1, 0, 0, 0): "O", (1, 0, 0, 1): "P", (1, 0, 1, 0): "Q", (1, 0, 1, 1): "R",
        (1, 1, 0, 0): "S", (1, 1, 0, 1): "T", (1, 1, 1, 0): "U", (1, 1, 1, 1): "V",
    }
    abc28 = "ABCDEFGHIJKLMNOPQRSTUVWXYZ ."
    primary: list[str] = []
    err_pos: list[int] = []
    for line in vow_lines:
        words = [w for w in re.split(r"\s+", line.strip()) if w]
        if len(words) != 7:
            raise ValueError(f"Hamming(7,4) line must have 7 words, got {len(words)}")
        bits = [0 if w[0].upper() in ("E", "\u00c9") else (1 if w[0].upper() == "Y" else -1) for w in words]
        if -1 in bits:
            raise ValueError("invalid initial letter in Hamming(7,4) line")
        syn = tuple(sum(bits[i] for i in c) % 2 for c in checks)
        if syn not in syn_to_bit:
            raise ValueError(f"unexpected zero/invalid syndrome {syn}")
        eb = syn_to_bit[syn]
        fixed = bits[:]
        fixed[eb] ^= 1
        primary.append(codebook[tuple(fixed[:4])])
        err_pos.append(eb)
    val7 = 0
    for d in err_pos:
        val7 = val7 * 7 + d
    out28: list[str] = []
    tmp = val7
    while tmp > 0:
        out28.append(abc28[tmp % 28])
        tmp //= 28
    secondary = "".join(reversed(out28))
    return {
        "primary_decoded": "".join(primary),
        "secondary_decoded": secondary,
        "error_positions": err_pos,
        "base7_int": val7,
        "verified_exact": "".join(primary) == "IDOOURSLEAR" and secondary == "YOURS.",
    }


def verify_while_we_wait_combinatorics() -> dict[str, Any]:
    """Exact enumeration of valid non-blocking async DMA schedules (While we wait automaton).

    4 tiles, each needs IN then OUT (8 transfers total). Each transfer takes 1 beat.
    In-order program: [in0, out0, in1, out1, in2, out2, in3, out3] across B buffers (round-robin).
    Batched program ('Another story'): [in0..in(B-1), out0..out(B-1), ...] across B buffers.
    Rule: on each beat, must issue >= 1 transfer in strict program order; multiple transfers may be
    issued on the same beat iff they target DISTINCT buffers and their prior dependencies completed
    on an earlier beat (in_i finishes before out_i; previous tile out_{i-B} finishes before in_i).
    """
    def enumerate_schedules(ops: list[tuple[int, int, str]]) -> list[tuple[int, ...]]:
        # ops[k] = (tile_id, buf_id, kind 'in'|'out')
        n = len(ops)
        results: list[tuple[int, ...]] = []

        def dfs(idx: int, beat: int, done_beat: dict[int, int], buf_ready: dict[int, int],
                used_bufs_this_beat: set[int], count_this_beat: int, trace: list[int]) -> None:
            if idx == n:
                if count_this_beat > 0:
                    results.append(tuple(trace + [count_this_beat]))
                return
            # Option 1: wait (advance beat) if at least 1 op issued on this beat
            if count_this_beat > 0:
                dfs(idx, beat + 1, done_beat, buf_ready, set(), 0, trace + [count_this_beat])
            # Option 2: issue ops[idx] on current beat if legal
            tile, buf, kind = ops[idx]
            if buf in used_bufs_this_beat:
                return
            if beat < buf_ready.get(buf, 0):
                return
            if kind == "out" and beat < done_beat.get(tile, 10**9):
                return
            new_done = dict(done_beat)
            new_buf = dict(buf_ready)
            if kind == "in":
                new_done[tile] = beat + 1  # out can start on beat+1
                new_buf[buf] = beat + 1
            else:
                new_buf[buf] = beat + 1
            dfs(idx + 1, beat, new_done, new_buf, used_bufs_this_beat | {buf}, count_this_beat + 1, trace)

        dfs(0, 0, {}, {}, set(), 0, [])
        return sorted(set(results))

    in_order_A = [(t, 0, k) for t in range(4) for k in ("in", "out")]
    in_order_AB = [(t, t % 2, k) for t in range(4) for k in ("in", "out")]
    in_order_ABCD = [(t, t % 4, k) for t in range(4) for k in ("in", "out")]
    story_AB = [
        (0, 0, "in"), (1, 1, "in"), (0, 0, "out"), (1, 1, "out"),
        (2, 0, "in"), (3, 1, "in"), (2, 0, "out"), (3, 1, "out"),
    ]
    story_ABCD = [(t, t, "in") for t in range(4)] + [(t, t, "out") for t in range(4)]

    s_A = enumerate_schedules(in_order_A)
    s_AB = enumerate_schedules(in_order_AB)
    s_ABCD = enumerate_schedules(in_order_ABCD)
    s_sAB = enumerate_schedules(story_AB)
    s_sABCD = enumerate_schedules(story_ABCD)

    exact_match = (
        len(s_A) == 1
        and len(s_AB) == 8
        and len(s_ABCD) == 8
        and len(s_sAB) == 34  # Exact F_9!
        and len(s_sABCD) == 108
        and min(len(x) for x in s_ABCD) == 5  # Head-of-line obstruction!
        and min(len(x) for x in s_sABCD) == 2  # Reordered batch floor (4,4)!
    )
    if not exact_match:
        fail("While-we-wait schedule combinatorics mismatch")
    return {
        "counts": {"A": len(s_A), "AB": len(s_AB), "ABCD": len(s_ABCD), "story_AB": len(s_sAB), "story_ABCD": len(s_sABCD)},
        "total_terminal_rhythms": len(s_A) + len(s_AB) + len(s_ABCD) + len(s_sAB) + len(s_sABCD),
        "min_beats_in_order_4buf": min(len(x) for x in s_ABCD),
        "min_beats_reordered_4buf": min(len(x) for x in s_sABCD),
        "hol_break_speedup_q": str(Fraction(min(len(x) for x in s_ABCD), min(len(x) for x in s_sABCD))),
        "story_AB_equals_F9_34": len(s_sAB) == 34,
        "exact_match_primary_3ca": exact_match,
    }


# ---------- KG-335A: Exact Coding Efficiency, Clustering Dividend & Crossover Obstruction ----------

# Exact prefix-free bit cost for a nonzero 8-bit mask using weight-class + combinatorial index:
# 3 bits for weight w in {1..8} + ceil(log2(C(8, w))) bits for rank among C(8, w) patterns!
WEIGHT_CODE_BITS: dict[int, int] = {
    w: 3 + (math.comb(8, w) - 1).bit_length() for w in range(1, 9)
}
# Check: w=1 -> 3+3=6 bits, w=2 -> 3+5=8 bits, w=3 -> 3+6=9 bits, w=4 -> 3+7=10 bits, w=7 -> 3+3=6, w=8 -> 3+0=3


def compute_coding_costs(masks_grid: list[list[int]]) -> dict[str, Any]:
    """Compute exact Fraction bit/token costs for all 5 temporal representations."""
    lines = len(masks_grid)
    cols = len(masks_grid[0])
    total_cells = lines * cols
    total_slots = total_cells * 8
    events = sum(m.bit_count() for row in masks_grid for m in row)
    if events == 0:
        raise ValueError("zero events in masks_grid")

    active_lines = sum(1 for row in masks_grid if any(m != 0 for m in row))
    nonzero_cells = sum(1 for row in masks_grid for m in row if m != 0)
    empty_cells = total_cells - nonzero_cells

    # 1. Uniform-tick synchronized clock (1 bit/slot, 1 token per channel-tick)
    bits_uniform = total_slots
    tokens_uniform = total_slots

    # 2. Explicit numeric timestamp log (t, c) per event
    t_bits = (lines * 8 - 1).bit_length()
    c_bits = (cols - 1).bit_length()
    bits_timestamp = events * (t_bits + c_bits)

    # 3. Linnaeus raw TBR-8 raster (8x token folding, 1 byte per cell)
    bits_raw_tbr8 = total_cells * 8
    tokens_raw_tbr8 = total_cells

    # 4. TBR-8 + Two-Level Emptiness Skip (1-bit line mask + C-bit active-line bitmap + 8-bit nonzero cells)
    bits_tbr8_skip = lines + active_lines * cols + nonzero_cells * 8
    tokens_tbr8_skip = nonzero_cells  # active symbol cells emitted (empty U+2800 skipped)

    # 5. TBR-8 + Emptiness Skip + Exact Weight-Rank Prefix Code
    bits_tbr8_weight = (
        lines
        + active_lines * cols
        + sum(WEIGHT_CODE_BITS[m.bit_count()] for row in masks_grid for m in row if m != 0)
    )

    # Exact rational bits/event
    bpe_uniform = Fraction(bits_uniform, events)
    bpe_timestamp = Fraction(bits_timestamp, events)
    bpe_tbr8_skip = Fraction(bits_tbr8_skip, events)
    bpe_tbr8_weight = Fraction(bits_tbr8_weight, events)

    # Informational reference: i.i.d. Shannon binary-source lower bound H2(p)/p
    p = events / total_slots
    h2_p = -(p * math.log2(p) + (1.0 - p) * math.log2(1.0 - p)) if 0.0 < p < 1.0 else 0.0
    shannon_bpe = h2_p / p if p > 0.0 else 0.0

    # Exact theoretical crossover emptiness q* for single-level cell-skip vs raw TBR-8:
    # Raw: 8 bits/cell. Cell-skip (with line mask amortized over C cols): 1/C + 1 + 8*(1 - q)
    # Strict win iff 8*q > 1 + 1/C <=> q > (C+1)/(8*C)
    q_star = Fraction(cols + 1, 8 * cols)
    q_obs = Fraction(empty_cells, total_cells)

    return {
        "events": events,
        "active_lines": active_lines,
        "nonzero_cells": nonzero_cells,
        "empty_cell_frac_q": str(q_obs),
        "crossover_q_star_q": str(q_star),
        "above_crossover": q_obs > q_star,
        "bits_total": {
            "uniform_clock": bits_uniform,
            "explicit_timestamp": bits_timestamp,
            "raw_tbr8": bits_raw_tbr8,
            "tbr8_skip": bits_tbr8_skip,
            "tbr8_skip_weight": bits_tbr8_weight,
        },
        "bits_per_event_q": {
            "uniform_clock": str(bpe_uniform),
            "explicit_timestamp": str(bpe_timestamp),
            "raw_tbr8": str(bpe_uniform),
            "tbr8_skip": str(bpe_tbr8_skip),
            "tbr8_skip_weight": str(bpe_tbr8_weight),
        },
        "bits_per_event_f": {
            "uniform_clock": round(float(bpe_uniform), 4),
            "explicit_timestamp": round(float(bpe_timestamp), 4),
            "tbr8_skip": round(float(bpe_tbr8_skip), 4),
            "tbr8_skip_weight": round(float(bpe_tbr8_weight), 4),
            "shannon_iid_wall": round(shannon_bpe, 4),
        },
        "speedup_ratios_q": {
            "tbr8_vs_uniform_tokens": str(Fraction(tokens_uniform, tokens_raw_tbr8)),
            "tbr8_skip_vs_uniform_tokens": str(Fraction(tokens_uniform, tokens_tbr8_skip)),
            "tbr8_skip_vs_timestamp_bits": str(bpe_timestamp / bpe_tbr8_skip),
            "tbr8_skip_vs_raw_bits": str(bpe_uniform / bpe_tbr8_skip),
            "tbr8_weight_vs_timestamp_bits": str(bpe_timestamp / bpe_tbr8_weight),
        },
    }


def run_kg335a_coding_and_nulls(masks_grid: list[list[int]]) -> dict[str, Any]:
    real = compute_coding_costs(masks_grid)
    lines = len(masks_grid)
    cols = len(masks_grid[0])
    total_slots = lines * cols * 8
    events = real["events"]

    # Null 1: 100-seed matched uniform-shuffle null (same T, C, E; destroys burst & silence clustering)
    null_skip_bits: list[int] = []
    null_weight_bits: list[int] = []
    null_active_lines: list[int] = []
    null_nonzero_cells: list[int] = []
    for seed in range(100):
        rng = random.Random(33500 + seed)
        chosen = rng.sample(range(total_slots), events)
        grid = [[0] * cols for _ in range(lines)]
        for pos in chosen:
            cell_idx, bit_idx = divmod(pos, 8)
            ri, ci = divmod(cell_idx, cols)
            grid[ri][ci] |= 1 << bit_idx
        c = compute_coding_costs(grid)
        null_skip_bits.append(c["bits_total"]["tbr8_skip"])
        null_weight_bits.append(c["bits_total"]["tbr8_skip_weight"])
        null_active_lines.append(c["active_lines"])
        null_nonzero_cells.append(c["nonzero_cells"])

    real_skip = real["bits_total"]["tbr8_skip"]
    real_weight = real["bits_total"]["tbr8_skip_weight"]
    wins_vs_null_skip = sum(1 for x in null_skip_bits if real_skip < x)
    wins_vs_null_weight = sum(1 for x in null_weight_bits if real_weight < x)
    mean_null_skip = Fraction(sum(null_skip_bits), len(null_skip_bits))
    mean_null_weight = Fraction(sum(null_weight_bits), len(null_weight_bits))

    # Null 2: Dense uniform saturation stress control (p = 1/2 -> q ~ 1/256 < q* = 21/160)
    rng_dense = random.Random(33599)
    dense_grid = [[rng_dense.randrange(256) for _ in range(cols)] for _ in range(lines)]
    dense_res = compute_coding_costs(dense_grid)
    dense_obstruction_confirmed = (
        (not dense_res["above_crossover"])
        and dense_res["bits_total"]["tbr8_skip"] > dense_res["bits_total"]["raw_tbr8"]
    )

    gate_pass = (
        Fraction(real["bits_per_event_q"]["tbr8_skip"]) < Fraction(real["bits_per_event_q"]["explicit_timestamp"])
        and Fraction(real["bits_per_event_q"]["tbr8_skip"]) < Fraction(real["bits_per_event_q"]["uniform_clock"])
        and wins_vs_null_skip == 100
        and wins_vs_null_weight == 100
        and dense_obstruction_confirmed
    )

    return {
        "verdict": "PASS" if gate_pass else "FAIL",
        "real_eim1": real,
        "uniform_shuffle_null_100": {
            "real_tbr8_skip_bits": real_skip,
            "null_min_bits": min(null_skip_bits),
            "null_mean_bits_q": str(mean_null_skip),
            "null_mean_bpe_f": round(float(mean_null_skip) / events, 4),
            "null_max_bits": max(null_skip_bits),
            "real_beats_null_count": f"{wins_vs_null_skip}/100",
            "clustering_dividend_bits_q": str(mean_null_skip - real_skip),
            "clustering_dividend_pct": round(100.0 * float(mean_null_skip - real_skip) / float(mean_null_skip), 2),
            "real_tbr8_weight_bits": real_weight,
            "null_mean_weight_bits_f": round(float(mean_null_weight), 2),
            "real_weight_beats_null_count": f"{wins_vs_null_weight}/100",
            "null_mean_active_lines": round(sum(null_active_lines) / len(null_active_lines), 2),
            "null_mean_nonzero_cells": round(sum(null_nonzero_cells) / len(null_nonzero_cells), 2),
        },
        "dense_p50_obstruction_control": {
            "empty_cell_frac_q": dense_res["empty_cell_frac_q"],
            "crossover_q_star_q": dense_res["crossover_q_star_q"],
            "above_crossover": dense_res["above_crossover"],
            "raw_tbr8_bits": dense_res["bits_total"]["raw_tbr8"],
            "tbr8_skip_bits": dense_res["bits_total"]["tbr8_skip"],
            "obstruction_confirmed_skip_loses_above_density_wall": dense_obstruction_confirmed,
        },
    }


# ---------- KG-335B: Overlap-Aware GPU Wave Packing & FIFO-Carry Burst Conservation ----------

def simulate_gpu_wave_scheduling(masks_grid: list[list[int]], tile_m: int = 16) -> dict[str, Any]:
    """Exact integer/Fraction GPU wave-packing analysis on a TBR-8 spatiotemporal raster.

    Compares:
      1. Uniform-Clock Lockstep: runs ceil(C/M) GPU waves on EVERY sub-tick (8*T ticks),
         padding all silent channels -> 100% KV/compute allocation on silence.
      2. Subtick Dynamic Pack (no temporal coalescing): skips empty sub-ticks, packs only active
         channels at each 16s sub-tick -> 1+ wave per active sub-tick.
      3. TBR-8 Window-Coalesced Overlap Pack (respecting exact intra-channel causal order):
         Within each 8-subtick TBR-8 window, an agent with popcount w_c must execute its w_c
         events sequentially in w_c causal rounds (round r in 0..w_c-1); across distinct channels,
         events in the same causal round r are independent and pack tightly into M=16 GPU waves!
         Empty lines (mask==0) consume 0 waves and 0 KV slots!
    """
    lines = len(masks_grid)
    cols = len(masks_grid[0])
    total_subticks = lines * 8
    total_events = sum(m.bit_count() for row in masks_grid for m in row)

    # 1. Uniform-clock lockstep
    waves_per_lockstep = (cols + tile_m - 1) // tile_m
    lockstep_waves = total_subticks * waves_per_lockstep
    lockstep_slots = lockstep_waves * tile_m

    # 2. Subtick dynamic packing (row-major bit order)
    subtick_waves = 0
    active_subticks = 0
    max_simultaneous = 0
    for ri in range(lines):
        for b in ORDER_ROW_MAJOR:
            k = sum((masks_grid[ri][ci] >> b) & 1 for ci in range(cols))
            if k > 0:
                active_subticks += 1
                subtick_waves += (k + tile_m - 1) // tile_m
                if k > max_simultaneous:
                    max_simultaneous = k

    # 3. TBR-8 window-coalesced overlap packing (causal-round preserving!)
    tbr8_waves = 0
    active_lines = 0
    for ri in range(lines):
        weights = [m.bit_count() for m in masks_grid[ri]]
        max_w = max(weights)
        if max_w == 0:
            continue
        active_lines += 1
        # Causal round r executes all channels that have at least (r+1) events in this window
        for r in range(max_w):
            ready = sum(1 for w in weights if w > r)
            tbr8_waves += (ready + tile_m - 1) // tile_m

    return {
        "tile_m": tile_m,
        "total_events": total_events,
        "total_subticks": total_subticks,
        "active_subticks": active_subticks,
        "active_lines": active_lines,
        "max_simultaneous_in_subtick": max_simultaneous,
        "waves": {
            "uniform_lockstep": lockstep_waves,
            "subtick_dynamic": subtick_waves,
            "tbr8_window_coalesced": tbr8_waves,
        },
        "wave_reduction_q": {
            "tbr8_vs_lockstep": str(Fraction(lockstep_waves, tbr8_waves)),
            "tbr8_vs_subtick": str(Fraction(subtick_waves, tbr8_waves)),
        },
        "wave_reduction_f": {
            "tbr8_vs_lockstep": round(lockstep_waves / tbr8_waves, 4),
            "tbr8_vs_subtick": round(subtick_waves / tbr8_waves, 4),
        },
        "tensor_core_util_q": {
            "uniform_lockstep": str(Fraction(total_events, lockstep_slots)),
            "subtick_dynamic": str(Fraction(total_events, subtick_waves * tile_m)),
            "tbr8_window_coalesced": str(Fraction(total_events, tbr8_waves * tile_m)),
        },
        "tensor_core_util_f": {
            "uniform_lockstep": round(total_events / lockstep_slots, 4),
            "subtick_dynamic": round(total_events / (subtick_waves * tile_m), 4),
            "tbr8_window_coalesced": round(total_events / (tbr8_waves * tile_m), 4),
        },
        "kv_silence_slots_avoided_frac_q": str(Fraction(total_subticks * cols - total_events, total_subticks * cols)),
    }


def verify_fifo_carry_vs_or_clipping() -> dict[str, Any]:
    """Verify Linnaeus's FIFO overflow carry rule ('took the next free place') on bursty arrivals.

    Tests 16 concurrent inference streams over 128 sub-ticks with deterministic burst arrivals
    (0, 1, 2, or 3 events in one sub-tick) comparing:
      - Lossy bit-OR occupancy mask (drops burst excess > 1)
      - Linnaeus FIFO-carry 1-bit Lindley queue (conserves 100% events, bounds max carry delay)
    """
    rng = random.Random(33542)
    streams = 16
    ticks = 128
    # Sparse bursty stream: 88% silent, 7% single event, 4% double burst, 1% triple burst
    arrivals: list[list[int]] = []
    total_arrivals = 0
    for _ in range(streams):
        row = []
        for _ in range(ticks):
            u = rng.randrange(100)
            a = 0 if u < 88 else (1 if u < 95 else (2 if u < 99 else 3))
            row.append(a)
            total_arrivals += a
        arrivals.append(row)

    # Lossy bit-OR
    or_kept = sum(1 for row in arrivals for a in row if a > 0)
    or_dropped = total_arrivals - or_kept

    # Linnaeus FIFO-carry (Lindley queue Q(t) = max(0, Q(t-1) + A(t) - 1) with trailing flush)
    fifo_emitted = 0
    max_queue_delay = 0
    total_delay_ticks = 0
    for row in arrivals:
        pending_ages: list[int] = []
        # Run up to ticks + max tail flush so all events drain
        t = 0
        while t < ticks or pending_ages:
            if t < ticks:
                for _ in range(row[t]):
                    pending_ages.append(t)
            if pending_ages:
                birth = pending_ages.pop(0)
                delay = t - birth
                if delay > max_queue_delay:
                    max_queue_delay = delay
                total_delay_ticks += delay
                fifo_emitted += 1
            t += 1

    return {
        "total_arrivals": total_arrivals,
        "or_clipping_kept": or_kept,
        "or_clipping_dropped": or_dropped,
        "or_loss_rate_q": str(Fraction(or_dropped, total_arrivals)),
        "fifo_carry_emitted": fifo_emitted,
        "fifo_carry_dropped": total_arrivals - fifo_emitted,
        "fifo_max_delay_subticks": max_queue_delay,
        "fifo_mean_delay_subticks_q": str(Fraction(total_delay_ticks, total_arrivals)),
        "exact_conservation": fifo_emitted == total_arrivals and or_dropped > 0,
    }


def run_kg335b_overlap_and_nulls(masks_grid: list[list[int]]) -> dict[str, Any]:
    real_sched = simulate_gpu_wave_scheduling(masks_grid, tile_m=16)
    fifo = verify_fifo_carry_vs_or_clipping()

    # Adversarial Null: Pure serial chain (all 1,038 events packed sequentially into column 0 only)
    # 1,038 events in 1 column -> 130 lines (129*8=1032, so place 1032 events in col 0 across 129 lines)
    serial_grid = [[0] * 20 for _ in range(129)]
    for ri in range(129):
        serial_grid[ri][0] = 0xFF  # all 8 subticks active in col 0 ONLY
    serial_sched = simulate_gpu_wave_scheduling(serial_grid, tile_m=16)
    serial_null_confirmed = Fraction(serial_sched["wave_reduction_q"]["tbr8_vs_subtick"]) == Fraction(1, 1)

    gate_pass = (
        Fraction(real_sched["wave_reduction_q"]["tbr8_vs_lockstep"]) >= Fraction(4, 1)
        and Fraction(real_sched["wave_reduction_q"]["tbr8_vs_subtick"]) >= Fraction(3, 2)
        and fifo["exact_conservation"]
        and serial_null_confirmed
    )
    return {
        "verdict": "PASS" if gate_pass else "FAIL",
        "real_eim1_m16_schedule": real_sched,
        "fifo_carry_vs_or_clipping": fifo,
        "serial_chain_null_obstruction": {
            "waves_subtick": serial_sched["waves"]["subtick_dynamic"],
            "waves_tbr8": serial_sched["waves"]["tbr8_window_coalesced"],
            "speedup_q": serial_sched["wave_reduction_q"]["tbr8_vs_subtick"],
            "obstruction_confirmed_zero_parallelism_gives_1x": serial_null_confirmed,
        },
    }


# ---------- KG-335C: Exact Rational Proof of Unequal-Cost Varn / Golden-Ratio Capacity Gain ----------

def verify_varn_unequal_cost_capacity() -> dict[str, Any]:
    """Certify in exact integer/rational arithmetic that Shannon-Varn unequal-cost capacity
    C_Varn(1, k) = log2(rho_k) strictly beats uniform binary allocation C_unif(1, k) = 2/(1+k)
    for cheap-step cost c1=1 and heavy-verify/pause cost c2=k in {2, 3, 4}.

    Proof without floats:
      Let f_k(x) = x^k - x^(k-1) - 1. On x > 1, f_k is strictly increasing with unique root rho_k > 1.
      We want to prove log2(rho_k) > 2/(1+k)  <=>  rho_k^(1+k) > 4.
      By strict monotonicity of f_k, rho_k > r  <=>  f_k(r) < 0.
      Therefore, exhibiting an explicit rational lower bound r in Q_{>1} satisfying BOTH
        (i) f_k(r) < 0   (proving rho_k > r unconditionally), AND
        (ii) r^(1+k) > 4 (proving rho_k^(1+k) > 4 <=> log2(rho_k) > 2/(1+k) unconditionally)
      is an exact zero-float certificate!
    """
    # Exact rational brackets (lo < rho_k < hi) for k=2 (phi), k=3, k=4
    specs = [
        (2, Fraction(1618033, 1000000), Fraction(1618034, 1000000)),  # phi ~ 1.6180339887...
        (3, Fraction(1465571, 1000000), Fraction(1465572, 1000000)),  # supergolden ~ 1.46557123...
        (4, Fraction(1380277, 1000000), Fraction(1380278, 1000000)),  # root of x^4-x^3-1 ~ 1.38027756...
    ]
    rows: list[dict[str, Any]] = []
    all_ok = True
    for k, r_lo, r_hi in specs:
        f_lo = r_lo**k - r_lo**(k - 1) - 1
        f_hi = r_hi**k - r_hi**(k - 1) - 1
        bracket_ok = (f_lo < 0) and (f_hi > 0)
        strict_beat_uniform = (r_lo ** (1 + k)) > 4  # exact rational proof of log2(rho_k) > 2/(1+k)!
        # Quantitative gain via math.log2 on certified bracket midpoint (display only; proof is exact!)
        c_varn = math.log2(float(r_lo))
        c_unif = 2.0 / (1 + k)
        gain_pct = 100.0 * (c_varn - c_unif) / c_unif
        if not (bracket_ok and strict_beat_uniform):
            all_ok = False
        rows.append({
            "cost_pair": [1, k],
            "rho_lo_q": str(r_lo),
            "rho_hi_q": str(r_hi),
            "exact_bracket_verified": bracket_ok,
            "exact_rho_pow_1plusk_gt_4": strict_beat_uniform,
            "c_uniform_q": str(Fraction(2, 1 + k)),
            "c_varn_bits_per_cost_lb": round(c_varn, 6),
            "c_uniform_bits_per_cost": round(c_unif, 6),
            "capacity_gain_pct_lb": round(gain_pct, 3),
            "optimal_p1_cheap_approx": round(1.0 / float(r_lo), 4),
            "optimal_p2_heavy_approx": round(1.0 / (float(r_lo) ** k), 4),
        })
    return {"verdict": "PASS" if all_ok else "FAIL", "regimes": rows}


def run_r1_r5_must_fail_controls(raster: list[tuple[int, str, str]]) -> dict[str, Any]:
    """Explicit R1/R3/R5 must-fail negative controls (every control MUST fail closed)."""
    controls: dict[str, bool] = {}

    # Control 1 (R1): empty raster rejected
    try:
        validate_raster_geometry([])
        controls["R1_empty_raster_rejected"] = False
    except ValueError:
        controls["R1_empty_raster_rejected"] = True

    # Control 2 (R3): ragged raster width rejected
    try:
        validate_raster_geometry([(0, "\u2801" * 20, ""), (1, "\u2801" * 19, "")])
        controls["R3_ragged_width_rejected"] = False
    except ValueError:
        controls["R3_ragged_width_rejected"] = True

    # Control 3 (R3): non-Braille character injected rejected
    try:
        validate_raster_geometry([(0, "A" * 20, "")])
        controls["R3_non_braille_char_rejected"] = False
    except ValueError:
        controls["R3_non_braille_char_rejected"] = True

    # Control 4 (R5 mutation): flipping 1 dot breaks exact popcount == 1038
    mut = list(raster)
    ri0, br0, rest0 = mut[0]
    m0 = (ord(br0[0]) - 0x2800) ^ 1
    mut[0] = (ri0, chr(0x2800 + m0) + br0[1:], rest0)
    mut_stats = validate_raster_geometry(mut)
    controls["R5_1bit_mutation_caught_popcount"] = mut_stats["total_dots"] != 1038

    # Control 5 (R5 mutation): corrupting 1 word in Hamming(7,4) vow breaks exact decoding
    try:
        bad_vow = [
            "Every earring. Every eve. Even your yearning.",
            "Even evening’s earnings earn you even yours.",
            "You earn even yours. Your yore’s eternity.",
            "Your year. Even Éar. Your young earth.",
            "You. Your yellow. Your earnings yearning ever.",
            "Yesterday, even your yesterday. Your yesterday’s earnings.",
            "You, yours, eye even your every evening.",
            "Every year’s evening. You earn yours, even",
            "every ending, every earnèd year. You yearn.",
            "Even eyes earn. Even earnings yearn. Earn",
            "Badword earned years. Your years. Even yours.",
        ]
        verify_hamming74_vow_exact(bad_vow)
        controls["R5_hamming_corrupted_initial_rejected"] = False
    except ValueError:
        controls["R5_hamming_corrupted_initial_rejected"] = True

    all_caught = all(controls.values())
    return {"verdict": "PASS" if all_caught else "FAIL", "controls": controls}


def main() -> int:
    raster = extract_verbatim_braille_raster(RAW_PORTAL_PATH)
    geo = validate_raster_geometry(raster)
    masks_grid = geo.pop("masks_grid")

    # Verify all primary-source forensic invariants
    forensic_ok = (
        geo["lines"] == 129
        and geo["cols"] == 20
        and geo["total_dots"] == 1038
        and geo["empty_lines_count"] == 27
        and geo["quote_total"] == 18
        and geo["quote_aligned"] == 18
        and geo["order_adjacency"]["row_major"]["total"] > geo["order_adjacency"]["unicode"]["total"]
        and geo["order_adjacency"]["unicode"]["total"] > geo["order_adjacency"]["col_major"]["total"]
    )
    golden = verify_golden_ratio_code_exact()
    hamming = verify_hamming74_vow_exact()
    www = verify_while_we_wait_combinatorics()

    kg335a = run_kg335a_coding_and_nulls(masks_grid)
    kg335b = run_kg335b_overlap_and_nulls(masks_grid)
    kg335c = verify_varn_unequal_cost_capacity()
    r1_r5 = run_r1_r5_must_fail_controls(raster)

    overall_pass = (
        forensic_ok
        and golden["exact_qsqrt5_contains_target"]
        and hamming["verified_exact"]
        and www["exact_match_primary_3ca"]
        and kg335a["verdict"] == "PASS"
        and kg335b["verdict"] == "PASS"
        and kg335c["verdict"] == "PASS"
        and r1_r5["verdict"] == "PASS"
    )

    payload = {
        "schema": "aletheia.kg335_stage1_verdict.v1",
        "track": "LPI-335",
        "gate": "KG-335",
        "oracle_class": "exact_Q_plus_deterministic_nulls",
        "cloud_cost_usd": "0.00",
        "overall_verdict": "PASS" if overall_pass else "FAIL",
        "kg335_forensic": {
            "verdict": "PASS" if forensic_ok else "FAIL",
            "braille_raster": geo,
            "golden_ratio_qsqrt5": golden,
            "hamming74_syndrome_vow": hamming,
            "while_we_wait_combinatorics": www,
        },
        "kg335a_coding_efficiency": kg335a,
        "kg335b_overlap_scheduling": kg335b,
        "kg335c_varn_unequal_cost": kg335c,
        "r1_r5_must_fail_controls": r1_r5,
    }

    encoded = json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    OUT_JSON_PATH.write_text(encoded, encoding="utf-8")
    digest = hashlib.sha256(encoded.encode("utf-8")).hexdigest()
    print(f"KG335_VERDICT={payload['overall_verdict']} SHA256={digest}")
    print(f"  FORENSIC: dots={geo['total_dots']} cells={geo['total_cells']} empty={geo['empty_cell_frac_f']} quotes={geo['quote_aligned']}/{geo['quote_total']} golden={golden['exact_qsqrt5_contains_target']} hamming={hamming['primary_decoded']}+{hamming['secondary_decoded']} www_F9={www['story_AB_equals_F9_34']}")
    print(f"  KG335A:   {kg335a['verdict']} | TBR8-Skip={kg335a['real_eim1']['bits_per_event_f']['tbr8_skip']} b/ev, TBR8-Weight={kg335a['real_eim1']['bits_per_event_f']['tbr8_skip_weight']} b/ev vs Timestamp={kg335a['real_eim1']['bits_per_event_f']['explicit_timestamp']} vs Uniform={kg335a['real_eim1']['bits_per_event_f']['uniform_clock']} (Shannon={kg335a['real_eim1']['bits_per_event_f']['shannon_iid_wall']}) | NullWins={kg335a['uniform_shuffle_null_100']['real_beats_null_count']} (dividend={kg335a['uniform_shuffle_null_100']['clustering_dividend_pct']}%) | DenseObstruction={kg335a['dense_p50_obstruction_control']['obstruction_confirmed_skip_loses_above_density_wall']}")
    print(f"  KG335B:   {kg335b['verdict']} | M=16 waves: Lockstep={kg335b['real_eim1_m16_schedule']['waves']['uniform_lockstep']} -> Subtick={kg335b['real_eim1_m16_schedule']['waves']['subtick_dynamic']} -> TBR8-Coalesced={kg335b['real_eim1_m16_schedule']['waves']['tbr8_window_coalesced']} ({kg335b['real_eim1_m16_schedule']['wave_reduction_f']['tbr8_vs_lockstep']}x vs lockstep, {kg335b['real_eim1_m16_schedule']['wave_reduction_f']['tbr8_vs_subtick']}x vs subtick) | FIFO_dropped={kg335b['fifo_carry_vs_or_clipping']['fifo_carry_dropped']} vs OR_dropped={kg335b['fifo_carry_vs_or_clipping']['or_clipping_dropped']} | SerialNull={kg335b['serial_chain_null_obstruction']['obstruction_confirmed_zero_parallelism_gives_1x']}")
    print(f"  KG335C:   {kg335c['verdict']} | Varn(1,2)=+{kg335c['regimes'][0]['capacity_gain_pct_lb']}%, Varn(1,3)=+{kg335c['regimes'][1]['capacity_gain_pct_lb']}%, Varn(1,4)=+{kg335c['regimes'][2]['capacity_gain_pct_lb']}% | R1..R5={r1_r5['verdict']}")
    return 0 if overall_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
