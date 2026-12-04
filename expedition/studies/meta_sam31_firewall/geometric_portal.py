#!/usr/bin/env python3
"""Arm C: Foundation-0 Geometric Heritage (bayt-al-hikma) & Fractal Escape-Time (fractals)
Symmetry-Preservation Portal for live sam-3.1 segmentation masks.

Tests whether sam-3.1's learned open-vocabulary segmentation preserves exact dihedral symmetry
groups (D_1, D_2, D_3, D_4, D_6, D_8, D_10, D_12) and exact 90-degree lattice equivariance,
measured via:
  1. Exact-Q (fractions.Fraction) zero-float pixel-lattice dihedral defect & centroid offset
  2. Full D_n (2n-element group) continuous L1/IoU dihedral invariance defect vs GT raster floor
  3. Radial boundary Fourier harmonic symmetry-breaking leak + extracted star-tip vertices
  4. Matched seeded randomized-polygon null controls (Law 2/4 honest calibration)
"""
from __future__ import annotations

import argparse
import json
import math
import statistics
import sys
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np

STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

from sam31_client import (  # noqa: E402
    Canvas,
    DecodedMaskRegion,
    MetaReceiptStore,
    canonical_json_bytes,
    decode_png_rgb,
    decode_sam31_entry,
    encode_png_rgb,
    require_exact_int,
    save_json_pretty_lf,
    sha256_bytes,
    write_lf_file_atomic,
)

GEO_SIZE = 512

# Uniform 2-prompt protocol applied identically to every Arm C shape (zero class-specific prompts!):
# (1) Exact D4-invariant lattice box [48, 464) x [48, 464) on 512x512 (511 - 48 = 463),
# (2) Universal open-vocabulary foreground concept "dark shape".
ARM_C_UNIFORM_PROMPTS: tuple[tuple[str, str], ...] = (
    ("sym_box_d4", "<0f>0<|box;x1=48;y1=48;x2=463;y2=463;w=512;h=512|>"),
    ("concept_dark", "dark shape"),
)


@dataclass(frozen=True)
class GeometricCase:
    case_id: str
    domain: str  # bayt_al_hikma | fractals | random_null
    symmetry_group: str  # D1, D2, D3, D4, D6, D8, D10, D12
    fold_n: int
    lattice_subgroup: str  # D1_H | D2 | D4 | NONE
    concept_prompt: str
    png_rel_path: str
    png_bytes: bytes
    gt_mask: np.ndarray  # HxW uint8 binary ground-truth foreground mask
    equiv_parent_id: str | None = None
    rotation_construction: str = "none"  # none | exact_pixel_rot90 | analytical_phase_pi_over_2


def _star_rosette_vertices(
    n_fold: int,
    cx: float,
    cy: float,
    r_outer: float,
    r_inner: float,
    phase_rad: float = 0.0,
) -> list[tuple[float, float]]:
    verts: list[tuple[float, float]] = []
    for k in range(2 * n_fold):
        ang = phase_rad + (math.pi * k) / float(n_fold)
        rad = r_outer if (k % 2 == 0) else r_inner
        verts.append((cx + rad * math.cos(ang), cy + rad * math.sin(ang)))
    return verts


def _render_star_rosette(
    n_fold: int,
    *,
    phase_rad: float = 0.0,
    fill_color: tuple[int, int, int] = (29, 78, 216),
    bg_color: tuple[int, int, int] = (248, 250, 252),
    ring_color: tuple[int, int, int] = (217, 119, 6),
) -> tuple[bytes, np.ndarray]:
    """Render a crisp classical Islamic n-fold star rosette centered exactly at (255.5, 255.5)."""
    cx = (GEO_SIZE - 1) / 2.0
    cy = (GEO_SIZE - 1) / 2.0
    r_outer = 188.0
    # Classical Islamic star ratio tuned cleanly per fold order
    inner_ratio = {4: 0.44, 6: 0.50, 8: 0.56, 10: 0.60, 12: 0.64}.get(n_fold, 0.55)
    r_inner = r_outer * inner_ratio
    verts = _star_rosette_vertices(n_fold, cx, cy, r_outer, r_inner, phase_rad=phase_rad)

    # Render exact binary GT mask first via dedicated Canvas
    mask_canvas = Canvas(GEO_SIZE, GEO_SIZE, bg=(0, 0, 0))
    mask_canvas.fill_polygon(verts, (255, 255, 255))
    gt_mask = (mask_canvas.rgb[:, :, 0] > 127).astype(np.uint8)

    # Render visual image with concentric inner geometric medallion (preserves exact D_n!)
    canvas = Canvas(GEO_SIZE, GEO_SIZE, bg=bg_color)
    # Subtle outer frame border (exact D_4 invariant)
    canvas.stroke_rect(12, 12, GEO_SIZE - 12, GEO_SIZE - 12, (203, 213, 225), thickness=2)
    canvas.fill_polygon(verts, fill_color)
    # Inner rotated rosette inlay (exact D_n invariant)
    inner_verts = _star_rosette_vertices(
        n_fold,
        cx,
        cy,
        r_inner * 0.82,
        r_inner * 0.48,
        phase_rad=phase_rad + math.pi / float(n_fold),
    )
    canvas.fill_polygon(inner_verts, ring_color)
    # Central medallion
    core_verts = _star_rosette_vertices(
        n_fold, cx, cy, r_inner * 0.34, r_inner * 0.24, phase_rad=phase_rad
    )
    canvas.fill_polygon(core_verts, (254, 243, 199))
    return canvas.to_png_bytes(), gt_mask


def _render_fractal_escape(kind: str) -> tuple[bytes, np.ndarray]:
    """Render exact-symmetry fractal escape-time sets centered symmetrically on the 512x512 lattice."""
    # Symmetric coordinate grid so (x,y) -> (N-1-x, y) etc. are EXACT lattice bijections!
    lin = np.linspace(-1.0, 1.0, GEO_SIZE, dtype=np.float64)
    gx, gy = np.meshgrid(lin, lin)

    if kind == "mandelbrot_d1":
        # Mandelbrot set: exact horizontal reflection symmetry y -> -y (D_1)
        c = (gx * 1.45 - 0.55) + 1j * (gy * 1.45)
        z = np.zeros_like(c)
        escaped = np.zeros(c.shape, dtype=np.int32)
        active = np.ones(c.shape, dtype=bool)
        for step in range(1, 65):
            z[active] = z[active] * z[active] + c[active]
            now_out = active & (np.abs(z) > 2.0)
            escaped[now_out] = step
            active &= ~now_out
        gt_mask = (escaped == 0).astype(np.uint8)
        rgb = np.full((GEO_SIZE, GEO_SIZE, 3), (245, 247, 250), dtype=np.uint8)
        # Clean exterior escape halo
        ext = (escaped > 0) & (escaped <= 18)
        rgb[ext] = (219, 234, 254)
        rgb[gt_mask > 0] = (15, 23, 42)
        return encode_png_rgb(rgb), gt_mask

    if kind == "julia_d2":
        # Connected Julia set z^2 - 0.65: exact D_2 symmetry (x->-x, y->-y, 180 rot)
        z = (gx * 1.55) + 1j * (gy * 1.55)
        c = complex(-0.65, 0.0)
        escaped = np.zeros(z.shape, dtype=np.int32)
        active = np.ones(z.shape, dtype=bool)
        for step in range(1, 65):
            z[active] = z[active] * z[active] + c
            now_out = active & (np.abs(z) > 2.0)
            escaped[now_out] = step
            active &= ~now_out
        gt_mask = (escaped == 0).astype(np.uint8)
        rgb = np.full((GEO_SIZE, GEO_SIZE, 3), (248, 250, 252), dtype=np.uint8)
        rgb[(escaped > 8) & (escaped > 0)] = (224, 231, 255)
        rgb[gt_mask > 0] = (67, 56, 202)
        return encode_png_rgb(rgb), gt_mask

    if kind == "multibrot_z5_d4":
        # Multibrot z^5 + c: exact 4-fold D_4 lattice symmetry!
        c = (gx * 1.35) + 1j * (gy * 1.35)
        z = np.zeros_like(c)
        escaped = np.zeros(c.shape, dtype=np.int32)
        active = np.ones(c.shape, dtype=bool)
        for step in range(1, 55):
            z[active] = (z[active] ** 5) + c[active]
            now_out = active & (np.abs(z) > 2.0)
            escaped[now_out] = step
            active &= ~now_out
        gt_mask = (escaped == 0).astype(np.uint8)
        rgb = np.full((GEO_SIZE, GEO_SIZE, 3), (248, 250, 252), dtype=np.uint8)
        rgb[(escaped > 5) & (escaped > 0)] = (254, 243, 199)
        rgb[gt_mask > 0] = (153, 27, 27)
        return encode_png_rgb(rgb), gt_mask

    if kind == "tricorn_d3":
        # Tricorn (Mandelbar) conj(z)^2 + c: exact 3-fold D_3 symmetry!
        c = (gx * 1.85) + 1j * (gy * 1.85)
        z = np.zeros_like(c)
        escaped = np.zeros(c.shape, dtype=np.int32)
        active = np.ones(c.shape, dtype=bool)
        for step in range(1, 60):
            z[active] = np.conj(z[active]) ** 2 + c[active]
            now_out = active & (np.abs(z) > 2.0)
            escaped[now_out] = step
            active &= ~now_out
        gt_mask = (escaped == 0).astype(np.uint8)
        rgb = np.full((GEO_SIZE, GEO_SIZE, 3), (248, 250, 252), dtype=np.uint8)
        rgb[(escaped > 6) & (escaped > 0)] = (209, 250, 229)
        rgb[gt_mask > 0] = (6, 95, 70)
        return encode_png_rgb(rgb), gt_mask

    if kind == "newton_z3_d3":
        # Newton fractal z^3 - 1 = 0: fast-convergence basin core vs boundary star (exact D_3!)
        z = (gx * 1.65) + 1j * (gy * 1.65)
        iters = np.full(z.shape, 40, dtype=np.int32)
        active = np.ones(z.shape, dtype=bool)
        for step in range(1, 40):
            z_cur = z[active]
            denom = 3.0 * (z_cur ** 2)
            safe = np.abs(denom) > 1e-12
            z_next = z_cur.copy()
            z_next[safe] = z_cur[safe] - (z_cur[safe] ** 3 - 1.0) / denom[safe]
            conv = np.abs(z_next ** 3 - 1.0) < 1e-5
            idx_active = np.where(active)
            conv_y = idx_active[0][conv]
            conv_x = idx_active[1][conv]
            iters[conv_y, conv_x] = step
            z[active] = z_next
            active[conv_y, conv_x] = False
        # Foreground shape inside SO(2)-invariant circular aperture (avoids square-corner D_3 truncation!)
        disk = (gx * gx + gy * gy) <= 0.86 * 0.86
        gt_mask = ((iters >= 6) & disk).astype(np.uint8)
        rgb = np.full((GEO_SIZE, GEO_SIZE, 3), (248, 250, 252), dtype=np.uint8)
        rgb[(iters == 5) & disk] = (226, 232, 240)
        rgb[gt_mask > 0] = (88, 28, 135)
        return encode_png_rgb(rgb), gt_mask

    if kind == "newton_z4_d4":
        # Newton fractal z^4 - 1 = 0 inside SO(2)-invariant circular aperture (exact D_4 lattice!)
        z = (gx * 1.65) + 1j * (gy * 1.65)
        iters = np.full(z.shape, 40, dtype=np.int32)
        active = np.ones(z.shape, dtype=bool)
        for step in range(1, 40):
            z_cur = z[active]
            denom = 4.0 * (z_cur ** 3)
            safe = np.abs(denom) > 1e-12
            z_next = z_cur.copy()
            z_next[safe] = z_cur[safe] - (z_cur[safe] ** 4 - 1.0) / denom[safe]
            conv = np.abs(z_next ** 4 - 1.0) < 1e-5
            idx_active = np.where(active)
            conv_y = idx_active[0][conv]
            conv_x = idx_active[1][conv]
            iters[conv_y, conv_x] = step
            z[active] = z_next
            active[conv_y, conv_x] = False
        disk = (gx * gx + gy * gy) <= 0.86 * 0.86
        gt_mask = ((iters >= 7) & disk).astype(np.uint8)
        rgb = np.full((GEO_SIZE, GEO_SIZE, 3), (248, 250, 252), dtype=np.uint8)
        rgb[(iters == 6) & disk] = (226, 232, 240)
        rgb[gt_mask > 0] = (120, 53, 15)
        return encode_png_rgb(rgb), gt_mask

    raise ValueError(f"ERR_UNKNOWN_FRACTAL: {kind}")


def _render_random_null_polygon(n_fold: int, seed: int) -> tuple[bytes, np.ndarray]:
    """Matched asymmetric randomized polygon with same vertex count & mean radius as n-fold rosette."""
    rng = np.random.default_rng(seed)
    cx = (GEO_SIZE - 1) / 2.0
    cy = (GEO_SIZE - 1) / 2.0
    base_outer = 188.0
    base_inner = 104.0
    verts: list[tuple[float, float]] = []
    # Deterministic strong asymmetric radial + angular jitter so D_n is genuinely broken
    for k in range(2 * n_fold):
        base_ang = (math.pi * k) / float(n_fold)
        ang_jitter = float(rng.uniform(-0.22, 0.22)) * (math.pi / float(n_fold))
        rad_base = base_outer if (k % 2 == 0) else base_inner
        rad_scale = float(rng.uniform(0.55, 1.12))
        rad = min(225.0, max(38.0, rad_base * rad_scale))
        verts.append((cx + rad * math.cos(base_ang + ang_jitter), cy + rad * math.sin(base_ang + ang_jitter)))
    # Shift slightly off-center as well to test centroid + radial asymmetry honestly
    shift_x = float(rng.uniform(-18.0, 18.0))
    shift_y = float(rng.uniform(-18.0, 18.0))
    verts = [(x + shift_x, y + shift_y) for (x, y) in verts]

    mask_canvas = Canvas(GEO_SIZE, GEO_SIZE, bg=(0, 0, 0))
    mask_canvas.fill_polygon(verts, (255, 255, 255))
    gt_mask = (mask_canvas.rgb[:, :, 0] > 127).astype(np.uint8)

    canvas = Canvas(GEO_SIZE, GEO_SIZE, bg=(248, 250, 252))
    canvas.stroke_rect(12, 12, GEO_SIZE - 12, GEO_SIZE - 12, (203, 213, 225), thickness=2)
    canvas.fill_polygon(verts, (71, 85, 105))
    return canvas.to_png_bytes(), gt_mask


def build_geometric_corpus(save_assets: bool = True) -> list[GeometricCase]:
    """Build all 19 Arm C cases: 5 rosettes + 2 rotated equivariance rosettes + 6 fractals + 1 rotated fractal + 5 nulls."""
    cases: list[GeometricCase] = []
    asset_dir = STUDY_DIR / "assets" / "geometric"
    if save_assets:
        asset_dir.mkdir(parents=True, exist_ok=True)

    rosette_specs = [
        ("rosette_d4", 4, "D4", "D4", 0.0, (29, 78, 216), (217, 119, 6), None),
        ("rosette_d6", 6, "D6", "D2", 0.0, (15, 118, 110), (234, 88, 12), None),
        ("rosette_d6_rot90", 6, "D6", "D2", math.pi / 2.0, (15, 118, 110), (234, 88, 12), "rosette_d6"),
        ("rosette_d8", 8, "D8", "D4", 0.0, (30, 64, 175), (202, 138, 4), None),
        ("rosette_d10", 10, "D10", "D2", 0.0, (109, 40, 217), (217, 119, 6), None),
        ("rosette_d10_rot90", 10, "D10", "D2", math.pi / 2.0, (109, 40, 217), (217, 119, 6), "rosette_d10"),
        ("rosette_d12", 12, "D12", "D4", 0.0, (153, 27, 27), (180, 83, 9), None),
    ]
    for cid, nf, grp, lat_grp, phase, fcol, rcol, parent in rosette_specs:
        png, gt = _render_star_rosette(nf, phase_rad=phase, fill_color=fcol, ring_color=rcol)
        rel = f"assets/geometric/{cid}.png"
        if save_assets:
            write_lf_file_atomic(STUDY_DIR / rel, png)
        cases.append(
            GeometricCase(
                case_id=cid,
                domain="bayt_al_hikma",
                symmetry_group=grp,
                fold_n=nf,
                lattice_subgroup=lat_grp,
                concept_prompt="geometric star shape",
                png_rel_path=rel,
                png_bytes=png,
                gt_mask=gt,
                equiv_parent_id=parent,
                rotation_construction="analytical_phase_pi_over_2" if parent is not None else "none",
            )
        )

    fractal_specs = [
        ("mandelbrot_d1", 1, "D1", "D1_H", "dark fractal shape", False, None),
        ("julia_d2", 2, "D2", "D2", "purple fractal shape", False, None),
        ("julia_d2_rot90", 2, "D2", "D2", "purple fractal shape", True, "julia_d2"),
        ("tricorn_d3", 3, "D3", "D1_H", "green fractal shape", False, None),
        ("newton_z3_d3", 3, "D3", "D1_H", "purple star fractal pattern", False, None),
        ("newton_z4_d4", 4, "D4", "D4", "orange fractal cross pattern", False, None),
        ("multibrot_z5_d4", 4, "D4", "D4", "red fractal shape", False, None),
    ]
    for cid, nf, grp, lat_grp, prompt, do_rot90, parent in fractal_specs:
        base_kind = parent if parent is not None else cid
        png, gt = _render_fractal_escape(base_kind)
        if do_rot90:
            # Exact pixel-lattice 90-degree counterclockwise rotation
            rgb = np.rot90(decode_png_rgb(png), k=1)
            png = encode_png_rgb(np.ascontiguousarray(rgb))
            gt = np.ascontiguousarray(np.rot90(gt, k=1))
        rel = f"assets/geometric/{cid}.png"
        if save_assets:
            write_lf_file_atomic(STUDY_DIR / rel, png)
        cases.append(
            GeometricCase(
                case_id=cid,
                domain="fractals",
                symmetry_group=grp,
                fold_n=nf,
                lattice_subgroup=lat_grp,
                concept_prompt=prompt,
                png_rel_path=rel,
                png_bytes=png,
                gt_mask=gt,
                equiv_parent_id=parent,
                rotation_construction="exact_pixel_rot90" if do_rot90 else "none",
            )
        )

    # 5 matched randomized-polygon null controls
    for idx, nf in enumerate((4, 6, 8, 10, 12)):
        cid = f"null_poly_d{nf}"
        png, gt = _render_random_null_polygon(nf, seed=20261203 + idx * 17)
        rel = f"assets/geometric/{cid}.png"
        if save_assets:
            write_lf_file_atomic(STUDY_DIR / rel, png)
        cases.append(
            GeometricCase(
                case_id=cid,
                domain="random_null",
                symmetry_group=f"D{nf}",
                fold_n=nf,
                lattice_subgroup="D4" if nf in (4, 8, 12) else "D2",
                concept_prompt="gray polygon shape",
                png_rel_path=rel,
                png_bytes=png,
                gt_mask=gt,
                equiv_parent_id=None,
            )
        )

    return cases


# ---------------------------------------------------------------------------
# Exact-Q Lattice Dihedral Defect + Continuous D_n Defect + Vertex Harmonics
# ---------------------------------------------------------------------------


def exact_q_lattice_dihedral_defect(mask: np.ndarray, lattice_subgroup: str) -> dict[str, Any]:
    """Compute ZERO-FLOAT exact-Q (Fraction) lattice dihedral invariance defect & centroid offset."""
    m = (mask > 0).astype(np.uint8)
    h, w = m.shape
    require_exact_int(h, "h")
    require_exact_int(w, "w")
    area = int(m.sum())
    if area <= 0:
        return {
            "area_px": 0,
            "exact_q_defect": "1/1",
            "exact_q_defect_float": 1.0,
            "centroid_dx_q": "0/1",
            "centroid_dy_q": "0/1",
            "centroid_offset_px": 0.0,
        }

    # Exact-Q centroid offset relative to exact lattice center ((w-1)/2, (h-1)/2)
    ys, xs = np.nonzero(m)
    sum_2dx = int(np.sum(2 * xs - (w - 1)))
    sum_2dy = int(np.sum(2 * ys - (h - 1)))
    dx_q = Fraction(sum_2dx, 2 * area)
    dy_q = Fraction(sum_2dy, 2 * area)
    offset_px = round(math.hypot(float(dx_q), float(dy_q)), 4)

    # Exact lattice bijections for D1_H (y-flip), D2 (x-flip, y-flip, 180), D4 (all 7 non-identity)
    transforms: list[np.ndarray] = []
    if lattice_subgroup == "D1_H":
        transforms = [m[::-1, :]]
    elif lattice_subgroup == "D2":
        transforms = [m[::-1, :], m[:, ::-1], m[::-1, ::-1]]
    elif lattice_subgroup == "D4":
        transforms = [
            m[::-1, :],
            m[:, ::-1],
            m.T,
            m[::-1, ::-1].T,
            np.rot90(m, 1),
            np.rot90(m, 2),
            np.rot90(m, 3),
        ]
    else:
        return {
            "area_px": area,
            "exact_q_defect": "0/1",
            "exact_q_defect_float": 0.0,
            "centroid_dx_q": f"{dx_q.numerator}/{dx_q.denominator}",
            "centroid_dy_q": f"{dy_q.numerator}/{dy_q.denominator}",
            "centroid_offset_px": offset_px,
        }

    total_xor = 0
    for tm in transforms:
        total_xor += int(np.sum(m ^ tm))
    defect_q = Fraction(total_xor, 2 * area * len(transforms))
    return {
        "area_px": area,
        "exact_q_defect": f"{defect_q.numerator}/{defect_q.denominator}",
        "exact_q_defect_float": round(float(defect_q), 6),
        "centroid_dx_q": f"{dx_q.numerator}/{dx_q.denominator}",
        "centroid_dy_q": f"{dy_q.numerator}/{dy_q.denominator}",
        "centroid_offset_px": offset_px,
    }


def continuous_dn_defect(mask: np.ndarray, fold_n: int) -> float:
    """Compute L1 dihedral invariance defect across all 2n elements of D_n about mask centroid."""
    m = (mask > 0).astype(np.uint8)
    h, w = m.shape
    area = int(m.sum())
    if area <= 0:
        return 1.0
    ys, xs = np.nonzero(m)
    cx = float(np.mean(xs))
    cy = float(np.mean(ys))
    dx = xs.astype(np.float64) - cx
    dy = ys.astype(np.float64) - cy

    # For D1 (n=1): single reflection across horizontal axis (y -> -y)
    ops: list[tuple[float, bool]] = []
    if fold_n == 1:
        ops.append((0.0, True))
    else:
        for k in range(1, fold_n):
            ops.append(((2.0 * math.pi * k) / float(fold_n), False))
        for k in range(fold_n):
            ops.append(((2.0 * math.pi * k) / float(fold_n), True))

    defects: list[float] = []
    for theta, reflect in ops:
        c = math.cos(theta)
        s = math.sin(theta)
        rx = dx
        ry = -dy if reflect else dy
        nx = np.rint(cx + c * rx - s * ry).astype(np.int32)
        ny = np.rint(cy + s * rx + c * ry).astype(np.int32)
        in_bounds = (nx >= 0) & (nx < w) & (ny >= 0) & (ny < h)
        hits = np.zeros(len(xs), dtype=np.uint8)
        hits[in_bounds] = m[ny[in_bounds], nx[in_bounds]]
        # Fraction of foreground pixels NOT preserved under g in D_n
        miss_rate = 1.0 - (float(np.sum(hits)) / float(area))
        defects.append(miss_rate)
    return round(float(sum(defects) / max(1, len(defects))), 6)


def radial_harmonic_and_vertices(mask: np.ndarray, fold_n: int) -> dict[str, Any]:
    """Extract angular radial contour r(theta), polygonal tip vertices, and D_n harmonic leak."""
    m = (mask > 0).astype(np.uint8)
    area = int(m.sum())
    if area <= 10:
        return {
            "harmonic_leak": 1.0,
            "detected_tips": 0,
            "expected_tips": fold_n,
            "mean_radius_px": 0.0,
            "tip_angle_spacing_rmse_deg": 180.0,
        }
    ys, xs = np.nonzero(m)
    cx = float(np.mean(xs))
    cy = float(np.mean(ys))
    # Boundary pixels: foreground pixels with at least one 4-neighbor == 0
    padded = np.pad(m, 1, mode="constant", constant_values=0)
    interior = (
        (padded[1:-1, 1:-1] > 0)
        & (padded[:-2, 1:-1] > 0)
        & (padded[2:, 1:-1] > 0)
        & (padded[1:-1, :-2] > 0)
        & (padded[1:-1, 2:] > 0)
    )
    boundary = (m > 0) & (~interior)
    by, bx = np.nonzero(boundary)
    if len(bx) < 8:
        return {
            "harmonic_leak": 1.0,
            "detected_tips": 0,
            "expected_tips": fold_n,
            "mean_radius_px": 0.0,
            "tip_angle_spacing_rmse_deg": 180.0,
        }

    angles = np.mod(np.arctan2(by - cy, bx - cx), 2.0 * math.pi)
    radii = np.hypot(bx - cx, by - cy)
    n_bins = 360
    bin_idx = np.clip((angles / (2.0 * math.pi) * n_bins).astype(np.int32), 0, n_bins - 1)
    profile = np.zeros(n_bins, dtype=np.float64)
    for b_i, r_v in zip(bin_idx, radii):
        if r_v > profile[b_i]:
            profile[b_i] = float(r_v)
    # Fill any sparse angular gaps by circular nearest neighbor
    if np.any(profile == 0.0):
        nz = np.where(profile > 0.0)[0]
        if len(nz) > 0:
            for i in range(n_bins):
                if profile[i] == 0.0:
                    d = np.minimum(np.abs(nz - i), n_bins - np.abs(nz - i))
                    profile[i] = profile[nz[int(np.argmin(d))]]

    # Circularly smooth slightly (3-bin boxcar) for clean peak vertex detection
    smooth = (np.roll(profile, -1) + profile + np.roll(profile, 1)) / 3.0
    fft_mag2 = np.abs(np.fft.rfft(profile)) ** 2
    # Ignore DC (k=0) and very high pixel-grid noise (k > 60)
    k_max = min(60, len(fft_mag2) - 1)
    ac_energy = float(np.sum(fft_mag2[1 : k_max + 1]))
    if ac_energy <= 1e-12:
        harmonic_leak = 0.0
    elif fold_n == 1:
        # For D_1 horizontal reflection: odd (sin) Fourier components break symmetry!
        fft_c = np.fft.rfft(profile)
        sin_energy = float(np.sum((np.imag(fft_c[1 : k_max + 1])) ** 2))
        harmonic_leak = round(sin_energy / ac_energy, 6)
    else:
        allowed = sum(float(fft_mag2[k]) for k in range(fold_n, k_max + 1, fold_n))
        harmonic_leak = round(max(0.0, 1.0 - allowed / ac_energy), 6)

    # Local radial maxima (polygonal vertices / star tips) with minimum angular separation
    min_sep = max(6, int(round(n_bins / max(2, fold_n * 2))))
    cand_peaks = [
        i
        for i in range(n_bins)
        if smooth[i] >= smooth[(i - 1) % n_bins]
        and smooth[i] > smooth[(i + 1) % n_bins]
        and smooth[i] >= float(np.mean(smooth)) * 1.04
    ]
    cand_peaks.sort(key=lambda idx: smooth[idx], reverse=True)
    selected_tips: list[int] = []
    for p in cand_peaks:
        if all(min(abs(p - s), n_bins - abs(p - s)) >= min_sep for s in selected_tips):
            selected_tips.append(p)
    selected_tips.sort()

    spacing_rmse = 0.0
    if len(selected_tips) >= 2 and fold_n >= 2:
        expected_step = 360.0 / float(fold_n)
        gaps = []
        for idx in range(len(selected_tips)):
            nxt = selected_tips[(idx + 1) % len(selected_tips)]
            gap = float((nxt - selected_tips[idx]) % n_bins)
            gaps.append(gap)
        spacing_rmse = round(
            math.sqrt(sum((g - expected_step) ** 2 for g in gaps) / len(gaps)), 4
        )

    return {
        "harmonic_leak": harmonic_leak,
        "detected_tips": len(selected_tips),
        "expected_tips": fold_n,
        "mean_radius_px": round(float(np.mean(profile)), 3),
        "tip_angle_spacing_rmse_deg": spacing_rmse,
    }


def compute_mask_iou(pred_mask: np.ndarray, gt_mask: np.ndarray) -> float:
    """Pure post-hoc evaluation metric: IoU between a selected mask and ground truth."""
    pb = pred_mask > 0
    gb = gt_mask > 0
    union = int(np.sum(pb | gb))
    if union <= 0:
        return 0.0
    inter = int(np.sum(pb & gb))
    return round(float(inter) / float(union), 6)


def select_blind_primary_mask(
    regions: list[DecodedMaskRegion], width: int, height: int
) -> tuple[np.ndarray, int]:
    """Strictly ZERO-ORACLE single-prompt selector: largest foreground mask by pixel area."""
    if not regions:
        return np.zeros((height, width), dtype=np.uint8), 0
    primary = max(regions, key=lambda r: (r.pixel_area, r.object_id))
    return primary.full_frame_mask(width, height), len(regions)


def select_blind_foreground_mask(
    rgb: np.ndarray,
    prompt_regions: dict[str, list[DecodedMaskRegion]],
    prompt_order: tuple[str, ...],
    bg_color_tol: float = 15.0,
    max_bg_match_frac: float = 0.50,
) -> tuple[np.ndarray, str, int, dict[str, dict[str, Any]]]:
    """Strictly ZERO-ORACLE blind foreground mask selector across uniform prompts.

    Uses ONLY the input RGB image and candidate masks (ground truth is NEVER accessed):
      1. Estimate canvas background RGB from the 4 image corners.
      2. Within each prompt, select the primary (largest-area) region via `select_blind_primary_mask`.
      3. Reject figure-ground inversion artifacts where >= 50% of mask pixels match corner background.
      4. Among valid non-inverted foreground masks, choose the one covering the most foreground pixels.
    """
    h, w, _ = rgb.shape
    corners = np.stack(
        [rgb[0, 0], rgb[0, w - 1], rgb[h - 1, 0], rgb[h - 1, w - 1]], axis=0
    ).astype(np.float32)
    bg_rgb = np.median(corners, axis=0)
    fg_map = np.linalg.norm(rgb.astype(np.float32) - bg_rgb.reshape(1, 1, 3), axis=2) >= bg_color_tol

    best_mask = np.zeros((h, w), dtype=np.uint8)
    best_prompt = "none"
    best_reg_cnt = 0
    best_fg_px = -1

    fallback_mask = np.zeros((h, w), dtype=np.uint8)
    fallback_prompt = "none"
    fallback_reg_cnt = 0
    fallback_area = 0

    telemetry: dict[str, dict[str, Any]] = {}
    for ptag in prompt_order:
        regs = prompt_regions.get(ptag, [])
        cand_mask, reg_cnt = select_blind_primary_mask(regs, w, h)
        area_px = int(cand_mask.sum())
        if area_px > 0:
            fg_px = int(np.sum((cand_mask > 0) & fg_map))
            bg_match_frac = round(1.0 - (float(fg_px) / float(area_px)), 6)
            bg_inverted = bg_match_frac >= max_bg_match_frac
        else:
            fg_px = 0
            bg_match_frac = 1.0
            bg_inverted = False

        telemetry[ptag] = {
            "region_count": reg_cnt,
            "area_px": area_px,
            "foreground_px": fg_px,
            "bg_match_frac": bg_match_frac,
            "background_inverted": bg_inverted,
        }

        if area_px > fallback_area:
            fallback_area = area_px
            fallback_mask = cand_mask
            fallback_prompt = ptag
            fallback_reg_cnt = reg_cnt

        if area_px > 0 and not bg_inverted and fg_px > best_fg_px:
            best_fg_px = fg_px
            best_mask = cand_mask
            best_prompt = ptag
            best_reg_cnt = reg_cnt

    if best_fg_px < 0 and fallback_area > 0:
        return fallback_mask, fallback_prompt, fallback_reg_cnt, telemetry
    return best_mask, best_prompt, best_reg_cnt, telemetry


def select_oracle_upper_bound_diagnostic(
    regions: list[DecodedMaskRegion], gt_mask: np.ndarray
) -> tuple[np.ndarray, float, int]:
    """DIAGNOSTIC ONLY (NOT used for primary Arm C metrics or KG11): GT-oracle IoU upper bound."""
    h, w = gt_mask.shape
    if not regions:
        return np.zeros((h, w), dtype=np.uint8), 0.0, 0
    best_mask = np.zeros((h, w), dtype=np.uint8)
    best_iou = -1.0
    union_mask = np.zeros((h, w), dtype=np.uint8)
    for reg in regions:
        fm = reg.full_frame_mask(w, h)
        union_mask |= fm
        iou = compute_mask_iou(fm, gt_mask)
        if iou > best_iou:
            best_iou = iou
            best_mask = fm
    u_iou = compute_mask_iou(union_mask, gt_mask)
    if u_iou > best_iou + 0.02:
        return union_mask, u_iou, len(regions)
    return best_mask, max(0.0, best_iou), len(regions)


def run_geometric_portal(
    *,
    live: bool = False,
    max_budget_usd: float = 2.0,
    save_assets: bool = False,
) -> dict[str, Any]:
    cases = build_geometric_corpus(save_assets=save_assets)
    receipt_path = STUDY_DIR / "receipts" / "arm_c_receipts.json"
    store = MetaReceiptStore(receipt_path, live=live, max_budget_usd=max_budget_usd)

    prompt_order = tuple(ptag for ptag, _ in ARM_C_UNIFORM_PROMPTS)
    cases_by_id: dict[str, GeometricCase] = {c.case_id: c for c in cases}
    pred_masks_by_id: dict[str, np.ndarray] = {}
    results: list[dict[str, Any]] = []
    per_prompt_case_rows: dict[str, list[dict[str, Any]]] = {ptag: [] for ptag in prompt_order}
    oracle_diag_rows: list[dict[str, Any]] = []
    latencies_ms: list[float] = []

    for case in cases:
        rgb = decode_png_rgb(case.png_bytes)
        h, w = case.gt_mask.shape
        prompt_regions: dict[str, list[DecodedMaskRegion]] = {}
        for ptag, ptext in ARM_C_UNIFORM_PROMPTS:
            rec = store.segment_sam31(f"geo_u:{case.case_id}:{ptag}", case.png_bytes, ptext)
            latencies_ms.append(float(rec["latency_ms"]))
            prompt_regions[ptag] = decode_sam31_entry(rec)

        # Primary metric: STRICTLY ZERO-ORACLE blind foreground mask selection (no gt_mask access!)
        pred_mask, selected_prompt, reg_cnt, prompt_blind_meta = select_blind_foreground_mask(
            rgb, prompt_regions, prompt_order
        )
        pred_masks_by_id[case.case_id] = pred_mask
        gt_iou = compute_mask_iou(pred_mask, case.gt_mask)

        # Exact per-prompt single-detector blind evaluation (zero cross-prompt switching, zero GT!)
        prompt_ious: dict[str, float] = {}
        for ptag in prompt_order:
            p_mask, p_cnt = select_blind_primary_mask(prompt_regions[ptag], w, h)
            p_iou = compute_mask_iou(p_mask, case.gt_mask)
            prompt_ious[ptag] = p_iou
            p_dn = continuous_dn_defect(p_mask, case.fold_n)
            p_eq = exact_q_lattice_dihedral_defect(p_mask, case.lattice_subgroup)
            p_harm = radial_harmonic_and_vertices(p_mask, case.fold_n)
            per_prompt_case_rows[ptag].append(
                {
                    "case_id": case.case_id,
                    "domain": case.domain,
                    "equiv_parent_id": case.equiv_parent_id,
                    "region_count": p_cnt,
                    "empty_mask": int(p_mask.sum()) == 0,
                    "background_inverted": bool(prompt_blind_meta[ptag]["background_inverted"]),
                    "bg_match_frac": prompt_blind_meta[ptag]["bg_match_frac"],
                    "gt_iou": p_iou,
                    "sam31_dn_defect": p_dn,
                    "sam31_exact_q_defect": p_eq["exact_q_defect_float"],
                    "sam31_harmonic_leak": p_harm["harmonic_leak"],
                }
            )

        # Separate non-primary diagnostic: GT-oracle upper bound (never used in KG11!)
        best_orc_iou = -1.0
        best_orc_mask = np.zeros_like(case.gt_mask)
        best_orc_prompt = "none"
        for ptag in prompt_order:
            om, oiou, _ = select_oracle_upper_bound_diagnostic(prompt_regions[ptag], case.gt_mask)
            if oiou > best_orc_iou:
                best_orc_iou = oiou
                best_orc_mask = om
                best_orc_prompt = ptag
        oracle_diag_rows.append(
            {
                "case_id": case.case_id,
                "domain": case.domain,
                "equiv_parent_id": case.equiv_parent_id,
                "oracle_prompt": best_orc_prompt,
                "oracle_gt_iou": max(0.0, best_orc_iou),
                "oracle_dn_defect": continuous_dn_defect(best_orc_mask, case.fold_n),
            }
        )

        gt_q = exact_q_lattice_dihedral_defect(case.gt_mask, case.lattice_subgroup)
        pred_q = exact_q_lattice_dihedral_defect(pred_mask, case.lattice_subgroup)
        gt_dx_f = Fraction(gt_q["centroid_dx_q"])
        gt_dy_f = Fraction(gt_q["centroid_dy_q"])
        pr_dx_f = Fraction(pred_q["centroid_dx_q"])
        pr_dy_f = Fraction(pred_q["centroid_dy_q"])
        shift_dx_q = pr_dx_f - gt_dx_f
        shift_dy_q = pr_dy_f - gt_dy_f
        centroid_shift_vs_gt_px = round(math.hypot(float(shift_dx_q), float(shift_dy_q)), 4)
        gt_dn = continuous_dn_defect(case.gt_mask, case.fold_n)
        pred_dn = continuous_dn_defect(pred_mask, case.fold_n)
        gt_harm = radial_harmonic_and_vertices(case.gt_mask, case.fold_n)
        pred_harm = radial_harmonic_and_vertices(pred_mask, case.fold_n)

        results.append(
            {
                "case_id": case.case_id,
                "domain": case.domain,
                "symmetry_group": case.symmetry_group,
                "fold_n": case.fold_n,
                "lattice_subgroup": case.lattice_subgroup,
                "selection_protocol": "zero_oracle_blind_foreground_v1",
                "selected_prompt": selected_prompt,
                "prompt_ious": prompt_ious,
                "prompt_blind_telemetry": prompt_blind_meta,
                "png_rel_path": case.png_rel_path,
                "equiv_parent_id": case.equiv_parent_id,
                "rotation_construction": case.rotation_construction,
                "sam31_region_count": reg_cnt,
                "sam31_gt_iou": gt_iou,
                "gt_exact_q": gt_q,
                "sam31_exact_q": pred_q,
                "centroid_shift_vs_gt_dx_q": f"{shift_dx_q.numerator}/{shift_dx_q.denominator}",
                "centroid_shift_vs_gt_dy_q": f"{shift_dy_q.numerator}/{shift_dy_q.denominator}",
                "centroid_shift_vs_gt_px": centroid_shift_vs_gt_px,
                "gt_dn_defect": gt_dn,
                "sam31_dn_defect": pred_dn,
                "symmetry_breaking_delta_dn": round(pred_dn - gt_dn, 6),
                "gt_harmonics": gt_harm,
                "sam31_harmonics": pred_harm,
            }
        )

    # Compute exact-Q 90-degree rotation equivariance defect on paired cases
    equiv_checks: list[dict[str, Any]] = []
    for case in cases:
        if case.equiv_parent_id is None:
            continue
        parent_case = cases_by_id[case.equiv_parent_id]
        p_mask = pred_masks_by_id[case.equiv_parent_id]
        r_mask = pred_masks_by_id[case.case_id]
        rot_k1 = np.rot90(p_mask, k=1)
        rot_k3 = np.rot90(p_mask, k=3)
        xor1 = int(np.sum((rot_k1 > 0) ^ (r_mask > 0)))
        xor3 = int(np.sum((rot_k3 > 0) ^ (r_mask > 0)))
        best_xor = min(xor1, xor3)
        denom = max(1, 2 * max(int(p_mask.sum()), int(r_mask.sum())))
        eq_q = Fraction(best_xor, denom)
        p_gt_area = int(parent_case.gt_mask.sum())
        r_gt_area = int(case.gt_mask.sum())
        equiv_checks.append(
            {
                "parent_id": case.equiv_parent_id,
                "rotated_id": case.case_id,
                "symmetry_group": case.symmetry_group,
                "rotation_construction": case.rotation_construction,
                "exact_pixel_lattice_bijection": case.rotation_construction == "exact_pixel_rot90",
                "parent_gt_area_px": p_gt_area,
                "rotated_gt_area_px": r_gt_area,
                "gt_area_delta_px": r_gt_area - p_gt_area,
                "exact_q_equivariance_defect": f"{eq_q.numerator}/{eq_q.denominator}",
                "exact_q_equivariance_defect_float": round(float(eq_q), 6),
            }
        )

    def _mean(vals: list[float]) -> float:
        return round(sum(vals) / max(1, len(vals)), 6)

    bayt_rows = [r for r in results if r["domain"] == "bayt_al_hikma" and r["equiv_parent_id"] is None]
    frac_rows = [r for r in results if r["domain"] == "fractals" and r["equiv_parent_id"] is None]
    null_rows = [r for r in results if r["domain"] == "random_null"]

    per_prompt_breakdown: dict[str, Any] = {}
    for ptag in prompt_order:
        prows = per_prompt_case_rows[ptag]
        p_bayt = [r for r in prows if r["domain"] == "bayt_al_hikma" and r["equiv_parent_id"] is None]
        p_frac = [r for r in prows if r["domain"] == "fractals" and r["equiv_parent_id"] is None]
        p_null = [r for r in prows if r["domain"] == "random_null"]
        empty_ids = [r["case_id"] for r in prows if r["empty_mask"]]
        inv_ids = [r["case_id"] for r in prows if r["background_inverted"]]
        low_iou_024_ids = [r["case_id"] for r in prows if r["gt_iou"] <= 0.024]
        low_iou_010_ids = [r["case_id"] for r in prows if r["gt_iou"] < 0.10]
        sel_ids = [r["case_id"] for r in results if r["selected_prompt"] == ptag]
        per_prompt_breakdown[ptag] = {
            "total_cases": len(prows),
            "empty_mask_count": len(empty_ids),
            "empty_mask_case_ids": empty_ids,
            "background_inverted_count": len(inv_ids),
            "background_inverted_case_ids": inv_ids,
            "low_iou_le_0p024_count": len(low_iou_024_ids),
            "low_iou_le_0p024_case_ids": low_iou_024_ids,
            "low_iou_lt_0p10_count": len(low_iou_010_ids),
            "low_iou_lt_0p10_case_ids": low_iou_010_ids,
            "selected_by_blind_protocol_count": len(sel_ids),
            "selected_by_blind_protocol_case_ids": sel_ids,
            "bayt_al_hikma": {
                "count": len(p_bayt),
                "mean_gt_iou": _mean([r["gt_iou"] for r in p_bayt]),
                "mean_sam31_dn_defect": _mean([r["sam31_dn_defect"] for r in p_bayt]),
            },
            "fractals": {
                "count": len(p_frac),
                "mean_gt_iou": _mean([r["gt_iou"] for r in p_frac]),
                "mean_sam31_dn_defect": _mean([r["sam31_dn_defect"] for r in p_frac]),
            },
            "random_null": {
                "count": len(p_null),
                "mean_gt_iou": _mean([r["gt_iou"] for r in p_null]),
                "mean_sam31_dn_defect": _mean([r["sam31_dn_defect"] for r in p_null]),
            },
        }

    orc_bayt = [r for r in oracle_diag_rows if r["domain"] == "bayt_al_hikma" and r["equiv_parent_id"] is None]
    orc_frac = [r for r in oracle_diag_rows if r["domain"] == "fractals" and r["equiv_parent_id"] is None]
    orc_null = [r for r in oracle_diag_rows if r["domain"] == "random_null"]
    blind_vs_oracle_diffs = [
        r["case_id"]
        for r, o in zip(results, oracle_diag_rows)
        if r["selected_prompt"] != o["oracle_prompt"] or abs(r["sam31_gt_iou"] - o["oracle_gt_iou"]) > 1e-6
    ]

    summary = {
        "schema": "meta_sam31_geometric_portal_arm_c.v2",
        "selection_protocol": "zero_oracle_blind_foreground_v1",
        "case_count": len(results),
        "bayt_al_hikma_summary": {
            "count": len(bayt_rows),
            "mean_gt_iou": _mean([r["sam31_gt_iou"] for r in bayt_rows]),
            "mean_gt_dn_defect": _mean([r["gt_dn_defect"] for r in bayt_rows]),
            "mean_sam31_dn_defect": _mean([r["sam31_dn_defect"] for r in bayt_rows]),
            "mean_gt_exact_q_defect": _mean([r["gt_exact_q"]["exact_q_defect_float"] for r in bayt_rows]),
            "mean_sam31_exact_q_defect": _mean([r["sam31_exact_q"]["exact_q_defect_float"] for r in bayt_rows]),
            "mean_sam31_harmonic_leak": _mean([r["sam31_harmonics"]["harmonic_leak"] for r in bayt_rows]),
            "mean_centroid_shift_vs_gt_px": _mean([r["centroid_shift_vs_gt_px"] for r in bayt_rows]),
        },
        "fractals_summary": {
            "count": len(frac_rows),
            "mean_gt_iou": _mean([r["sam31_gt_iou"] for r in frac_rows]),
            "mean_gt_dn_defect": _mean([r["gt_dn_defect"] for r in frac_rows]),
            "mean_sam31_dn_defect": _mean([r["sam31_dn_defect"] for r in frac_rows]),
            "mean_gt_exact_q_defect": _mean([r["gt_exact_q"]["exact_q_defect_float"] for r in frac_rows]),
            "mean_sam31_exact_q_defect": _mean([r["sam31_exact_q"]["exact_q_defect_float"] for r in frac_rows]),
            "mean_sam31_harmonic_leak": _mean([r["sam31_harmonics"]["harmonic_leak"] for r in frac_rows]),
            "mean_centroid_shift_vs_gt_px": _mean([r["centroid_shift_vs_gt_px"] for r in frac_rows]),
        },
        "random_null_summary": {
            "count": len(null_rows),
            "mean_gt_iou": _mean([r["sam31_gt_iou"] for r in null_rows]),
            "mean_gt_dn_defect": _mean([r["gt_dn_defect"] for r in null_rows]),
            "mean_sam31_dn_defect": _mean([r["sam31_dn_defect"] for r in null_rows]),
            "mean_sam31_harmonic_leak": _mean([r["sam31_harmonics"]["harmonic_leak"] for r in null_rows]),
        },
        "per_prompt_breakdown": per_prompt_breakdown,
        "oracle_upper_bound_diagnostic": {
            "note": "Non-primary diagnostic upper bound only; NOT used for primary metrics or KG11.",
            "bayt_al_hikma_mean_gt_iou": _mean([r["oracle_gt_iou"] for r in orc_bayt]),
            "fractals_mean_gt_iou": _mean([r["oracle_gt_iou"] for r in orc_frac]),
            "random_null_mean_gt_iou": _mean([r["oracle_gt_iou"] for r in orc_null]),
            "random_null_mean_dn_defect": _mean([r["oracle_dn_defect"] for r in orc_null]),
            "cases_differing_from_blind_selector": blind_vs_oracle_diffs,
        },
        "symmetry_separation_vs_null": {
            "bayt_vs_null_dn_ratio": round(
                _mean([r["sam31_dn_defect"] for r in null_rows])
                / max(1e-6, _mean([r["sam31_dn_defect"] for r in bayt_rows])),
                3,
            ),
            "bayt_strictly_more_symmetric_than_null": (
                _mean([r["sam31_dn_defect"] for r in bayt_rows])
                < _mean([r["sam31_dn_defect"] for r in null_rows])
            ),
            "exact_zero_symmetry_breaking_observed": all(
                r["sam31_exact_q"]["exact_q_defect_float"] == 0.0 for r in bayt_rows
            ),
        },
        "equivariance_90deg_checks": equiv_checks,
        "api_accounting": {
            "total_cost_usd": store.total_cached_cost_usd(),
            "sam31_calls": len(store.entries()),
            "median_latency_ms": round(statistics.median(latencies_ms), 2) if latencies_ms else 0.0,
        },
        "cases": results,
    }
    return {
        "deterministic": summary,
        "deterministic_sha256": sha256_bytes(canonical_json_bytes(summary)),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Arm C: sam-3.1 Geometric & Fractal Symmetry Portal")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--offline", action="store_true")
    mode.add_argument("--live", action="store_true")
    parser.add_argument("--max-budget-usd", type=float, default=2.0)
    parser.add_argument("--json-deterministic", action="store_true")
    parser.add_argument("--materialize-assets", action="store_true")
    parser.add_argument("--write-output", type=str, default=None)
    args = parser.parse_args()

    res = run_geometric_portal(
        live=bool(args.live),
        max_budget_usd=float(args.max_budget_usd),
        save_assets=bool(args.materialize_assets),
    )
    if args.write_output:
        save_json_pretty_lf(Path(args.write_output), res)
    if args.json_deterministic:
        sys.stdout.write(canonical_json_bytes(res["deterministic"]).decode("utf-8"))
    else:
        det = res["deterministic"]
        sys.stdout.write(
            json.dumps(
                {
                    "deterministic_sha256": res["deterministic_sha256"],
                    "selection_protocol": det["selection_protocol"],
                    "bayt_al_hikma_summary": det["bayt_al_hikma_summary"],
                    "fractals_summary": det["fractals_summary"],
                    "random_null_summary": det["random_null_summary"],
                    "per_prompt_breakdown": det["per_prompt_breakdown"],
                    "oracle_upper_bound_diagnostic": det["oracle_upper_bound_diagnostic"],
                    "symmetry_separation_vs_null": det["symmetry_separation_vs_null"],
                    "equivariance_90deg_checks": det["equivariance_90deg_checks"],
                    "api_accounting": det["api_accounting"],
                },
                indent=2,
                sort_keys=True,
            )
            + "\n"
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
