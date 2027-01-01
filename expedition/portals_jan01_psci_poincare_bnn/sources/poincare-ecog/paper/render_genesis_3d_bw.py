#!/usr/bin/env python3
"""
Pure Black-and-White (#000000 on #FFFFFF, zero gray) 3D Perspective Hidden-Surface
Vector Renderer for Method2_Spectral_Ball_Paper.tex.
"""

import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon


def make_camera(azim_deg=-52.0, elev_deg=22.0, cam_dist=11.0):
    az = math.radians(azim_deg)
    el = math.radians(elev_deg)
    cx = cam_dist * math.cos(el) * math.cos(az)
    cy = cam_dist * math.cos(el) * math.sin(az)
    cz = cam_dist * math.sin(el)
    cam_pos = np.array([cx, cy, cz], dtype=float)

    fwd = -cam_pos / np.linalg.norm(cam_pos)
    up_world = np.array([0.0, 0.0, 1.0])
    right = np.cross(fwd, up_world)
    right /= np.linalg.norm(right)
    up = np.cross(right, fwd)
    up /= np.linalg.norm(up)

    def project(pts):
        p = np.asarray(pts, dtype=float)
        rel = p - cam_pos
        z_cam = np.tensordot(rel, fwd, axes=([-1], [0]))
        x_cam = np.tensordot(rel, right, axes=([-1], [0]))
        y_cam = np.tensordot(rel, up, axes=([-1], [0]))
        scale = cam_dist / np.maximum(z_cam, 0.5)
        return x_cam * scale, y_cam * scale, z_cam

    return project, cam_pos


def add_quad_mesh(quads_list, X, Y, Z, lw=0.6, hatch_back=False, cam_pos=None):
    m, n = X.shape
    light_dir = np.array([0.45, -0.55, 0.70])
    light_dir /= np.linalg.norm(light_dir)
    for i in range(m - 1):
        for j in range(n - 1):
            p0 = np.array([X[i, j], Y[i, j], Z[i, j]])
            p1 = np.array([X[i + 1, j], Y[i + 1, j], Z[i + 1, j]])
            p2 = np.array([X[i + 1, j + 1], Y[i + 1, j + 1], Z[i + 1, j + 1]])
            p3 = np.array([X[i, j + 1], Y[i, j + 1], Z[i, j + 1]])
            normal = np.cross(p1 - p0, p3 - p0)
            norm_len = np.linalg.norm(normal)
            shade_lines = False
            if hatch_back and norm_len > 1e-9:
                normal_u = normal / norm_len
                if cam_pos is not None:
                    center = 0.25 * (p0 + p1 + p2 + p3)
                    if np.dot(normal_u, cam_pos - center) < 0:
                        normal_u = -normal_u
                if np.dot(normal_u, light_dir) < 0.02:
                    shade_lines = True
            quads_list.append((np.array([p0, p1, p2, p3]), lw, shade_lines))


def render_quads(ax, project, quads_list):
    scored = []
    for pts4, lw, shade_lines in quads_list:
        x2, y2, zc = project(pts4)
        depth = float(np.mean(zc))
        scored.append((depth, x2, y2, lw, shade_lines))
    scored.sort(key=lambda item: item[0], reverse=True)

    for _, x2, y2, lw, shade_lines in scored:
        xy = np.column_stack([x2, y2])
        poly = Polygon(
            xy,
            closed=True,
            facecolor="#FFFFFF",
            edgecolor="#000000",
            linewidth=lw,
            joinstyle="round",
            alpha=1.0,
        )
        ax.add_patch(poly)
        if shade_lines:
            mx0 = 0.5 * (xy[0] + xy[1])
            mx1 = 0.5 * (xy[3] + xy[2])
            ax.plot([mx0[0], mx1[0]], [mx0[1], mx1[1]], color="#000000", lw=0.40)


def draw_polyline_3d(ax, project, pts, lw=1.0, ls="-", zorder=None):
    x2, y2, _ = project(pts)
    kwargs = dict(color="#000000", lw=lw, ls=ls, solid_capstyle="round")
    if zorder is not None:
        kwargs["zorder"] = zorder
    ax.plot(x2, y2, **kwargs)


def build_panel_a(ax):
    """
    (a) 3D Prime-Braced Waveguide Resonator (Cutaway open directly toward camera).
    Camera at azim=-52 deg, elev=22 deg -> cy < 0, cz > 0 -> in (Y,Z)=(cos th, sin th),
    camera direction in YZ plane is atan2(cz, cy) ~ +153 deg.
    So leaving theta in [95 deg, 205 deg] open cuts away the exact front-upper wall!
    """
    project, cam_pos = make_camera(azim_deg=-52.0, elev_deg=22.0, cam_dist=11.2)
    quads = []

    L = 2.02
    R = 0.96

    # 1. Cutaway cylindrical shell: theta from -155 deg (205 deg) up to +95 deg (leaves front-upper open!)
    u_vals = np.linspace(-L, L, 23)
    th_vals = np.linspace(math.radians(-155), math.radians(95), 26)
    U, TH = np.meshgrid(u_vals, th_vals, indexing="ij")
    add_quad_mesh(quads, U, R * np.cos(TH), R * np.sin(TH), lw=0.55, hatch_back=True, cam_pos=cam_pos)

    # 2. Full end-cap collars at X = -L and X = +L + central belt at X = 0 (open across cutaway on X=0)
    th_full = np.linspace(0, 2 * math.pi, 41)
    for x0 in (-L, L):
        u_cap = np.linspace(x0 - 0.055, x0 + 0.055, 2)
        UC, THC = np.meshgrid(u_cap, th_full, indexing="ij")
        add_quad_mesh(quads, UC, (R + 0.05) * np.cos(THC), (R + 0.05) * np.sin(THC),
                      lw=0.72, hatch_back=False, cam_pos=cam_pos)

    u_belt = np.linspace(-0.07, 0.07, 3)
    UB, THB = np.meshgrid(u_belt, th_vals, indexing="ij")
    add_quad_mesh(quads, UB, (R + 0.06) * np.cos(THB), (R + 0.06) * np.sin(THB),
                  lw=0.72, hatch_back=True, cam_pos=cam_pos)

    # 3. 3D Arched Prime-Ligament Vaults (ln 2, ln 3, ln 5/7 spans) vaulting over top of resonator
    prime_arches = [
        (-1.72, -0.90, 0.50, math.radians(10)),
        (-1.12,  0.16, 0.72, math.radians(-8)),
        (-0.32,  1.56, 0.94, math.radians(6)),
    ]
    for xa, xb, h_arch, tilt in prime_arches:
        t_param = np.linspace(0.0, math.pi, 19)
        w_param = np.linspace(-0.065, 0.065, 3)
        TP, WP = np.meshgrid(t_param, w_param, indexing="ij")
        x_arch = 0.5 * (xa + xb) - 0.5 * (xb - xa) * np.cos(TP)
        r_arch = R + h_arch * np.sin(TP)
        y_arch = r_arch * math.sin(tilt) + WP * math.cos(tilt)
        z_arch = r_arch * math.cos(tilt) - WP * math.sin(tilt)
        add_quad_mesh(quads, x_arch, y_arch, z_arch, lw=0.75, hatch_back=True, cam_pos=cam_pos)

    render_quads(ax, project, quads)

    # 4. Interior central longitudinal axis + central horizon anchor spokes (visible cleanly through cutaway!)
    axis_pts = np.array([[-L, 0.0, 0.0], [L, 0.0, 0.0]])
    draw_polyline_3d(ax, project, axis_pts, lw=1.1, ls="--")
    for ang_deg in (0, 90, 180, 270):
        a = math.radians(ang_deg)
        spoke = np.array([[0.0, 0.0, 0.0], [0.0, R * math.cos(a), R * math.sin(a)]])
        draw_polyline_3d(ax, project, spoke, lw=1.15, ls="-")
    # Dashed front-arc completion of central ring
    th_open = np.linspace(math.radians(95), math.radians(205), 25)
    ring_open = np.column_stack([np.zeros_like(th_open), R * np.cos(th_open), R * np.sin(th_open)])
    draw_polyline_3d(ax, project, ring_open, lw=0.85, ls=":")
    cx0, cy0, _ = project(np.array([[0.0, 0.0, 0.0]]))
    ax.scatter(cx0, cy0, s=22, color="#000000", zorder=10)

    # 5. Method-2 inscribed 3D regular polygons inside front circular divisor-wave aperture (X = -L)
    for d_sides, rad_scale, lw_poly in ((3, 0.60, 1.0), (4, 0.79, 1.05), (5, 0.96, 1.2)):
        angs = [math.pi / 2 + 2 * math.pi * k / d_sides for k in range(d_sides + 1)]
        poly_pts = np.array([[-L, rad_scale * R * math.cos(a), rad_scale * R * math.sin(a)] for a in angs])
        draw_polyline_3d(ax, project, poly_pts, lw=lw_poly, ls="-")
    fx0, fy0, _ = project(np.array([[-L, 0.0, 0.0]]))
    ax.scatter(fx0, fy0, s=20, color="#000000", zorder=10)

    # Crisp pure-black annotations with generous padding inside [-2.95, 2.95] x [-2.25, 2.48]
    ax.text(0.15, 2.08, "3D prime-ligament vaults ($\\ell = m\\ln p$)",
            fontsize=8.3, fontweight="bold", ha="center", va="bottom", color="#000000")

    ax.text(-1.82, -1.28, "Divisor-wave $\\widetilde{\\Psi}(s)$ &\nMethod 2 aperture ($u=-L$)",
            fontsize=7.8, ha="center", va="top", color="#000000")

    ax.text(0.12, -1.66, "Central horizon anchor ($u=0$)",
            fontsize=7.8, ha="center", va="top", color="#000000")

    ax.text(2.26, -1.66, "Boundary $+L$",
            fontsize=7.8, ha="center", va="top", color="#000000")

    ax.set_title("(a) 3D Prime-Braced Waveguide Resonator", fontsize=9.5, fontweight="bold", pad=7, color="#000000")
    ax.set_xlim(-2.95, 2.95)
    ax.set_ylim(-2.22, 2.48)
    ax.set_box_aspect(0.80)


def build_panel_b(ax):
    """
    (b) 3D Cayley Unit Contraction Sphere (||S_L|| < 1) Enclosing Certified 130-Digit Metric Ball.
    """
    project, cam_pos = make_camera(azim_deg=-38.0, elev_deg=21.0, cam_dist=10.8)

    R_outer = 1.62

    # 1. Wireframe meridians/parallels of outer Cayley unit sphere
    for lat_deg in (-60, -30, 0, 30, 60):
        lat = math.radians(lat_deg)
        lons = np.linspace(0, 2 * math.pi, 121)
        pts = np.column_stack([
            R_outer * math.cos(lat) * np.cos(lons),
            R_outer * math.cos(lat) * np.sin(lons),
            np.full_like(lons, R_outer * math.sin(lat)),
        ])
        draw_polyline_3d(ax, project, pts, lw=0.55 if lat_deg != 0 else 0.95,
                         ls="--" if lat_deg != 0 else "-.")

    for lon_deg in (0, 45, 90, 135):
        lon = math.radians(lon_deg)
        lats = np.linspace(0, 2 * math.pi, 121)
        pts = np.column_stack([
            R_outer * np.cos(lats) * np.cos(lon),
            R_outer * np.cos(lats) * np.sin(lon),
            R_outer * np.sin(lats),
        ])
        draw_polyline_3d(ax, project, pts, lw=0.55, ls="--")

    # 2. Solid 3D Certified Inner Metric Ball + Outer Cutaway Spherical Bowl
    quads = []

    phi_shell = np.linspace(math.radians(-90), math.radians(-14), 11)
    th_shell = np.linspace(0, 2 * math.pi, 37)
    PHS, THS = np.meshgrid(phi_shell, th_shell, indexing="ij")
    add_quad_mesh(
        quads,
        R_outer * np.cos(PHS) * np.cos(THS),
        R_outer * np.cos(PHS) * np.sin(THS),
        R_outer * np.sin(PHS),
        lw=0.5,
        hatch_back=True,
        cam_pos=cam_pos,
    )

    ball_c = np.array([0.30, 0.24, 0.34])
    R_ball = 0.42
    phi_b = np.linspace(-0.5 * math.pi, 0.5 * math.pi, 15)
    th_b = np.linspace(0, 2 * math.pi, 29)
    PHB, THB = np.meshgrid(phi_b, th_b, indexing="ij")
    add_quad_mesh(
        quads,
        ball_c[0] + R_ball * np.cos(PHB) * np.cos(THB),
        ball_c[1] + R_ball * np.cos(PHB) * np.sin(THB),
        ball_c[2] + R_ball * np.sin(PHB),
        lw=0.65,
        hatch_back=True,
        cam_pos=cam_pos,
    )

    render_quads(ax, project, quads)

    # 3. Bold outer silhouette circle of the 3D Cayley Unit Sphere
    ang_sil = np.linspace(0, 2 * math.pi, 181)
    d_cam = np.linalg.norm(cam_pos)
    r_app = R_outer * d_cam / math.sqrt(d_cam ** 2 - R_outer ** 2)
    ax.plot(r_app * np.cos(ang_sil), r_app * np.sin(ang_sil), color="#000000", lw=1.75)

    # 4. Clear 3D radial gap arrow in plane perpendicular to view direction (right-upward to outer rim!)
    xb_c, yb_c, _ = project(ball_c)
    ang_gap = math.radians(34)
    p_start = (xb_c + (R_ball + 0.03) * math.cos(ang_gap), yb_c + (R_ball + 0.03) * math.sin(ang_gap))
    # Ray intersection with outer silhouette circle of radius r_app centered at (0,0)
    # Solve |(p_start) + t*(cos, sin)|^2 = r_app^2
    dx, dy = math.cos(ang_gap), math.sin(ang_gap)
    b_coef = 2 * (p_start[0] * dx + p_start[1] * dy)
    c_coef = p_start[0] ** 2 + p_start[1] ** 2 - (r_app - 0.03) ** 2
    t_hit = (-b_coef + math.sqrt(max(0.0, b_coef ** 2 - 4 * c_coef))) / 2.0
    p_end = (p_start[0] + t_hit * dx, p_start[1] + t_hit * dy)
    ax.annotate(
        "",
        xy=p_end,
        xytext=p_start,
        arrowprops=dict(arrowstyle="<->", color="#000000", lw=1.35),
        zorder=15,
    )

    # 5. Ejected off-line 3D wireframe sphere outside ||S_L|| = 1
    off_c = np.array([1.46, 1.04, -0.78])
    R_off = 0.23
    for lat_d in (-35, 0, 35):
        la = math.radians(lat_d)
        lo = np.linspace(0, 2 * math.pi, 61)
        pts_o = np.column_stack([
            off_c[0] + R_off * math.cos(la) * np.cos(lo),
            off_c[1] + R_off * math.cos(la) * np.sin(lo),
            np.full_like(lo, off_c[2] + R_off * math.sin(la)),
        ])
        draw_polyline_3d(ax, project, pts_o, lw=0.75, ls="--")
    for lon_d in (0, 90):
        lo = math.radians(lon_d)
        la = np.linspace(0, 2 * math.pi, 61)
        pts_o = np.column_stack([
            off_c[0] + R_off * np.cos(la) * math.cos(lo),
            off_c[1] + R_off * np.cos(la) * math.sin(lo),
            off_c[2] + R_off * np.sin(la),
        ])
        draw_polyline_3d(ax, project, pts_o, lw=0.75, ls="--")

    # Crisp pure-black labels
    ax.text(-0.45, 1.88, "3D Cayley unit sphere $\\|S_M\\| = 1$",
            fontsize=8.3, fontweight="bold", ha="center", va="bottom", color="#000000")

    ax.text(xb_c - 0.36, yb_c + 0.36,
            "Certified 3D ball\n($r < 10^{-130}$)",
            fontsize=8.0, fontweight="bold", ha="right", va="bottom", color="#000000",
            bbox=dict(boxstyle="round,pad=0.14", facecolor="#FFFFFF", edgecolor="none", alpha=1.0))

    ax.text(0.5 * (p_start[0] + p_end[0]) + 0.08, 0.5 * (p_start[1] + p_end[1]) - 0.22,
            "3D gap $> 0$",
            fontsize=8.0, fontweight="bold", ha="left", va="center", color="#000000",
            bbox=dict(boxstyle="round,pad=0.12", facecolor="#FFFFFF", edgecolor="none", alpha=1.0))

    xo_c, yo_c, _ = project(off_c)
    ax.text(xo_c - 0.05, yo_c - 0.34,
            "Ejected off-line ball\n($\\|S_M\\| > 1$)",
            fontsize=7.8, ha="center", va="top", color="#000000")

    ax.set_title("(b) 3D Cayley Sphere & Certified Metric Ball", fontsize=9.5, fontweight="bold", pad=7, color="#000000")
    ax.set_xlim(-2.95, 2.95)
    ax.set_ylim(-2.22, 2.48)
    ax.set_box_aspect(0.80)


def main():
    plt.rcParams["font.family"] = "serif"
    plt.rcParams["font.serif"] = ["Liberation Serif", "Nimbus Roman", "TeX Gyre Termes", "DejaVu Serif"]
    plt.rcParams["mathtext.fontset"] = "stix"
    plt.rcParams["pdf.fonttype"] = 42
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.35), facecolor="#FFFFFF")
    fig.subplots_adjust(left=0.015, right=0.985, bottom=0.02, top=0.91, wspace=0.05)

    build_panel_a(ax1)
    build_panel_b(ax2)

    for ax in (ax1, ax2):
        for spine in ax.spines.values():
            spine.set_visible(True)
            spine.set_edgecolor("#000000")
            spine.set_linewidth(0.9)
        ax.set_xticks([])
        ax.set_yticks([])
        ax.set_facecolor("#FFFFFF")

    out_pdf = str(Path(__file__).resolve().parent / "genesis_3d_final_render.pdf")
    fig.savefig(out_pdf, format="pdf", facecolor="#FFFFFF", edgecolor="none")
    plt.close(fig)
    print("Saved:", out_pdf)


if __name__ == "__main__":
    main()
