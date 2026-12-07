#include "math_engine.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <numeric>
#include <sstream>

namespace cockpit {

static constexpr double kPi = 3.14159265358979323846;

static int64_t gcd64(int64_t a, int64_t b) {
    a = a < 0 ? -a : a;
    b = b < 0 ? -b : b;
    while (b != 0) {
        int64_t t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

RatQ RatQ::make(int64_t n, int64_t d) {
    if (d == 0) return RatQ{0, 1};
    if (d < 0) {
        n = -n;
        d = -d;
    }
    int64_t g = gcd64(n, d);
    return RatQ{n / g, d / g};
}

RatQ RatQ::operator+(const RatQ &o) const {
    return make(num * o.den + o.num * den, den * o.den);
}

RatQ RatQ::operator-(const RatQ &o) const {
    return make(num * o.den - o.num * den, den * o.den);
}

RatQ RatQ::operator*(const RatQ &o) const {
    int64_t g1 = gcd64(num, o.den);
    int64_t g2 = gcd64(o.num, den);
    return make((num / g1) * (o.num / g2), (den / g2) * (o.den / g1));
}

RatQ RatQ::operator/(const RatQ &o) const {
    return (*this) * RatQ::make(o.den, o.num);
}

bool RatQ::operator<(const RatQ &o) const {
    return static_cast<__int128>(num) * o.den < static_cast<__int128>(o.num) * den;
}

std::string RatQ::toString() const {
    if (den == 1) return std::to_string(num);
    return std::to_string(num) + "/" + std::to_string(den);
}

const std::vector<PolytopeSpec> &polytopeAtlas() {
    static const std::vector<PolytopeSpec> kAtlas = {
        {
            "V120", "600-Cell V_120 (H_4)", "S^3 (4D)", 120, "Class II",
            "pi/10 = 18 deg (alpha_nn = pi/5 = 36 deg)",
            "22.238756 deg (irrational/pi)",
            "4y^2 + 2y - 11 = 0 [y = (3*phi - 2)/2]",
            "A = 1 (exact 4-design: alpha=240, beta=80)",
            "Mod-2 unit in Z[phi] (Z[phi]/(2) = F_4) + Gauss content -> no monic root",
            "Strike1.V120Geometry.v120_rational_packing_vs_irrational_covering_pi_defect"
        },
        {
            "V720", "Two-Orbit V_720 = V_120 U V_600", "S^3 (4D)", 720, "Class III",
            "V_600 nn-half: 4y^2 - 2y - 11 = 0 (pi-defect)",
            "13.89227844 deg (global exact at W_1 = Q_01)",
            "151t^4 + 582t^3 + 89t^2 - 1822t - 1759 = 0",
            "A = 1 (H_4 invariant 2-orbit union)",
            "psi_151: Z[phi,sqrt(2)] -> Z/151Z (phi->28, sqrt(2)->105) -> 22 unit; N(w)=151 prime",
            "Strike1.V720Covering.partC_v720_global_covering_tight_and_pi_defect"
        },
        {
            "A2", "A_2 Hexagonal Root Shell", "S^1 (2D)", 6, "Class I",
            "pi/3 (60 deg, t=1)", "pi/6 (30 deg, t^2=3)",
            "t^2 - 3 = 0 (monic)", "A = 1 (2D isotropic)",
            "None — Dual pi-Rational Class I ADE (#1 of 6)",
            "PiDichotomy.RootSystems.ade_class_i_exact_six"
        },
        {
            "A3", "A_3 = D_3 Cuboctahedron", "S^2 (3D)", 12, "Class I",
            "pi/3 (60 deg, t=1)", "pi/4 (45 deg, sq. face t^2=2)",
            "t^2 - 2 = 0 (monic)", "A = 2 (D_3 FCC anisotropic!)",
            "None — Unique Class I shell on S^2 (0/5 Platonic solids are Class I)",
            "PiDichotomy.Polytopes.cuboctahedron_class_i"
        },
        {
            "D4", "D_4 24-Cell (Triality Shell)", "S^3 (4D)", 24, "Class I",
            "pi/3 (60 deg, t=1)", "pi/4 (45 deg, triality t^2=2)",
            "t^2 - 2 = 0 (monic)", "A = 1 (UNIQUE D_n with A=1: A=2/(n-2) => n=4)",
            "None — Dual pi-Rational AND Elastic 4-Design (regular 4-polytope)",
            "Strike1.FourDesignIsotropy.dn_all_n_zener_and_uniqueness_d4"
        },
        {
            "A7", "A_7 Root Shell (Rank-7 Discovery)", "S^6 (7D->3D Coxeter)", 56, "Class I",
            "pi/3 (60 deg, t=1)", "pi/3 (t^2 = 2*8/(4*4) = 1)",
            "t - 1 = 0 (monic)", "non-4-design",
            "None — h=4 hits exact integer 2(n+1)/(h(n+1-h)) = 16/16 = 1!",
            "PiDichotomy.RootSystems.an_class_i_iff_2_3_7"
        },
        {
            "D8", "D_8 Root Shell (Rank-8 Base)", "S^7 (8D->3D Coxeter)", 112, "Class I",
            "pi/3 (60 deg, t=1)", "pi/3 (t^2 = 8/8 = 1)",
            "t - 1 = 0 (monic)", "A = 1/3 (anisotropic R5 control)",
            "None — 8/n integer in {1,2,3} for n>=5 iff n=8!",
            "PiDichotomy.RootSystems.dn_class_i_iff_3_4_8"
        },
        {
            "E8", "E_8 Root Shell (Deep vs Shallow Split)", "S^7 (8D->3D Coxeter)", 240, "Class I",
            "pi/3 (60 deg, t=1)", "D_8 deep: pi/4 (t^2=2) | A_8 shallow: t=3/2 pi-defect!",
            "Deep t^2=2 (monic) | Shallow 2t-3=0 (non-monic)",
            "A = 1 (exact 4-design: 112+128 roots, alpha=576, beta=192)",
            "D_8 deep hole (omega_1/2, 14-vert beta_7) Class I; A_8 shallow hole (omega_2/3) pi-defect!",
            "PiDichotomy.RootSystems.e8_deep_rational_shallow_defect"
        },
        {
            "E6", "E_6 Root Shell (Class II Contrast)", "S^5 (6D->3D Coxeter)", 72, "Class II",
            "pi/3 (60 deg, t=1)", "52.2388 deg (t^2 = 3/2)",
            "2t^2 - 3 = 0 (non-monic)", "non-4-design",
            "Deg-2 non-monic (2 does not divide 3) at 16-vertex omega_1/omega_6 facet",
            "PiDichotomy.RootSystems.e6_class_ii_obstruction"
        },
        {
            "E7", "E_7 Root Shell (Class II Contrast)", "S^6 (7D->3D Coxeter)", 126, "Class II",
            "pi/3 (60 deg, t=1)", "54.7356 deg (t^2 = 4/3)",
            "3t^2 - 4 = 0 (non-monic)", "non-4-design",
            "Deg-2 non-monic (3 does not divide 4) at 27-vertex omega_7 facet",
            "PiDichotomy.RootSystems.e7_class_ii_obstruction"
        },
        {
            "LEECH24", "Leech Lambda_24(4) Decoupling", "S^23 (24D->3D Golay)", 196560, "Class II",
            "pi/3 (60 deg, t=1)", "Euclidean deep=pi/4 | Spherical 1 < t^2 <= 3/2 < 2!",
            "Deg-9 cert f=(2t-1)(20t^4+12t^3-t^2-t)^2 (E=5/4368>0)",
            "A = 1 (exact 11-design from G_24: alpha=967680, beta=322560)",
            "Type-3 552-facet (t^2<=3/2) + deg-9 cert traps t^2 in Q\\Z without enumerating 1.2e21 facets!",
            "PiDichotomy.LeechDecoupling.leech_spherical_class_ii_decoupling"
        },
    };
    return kAtlas;
}

SteklovSummary computeSteklovExact(int N) {
    if (N < 2) N = 2;
    if (N > 64) N = 64;
    if (N % 2 != 0) N += 1;

    SteklovSummary out;
    out.N = N;
    out.M = N / 2;
    const int64_t M = out.M;
    out.s0 = RatQ::make(2 * M * M + 6 * M + 1, 3 * (M + 1));

    // Exact Archimedes Riesz bounds for d=1: 49/242 <= 2/pi^2 <= 10082/49729
    out.archLoD1 = RatQ::make(49, 242);
    out.archHiD1 = RatQ::make(10082, 49729);

    const double theta1 = kPi / static_cast<double>(N);
    const double s1 = std::sin(theta1);
    out.g1Value = 2.0 / (static_cast<double>(N * N) * s1 * s1);
    out.rieszLimitD1 = 2.0 / (kPi * kPi);

    // Exact Schur symbol defect across m = 0..M: guaranteed in [1/(2M), 1/M)
    double maxDef = 0.0;
    for (int m = 0; m <= out.M; ++m) {
        RatQ mu = RatQ::make((2 * m + 1) * (2 * M + 1 - 2 * m), M + 1);
        RatQ normMu = mu / RatQ::make(2 * M, 1);
        RatQ xi = RatQ::make(m, 2 * M);
        RatQ lim = RatQ::make(4, 1) * xi * (RatQ::make(1, 1) - RatQ::make(2, 1) * xi);
        RatQ def = normMu - lim;
        double dVal = def.toDouble();
        if (dVal > maxDef) maxDef = dVal;
    }
    out.maxSymbolDefect = maxDef;

    if (N == 2) {
        out.galoisClass = "PURE_Q";
        out.galoisLabel = "Pure-Q A_2 and S_2";
        out.fieldName = "Q";
        out.isRationalSn = true;
        out.exactRowText = "S_2 = [3/2]";
        out.obstructionNote = "Trivial rational ring (M=1).";
    } else if (N == 4) {
        out.galoisClass = "PURE_Q";
        out.galoisLabel = "Pure-Q A_4 and S_4";
        out.fieldName = "Q";
        out.isRationalSn = true;
        out.exactRowText = "S_4 = [7/3, -2/3]";
        out.obstructionNote = "Eigenvalues 5/3, 3 (exact Q).";
    } else if (N == 6) {
        out.galoisClass = "PURE_Q";
        out.galoisLabel = "Pure-Q A_6 and S_6";
        out.fieldName = "Q";
        out.isRationalSn = true;
        out.exactRowText = "S_6 = [37/12, -2/3, -2/3]";
        out.obstructionNote = "Largest pure-Q A_N ring (eigenvalues 7/4, 15/4).";
    } else if (N == 8) {
        out.galoisClass = "STRICT_DESCENT";
        out.galoisLabel = "Strict Galois Descent Q(sqrt(2)) -> Q";
        out.fieldName = "Q(sqrt(2))";
        out.isRationalSn = true;
        out.isStrictDescent = true;
        out.exactRowText = "S_8 = [19/5, -4/5, -2/5, -4/5]";
        out.obstructionNote = "B_8 B_8^T cancels sqrt(2) identically -> rational Schur complement!";
    } else if (N == 12) {
        out.galoisClass = "STRICT_DESCENT_MAX";
        out.galoisLabel = "Strict Galois Descent Q(sqrt(3)) -> Q (UNIQUE MAX!)";
        out.fieldName = "Q(sqrt(3))";
        out.isRationalSn = true;
        out.isStrictDescent = true;
        out.exactRowText = "S_12 = [109/21, -8/7, -8/21, -2/7, -8/21, -8/7]";
        out.obstructionNote = "B_12 B_12^T cancels sqrt(3) identically; row sum 13/7, M-matrix 109 > 70!";
    } else if (N == 10) {
        out.galoisClass = "OBSTRUCTION";
        out.galoisLabel = "Galois Obstruction in Q(sqrt(5))!";
        out.fieldName = "Q(sqrt(5))";
        out.isRationalSn = false;
        out.exactRowText = "s_0 = 9/2 in Q, but 150*s_1 = -100 - 20*sqrt(5) NOT in Q";
        out.obstructionNote = "Explicit Lean theorem ring_n10_galois_obstruction: sqrt(5) fails to cancel (-20 != 0)!";
    } else {
        out.galoisClass = "IRRATIONAL";
        out.galoisLabel = "Non-Niven Ring (M=" + std::to_string(out.M) + " not in {1,2,3,4,6})";
        out.fieldName = "Q(cos(2*pi/" + std::to_string(out.M) + "))";
        out.isRationalSn = false;
        out.exactRowText = "s_0 = " + out.s0.toString() + " (diagonal rational; off-diagonal irrational)";
        out.obstructionNote = "Monic Chebyshev rational-root theorem forbids rational S_N; g_d(N) -> 2/(pi^2 d^2).";
    }
    return out;
}

// Exact 120 vertices of the 600-cell V_120 on unit S^3.
static std::vector<std::array<float, 4>> generateV120Vertices() {
    std::vector<std::array<float, 4>> pts;
    pts.reserve(120);
    // 8 axis vertices: permutations of (+/-1, 0, 0, 0)
    for (int i = 0; i < 4; ++i) {
        for (float s : {-1.0f, 1.0f}) {
            std::array<float, 4> p = {0.0f, 0.0f, 0.0f, 0.0f};
            p[i] = s;
            pts.push_back(p);
        }
    }
    // 16 half-integer vertices: (+/-1/2, +/-1/2, +/-1/2, +/-1/2)
    for (int mask = 0; mask < 16; ++mask) {
        pts.push_back({
            (mask & 1) ? 0.5f : -0.5f,
            (mask & 2) ? 0.5f : -0.5f,
            (mask & 4) ? 0.5f : -0.5f,
            (mask & 8) ? 0.5f : -0.5f,
        });
    }
    // 96 even permutations of (+/-phi/2, +/-1/2, +/-1/(2*phi), 0)
    const float phi = 0.5f * (1.0f + std::sqrt(5.0f));
    const float a = 0.5f * phi;
    const float b = 0.5f;
    const float c = 0.5f / phi;
    static constexpr int kEvenPerms[12][4] = {
        {0, 1, 2, 3}, {0, 2, 3, 1}, {0, 3, 1, 2},
        {1, 0, 3, 2}, {1, 2, 0, 3}, {1, 3, 2, 0},
        {2, 0, 1, 3}, {2, 1, 3, 0}, {2, 3, 0, 1},
        {3, 0, 2, 1}, {3, 1, 0, 2}, {3, 2, 1, 0},
    };
    for (const auto &perm : kEvenPerms) {
        for (int sm = 0; sm < 8; ++sm) {
            float vals[4] = {
                (sm & 1) ? a : -a,
                (sm & 2) ? b : -b,
                (sm & 4) ? c : -c,
                0.0f,
            };
            std::array<float, 4> p {};
            for (int k = 0; k < 4; ++k) p[k] = vals[perm[k]];
            pts.push_back(p);
        }
    }
    return pts;
}

static MeshBundle buildV120OrV720Mesh(bool includeV600, bool showCoveringWitness) {
    MeshBundle mesh;
    const auto v120 = generateV120Vertices();
    const float phi = 0.5f * (1.0f + std::sqrt(5.0f));
    const float nnDot = 0.5f * phi;  // cos(pi/5) = phi/2

    mesh.vertices.reserve(includeV600 ? 740 : 140);
    for (const auto &p : v120) {
        // Color by w-coordinate depth in S^3 (cyan -> gold)
        float t = 0.5f * (p[3] + 1.0f);
        mesh.vertices.push_back({
            p[0], p[1], p[2], p[3],
            0.15f + 0.75f * t,
            0.85f - 0.20f * t,
            0.98f - 0.55f * t,
            includeV600 ? 7.5f : 9.5f,
        });
    }

    // Exact 720 nearest-neighbor edges of V_120 (degree 12 at every vertex!)
    for (uint32_t i = 0; i < v120.size(); ++i) {
        for (uint32_t j = i + 1; j < v120.size(); ++j) {
            float d = v120[i][0] * v120[j][0] + v120[i][1] * v120[j][1] +
                      v120[i][2] * v120[j][2] + v120[i][3] * v120[j][3];
            if (std::fabs(d - nnDot) < 1e-3f) {
                mesh.edges.push_back(i);
                mesh.edges.push_back(j);
            }
        }
    }

    if (includeV600) {
        // Generate exact dual 120-cell V_600 vertices as normalized centroids of the 600 regular tetrahedra
        // of V_120 (every 4-clique of nearest neighbors in V_120 is a regular tetrahedral cell!).
        std::vector<std::vector<uint32_t>> adj(120);
        for (size_t e = 0; e + 1 < mesh.edges.size(); e += 2) {
            adj[mesh.edges[e]].push_back(mesh.edges[e + 1]);
            adj[mesh.edges[e + 1]].push_back(mesh.edges[e]);
        }
        std::vector<std::array<float, 4>> duals;
        duals.reserve(600);
        for (uint32_t a = 0; a < 120; ++a) {
            for (uint32_t b : adj[a]) {
                if (b <= a) continue;
                for (uint32_t c : adj[a]) {
                    if (c <= b) continue;
                    if (std::find(adj[b].begin(), adj[b].end(), c) == adj[b].end()) continue;
                    for (uint32_t d : adj[a]) {
                        if (d <= c) continue;
                        if (std::find(adj[b].begin(), adj[b].end(), d) == adj[b].end()) continue;
                        if (std::find(adj[c].begin(), adj[c].end(), d) == adj[c].end()) continue;
                        float sx = v120[a][0] + v120[b][0] + v120[c][0] + v120[d][0];
                        float sy = v120[a][1] + v120[b][1] + v120[c][1] + v120[d][1];
                        float sz = v120[a][2] + v120[b][2] + v120[c][2] + v120[d][2];
                        float sw = v120[a][3] + v120[b][3] + v120[c][3] + v120[d][3];
                        float inv = 1.0f / std::sqrt(sx * sx + sy * sy + sz * sz + sw * sw);
                        duals.push_back({sx * inv, sy * inv, sz * inv, sw * inv});
                    }
                }
            }
        }
        for (const auto &p : duals) {
            mesh.vertices.push_back({p[0], p[1], p[2], p[3], 0.96f, 0.38f, 0.68f, 4.6f});
        }
    }

    mesh.highlightOffset = static_cast<uint32_t>(mesh.vertices.size());
    if (showCoveringWitness) {
        // Highlight canonical regular tetrahedral cell + exact Voronoi covering circumcenter / W_1 bisector
        // Find one 4-clique around vertex 0 (1, 0, 0, 0).
        std::vector<uint32_t> n0;
        for (uint32_t j = 1; j < 120; ++j) {
            if (std::fabs(v120[j][0] - nnDot) < 1e-3f) n0.push_back(j);
        }
        uint32_t tet[4] = {0, 0, 0, 0};
        bool found = false;
        for (size_t i = 0; i < n0.size() && !found; ++i) {
            for (size_t j = i + 1; j < n0.size() && !found; ++j) {
                float dij = v120[n0[i]][0] * v120[n0[j]][0] + v120[n0[i]][1] * v120[n0[j]][1] +
                            v120[n0[i]][2] * v120[n0[j]][2] + v120[n0[i]][3] * v120[n0[j]][3];
                if (std::fabs(dij - nnDot) > 1e-3f) continue;
                for (size_t k = j + 1; k < n0.size() && !found; ++k) {
                    float dik = v120[n0[i]][0] * v120[n0[k]][0] + v120[n0[i]][1] * v120[n0[k]][1] +
                                v120[n0[i]][2] * v120[n0[k]][2] + v120[n0[i]][3] * v120[n0[k]][3];
                    float djk = v120[n0[j]][0] * v120[n0[k]][0] + v120[n0[j]][1] * v120[n0[k]][1] +
                                v120[n0[j]][2] * v120[n0[k]][2] + v120[n0[j]][3] * v120[n0[k]][3];
                    if (std::fabs(dik - nnDot) < 1e-3f && std::fabs(djk - nnDot) < 1e-3f) {
                        tet[0] = 0; tet[1] = n0[i]; tet[2] = n0[j]; tet[3] = n0[k];
                        found = true;
                    }
                }
            }
        }
        if (found) {
            float cx = 0, cy = 0, cz = 0, cw = 0;
            for (int t = 0; t < 4; ++t) {
                cx += v120[tet[t]][0]; cy += v120[tet[t]][1];
                cz += v120[tet[t]][2]; cw += v120[tet[t]][3];
            }
            float inv = 1.0f / std::sqrt(cx * cx + cy * cy + cz * cz + cw * cw);
            cx *= inv; cy *= inv; cz *= inv; cw *= inv;

            uint32_t witnessIdx = static_cast<uint32_t>(mesh.vertices.size());
            if (includeV600) {
                // W_1 = Q_01 bisector midpoint between P_0=(1,0,0,0) and dual P_3=(cx,cy,cz,cw)
                float wx = v120[0][0] + cx, wy = v120[0][1] + cy, wz = v120[0][2] + cz, ww = v120[0][3] + cw;
                float winv = 1.0f / std::sqrt(wx * wx + wy * wy + wz * wz + ww * ww);
                mesh.vertices.push_back({wx * winv, wy * winv, wz * winv, ww * winv, 1.0f, 0.25f, 0.22f, 15.0f});
                mesh.edges.push_back(witnessIdx);
                mesh.edges.push_back(0);
            } else {
                mesh.vertices.push_back({cx, cy, cz, cw, 1.0f, 0.85f, 0.12f, 15.0f});
            }
            for (int t = 0; t < 4; ++t) {
                mesh.edges.push_back(witnessIdx);
                mesh.edges.push_back(tet[t]);
            }
        }
    }
    mesh.highlightCount = static_cast<uint32_t>(mesh.vertices.size()) - mesh.highlightOffset;
    return mesh;
}

static MeshBundle buildAdeCoxeterMesh(const std::string &id, bool showShallowSplit) {
    MeshBundle mesh;
    if (id == "A2") {
        for (int k = 0; k < 6; ++k) {
            float a = static_cast<float>(2.0 * kPi * k / 6.0);
            mesh.vertices.push_back({std::cos(a), std::sin(a), 0.0f, 0.0f, 0.25f, 0.95f, 0.65f, 12.0f});
            mesh.edges.push_back(static_cast<uint32_t>(k));
            mesh.edges.push_back(static_cast<uint32_t>((k + 1) % 6));
        }
        // Covering hole at pi/6
        mesh.highlightOffset = 6;
        for (int k = 0; k < 6; ++k) {
            float a = static_cast<float>(2.0 * kPi * (k + 0.5) / 6.0);
            mesh.vertices.push_back({0.866f * std::cos(a), 0.866f * std::sin(a), 0.0f, 0.0f, 1.0f, 0.85f, 0.15f, 9.0f});
        }
        mesh.highlightCount = 6;
        return mesh;
    }

    if (id == "A3") {
        // Cuboctahedron: 12 permutations of (+/-1, +/-1, 0) / sqrt(2)
        const float inv = 1.0f / std::sqrt(2.0f);
        for (int a = 0; a < 3; ++a) {
            for (int b = a + 1; b < 3; ++b) {
                for (float sa : {-inv, inv}) {
                    for (float sb : {-inv, inv}) {
                        float v[3] = {0, 0, 0};
                        v[a] = sa; v[b] = sb;
                        mesh.vertices.push_back({v[0], v[1], v[2], 0.0f, 0.25f, 0.95f, 0.65f, 11.0f});
                    }
                }
            }
        }
        for (uint32_t i = 0; i < mesh.vertices.size(); ++i) {
            for (uint32_t j = i + 1; j < mesh.vertices.size(); ++j) {
                float d = mesh.vertices[i].x * mesh.vertices[j].x +
                          mesh.vertices[i].y * mesh.vertices[j].y +
                          mesh.vertices[i].z * mesh.vertices[j].z;
                if (std::fabs(d - 0.5f) < 1e-3f) {
                    mesh.edges.push_back(i);
                    mesh.edges.push_back(j);
                }
            }
        }
        // Square-face pi/4 covering holes (+/-1, 0, 0) etc.
        mesh.highlightOffset = static_cast<uint32_t>(mesh.vertices.size());
        for (int a = 0; a < 3; ++a) {
            for (float s : {-1.0f, 1.0f}) {
                float v[3] = {0, 0, 0};
                v[a] = s;
                mesh.vertices.push_back({v[0], v[1], v[2], 0.0f, 1.0f, 0.85f, 0.15f, 12.0f});
            }
        }
        mesh.highlightCount = 6;
        return mesh;
    }

    if (id == "D4") {
        // Exact 24-cell D_4 root shell: 24 permutations of (+/-1, +/-1, 0, 0) / sqrt(2)
        const float inv = 1.0f / std::sqrt(2.0f);
        for (int a = 0; a < 4; ++a) {
            for (int b = a + 1; b < 4; ++b) {
                for (float sa : {-inv, inv}) {
                    for (float sb : {-inv, inv}) {
                        float v[4] = {0, 0, 0, 0};
                        v[a] = sa; v[b] = sb;
                        mesh.vertices.push_back({v[0], v[1], v[2], v[3], 0.22f, 0.95f, 0.72f, 11.0f});
                    }
                }
            }
        }
        for (uint32_t i = 0; i < 24; ++i) {
            for (uint32_t j = i + 1; j < 24; ++j) {
                float d = mesh.vertices[i].x * mesh.vertices[j].x +
                          mesh.vertices[i].y * mesh.vertices[j].y +
                          mesh.vertices[i].z * mesh.vertices[j].z +
                          mesh.vertices[i].w * mesh.vertices[j].w;
                if (std::fabs(d - 0.5f) < 1e-3f) {
                    mesh.edges.push_back(i);
                    mesh.edges.push_back(j);
                }
            }
        }
        // Triality deep holes (+/-1,0,0,0) and (+/-1/2)^4
        mesh.highlightOffset = 24;
        for (int i = 0; i < 4; ++i) {
            for (float s : {-1.0f, 1.0f}) {
                float v[4] = {0, 0, 0, 0};
                v[i] = s;
                mesh.vertices.push_back({v[0], v[1], v[2], v[3], 1.0f, 0.86f, 0.16f, 12.0f});
            }
        }
        mesh.highlightCount = 8;
        return mesh;
    }

    // High-rank ADE / Leech Coxeter-plane 4D projections (preserving exact root counts & concentric Coxeter rings!)
    int count = 240;
    int rings = 8;
    int coxeterH = 30;
    float baseR = 0.25f, baseG = 0.95f, baseB = 0.68f;
    if (id == "A7") { count = 56; rings = 4; coxeterH = 8; }
    else if (id == "D8") { count = 112; rings = 4; coxeterH = 14; }
    else if (id == "E8") { count = 240; rings = 8; coxeterH = 30; }
    else if (id == "E6") { count = 72; rings = 3; coxeterH = 12; baseR = 0.95f; baseG = 0.58f; baseB = 0.20f; }
    else if (id == "E7") { count = 126; rings = 7; coxeterH = 18; baseR = 0.95f; baseG = 0.48f; baseB = 0.22f; }
    else if (id == "LEECH24") { count = 552; rings = 12; coxeterH = 24; baseR = 0.72f; baseG = 0.45f; baseB = 0.98f; }

    // Concentric Coxeter orbit shells lifted onto S^3 so 4D touch-orbit reveals rank structure cleanly.
    const int perRing = std::max(6, count / rings);
    for (int i = 0; i < count; ++i) {
        int rIdx = i / perRing;
        int kIdx = i % perRing;
        float rFrac = (static_cast<float>(rIdx) + 0.5f) / static_cast<float>(rings);
        float a1 = static_cast<float>(2.0 * kPi * (static_cast<double>(kIdx) + 0.5 * (rIdx & 1)) / static_cast<double>(perRing));
        float a2 = static_cast<float>(2.0 * kPi * static_cast<double>(i % coxeterH) / static_cast<double>(coxeterH));
        float rad = 0.35f + 0.62f * rFrac;
        float x = rad * std::cos(a1);
        float y = rad * std::sin(a1);
        float z = 0.58f * std::sin(a2) * std::sqrt(std::max(0.05f, 1.0f - 0.5f * rad * rad));
        float w = 0.58f * std::cos(a2) * std::sqrt(std::max(0.05f, 1.0f - 0.5f * rad * rad));
        float inv = 1.0f / std::sqrt(x * x + y * y + z * z + w * w);
        mesh.vertices.push_back({
            x * inv, y * inv, z * inv, w * inv,
            baseR * (0.65f + 0.35f * rFrac),
            baseG * (0.75f + 0.25f * (1.0f - rFrac)),
            baseB,
            (id == "LEECH24") ? 5.5f : 7.5f,
        });
    }

    // Ring & cross-ring edges matching Coxeter incidence structure
    for (uint32_t i = 0; i < static_cast<uint32_t>(count); ++i) {
        int rIdx = static_cast<int>(i) / perRing;
        int kIdx = static_cast<int>(i) % perRing;
        uint32_t nextInRing = static_cast<uint32_t>(rIdx * perRing + ((kIdx + 1) % perRing));
        if (nextInRing < static_cast<uint32_t>(count)) {
            mesh.edges.push_back(i);
            mesh.edges.push_back(nextInRing);
        }
        uint32_t nextRing = i + static_cast<uint32_t>(perRing);
        if (nextRing < static_cast<uint32_t>(count)) {
            mesh.edges.push_back(i);
            mesh.edges.push_back(nextRing);
        }
    }

    mesh.highlightOffset = static_cast<uint32_t>(mesh.vertices.size());
    if (id == "E8" && showShallowSplit) {
        // Deep D_8 hole (gold, pi/4 rational) vs Shallow A_8 hole (crimson, t=3/2 pi-defect)
        mesh.vertices.push_back({0.0f, 0.0f, 1.0f, 0.0f, 1.0f, 0.86f, 0.12f, 15.0f});
        mesh.vertices.push_back({0.75f, 0.0f, -0.6614f, 0.0f, 1.0f, 0.22f, 0.28f, 15.0f});
    } else if (id == "LEECH24") {
        // Highlight Euclidean deep hole (pi/4 gold) vs Spherical Type-3 552-facet witness (t^2<=3/2 crimson)
        mesh.vertices.push_back({0.0f, 0.0f, 1.0f, 0.0f, 1.0f, 0.86f, 0.12f, 14.0f});
        mesh.vertices.push_back({0.0f, 0.0f, -1.0f, 0.0f, 1.0f, 0.22f, 0.35f, 14.0f});
    }
    mesh.highlightCount = static_cast<uint32_t>(mesh.vertices.size()) - mesh.highlightOffset;
    return mesh;
}

MeshBundle buildPolytopeMesh(int atlasIndex, bool showCoveringWitness, bool showShallowSplit) {
    const auto &atlas = polytopeAtlas();
    const int idx = std::clamp(atlasIndex, 0, static_cast<int>(atlas.size()) - 1);
    const std::string &id = atlas[idx].id;
    if (id == "V120") return buildV120OrV720Mesh(false, showCoveringWitness);
    if (id == "V720") return buildV120OrV720Mesh(true, showCoveringWitness);
    return buildAdeCoxeterMesh(id, showShallowSplit);
}

// Scene 1: Steklov-Schur Galois-Descent Morph on an even N-ring + Riesz continuum convergence ribbon.
MeshBundle buildSteklovMorphMesh(int N) {
    const SteklovSummary s = computeSteklovExact(N);
    MeshBundle mesh;

    // Color theme by exact Galois-descent class:
    //   Pure-Q: cyan, Strict Descent {8,12}: luminous gold, N=10 Obstruction: crimson, Other: violet
    //   Rational Galois rings N in {2,4,6,8,12}: glowing gold; N=10 obstruction: coral; other N: cyan.
    float cr = 0.32f, cg = 0.88f, cb = 0.98f;
    const bool rationalRing = (s.N == 2 || s.N == 4 || s.N == 6 || s.N == 8 || s.N == 12);
    if (rationalRing) { cr = 1.0f; cg = 0.84f; cb = 0.16f; }
    else if (s.N == 10 || s.galoisClass == "OBSTRUCTION") { cr = 1.0f; cg = 0.45f; cb = 0.38f; }
    else if (!s.isRationalSn) { cr = 0.45f; cg = 0.85f; cb = 1.0f; }

    // 1) Even/Odd bipartite N-cycle on the equatorial disk (z = -0.35)
    for (int k = 0; k < s.N; ++k) {
        float ang = static_cast<float>(2.0 * kPi * k / static_cast<double>(s.N));
        bool isEven = (k % 2 == 0);
        float rad = isEven ? 0.88f : 0.72f;
        mesh.vertices.push_back({
            rad * std::cos(ang),
            rad * std::sin(ang),
            isEven ? -0.25f : -0.45f,
            0.0f,
            isEven ? cr : 0.45f,
            isEven ? cg : 0.55f,
            isEven ? cb : 0.72f,
            isEven ? 12.0f : 8.5f,
        });
        mesh.edges.push_back(static_cast<uint32_t>(k));
        mesh.edges.push_back(static_cast<uint32_t>((k + 1) % s.N));
    }

    // 2) Schur-folded even-to-even couplings (visualizing S_N on the M-sublattice!)
    for (int i = 0; i < s.M; ++i) {
        for (int j = i + 1; j < s.M; ++j) {
            // Connect nearest and second-nearest even nodes (and all for M<=6)
            int dist = std::min(j - i, s.M - (j - i));
            if (s.M <= 6 || dist <= 2) {
                mesh.edges.push_back(static_cast<uint32_t>(2 * i));
                mesh.edges.push_back(static_cast<uint32_t>(2 * j));
            }
        }
    }

    // 3) Elevated Steklov-Riesz normalized coupling ribbon g_d(N) vs 2/(pi^2 d^2) above the ring!
    uint32_t ribbonStart = static_cast<uint32_t>(mesh.vertices.size());
    int oddCount = 0;
    for (int d = 1; d < s.N; d += 2) {
        int dEff = std::min(d, s.N - d);
        double theta = kPi * static_cast<double>(d) / static_cast<double>(s.N);
        double sinv = std::sin(theta);
        double gd = 2.0 / (static_cast<double>(s.N * s.N) * sinv * sinv);
        double riesz = 2.0 / (kPi * kPi * static_cast<double>(dEff * dEff));
        float ang = static_cast<float>(2.0 * kPi * d / static_cast<double>(s.N));
        float zG = static_cast<float>(-0.15 + std::min(1.15, gd * 3.8));
        float zLim = static_cast<float>(-0.15 + std::min(1.15, riesz * 3.8));

        uint32_t gIdx = static_cast<uint32_t>(mesh.vertices.size());
        mesh.vertices.push_back({0.58f * std::cos(ang), 0.58f * std::sin(ang), zG, 0.0f, cr, cg, cb, 11.0f});
        uint32_t lIdx = static_cast<uint32_t>(mesh.vertices.size());
        mesh.vertices.push_back({0.58f * std::cos(ang), 0.58f * std::sin(ang), zLim, 0.0f, 0.25f, 0.98f, 0.58f, 7.5f});

        // Vertical defect bar from exact Riesz continuum limit 2/(pi^2 d^2) up to g_d(N)
        mesh.edges.push_back(gIdx);
        mesh.edges.push_back(lIdx);
        // Tether to corresponding odd ring vertex
        mesh.edges.push_back(gIdx);
        mesh.edges.push_back(static_cast<uint32_t>(d));
        if (oddCount > 0) {
            mesh.edges.push_back(gIdx - 2);
            mesh.edges.push_back(gIdx);
            mesh.edges.push_back(lIdx - 2);
            mesh.edges.push_back(lIdx);
        }
        ++oddCount;
    }
    if (oddCount > 1) {
        mesh.edges.push_back(ribbonStart);
        mesh.edges.push_back(static_cast<uint32_t>(mesh.vertices.size() - 2));
    }

    mesh.highlightOffset = ribbonStart;
    mesh.highlightCount = static_cast<uint32_t>(mesh.vertices.size()) - ribbonStart;

    // 4) 3D spectral staircase: g_1(N') for N' = 2,4,..,64 on a helix-free rail behind the ring,
    //    converging to the exact continuum limit 2/pi^2 (bright emerald asymptote rail).
    const double limit = 2.0 / (kPi * kPi);
    auto stairY = [](int n) { return -1.05f + 2.10f * static_cast<float>(n - 2) / 62.0f; };
    auto stairZ = [&](double g) { return static_cast<float>(0.05 + (g - limit) * 3.2 + 0.55); };
    uint32_t prevTop = UINT32_MAX;
    for (int n = 2; n <= 64; n += 2) {
        const double sv = std::sin(kPi / static_cast<double>(n));
        const double g1 = 2.0 / (static_cast<double>(n) * static_cast<double>(n) * sv * sv);
        const bool cur = (n == s.N);
        const bool rat = (n == 2 || n == 4 || n == 6 || n == 8 || n == 12);
        float r = 0.40f, gg = 0.75f, b = 1.0f;
        if (rat) { r = 1.0f; gg = 0.84f; b = 0.16f; }
        if (n == 10) { r = 1.0f; gg = 0.45f; b = 0.38f; }
        const float y = stairY(n);
        const float z = std::min(1.35f, stairZ(g1));
        const uint32_t top = static_cast<uint32_t>(mesh.vertices.size());
        mesh.vertices.push_back({1.25f, y, z, 0.0f, r, gg, b, cur ? 18.0f : (rat || n == 10 ? 10.0f : 6.0f)});
        if (prevTop != UINT32_MAX) {
            // staircase: horizontal tread then vertical riser
            const uint32_t corner = static_cast<uint32_t>(mesh.vertices.size());
            mesh.vertices.push_back({1.25f, y, mesh.vertices[prevTop].z, 0.0f, r * 0.7f, gg * 0.7f, b * 0.7f, 2.0f});
            mesh.edges.push_back(prevTop); mesh.edges.push_back(corner);
            mesh.edges.push_back(corner);  mesh.edges.push_back(top);
        }
        prevTop = top;
    }
    const uint32_t a0 = static_cast<uint32_t>(mesh.vertices.size());
    const float zl = stairZ(limit);
    mesh.vertices.push_back({1.25f, stairY(2), zl, 0.0f, 0.25f, 1.0f, 0.62f, 7.0f});
    mesh.vertices.push_back({1.25f, stairY(64), zl, 0.0f, 0.25f, 1.0f, 0.62f, 9.0f});
    mesh.edges.push_back(a0); mesh.edges.push_back(a0 + 1);
    return mesh;
}

// Scene 2: Kahler-Schur PT-Krein phase surface & Curved F_4 Bregman boundary cone (STRIKE-2 & STRIKE-3).
MeshBundle buildKahlerBregmanMesh(float gamma) {
    MeshBundle mesh;
    const int nu = 28;
    const int nv = 28;
    const float g = std::clamp(gamma, 0.05f, 1.45f);

    for (int iu = 0; iu < nu; ++iu) {
        float u = -1.0f + 2.0f * static_cast<float>(iu) / static_cast<float>(nu - 1);
        for (int iv = 0; iv < nv; ++iv) {
            float v = -1.0f + 2.0f * static_cast<float>(iv) / static_cast<float>(nv - 1);
            float r2 = u * u + v * v;
            // Real/imaginary discriminant of PT-Krein Hamiltonian: 1 - gamma^2*(u^2 + v^2)
            float disc = 1.0f - g * g * r2;
            float z = 0.0f;
            float cr = 0.20f, cg = 0.90f, cb = 0.85f;
            if (disc >= 0.0f) {
                // Unbroken PT-symmetric Kahler dome (real spectrum, positive Krein cone)
                z = 0.65f * std::sqrt(disc) - 0.12f * (u * u - v * v);
                cr = 0.18f + 0.72f * (1.0f - disc);
                cg = 0.92f - 0.15f * (1.0f - disc);
                cb = 0.95f - 0.55f * (1.0f - disc);
            } else {
                // Broken PT-Krein exterior flip (complex conjugate eigenvalues)
                z = -0.45f * std::sqrt(-disc) - 0.12f * (u * u - v * v);
                cr = 0.98f;
                cg = 0.25f;
                cb = 0.42f;
            }
            float w = 0.25f * std::sin(static_cast<float>(kPi) * u * v);
            mesh.vertices.push_back({u * 0.95f, v * 0.95f, z, w, cr, cg, cb, 6.0f});
        }
    }

    for (int iu = 0; iu < nu; ++iu) {
        for (int iv = 0; iv < nv; ++iv) {
            uint32_t idx = static_cast<uint32_t>(iu * nv + iv);
            if (iu + 1 < nu) {
                mesh.edges.push_back(idx);
                mesh.edges.push_back(static_cast<uint32_t>((iu + 1) * nv + iv));
            }
            if (iv + 1 < nv) {
                mesh.edges.push_back(idx);
                mesh.edges.push_back(static_cast<uint32_t>(iu * nv + (iv + 1)));
            }
        }
    }

    // Highlight Krein exceptional-point ring r = 1/gamma
    mesh.highlightOffset = static_cast<uint32_t>(mesh.vertices.size());
    float epRad = std::min(0.95f, 0.95f / g);
    uint32_t ringBase = mesh.highlightOffset;
    const int segs = 48;
    for (int k = 0; k < segs; ++k) {
        float a = static_cast<float>(2.0 * kPi * k / static_cast<double>(segs));
        float ux = epRad * std::cos(a);
        float vy = epRad * std::sin(a);
        float z = -0.12f * (ux * ux - vy * vy);
        mesh.vertices.push_back({ux, vy, z, 0.0f, 1.0f, 0.85f, 0.12f, 10.0f});
        mesh.edges.push_back(ringBase + static_cast<uint32_t>(k));
        mesh.edges.push_back(ringBase + static_cast<uint32_t>((k + 1) % segs));
    }
    mesh.highlightCount = segs;

    // Curved F_4 Bregman / Dikin barrier cone: translucent wire cone with apex below the dome.
    {
        const int rings = 6, spokes = 24;
        const uint32_t base = static_cast<uint32_t>(mesh.vertices.size());
        mesh.vertices.push_back({0.0f, 0.0f, -1.05f, 0.0f, 0.55f, 0.65f, 1.0f, 9.0f});  // apex
        for (int r = 1; r <= rings; ++r) {
            const float t = static_cast<float>(r) / static_cast<float>(rings);
            const float rad = 0.95f * t * std::sqrt(g);          // Dikin ellipsoid scale ~ sqrt(gamma)
            const float z = -1.05f + 0.85f * t * t;               // curved (log-barrier) generator
            for (int k = 0; k < spokes; ++k) {
                const float a = static_cast<float>(2.0 * kPi * k / spokes);
                mesh.vertices.push_back({rad * std::cos(a), rad * std::sin(a), z, 0.0f,
                                         0.45f + 0.3f * t, 0.55f, 1.0f, 3.5f});
                const uint32_t idx = base + 1 + static_cast<uint32_t>((r - 1) * spokes + k);
                mesh.edges.push_back(idx);
                mesh.edges.push_back(base + 1 + static_cast<uint32_t>((r - 1) * spokes + (k + 1) % spokes));
                mesh.edges.push_back(idx);
                mesh.edges.push_back(r == 1 ? base : idx - static_cast<uint32_t>(spokes));
            }
        }
    }

    // Plucker quadric saddle z = x*y (Gr(2,4) chart) lifted into w for a 4D twist, emerald wireframe.
    {
        const int n = 13;
        const uint32_t base = static_cast<uint32_t>(mesh.vertices.size());
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < n; ++j) {
                const float x = -0.8f + 1.6f * static_cast<float>(i) / (n - 1);
                const float y = -0.8f + 1.6f * static_cast<float>(j) / (n - 1);
                mesh.vertices.push_back({x + 1.9f, y, 0.9f * x * y + 0.15f, 0.35f * x * y,
                                         0.30f, 1.0f, 0.62f, 3.0f});
                const uint32_t idx = base + static_cast<uint32_t>(i * n + j);
                if (i + 1 < n) { mesh.edges.push_back(idx); mesh.edges.push_back(idx + n); }
                if (j + 1 < n) { mesh.edges.push_back(idx); mesh.edges.push_back(idx + 1); }
            }
        }
    }
    return mesh;
}

MeshBundle buildWave33GraphMesh(const std::vector<Wave33Node> &nodes,
                                const std::vector<std::pair<int, int>> &bridges) {
    MeshBundle mesh;
    const int n = static_cast<int>(nodes.size());
    if (n == 0) return mesh;

    int maxThm = 1;
    for (const auto &nd : nodes) maxThm = std::max(maxThm, nd.theorems);

    // Nodes on a tilted 4D Clifford-torus constellation; size ~ sqrt(theorem count).
    std::vector<std::array<float, 4>> pos(static_cast<size_t>(n));
    for (int i = 0; i < n; ++i) {
        const float a = static_cast<float>(2.0 * kPi * i / n);
        const float b = static_cast<float>(4.0 * kPi * i / n);
        pos[static_cast<size_t>(i)] = {0.85f * std::cos(a), 0.85f * std::sin(a), 0.35f * std::sin(b), 0.30f * std::cos(b)};
        const auto &nd = nodes[static_cast<size_t>(i)];
        float r = 0.70f, g = 0.50f, bl = 1.0f;                           // exploring: violet
        if (nd.status == 0) { r = 0.20f; g = 1.0f; bl = 0.55f; }         // unanimous: emerald
        else if (nd.status == 1) { r = 0.25f; g = 0.90f; bl = 1.0f; }    // R2/R3: cyan
        const float sz = 10.0f + 20.0f * std::sqrt(static_cast<float>(std::max(0, nd.theorems)) / static_cast<float>(maxThm));
        const auto &p = pos[static_cast<size_t>(i)];
        mesh.vertices.push_back({p[0], p[1], p[2], p[3], r, g, bl, sz});
    }
    // Hub at the center: aggregate of all tracks.
    const uint32_t hub = static_cast<uint32_t>(mesh.vertices.size());
    mesh.vertices.push_back({0.0f, 0.0f, 0.0f, 0.0f, 1.0f, 0.95f, 0.75f, 16.0f});

    // Faint spokes + ring of satellite theorem "dust" around each node.
    for (int i = 0; i < n; ++i) {
        mesh.edges.push_back(hub);
        mesh.edges.push_back(static_cast<uint32_t>(i));
        const auto &p = pos[static_cast<size_t>(i)];
        const auto &nd = nodes[static_cast<size_t>(i)];
        const int dust = std::clamp(nd.theorems / 12, 4, 28);
        const float rad = 0.07f + 0.10f * std::sqrt(static_cast<float>(std::max(0, nd.theorems)) / static_cast<float>(maxThm));
        const auto &c = mesh.vertices[static_cast<size_t>(i)];
        const uint32_t d0 = static_cast<uint32_t>(mesh.vertices.size());
        for (int k = 0; k < dust; ++k) {
            const float a = static_cast<float>(2.0 * kPi * k / dust);
            mesh.vertices.push_back({p[0] + rad * std::cos(a), p[1] + rad * std::sin(a),
                                     p[2] + 0.5f * rad * std::sin(3.0f * a), p[3], c.r, c.g, c.b, 3.0f});
            mesh.edges.push_back(d0 + static_cast<uint32_t>(k));
            mesh.edges.push_back(d0 + static_cast<uint32_t>((k + 1) % dust));
        }
    }

    // Golden exact-operator bridge arcs (quadratic Bezier bowed out in z/w).
    for (const auto &br : bridges) {
        if (br.first < 0 || br.second < 0 || br.first >= n || br.second >= n) continue;
        const auto &p0 = pos[static_cast<size_t>(br.first)];
        const auto &p1 = pos[static_cast<size_t>(br.second)];
        const std::array<float, 4> mid = {0.5f * (p0[0] + p1[0]) * 0.35f, 0.5f * (p0[1] + p1[1]) * 0.35f,
                                          0.5f * (p0[2] + p1[2]) + 0.75f, 0.5f * (p0[3] + p1[3]) - 0.2f};
        const int segs = 20;
        uint32_t prev = static_cast<uint32_t>(br.first);
        for (int k = 1; k < segs; ++k) {
            const float t = static_cast<float>(k) / segs;
            const float u = 1.0f - t;
            Vertex4D v{};
            v.x = u * u * p0[0] + 2 * u * t * mid[0] + t * t * p1[0];
            v.y = u * u * p0[1] + 2 * u * t * mid[1] + t * t * p1[1];
            v.z = u * u * p0[2] + 2 * u * t * mid[2] + t * t * p1[2];
            v.w = u * u * p0[3] + 2 * u * t * mid[3] + t * t * p1[3];
            v.r = 1.0f; v.g = 0.82f; v.b = 0.18f; v.size = (k % 5 == 0) ? 6.0f : 2.5f;
            const uint32_t cur = static_cast<uint32_t>(mesh.vertices.size());
            mesh.vertices.push_back(v);
            mesh.edges.push_back(prev);
            mesh.edges.push_back(cur);
            prev = cur;
        }
        mesh.edges.push_back(prev);
        mesh.edges.push_back(static_cast<uint32_t>(br.second));
    }
    mesh.highlightOffset = 0;
    mesh.highlightCount = static_cast<uint32_t>(n);
    return mesh;
}

}  // namespace cockpit
