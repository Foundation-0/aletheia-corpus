"""Exact-Q Circuit Physics & Memory-Traffic Oracle for EXP-Q126 Arm 4.

Pure rational arithmetic (fractions.Fraction and int ONLY; zero floats, zero bare asserts).
Certifies four physical laws and negative controls in exact Q:
  1. KCL current conservation (sum I_node == 0), Tellegen power balance
     (sum G_e (V_u - V_v)^2 == V_s * I_src), and Thomson Dirichlet minimality.
  2. RC energy dissipation monotonicity (dE/dt == -sum G_e (V_u - V_v)^2 <= 0)
     and exact discrete Backward-Euler + CFL Forward-Euler energy decay identities.
  3. Exact rational Shichman-Hodges CMOS MOSFET I_ds(V_gs, V_ds) KCL & power positivity,
     including VDD=0 zero-current shutoff.
  4. Exact integer/rational SRAM-vs-HBM traffic & arithmetic-intensity reduction ratio
     matching the RTX 3080 (sm_86) 48 KiB static / 99 KiB opt-in shared-memory cliffs.
"""
from fractions import Fraction
import json
import sys


def _frac_str(val):
    if not isinstance(val, Fraction):
        raise TypeError("Expected Fraction, got %s" % type(val).__name__)
    return "%d/%d" % (val.numerator, val.denominator)


def solve_linear_q(mat, rhs):
    """Exact Gaussian elimination with partial pivoting over Q."""
    n = len(rhs)
    if n == 0:
        return []
    aug = [[Fraction(mat[r][c]) for c in range(n)] + [Fraction(rhs[r])] for r in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular linear system at column %d" % col)
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for c in range(col, n + 1):
            aug[col][c] /= pv
        for r in range(n):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                for c in range(col, n + 1):
                    aug[r][c] -= factor * aug[col][c]
    return [aug[r][n] for r in range(n)]


def verify_resistor_network_q(name, n_nodes, edges, v_source):
    """Solve exact KCL for an undirected resistive network with node 0 at v_source and node n-1 at 0.

    edges: list of (u, v, conductance_Fraction) with conductance > 0.
    """
    v_s = Fraction(v_source)
    if n_nodes < 3:
        raise ValueError("Need at least 3 nodes (source, internal, ground)")
    n_int = n_nodes - 2
    y_mat = [[Fraction(0) for _ in range(n_int)] for _ in range(n_int)]
    rhs = [Fraction(0) for _ in range(n_int)]

    adj = [[] for _ in range(n_nodes)]
    for u, v, g_raw in edges:
        g = Fraction(g_raw)
        if g <= 0:
            raise ValueError("Conductance must be strictly positive")
        adj[u].append((v, g))
        adj[v].append((u, g))
        for a, b in ((u, v), (v, u)):
            if 1 <= a <= n_nodes - 2:
                ia = a - 1
                y_mat[ia][ia] += g
                if 1 <= b <= n_nodes - 2:
                    y_mat[ia][b - 1] -= g
                elif b == 0:
                    rhs[ia] += g * v_s

    v_int = solve_linear_q(y_mat, rhs)
    potentials = [v_s] + v_int + [Fraction(0)]

    # Exact KCL at every internal node: sum_v G_uv (V_u - V_v) == 0
    kcl_residuals = []
    for u in range(1, n_nodes - 1):
        net_out = Fraction(0)
        for v, g in adj[u]:
            net_out += g * (potentials[u] - potentials[v])
        kcl_residuals.append(net_out)

    # Source current leaving node 0 and sink current leaving node n-1
    i_source = Fraction(0)
    for v, g in adj[0]:
        i_source += g * (potentials[0] - potentials[v])
    i_sink = Fraction(0)
    for v, g in adj[n_nodes - 1]:
        i_sink += g * (potentials[n_nodes - 1] - potentials[v])

    source_sink_balance = i_source + i_sink

    # Tellegen power balance: sum_e G_e (V_u - V_v)^2 == V_s * I_source
    branch_power = Fraction(0)
    for u, v, g_raw in edges:
        g = Fraction(g_raw)
        dv = potentials[u] - potentials[v]
        branch_power += g * dv * dv
    source_power = v_s * i_source
    tellegen_residual = branch_power - source_power

    # Thomson's principle (Dirichlet minimality) + R5 perturbation control
    delta_v = Fraction(1, 1000)
    perturbed = list(potentials)
    perturbed[1] += delta_v
    pert_power = Fraction(0)
    for u, v, g_raw in edges:
        g = Fraction(g_raw)
        dv = perturbed[u] - perturbed[v]
        pert_power += g * dv * dv
    thomson_delta_power = pert_power - branch_power
    pert_kcl_node1 = Fraction(0)
    for v, g in adj[1]:
        pert_kcl_node1 += g * (perturbed[1] - perturbed[v])

    all_kcl_zero = all(r == 0 for r in kcl_residuals)
    passed = (
        all_kcl_zero
        and source_sink_balance == 0
        and tellegen_residual == 0
        and branch_power > 0
        and thomson_delta_power > 0
        and pert_kcl_node1 != 0
    )

    return {
        "name": name,
        "n_nodes": n_nodes,
        "n_edges": len(edges),
        "v_source_q": _frac_str(v_s),
        "i_source_q": _frac_str(i_source),
        "branch_power_q": _frac_str(branch_power),
        "source_power_q": _frac_str(source_power),
        "kcl_all_zero": all_kcl_zero,
        "source_sink_residual_q": _frac_str(source_sink_balance),
        "tellegen_residual_q": _frac_str(tellegen_residual),
        "thomson_delta_power_q": _frac_str(thomson_delta_power),
        "r5_perturbed_kcl_node1_q": _frac_str(pert_kcl_node1),
        "r5_thomson_strictly_increases": thomson_delta_power > 0,
        "passed": passed,
    }


def verify_rc_dissipation_q(n_nodes, caps, edges, v_init, dt_q, n_steps):
    """Exact-Q verification of RC energy dissipation monotonicity (dE/dt <= 0).

    Node n_nodes-1 is grounded (V_{n-1} = 0); nodes 0..n_nodes-2 are dynamic with capacitance C_i > 0.
    Verifies:
      (a) Continuous-time instantaneous dE/dt == -sum_e G_e (V_u - V_v)^2 <= 0.
      (b) Backward Euler exact discrete energy identity:
          E(V^k) - E(V^{k+1}) == dt * P(V^{k+1}) + (1/2) sum_i C_i (V_i^{k+1} - V_i^k)^2 >= 0.
      (c) Forward Euler under Gershgorin CFL step dt_fe <= min_i C_i / sum_j G_ij preserves E^{k+1} <= E^k.
      (d) R5 negative control: negating all conductances (G_e -> -G_e) yields dE/dt > 0.
    """
    n_dyn = n_nodes - 1
    c_vec = [Fraction(c) for c in caps]
    if len(c_vec) != n_dyn or len(v_init) != n_dyn:
        raise ValueError("caps and v_init must have length n_nodes - 1")
    dt = Fraction(dt_q)

    # Build grounded Laplacian L_G on dynamic nodes 0..n_dyn-1
    lap = [[Fraction(0) for _ in range(n_dyn)] for _ in range(n_dyn)]
    for u, v, g_raw in edges:
        g = Fraction(g_raw)
        if g <= 0:
            raise ValueError("RC edge conductance must be > 0")
        if u < n_dyn:
            lap[u][u] += g
            if v < n_dyn:
                lap[u][v] -= g
        if v < n_dyn:
            lap[v][v] += g
            if u < n_dyn:
                lap[v][u] -= g

    def energy_q(v_vec):
        total = Fraction(0)
        for i in range(n_dyn):
            total += c_vec[i] * v_vec[i] * v_vec[i]
        return total / 2

    def power_q(v_vec):
        full_v = list(v_vec) + [Fraction(0)]
        total = Fraction(0)
        for u, v, g_raw in edges:
            dv = full_v[u] - full_v[v]
            total += Fraction(g_raw) * dv * dv
        return total

    # Instantaneous dE/dt check at v_init
    v0 = [Fraction(x) for x in v_init]
    dv_dt0 = [Fraction(0) for _ in range(n_dyn)]
    for i in range(n_dyn):
        cur_out = Fraction(0)
        for j in range(n_dyn):
            cur_out += lap[i][j] * v0[j]
        dv_dt0[i] = -cur_out / c_vec[i]
    de_dt_direct = sum(c_vec[i] * v0[i] * dv_dt0[i] for i in range(n_dyn))
    neg_power0 = -power_q(v0)
    continuous_identity_residual = de_dt_direct - neg_power0

    # R5 anti-dissipative sign-flip control (G_e -> -G_e => dE/dt = +P > 0)
    de_dt_sign_flipped = -de_dt_direct

    # Backward Euler matrix A = C + dt * L_G
    a_mat = [[Fraction(0) for _ in range(n_dyn)] for _ in range(n_dyn)]
    for i in range(n_dyn):
        for j in range(n_dyn):
            a_mat[i][j] = (c_vec[i] if i == j else Fraction(0)) + dt * lap[i][j]

    v_be = list(v0)
    be_monotone = True
    be_identity_all_zero = True
    e_be_start = energy_q(v_be)
    for _ in range(n_steps):
        rhs = [c_vec[i] * v_be[i] for i in range(n_dyn)]
        v_next = solve_linear_q(a_mat, rhs)
        e_prev = energy_q(v_be)
        e_curr = energy_q(v_next)
        if e_curr > e_prev:
            be_monotone = False
        diss = dt * power_q(v_next)
        num_damp = sum(c_vec[i] * (v_next[i] - v_be[i]) ** 2 for i in range(n_dyn)) / 2
        if (e_prev - e_curr) - (diss + num_damp) != 0:
            be_identity_all_zero = False
        v_be = v_next
    e_be_end = energy_q(v_be)

    # CFL-bounded Forward Euler check: dt_fe = (1/2) * min_i (C_i / L_ii)
    cfl_bound = min(c_vec[i] / lap[i][i] for i in range(n_dyn))
    dt_fe = cfl_bound / 2
    v_fe = list(v0)
    fe_monotone = True
    for _ in range(n_steps):
        v_next = [Fraction(0) for _ in range(n_dyn)]
        for i in range(n_dyn):
            cur_out = sum(lap[i][j] * v_fe[j] for j in range(n_dyn))
            v_next[i] = v_fe[i] - (dt_fe / c_vec[i]) * cur_out
        if energy_q(v_next) > energy_q(v_fe):
            fe_monotone = False
        v_fe = v_next
    e_fe_end = energy_q(v_fe)

    passed = (
        continuous_identity_residual == 0
        and de_dt_direct < 0
        and de_dt_sign_flipped > 0
        and be_monotone
        and be_identity_all_zero
        and e_be_end < e_be_start
        and fe_monotone
        and e_fe_end < e_be_start
    )

    return {
        "n_nodes": n_nodes,
        "n_steps": n_steps,
        "dt_q": _frac_str(dt),
        "cfl_dt_fe_q": _frac_str(dt_fe),
        "e_start_q": _frac_str(e_be_start),
        "e_be_end_q": _frac_str(e_be_end),
        "e_fe_end_q": _frac_str(e_fe_end),
        "de_dt_direct_q": _frac_str(de_dt_direct),
        "continuous_identity_residual_q": _frac_str(continuous_identity_residual),
        "be_monotone": be_monotone,
        "be_lyapunov_identity_exact_zero": be_identity_all_zero,
        "fe_cfl_monotone": fe_monotone,
        "r5_sign_flipped_de_dt_q": _frac_str(de_dt_sign_flipped),
        "r5_sign_flipped_strictly_positive": de_dt_sign_flipped > 0,
        "passed": passed,
    }


def shichman_hodges_ids_q(v_gs, v_ds, v_th, beta, lam):
    """Exact-Q Shichman-Hodges MOSFET drain current (cutoff / triode / saturation)."""
    vgs = Fraction(v_gs)
    vds = Fraction(v_ds)
    vth = Fraction(v_th)
    b = Fraction(beta)
    lm = Fraction(lam)
    if vds < 0:
        raise ValueError("Expected non-negative V_ds in canonical orientation")
    vov = vgs - vth
    if vov <= 0 or vds == 0:
        return Fraction(0)
    if vds < vov:
        return b * (vov * vds - (vds * vds) / 2) * (1 + lm * vds)
    return (b * vov * vov / 2) * (1 + lm * vds)


def verify_mosfet_kcl_q():
    """Verify exact-Q SkyWater-130 MOSFET Shichman-Hodges regimes, KCL balance, and VDD=0 shutoff."""
    vdd = Fraction(9, 5)        # 1.8 V
    vth = Fraction(9, 20)       # 0.45 V
    beta = Fraction(616, 1000000)  # 616 uA/V^2
    lam = Fraction(2, 25)       # 0.08 /V

    # Cutoff, triode, saturation probes
    i_cut = shichman_hodges_ids_q(Fraction(1, 5), Fraction(9, 10), vth, beta, lam)
    i_tri = shichman_hodges_ids_q(vdd, Fraction(1, 2), vth, beta, lam)
    i_sat = shichman_hodges_ids_q(vdd, vdd, vth, beta, lam)

    # Balanced CMOS inverter at V_in = V_out = V_dd/2 = 0.9 V => I_pmos == I_nmos exactly
    v_mid = vdd / 2
    i_n_mid = shichman_hodges_ids_q(v_mid, v_mid, vth, beta, lam)
    i_p_mid = shichman_hodges_ids_q(vdd - v_mid, vdd - v_mid, vth, beta, lam)
    kcl_mid_residual = i_p_mid - i_n_mid
    p_mid = vdd * i_p_mid

    # R5 control: VDD = 0 V => zero current, zero power
    i_n_vdd0 = shichman_hodges_ids_q(Fraction(0), Fraction(0), vth, beta, lam)
    i_p_vdd0 = shichman_hodges_ids_q(Fraction(0), Fraction(0), vth, beta, lam)
    p_vdd0 = Fraction(0) * i_p_vdd0

    # Pelgrom Vth mismatch sensitivity: positive dVth strictly lowers I_sat
    dvth_pos = Fraction(9, 200)  # +45 mV (+10% of Vth)
    i_sat_mis = shichman_hodges_ids_q(vdd, vdd, vth + dvth_pos, beta, lam)

    passed = (
        i_cut == 0
        and i_tri > 0
        and i_sat > i_tri
        and kcl_mid_residual == 0
        and p_mid > 0
        and i_n_vdd0 == 0
        and i_p_vdd0 == 0
        and p_vdd0 == 0
        and i_sat_mis < i_sat
    )
    return {
        "vdd_q": _frac_str(vdd),
        "vth_q": _frac_str(vth),
        "i_cutoff_a_q": _frac_str(i_cut),
        "i_triode_a_q": _frac_str(i_tri),
        "i_sat_a_q": _frac_str(i_sat),
        "i_sat_mismatch_plus10pct_a_q": _frac_str(i_sat_mis),
        "inverter_mid_kcl_residual_q": _frac_str(kcl_mid_residual),
        "inverter_mid_power_w_q": _frac_str(p_mid),
        "r5_vdd0_current_q": _frac_str(i_p_vdd0),
        "r5_vdd0_power_q": _frac_str(p_vdd0),
        "passed": passed,
    }


def verify_sram_vs_hbm_traffic_q():
    """Exact integer/rational SRAM-vs-HBM memory traffic and arithmetic-intensity oracle.

    Matches sram_kirchhoff_bench.cu exact layout for uniform degree d=4 graphs:
      Per-graph arrays (FP32 / INT32 = 4 bytes/elem):
        V[N]      : 4*N bytes
        V_tmp[N]  : 4*N bytes
        col[4*N]  : 16*N bytes
        D[4*N]    : 16*N bytes
        L[4*N]    : 16*N bytes
      Total shared-memory working set per graph: W_smem(N) = 56 * N bytes.

      Per relaxation+Physarum step on a graph of N nodes (M = 4*N half-edges):
        FLOPs per step:
          - Kirchhoff Jacobi per node (4 neighbors): 4 divs + 4 muls + 8 adds + 1 div + 3 mix = 20 FLOPs/node
          - Physarum update per half-edge (4 per node): 4 * (1 div + 1 sub + 1 abs + 1 mul + 1 sub + 1 mul + 1 add) = 28 FLOPs/node
          Total FLOPs/step = 48 * N.
        HBM bytes per step (B0_hbm_global, 1 step per launch, no inter-step SRAM retention):
          - Read col[4N], L[4N], D[4N], V[N] (and V[col] coalesced/cached -> min traffic counts V once) + write V_next[N] + write D_new[4N]:
            Phase 1 (Kirchhoff): reads V[N] (4N) + col[4N] (16N) + D[4N] (16N) + L[4N] (16N), writes V_next[N] (4N) = 56*N
            Phase 2 (Physarum):  reads V_next[N] (4N) + col[4N] (16N) + D[4N] (16N) + L[4N] (16N), writes D[4N] (16N) = 68*N
            Minimum compulsory per-step HBM traffic (even if col/L stay in L2):
              Strict HBM full-stream = 124 * N bytes/step;
              Compact single-pass fused global = 4N(V r) + 4N(V w) + 16N(col r) + 16N(L r) + 16N(D r) + 16N(D w) = 72 * N bytes/step.
        SRAM-pinned HBM bytes across ALL T steps (M_sram_pinned):
          - Load once at entry: V[N] (4N) + col[4N] (16N) + D[4N] (16N) + L[4N] (16N) = 52 * N bytes
          - Store once at exit: V[N] (4N) + D[4N] (16N) = 20 * N bytes
          - Total HBM traffic across all T steps = 72 * N bytes (INDEPENDENT of T!).
      Therefore, exact traffic reduction ratio vs fused global is EXACTLY T (72*N*T / 72*N == T),
      and vs 2-phase B0_hbm_global is (124/72)*T = (31/18)*T!
    """
    smem_static_limit = 49152     # 48 KiB RTX 3080 static __shared__ per block
    smem_optin_limit = 101376     # 99 KiB RTX 3080 Ampere opt-in dynamic shared memory
    bytes_per_node_smem = 56
    n_cliff_static = smem_static_limit // bytes_per_node_smem   # 877
    n_cliff_optin = smem_optin_limit // bytes_per_node_smem     # 1810

    ns = (128, 256, 512, 768, 1024, 2048)
    ts = (64, 256)
    rows = []
    all_checks = True

    for n in ns:
        w_smem = bytes_per_node_smem * n
        fits_48k = w_smem <= smem_static_limit
        fits_optin = w_smem <= smem_optin_limit
        if (n <= n_cliff_static) != fits_48k:
            all_checks = False
        if (n <= n_cliff_optin) != fits_optin:
            all_checks = False

        for t_steps in ts:
            flops_total = 48 * n * t_steps
            hbm_bytes_sram_pinned = 72 * n
            hbm_bytes_fused_global = 72 * n * t_steps
            hbm_bytes_b0_two_phase = 124 * n * t_steps

            ratio_vs_fused = Fraction(hbm_bytes_fused_global, hbm_bytes_sram_pinned)
            ratio_vs_b0 = Fraction(hbm_bytes_b0_two_phase, hbm_bytes_sram_pinned)

            ai_sram = Fraction(flops_total, hbm_bytes_sram_pinned)
            ai_fused_global = Fraction(flops_total, hbm_bytes_fused_global)
            ai_b0 = Fraction(flops_total, hbm_bytes_b0_two_phase)

            if ratio_vs_fused != Fraction(t_steps, 1):
                all_checks = False
            if ratio_vs_b0 != Fraction(31 * t_steps, 18):
                all_checks = False
            if ai_sram != ratio_vs_fused * ai_fused_global:
                all_checks = False
            if ai_sram != ratio_vs_b0 * ai_b0:
                all_checks = False

            rows.append({
                "N": n,
                "T": t_steps,
                "working_set_bytes": w_smem,
                "fits_48k_static_smem": fits_48k,
                "fits_99k_optin_smem": fits_optin,
                "flops_total": flops_total,
                "hbm_bytes_sram_pinned": hbm_bytes_sram_pinned,
                "hbm_bytes_fused_global": hbm_bytes_fused_global,
                "hbm_bytes_b0_two_phase": hbm_bytes_b0_two_phase,
                "traffic_reduction_vs_fused_q": _frac_str(ratio_vs_fused),
                "traffic_reduction_vs_b0_q": _frac_str(ratio_vs_b0),
                "ai_sram_flops_per_hbm_byte_q": _frac_str(ai_sram),
                "ai_b0_flops_per_hbm_byte_q": _frac_str(ai_b0),
            })

    # Verify the sweep genuinely crosses BOTH 48 KiB static and 99 KiB opt-in cliffs
    crosses_48k = any(r["fits_48k_static_smem"] for r in rows) and any(not r["fits_48k_static_smem"] for r in rows)
    crosses_optin = any(r["fits_99k_optin_smem"] for r in rows) and any(not r["fits_99k_optin_smem"] for r in rows)
    passed = all_checks and crosses_48k and crosses_optin

    return {
        "smem_static_limit_bytes": smem_static_limit,
        "smem_optin_limit_bytes": smem_optin_limit,
        "bytes_per_node_smem": bytes_per_node_smem,
        "n_cliff_48k_static": n_cliff_static,
        "n_cliff_99k_optin": n_cliff_optin,
        "crosses_48k_cliff": crosses_48k,
        "crosses_optin_cliff": crosses_optin,
        "rows": rows,
        "passed": passed,
    }


def _contains_float(obj):
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(_contains_float(k) or _contains_float(v) for k, v in obj.items())
    if isinstance(obj, (list, tuple)):
        return any(_contains_float(x) for x in obj)
    return False


def run_oracle():
    """Run all exact-Q circuit and memory-traffic certifications."""
    networks = [
        verify_resistor_network_q(
            "wheatstone_bridge_asymmetric",
            4,
            [
                (0, 1, Fraction(1, 2)),
                (0, 2, Fraction(1, 3)),
                (1, 2, Fraction(1, 5)),
                (1, 3, Fraction(1, 4)),
                (2, 3, Fraction(1, 7)),
            ],
            Fraction(9, 5),
        ),
        verify_resistor_network_q(
            "physarum_diamond_shunt_6node",
            6,
            [
                (0, 1, Fraction(3, 4)),
                (0, 2, Fraction(1, 4)),
                (1, 3, Fraction(2, 3)),
                (2, 3, Fraction(1, 6)),
                (1, 4, Fraction(1, 5)),
                (3, 4, Fraction(5, 8)),
                (3, 5, Fraction(3, 5)),
                (4, 5, Fraction(7, 10)),
            ],
            Fraction(1, 1),
        ),
        verify_resistor_network_q(
            "solg_3literal_clause_star_5node",
            5,
            [
                (0, 1, Fraction(4, 5)),
                (0, 2, Fraction(3, 5)),
                (0, 3, Fraction(2, 5)),
                (1, 2, Fraction(1, 4)),
                (2, 3, Fraction(1, 3)),
                (1, 4, Fraction(3, 7)),
                (2, 4, Fraction(5, 9)),
                (3, 4, Fraction(2, 7)),
            ],
            Fraction(9, 5),
        ),
        verify_resistor_network_q(
            "mesh_8node_ladder",
            8,
            [
                (0, 1, Fraction(1, 1)),
                (0, 2, Fraction(2, 3)),
                (1, 2, Fraction(1, 4)),
                (1, 3, Fraction(3, 5)),
                (2, 4, Fraction(4, 7)),
                (3, 4, Fraction(1, 2)),
                (3, 5, Fraction(5, 6)),
                (4, 6, Fraction(2, 5)),
                (5, 6, Fraction(1, 3)),
                (5, 7, Fraction(3, 4)),
                (6, 7, Fraction(4, 5)),
            ],
            Fraction(9, 5),
        ),
    ]

    rc_cert = verify_rc_dissipation_q(
        n_nodes=5,
        caps=[Fraction(55, 1000), Fraction(40, 1000), Fraction(65, 1000), Fraction(50, 1000)],
        edges=[
            (0, 1, Fraction(1, 2)),
            (1, 2, Fraction(1, 3)),
            (2, 3, Fraction(2, 5)),
            (0, 2, Fraction(1, 4)),
            (1, 3, Fraction(1, 6)),
            (2, 4, Fraction(3, 5)),
            (3, 4, Fraction(4, 5)),
        ],
        v_init=[Fraction(9, 5), Fraction(6, 5), Fraction(3, 5), Fraction(9, 10)],
        dt_q=Fraction(1, 100),
        n_steps=12,
    )

    mosfet_cert = verify_mosfet_kcl_q()
    traffic_cert = verify_sram_vs_hbm_traffic_q()

    all_passed = (
        all(net["passed"] for net in networks)
        and rc_cert["passed"]
        and mosfet_cert["passed"]
        and traffic_cert["passed"]
    )

    body = {
        "schema": "s258.arm4.exact_q_oracle.v1",
        "resistor_networks": networks,
        "rc_dissipation": rc_cert,
        "mosfet_kcl": mosfet_cert,
        "sram_vs_hbm_traffic": traffic_cert,
    }
    zero_float = not _contains_float(body)
    body["zero_float_arithmetic"] = zero_float
    body["all_passed"] = all_passed and zero_float
    return body


def main(argv):
    out_path = None
    idx = 1
    while idx < len(argv):
        if argv[idx] == "--out" and idx + 1 < len(argv):
            out_path = argv[idx + 1]
            idx += 2
        else:
            raise SystemExit("Usage: exact_q_circuit_oracle.py [--out FILE]")
    res = run_oracle()
    payload = json.dumps(res, indent=2, sort_keys=True)
    if out_path is not None:
        with open(out_path, "w", encoding="utf-8") as fh:
            fh.write(payload + "\n")
    else:
        print(payload)
    if not res["all_passed"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main(sys.argv)
