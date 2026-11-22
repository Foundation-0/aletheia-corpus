"""Pure-Q exact oracle (v1) for Track S4 (AUDIT-100): Nature-Inspired Deterministic
& Collective Mechanics.

Governance & Mathematical Discipline (Aletheia v2.0.0):
- Pure Python 3 standard library only; zero floats anywhere on trust paths.
- Zero bare assert statements; fail closed with typed NatureMechanicsError.
- Strict Law-4 N0 prior-art quarantine for all 10 DOI-verified biological models.
- Strict Law-5 anti-metaphor discipline: every biological mechanism is verified
  strictly as an exact mathematical operator with explicit must-fail controls.
- Full cryptographic Pillar-4 re-derivation of Pillars 1-3 and explicit
  live_graph_recounted boolean separating live recount vs standalone replay.
"""

from fractions import Fraction
import hashlib
import json
import re
import unicodedata


SCHEMA_VERSION = "aletheia.nature_mechanics_oracle.v1"
AUDIT_ID = "AUDIT-100"
CANONICAL_DECIMALS = 6

FORBIDDEN_METAPHOR_TOKENS = (
    "miracle",
    "quantumconsciousness",
    "divinecode",
    "magical",
    "numerology",
    "telepathy",
)

EXPECTED_PRIMARY_SOURCE_IDS = (
    "NAT-N0-01",
    "NAT-N0-02",
    "NAT-N0-03",
    "NAT-N0-04",
    "NAT-N0-05",
    "NAT-N0-06",
    "NAT-N0-07",
    "NAT-N0-08",
    "NAT-N0-09",
    "NAT-N0-10",
)

HEX64_RE = re.compile(r"[0-9a-f]{64}")
NON_ALNUM_RE = re.compile(r"[^a-z0-9]")


class NatureMechanicsError(ValueError):
    """Typed fail-closed error carrying a stable machine-readable code."""

    def __init__(self, code, message):
        super().__init__(f"{code}: {message}")
        self.code = code


def verify_no_floats(obj, path="root"):
    """Recursively reject float and complex values anywhere in a structure."""
    if isinstance(obj, (float, complex)):
        raise NatureMechanicsError("FLOAT_FORBIDDEN", f"float/complex at {path}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            verify_no_floats(k, f"{path}.<key>")
            verify_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple, set, frozenset)):
        for idx, item in enumerate(obj):
            verify_no_floats(item, f"{path}[{idx}]")


def require_non_empty_str(val, field):
    if not isinstance(val, str):
        raise NatureMechanicsError("INVALID_TYPE", f"{field} must be str")
    for ch in val:
        code = ord(ch)
        if code < 32 or code == 127 or unicodedata.category(ch) == "Cf":
            raise NatureMechanicsError("CONTROL_CHAR", f"{field} contains control or format char")
    stripped = val.strip()
    if not stripped:
        raise NatureMechanicsError("EMPTY_STRING", f"{field} must be non-empty")
    return stripped


def require_exact_bool(val, field):
    if not isinstance(val, bool):
        raise NatureMechanicsError("INVALID_BOOL", f"{field} must be bool")
    return val


def require_exact_int(val, field, min_value=None, max_value=None):
    if isinstance(val, bool) or not isinstance(val, int):
        raise NatureMechanicsError("INVALID_INT", f"{field} must be int")
    if min_value is not None and val < min_value:
        raise NatureMechanicsError("RANGE_ERROR", f"{field} < {min_value}")
    if max_value is not None and val > max_value:
        raise NatureMechanicsError("RANGE_ERROR", f"{field} > {max_value}")
    return val


def require_exact_fraction(val, field, min_value=None, max_value=None):
    if isinstance(val, bool):
        raise NatureMechanicsError("INVALID_FRACTION", f"{field} must not be bool")
    if isinstance(val, int):
        out = Fraction(val, 1)
    elif isinstance(val, Fraction):
        out = val
    elif isinstance(val, (list, tuple)) and len(val) == 2:
        num = require_exact_int(val[0], f"{field}[0]")
        den = require_exact_int(val[1], f"{field}[1]", min_value=1)
        out = Fraction(num, den)
    else:
        raise NatureMechanicsError("INVALID_FRACTION", f"{field} must be Fraction, int, or [num, den]")
    if min_value is not None and out < min_value:
        raise NatureMechanicsError("RANGE_ERROR", f"{field} < {min_value}")
    if max_value is not None and out > max_value:
        raise NatureMechanicsError("RANGE_ERROR", f"{field} > {max_value}")
    return out


def frac_str(val):
    f = require_exact_fraction(val, "frac")
    return f"{f.numerator}/{f.denominator}"


def frac_pair(val):
    f = require_exact_fraction(val, "frac_pair")
    return [f.numerator, f.denominator]


def format_exact_decimal(val, places=CANONICAL_DECIMALS):
    """Pure-integer half-up decimal formatting of a Fraction."""
    f = require_exact_fraction(val, "decimal_val")
    p = require_exact_int(places, "places", min_value=0, max_value=12)
    neg = f < 0
    mag = -f if neg else f
    scale = 10 ** p
    quot, rem = divmod(mag.numerator * scale, mag.denominator)
    if rem * 2 >= mag.denominator:
        quot += 1
    prefix = "-" if (neg and quot > 0) else ""
    if p == 0:
        return f"{prefix}{quot}"
    whole, frac_part = divmod(quot, scale)
    return f"{prefix}{whole}.{frac_part:0{p}d}"


def quantize_fraction_exact(val, denom, min_num=1):
    """Exact half-up rational quantization into (1/denom)*Z with optional floor."""
    f = require_exact_fraction(val, "q_val")
    d = require_exact_int(denom, "denom", min_value=1)
    mn = require_exact_int(min_num, "min_num")
    scaled = f * d
    quot, rem = divmod(scaled.numerator, scaled.denominator)
    if rem * 2 >= scaled.denominator:
        quot += 1
    if quot < mn:
        quot = mn
    return Fraction(quot, d)


def canonical_json_bytes(payload):
    verify_no_floats(payload, "canonical_json")
    return json.dumps(
        payload,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
    ).encode("utf-8")


def canonical_sha256(payload):
    return hashlib.sha256(canonical_json_bytes(payload)).hexdigest()


def enforce_law5_label_hygiene(operator_labels):
    """Feature/operator label hygiene filter (NOT a mathematical proof of validity)."""
    verify_no_floats(operator_labels, "operator_labels")
    if not isinstance(operator_labels, (list, tuple)) or len(operator_labels) == 0:
        raise NatureMechanicsError("INVALID_LABELS", "operator_labels must be non-empty sequence")
    seen = set()
    cleaned = []
    for idx, raw in enumerate(operator_labels):
        name = unicodedata.normalize("NFKC", require_non_empty_str(raw, f"operator_labels[{idx}]")).lower()
        compact = NON_ALNUM_RE.sub("", name)
        if not compact:
            raise NatureMechanicsError("EMPTY_STRING", f"operator_labels[{idx}] has no alnum chars")
        if compact in seen:
            raise NatureMechanicsError("DUPLICATE_LABEL", f"duplicate label {name}")
        for bad in FORBIDDEN_METAPHOR_TOKENS:
            if bad in compact:
                raise NatureMechanicsError("METAPHOR_FORBIDDEN", f"forbidden metaphor token in {name}")
        seen.add(compact)
        cleaned.append(name)
    return {
        "label_filter_ok": True,
        "guard_scope": "label_filter_only_not_mathematical_proof",
        "label_count": len(cleaned),
        "labels": cleaned,
    }


# =============================================================================
# Exact Pure-Q Linear Algebra, Kirchhoff Solver & Schur Complement
# =============================================================================


def solve_linear_multi_exact(matrix_a, rhs_cols):
    """Exact sparse-pivot Gauss-Jordan solver over Q for A * X = B (multiple RHS columns)."""
    verify_no_floats({"a": matrix_a, "b": rhs_cols}, "solve_linear_multi_exact")
    if not isinstance(matrix_a, (list, tuple)) or len(matrix_a) == 0:
        raise NatureMechanicsError("INVALID_MATRIX", "matrix_a must be non-empty square matrix")
    m = len(matrix_a)
    if not isinstance(rhs_cols, (list, tuple)) or len(rhs_cols) == 0:
        raise NatureMechanicsError("INVALID_RHS", "rhs_cols must be non-empty list of columns")
    k = len(rhs_cols)
    for col in rhs_cols:
        if not isinstance(col, (list, tuple)) or len(col) != m:
            raise NatureMechanicsError("DIMENSION_MISMATCH", "rhs column length != matrix size")

    aug = []
    for i in range(m):
        row = matrix_a[i]
        if not isinstance(row, (list, tuple)) or len(row) != m:
            raise NatureMechanicsError("INVALID_MATRIX", f"row {i} length != {m}")
        aug.append(
            [require_exact_fraction(v, f"A[{i}][{j}]") for j, v in enumerate(row)]
            + [require_exact_fraction(rhs_cols[c][i], f"B[{c}][{i}]") for c in range(k)]
        )

    total_cols = m + k
    for col in range(m):
        piv = None
        best_nnz = total_cols + 1
        for r in range(col, m):
            if aug[r][col] != 0:
                nnz = 0
                row_r = aug[r]
                for c_idx in range(col, m):
                    if row_r[c_idx] != 0:
                        nnz += 1
                if nnz < best_nnz:
                    best_nnz = nnz
                    piv = r
        if piv is None:
            raise NatureMechanicsError("SINGULAR_MATRIX", f"singular matrix at column {col}")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        row_p = aug[col]
        pv = row_p[col]
        if pv != 1:
            for c_idx in range(col, total_cols):
                if row_p[c_idx] != 0:
                    row_p[c_idx] = row_p[c_idx] / pv
        for r in range(m):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                row_r = aug[r]
                row_r[col] = Fraction(0, 1)
                for c_idx in range(col + 1, total_cols):
                    if row_p[c_idx] != 0:
                        row_r[c_idx] = row_r[c_idx] - fac * row_p[c_idx]

    return [[aug[r][m + c] for r in range(m)] for c in range(k)]


def build_weighted_laplacian(n_nodes, edges, conductances, lengths=None):
    """Build exact weighted Kirchhoff Laplacian L = B diag(D_e / L_e) B^T."""
    n = require_exact_int(n_nodes, "n_nodes", min_value=2)
    if not isinstance(edges, (list, tuple)) or len(edges) == 0:
        raise NatureMechanicsError("INVALID_GRAPH", "edges must be non-empty sequence")
    if not isinstance(conductances, (list, tuple)) or len(conductances) != len(edges):
        raise NatureMechanicsError("LENGTH_MISMATCH", "conductances length != edges length")
    lens = [Fraction(1, 1)] * len(edges) if lengths is None else lengths
    if not isinstance(lens, (list, tuple)) or len(lens) != len(edges):
        raise NatureMechanicsError("LENGTH_MISMATCH", "lengths length != edges length")

    lap = [[Fraction(0, 1) for _ in range(n)] for _ in range(n)]
    for idx, edge in enumerate(edges):
        if not isinstance(edge, (list, tuple)) or len(edge) != 2:
            raise NatureMechanicsError("INVALID_EDGE", f"edge[{idx}] must be (u, v)")
        u = require_exact_int(edge[0], f"edge[{idx}][0]", 0, n - 1)
        v = require_exact_int(edge[1], f"edge[{idx}][1]", 0, n - 1)
        if u == v:
            raise NatureMechanicsError("SELF_LOOP", f"self-loop on node {u}")
        d_val = require_exact_fraction(conductances[idx], f"D[{idx}]")
        l_val = require_exact_fraction(lens[idx], f"L[{idx}]")
        if d_val <= 0 or l_val <= 0:
            raise NatureMechanicsError("NON_POSITIVE_WEIGHT", f"edge[{idx}] conductance/length must be > 0")
        w = d_val / l_val
        lap[u][u] += w
        lap[v][v] += w
        lap[u][v] -= w
        lap[v][u] -= w
    return lap


def solve_kirchhoff_exact(n_nodes, edges, conductances, flux_vec, ground=0, lengths=None):
    """Solve L(D) * p = s with p[ground] = 0 and verify exact 0/1 residual."""
    n = require_exact_int(n_nodes, "n_nodes", min_value=2)
    g_node = require_exact_int(ground, "ground", 0, n - 1)
    if not isinstance(flux_vec, (list, tuple)) or len(flux_vec) != n:
        raise NatureMechanicsError("DIMENSION_MISMATCH", "flux_vec length != n_nodes")
    s_clean = [require_exact_fraction(v, f"flux[{i}]") for i, v in enumerate(flux_vec)]
    if sum(s_clean, Fraction(0, 1)) != 0:
        raise NatureMechanicsError("FLUX_UNBALANCED", "sum(flux_vec) must equal 0")

    lap = build_weighted_laplacian(n, edges, conductances, lengths=lengths)
    free = [i for i in range(n) if i != g_node]
    lap_red = [[lap[r][c] for c in free] for r in free]
    rhs_red = [s_clean[r] for r in free]
    p_red = solve_linear_multi_exact(lap_red, [rhs_red])[0]

    pot = [Fraction(0, 1)] * n
    for node_idx, val in zip(free, p_red):
        pot[node_idx] = val

    # Verify exact Kirchhoff residual across ALL nodes (including grounded node)
    for r in range(n):
        acc = Fraction(0, 1)
        for c in range(n):
            if lap[r][c] != 0 and pot[c] != 0:
                acc += lap[r][c] * pot[c]
        if acc != s_clean[r]:
            raise NatureMechanicsError("KIRCHHOFF_RESIDUAL", f"residual mismatch at node {r}")

    lens = [Fraction(1, 1)] * len(edges) if lengths is None else lengths
    flows = []
    for idx, (u, v) in enumerate(edges):
        d_val = require_exact_fraction(conductances[idx], f"D[{idx}]")
        l_val = require_exact_fraction(lens[idx], f"L[{idx}]")
        flows.append((d_val / l_val) * (pot[u] - pot[v]))
    return pot, flows


def schur_complement_exact(laplacian, terminals):
    """Exact Schur complement S = L_AA - L_AB * L_BB^{-1} * L_BA eliminating internal B = V \\ A."""
    verify_no_floats({"lap": laplacian, "terms": terminals}, "schur_complement_exact")
    if not isinstance(laplacian, (list, tuple)) or len(laplacian) < 2:
        raise NatureMechanicsError("INVALID_MATRIX", "laplacian must be at least 2x2")
    n = len(laplacian)
    if not isinstance(terminals, (list, tuple)) or len(terminals) < 2:
        raise NatureMechanicsError("INVALID_TERMINALS", "need at least 2 distinct terminals")
    a_list = []
    a_set = set()
    for idx, t in enumerate(terminals):
        ti = require_exact_int(t, f"terminals[{idx}]", 0, n - 1)
        if ti in a_set:
            raise NatureMechanicsError("DUPLICATE_TERMINAL", f"duplicate terminal {ti}")
        a_set.add(ti)
        a_list.append(ti)
    b_list = [i for i in range(n) if i not in a_set]
    k = len(a_list)
    if not b_list:
        return [[require_exact_fraction(laplacian[r][c], "L_AA") for c in a_list] for r in a_list]

    l_bb = [[laplacian[r][c] for c in b_list] for r in b_list]
    l_ba_cols = [[laplacian[r][aj] for r in b_list] for aj in a_list]
    x_cols = solve_linear_multi_exact(l_bb, l_ba_cols)

    schur = [[Fraction(0, 1) for _ in range(k)] for _ in range(k)]
    for i, ai in enumerate(a_list):
        for j, aj in enumerate(a_list):
            val = require_exact_fraction(laplacian[ai][aj], "L_AA")
            xj = x_cols[j]
            for bi_idx, bi in enumerate(b_list):
                if laplacian[ai][bi] != 0 and xj[bi_idx] != 0:
                    val -= laplacian[ai][bi] * xj[bi_idx]
            schur[i][j] = val
    return schur


# =============================================================================
# Pillar 1: Colony Governance Operators (N1a Seeley, N1b Deneubourg/Robinson, N1c Bonabeau)
# =============================================================================


def evaluate_seeley_cross_inhibition_exact(
    gamma=Fraction(1, 10),
    alpha=Fraction(1, 5),
    rho=Fraction(1, 1),
    sigma_lo=Fraction(1, 16),
    sigma_hi=Fraction(2, 1),
    dt=Fraction(1, 4),
    eps=Fraction(1, 1000),
    steps=60,
):
    """N1a: Exact pure-Q Seeley (2012) cross-inhibition pitchfork bifurcation verifier."""
    verify_no_floats(
        {"g": gamma, "a": alpha, "r": rho, "slo": sigma_lo, "shi": sigma_hi, "dt": dt, "eps": eps, "st": steps},
        "n1a",
    )
    g = require_exact_fraction(gamma, "gamma")
    a = require_exact_fraction(alpha, "alpha")
    r = require_exact_fraction(rho, "rho")
    slo = require_exact_fraction(sigma_lo, "sigma_lo")
    shi = require_exact_fraction(sigma_hi, "sigma_hi")
    step_dt = require_exact_fraction(dt, "dt")
    ep = require_exact_fraction(eps, "eps")
    n_steps = require_exact_int(steps, "steps", min_value=5, max_value=200)

    if g <= 0 or a <= 0 or r <= a or step_dt <= 0 or step_dt > Fraction(1, 2) or ep <= 0 or slo < 0 or shi <= 0:
        raise NatureMechanicsError("INVALID_PARAMS", "invalid Seeley parameters (require g>0, r>a>0, 0<dt<=1/2, eps>0)")

    sigma_crit = (4 * g * a * r) / ((r - a) * (r - a))
    u_crit = a / r
    x_crit = (r - a) / (2 * r)
    # Exact 0/1 algebraic fixed-point & antisymmetric-eigenvalue residual at sigma = sigma_crit
    fp_residual = g * u_crit + (r * u_crit - a) * x_crit - sigma_crit * x_crit * x_crit
    lam_crit = r * u_crit - a

    def _run_euler(sigma_val):
        # Start near the critical symmetric state with tiny asymmetry +eps / -eps
        x1 = x_crit + ep
        x2 = x_crit - ep
        init_gap = abs(x1 - x2)
        for _ in range(n_steps):
            u = Fraction(1, 1) - x1 - x2
            dx1 = g * u + r * u * x1 - a * x1 - sigma_val * x1 * x2
            dx2 = g * u + r * u * x2 - a * x2 - sigma_val * x2 * x1
            nx1 = x1 + step_dt * dx1
            nx2 = x2 + step_dt * dx2
            if nx1 < 0:
                nx1 = Fraction(0, 1)
            if nx2 < 0:
                nx2 = Fraction(0, 1)
            if nx1 + nx2 > Fraction(1, 1):
                tot = nx1 + nx2
                nx1 = nx1 / tot
                nx2 = nx2 / tot
            # Quantize to 10^6 denominator to prevent exact rational bit explosion over 30 nonlinear steps
            x1 = quantize_fraction_exact(nx1, 1000000, min_num=0)
            x2 = quantize_fraction_exact(nx2, 1000000, min_num=0)
        final_gap = abs(x1 - x2)
        return x1, x2, init_gap, final_gap

    lo_x1, lo_x2, lo_init_gap, lo_final_gap = _run_euler(slo)
    hi_x1, hi_x2, hi_init_gap, hi_final_gap = _run_euler(shi)

    subcrit_deadlock_stable = slo < sigma_crit and lo_final_gap < lo_init_gap
    supercrit_breaks_symmetry = shi > sigma_crit and hi_final_gap > hi_init_gap * 10
    exact_crit_verified = fp_residual == 0 and lam_crit == 0

    return {
        "gamma_exact": frac_str(g),
        "alpha_exact": frac_str(a),
        "rho_exact": frac_str(r),
        "sigma_crit_exact": frac_str(sigma_crit),
        "sigma_crit_dec6": format_exact_decimal(sigma_crit),
        "x_star_crit_exact": frac_str(x_crit),
        "u_star_crit_exact": frac_str(u_crit),
        "critical_fixed_point_residual_exact": frac_str(fp_residual),
        "critical_antisym_eigenvalue_exact": frac_str(lam_crit),
        "sigma_lo_exact": frac_str(slo),
        "sigma_hi_exact": frac_str(shi),
        "subcritical_init_gap_dec6": format_exact_decimal(lo_init_gap),
        "subcritical_final_gap_dec6": format_exact_decimal(lo_final_gap),
        "subcritical_final_x_dec6": [format_exact_decimal(lo_x1), format_exact_decimal(lo_x2)],
        "supercritical_init_gap_dec6": format_exact_decimal(hi_init_gap),
        "supercritical_final_gap_dec6": format_exact_decimal(hi_final_gap),
        "supercritical_final_x_dec6": [format_exact_decimal(hi_x1), format_exact_decimal(hi_x2)],
        "exact_critical_point_verified": exact_crit_verified,
        "subcritical_deadlock_stable": subcrit_deadlock_stable,
        "supercritical_symmetry_broken": supercrit_breaks_symmetry,
        "passed": exact_crit_verified and subcrit_deadlock_stable and supercrit_breaks_symmetry,
    }


def evaluate_ant_pheromone_switching_exact(
    k_base=Fraction(1, 1),
    c1_init=Fraction(20, 1),
    c2_init=Fraction(0, 1),
    q1=Fraction(1, 1),
    q2=Fraction(3, 1),
    evap_rho=Fraction(1, 4),
    neg_lambda=Fraction(2, 1),
    n1_marker=Fraction(5, 1),
    steps=25,
):
    """N1b: Exact pure-Q Deneubourg (1990) lock-in vs Robinson (2005) negative no-entry switching."""
    verify_no_floats(
        {"k": k_base, "c1": c1_init, "c2": c2_init, "q1": q1, "q2": q2, "r": evap_rho, "l": neg_lambda, "n1": n1_marker, "s": steps},
        "n1b",
    )
    k = require_exact_fraction(k_base, "k_base")
    c1_0 = require_exact_fraction(c1_init, "c1_init")
    c2_0 = require_exact_fraction(c2_init, "c2_init")
    qual1 = require_exact_fraction(q1, "q1")
    qual2 = require_exact_fraction(q2, "q2")
    rho = require_exact_fraction(evap_rho, "evap_rho")
    lam = require_exact_fraction(neg_lambda, "neg_lambda")
    n1 = require_exact_fraction(n1_marker, "n1_marker")
    n_steps = require_exact_int(steps, "steps", min_value=5, max_value=200)

    if k <= 0 or c1_0 < 0 or c2_0 < 0 or qual1 <= 0 or qual2 <= qual1 or rho <= 0 or rho >= 1 or lam <= 0 or n1 <= 0:
        raise NatureMechanicsError("INVALID_PARAMS", "invalid N1b pheromone parameters")

    def _run_bridge(rho_val, lam_val, n1_val):
        c1, c2 = c1_0, c2_0
        switch_step = None
        p2 = Fraction(0, 1)
        for t in range(1, n_steps + 1):
            w1 = ((k + c1) * (k + c1)) / (Fraction(1, 1) + lam_val * n1_val)
            w2 = (k + c2) * (k + c2)
            p1 = w1 / (w1 + w2)
            p2 = w2 / (w1 + w2)
            if switch_step is None and p2 > Fraction(1, 2):
                switch_step = t
            c1 = quantize_fraction_exact((Fraction(1, 1) - rho_val) * c1 + qual1 * p1, 100000, min_num=0)
            c2 = quantize_fraction_exact((Fraction(1, 1) - rho_val) * c2 + qual2 * p2, 100000, min_num=0)
        return p2, switch_step, c1, c2

    p2_lock, sw_lock, _, _ = _run_bridge(Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))
    p2_evap, sw_evap, _, _ = _run_bridge(rho, Fraction(0, 1), Fraction(0, 1))
    p2_neg, sw_neg, _, _ = _run_bridge(rho, lam, n1)

    lock_in_trapped = p2_lock < Fraction(1, 2) and sw_lock is None
    neg_marker_reroutes = p2_neg > Fraction(1, 2) and sw_neg is not None
    neg_beats_evap = p2_neg > p2_evap and (sw_evap is None or (sw_neg is not None and sw_neg < sw_evap))

    return {
        "lock_in_final_p2_dec6": format_exact_decimal(p2_lock),
        "lock_in_switch_step": sw_lock,
        "evap_only_final_p2_dec6": format_exact_decimal(p2_evap),
        "evap_only_switch_step": sw_evap,
        "negative_marker_final_p2_dec6": format_exact_decimal(p2_neg),
        "negative_marker_switch_step": sw_neg,
        "lock_in_trapped_control": lock_in_trapped,
        "negative_marker_reroutes": neg_marker_reroutes,
        "negative_marker_beats_evap_only": neg_beats_evap,
        "passed": lock_in_trapped and neg_marker_reroutes and neg_beats_evap,
    }


def evaluate_response_threshold_load_balance_exact(
    delta=Fraction(1, 4),
    alpha_cap=Fraction(1, 1),
    xi=Fraction(1, 10),
    phi=Fraction(1, 20),
    theta_min=Fraction(1, 5),
    theta_max=Fraction(5, 1),
    steps=30,
):
    """N1c: Exact pure-Q Bonabeau-Theraulaz (1996) Hill-2 adaptive response-threshold load balancer."""
    verify_no_floats(
        {"d": delta, "a": alpha_cap, "x": xi, "p": phi, "tmin": theta_min, "tmax": theta_max, "s": steps},
        "n1c",
    )
    d = require_exact_fraction(delta, "delta")
    a = require_exact_fraction(alpha_cap, "alpha_cap")
    x = require_exact_fraction(xi, "xi")
    ph = require_exact_fraction(phi, "phi")
    tmin = require_exact_fraction(theta_min, "theta_min")
    tmax = require_exact_fraction(theta_max, "theta_max")
    n_steps = require_exact_int(steps, "steps", min_value=5, max_value=200)

    if d <= 0 or a <= 0 or x <= 0 or ph <= 0 or tmin <= 0 or tmax <= tmin:
        raise NatureMechanicsError("INVALID_PARAMS", "invalid N1c response-threshold parameters")

    def _run_colony(demand_delta):
        # 2 tasks, 2 equal-size specialist seats with slight initial preference (19/10 vs 21/10)
        s = [Fraction(1, 1), Fraction(1, 1)]
        theta = [
            [Fraction(19, 10), Fraction(21, 10)],
            [Fraction(21, 10), Fraction(19, 10)],
        ]
        init_gap = (theta[0][1] - theta[0][0]) + (theta[1][0] - theta[1][1])
        for _ in range(n_steps):
            # Hill-2 activation fractions T_{i,j} = s_j^2 / (s_j^2 + theta_{i,j}^2)
            act = [[Fraction(0, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(0, 1)]]
            for i in range(2):
                for j in range(2):
                    sj2 = s[j] * s[j]
                    th2 = theta[i][j] * theta[i][j]
                    act[i][j] = quantize_fraction_exact(sj2 / (sj2 + th2), 100000, min_num=0)
            # Normalize per-seat effort if sum > 1 so seat never exceeds 100% capacity
            for i in range(2):
                tot_i = act[i][0] + act[i][1]
                if tot_i > Fraction(1, 1):
                    act[i][0] = quantize_fraction_exact(act[i][0] / tot_i, 100000, min_num=0)
                    act[i][1] = quantize_fraction_exact(act[i][1] / tot_i, 100000, min_num=0)
            # Update stimulus & thresholds
            for j in range(2):
                work_j = (act[0][j] + act[1][j]) / 2
                ns = s[j] + demand_delta - a * work_j
                s[j] = Fraction(0, 1) if ns < 0 else quantize_fraction_exact(ns, 100000, min_num=0)
            for i in range(2):
                for j in range(2):
                    nt = theta[i][j] - x * act[i][j] + ph * (Fraction(1, 1) - act[i][j])
                    if nt < tmin:
                        nt = tmin
                    elif nt > tmax:
                        nt = tmax
                    theta[i][j] = quantize_fraction_exact(nt, 100000, min_num=0)
        final_gap = (theta[0][1] - theta[0][0]) + (theta[1][0] - theta[1][1])
        return s, theta, init_gap, final_gap

    s_ok, th_ok, gap_init, gap_final = _run_colony(d)
    # Must-fail overloaded control: demand > maximum seat capacity (a + 1/2)
    s_over, _, _, _ = _run_colony(a + Fraction(1, 2))

    stimulus_bounded = max(s_ok) < Fraction(2, 1)
    specialization_emerged = gap_final > gap_init
    overload_diverges = min(s_over) > Fraction(5, 1)

    return {
        "balanced_final_stimuli_dec6": [format_exact_decimal(v) for v in s_ok],
        "balanced_final_thresholds_dec6": [[format_exact_decimal(v) for v in row] for row in th_ok],
        "specialization_gap_init_dec6": format_exact_decimal(gap_init),
        "specialization_gap_final_dec6": format_exact_decimal(gap_final),
        "overload_final_stimuli_dec6": [format_exact_decimal(v) for v in s_over],
        "stimulus_bounded": stimulus_bounded,
        "specialization_emerged": specialization_emerged,
        "overload_diverges_control": overload_diverges,
        "passed": stimulus_bounded and specialization_emerged and overload_diverges,
    }


def audit_colony_governance_exact(n1a_params=None, n1b_params=None, n1c_params=None):
    """Pillar 1: Combined colony governance operators (N1a, N1b, N1c)."""
    p1a = evaluate_seeley_cross_inhibition_exact(**(n1a_params or {}))
    p1b = evaluate_ant_pheromone_switching_exact(**(n1b_params or {}))
    p1c = evaluate_response_threshold_load_balance_exact(**(n1c_params or {}))
    passed = p1a["passed"] and p1b["passed"] and p1c["passed"]
    return {
        "n1a_seeley_cross_inhibition": p1a,
        "n1b_ant_pheromone_switching": p1b,
        "n1c_response_threshold_load_balance": p1c,
        "passed": passed,
    }


# =============================================================================
# Pillar 2: Mycelium / Physarum Exact Kirchhoff-Schur Adaptive Router (N2)
# =============================================================================


def run_physarum_network_exact(
    n_nodes,
    edges,
    lengths,
    terminal_pairs,
    steps=15,
    dt=Fraction(1, 2),
    hill=False,
    quantize_denom=10000,
    min_conductance_num=1,
):
    """Pure-Q discrete-time Tero/Bonifaci-Mehlhorn-Varma Physarum router."""
    n = require_exact_int(n_nodes, "n_nodes", min_value=2)
    n_steps = require_exact_int(steps, "steps", min_value=1, max_value=100)
    step_dt = require_exact_fraction(dt, "dt")
    if step_dt <= 0 or step_dt > Fraction(1, 1):
        raise NatureMechanicsError("INVALID_PARAMS", "dt must be in (0, 1]")
    if not isinstance(terminal_pairs, (list, tuple)) or len(terminal_pairs) == 0:
        raise NatureMechanicsError("INVALID_TERMINALS", "terminal_pairs must be non-empty")
    clean_pairs = []
    for idx, pair in enumerate(terminal_pairs):
        if not isinstance(pair, (list, tuple)) or len(pair) != 2:
            raise NatureMechanicsError("INVALID_TERMINALS", f"terminal_pairs[{idx}] must be (src, dst)")
        s_i = require_exact_int(pair[0], f"pair[{idx}][0]", 0, n - 1)
        t_i = require_exact_int(pair[1], f"pair[{idx}][1]", 0, n - 1)
        if s_i == t_i:
            raise NatureMechanicsError("INVALID_TERMINALS", f"terminal_pairs[{idx}] src == dst")
        clean_pairs.append((s_i, t_i))

    use_hill = require_exact_bool(hill, "hill")
    q_den = require_exact_int(quantize_denom, "quantize_denom", min_value=10)
    min_num = require_exact_int(min_conductance_num, "min_conductance_num", min_value=1)

    m = len(edges)
    d_vec = [Fraction(1, 1) for _ in range(m)]
    lens_clean = [require_exact_fraction(lv, f"lengths[{i}]") for i, lv in enumerate(lengths)]

    # Ground node 0 for multi-RHS simultaneous solve across all terminal pairs in a single elimination!
    free = [i for i in range(1, n)]
    for _ in range(n_steps):
        lap = build_weighted_laplacian(n, edges, d_vec, lengths=lens_clean)
        lap_red = [[lap[r][c] for c in free] for r in free]
        rhs_cols = []
        for s_i, t_i in clean_pairs:
            col = [Fraction(0, 1) for _ in free]
            if s_i != 0:
                col[s_i - 1] = Fraction(1, 1)
            if t_i != 0:
                col[t_i - 1] = Fraction(-1, 1)
            rhs_cols.append(col)
        sol_cols = solve_linear_multi_exact(lap_red, rhs_cols)

        q_acc = [Fraction(0, 1) for _ in range(m)]
        for p_red in sol_cols:
            pot = [Fraction(0, 1)] + p_red
            for e_idx, (u, v) in enumerate(edges):
                q_e = abs((d_vec[e_idx] / lens_clean[e_idx]) * (pot[u] - pot[v]))
                q_acc[e_idx] += q_e

        next_d = []
        n_pairs = len(clean_pairs)
        for e_idx in range(m):
            q_avg = q_acc[e_idx] / n_pairs
            fq = (q_avg * q_avg) / (Fraction(1, 1) + q_avg * q_avg) if use_hill else q_avg
            raw = (Fraction(1, 1) - step_dt) * d_vec[e_idx] + step_dt * fq
            next_d.append(quantize_fraction_exact(raw, q_den, min_num=min_num))
        d_vec = next_d
    return d_vec


def evaluate_synthetic_physarum_benchmarks_exact():
    """Exact known-answer parallel-bridge & Wheatstone-diamond Kirchhoff-Schur benchmarks."""
    # Benchmark 1: Unequal parallel bridge (nodes 0-1-3 length 2 vs 0-2-3 length 6)
    p_edges = [(0, 1), (1, 3), (0, 2), (2, 3)]
    p_lens = [Fraction(1, 1), Fraction(1, 1), Fraction(3, 1), Fraction(3, 1)]
    p_d0 = [Fraction(1, 1)] * 4
    p_flux = [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(-1, 1)]
    pot_p, _ = solve_kirchhoff_exact(4, p_edges, p_d0, p_flux, ground=3, lengths=p_lens)
    lap_p = build_weighted_laplacian(4, p_edges, p_d0, lengths=p_lens)
    schur_p = schur_complement_exact(lap_p, [0, 3])
    # Exact parallel effective resistance: (2 * 6) / (2 + 6) = 12/8 = 3/2!
    p_reff_full = pot_p[0] - pot_p[3]
    p_reff_schur = Fraction(1, 1) / schur_p[0][0]
    p_schur_res = abs(p_reff_full - p_reff_schur)
    d_par = run_physarum_network_exact(4, p_edges, p_lens, [(0, 3)], steps=20, dt=Fraction(1, 2), quantize_denom=10000)
    par_shortest_wins = (
        p_reff_full == Fraction(3, 2)
        and p_schur_res == 0
        and d_par[0] > Fraction(9, 10)
        and d_par[2] < Fraction(1, 10)
    )

    # Benchmark 2: 4-node Wheatstone diamond with diagonal chord (1, 2)
    w_edges = [(0, 1), (1, 3), (0, 2), (2, 3), (1, 2)]
    w_lens = [Fraction(1, 1), Fraction(1, 1), Fraction(2, 1), Fraction(2, 1), Fraction(1, 1)]
    w_d0 = [Fraction(1, 1)] * 5
    pot_w, flows_w = solve_kirchhoff_exact(4, w_edges, w_d0, p_flux, ground=3, lengths=w_lens)
    lap_w = build_weighted_laplacian(4, w_edges, w_d0, lengths=w_lens)
    schur_w = schur_complement_exact(lap_w, [0, 3])
    w_reff_full = pot_w[0] - pot_w[3]
    w_reff_schur = Fraction(1, 1) / schur_w[0][0]
    w_schur_res = abs(w_reff_full - w_reff_schur)

    # Single-pair linear Physarum selects shortest path (0,1)-(1,3) and prunes (0,2),(2,3),(1,2)
    d_w_single = run_physarum_network_exact(4, w_edges, w_lens, [(0, 3)], steps=25, dt=Fraction(1, 2), quantize_denom=10000)
    w_single_prunes_to_shortest = (
        min(d_w_single[0], d_w_single[1]) > Fraction(9, 10)
        and max(d_w_single[2], d_w_single[3], d_w_single[4]) < Fraction(1, 10)
    )

    # Multi-pair demand {(0,3), (0,2)} retains backup edges beyond a single shortest path!
    d_w_multi = run_physarum_network_exact(
        4, w_edges, w_lens, [(0, 3), (0, 2)], steps=25, dt=Fraction(1, 2), quantize_denom=10000
    )
    single_active_cnt = sum(1 for d in d_w_single if d >= Fraction(1, 10))
    multi_active_cnt = sum(1 for d in d_w_multi if d >= Fraction(1, 10))
    multi_retains_backup = multi_active_cnt > single_active_cnt

    # Severing shortest edge (0,1) forces exact Kirchhoff rerouting over (0,2)-(2,3) & (0,2)-(1,2)-(1,3)
    sev_edges = w_edges[1:]
    sev_lens = w_lens[1:]
    sev_d0 = [Fraction(1, 1)] * 4
    pot_sev, flows_sev = solve_kirchhoff_exact(4, sev_edges, sev_d0, p_flux, ground=3, lengths=sev_lens)
    w_reff_sev = pot_sev[0] - pot_sev[3]
    q_edge02_before = abs(flows_w[2])
    q_edge02_after = abs(flows_sev[1])
    severing_reroutes = w_reff_sev > w_reff_full and q_edge02_after == Fraction(1, 1) and q_edge02_after > q_edge02_before

    return {
        "parallel_reff_exact": frac_str(p_reff_full),
        "parallel_schur_residual_exact": frac_str(p_schur_res),
        "parallel_final_conductances_dec6": [format_exact_decimal(d) for d in d_par],
        "parallel_shortest_selected": par_shortest_wins,
        "wheatstone_reff_intact_exact": frac_str(w_reff_full),
        "wheatstone_reff_schur_exact": frac_str(w_reff_schur),
        "wheatstone_schur_residual_exact": frac_str(w_schur_res),
        "wheatstone_single_pair_conductances_dec6": [format_exact_decimal(d) for d in d_w_single],
        "wheatstone_multi_pair_conductances_dec6": [format_exact_decimal(d) for d in d_w_multi],
        "wheatstone_single_active_edges": single_active_cnt,
        "wheatstone_multi_active_edges": multi_active_cnt,
        "wheatstone_reff_severed_exact": frac_str(w_reff_sev),
        "wheatstone_backup_flux_before_exact": frac_str(q_edge02_before),
        "wheatstone_backup_flux_after_exact": frac_str(q_edge02_after),
        "wheatstone_schur_exact_zero": w_schur_res == 0,
        "wheatstone_shortest_selected": w_single_prunes_to_shortest,
        "wheatstone_multi_pair_retains_backup": multi_retains_backup,
        "wheatstone_severing_reroutes": severing_reroutes,
        "passed": (
            par_shortest_wins
            and w_schur_res == 0
            and w_single_prunes_to_shortest
            and multi_retains_backup
            and severing_reroutes
        ),
    }


def audit_physarum_kirchhoff_schur_exact(live_graph_metrics):
    """Pillar 2: Synthetic Kirchhoff-Schur benchmarks + live cross_pollination_graph.json audit."""
    verify_no_floats(live_graph_metrics, "pillar2_live")
    synth = evaluate_synthetic_physarum_benchmarks_exact()

    if not isinstance(live_graph_metrics, dict):
        raise NatureMechanicsError("INVALID_METRICS", "live_graph_metrics must be dict")
    req_keys = {
        "total_nodes",
        "directed_edges",
        "undirected_simple_edges_all",
        "connected_components",
        "giant_component_nodes",
        "giant_component_edges",
        "two_core_nodes",
        "two_core_edges",
        "top_hub_id",
        "top_hub_degree",
        "schur_terminal_count",
        "schur_max_residual",
        "reff_warp_bayt_intact",
        "reff_warp_bayt_after_direct_edge_cut",
        "aletheia_removal_components",
        "aletheia_removal_residual_giant",
        "sched_a_active_edges",
        "sched_b_active_edges",
        "sched_ab_inter_edges",
        "sched_ab_union_edges",
    }
    if set(live_graph_metrics.keys()) != req_keys:
        raise NatureMechanicsError("INVALID_METRICS", "live_graph_metrics keys mismatch")

    tot_n = require_exact_int(live_graph_metrics["total_nodes"], "total_nodes", min_value=2)
    dir_e = require_exact_int(live_graph_metrics["directed_edges"], "directed_edges", min_value=1)
    und_e = require_exact_int(live_graph_metrics["undirected_simple_edges_all"], "undirected_simple_edges_all", min_value=1, max_value=dir_e)
    n_comp = require_exact_int(live_graph_metrics["connected_components"], "connected_components", min_value=1, max_value=tot_n)
    gc_n = require_exact_int(live_graph_metrics["giant_component_nodes"], "giant_component_nodes", min_value=2, max_value=tot_n)
    gc_e = require_exact_int(live_graph_metrics["giant_component_edges"], "giant_component_edges", min_value=gc_n - 1, max_value=und_e)
    if gc_n + n_comp - 1 > tot_n:
        raise NatureMechanicsError("CONSERVATION_ERROR", "giant_component_nodes + (connected_components - 1) > total_nodes")
    if n_comp == 1 and (gc_n != tot_n or gc_e != und_e):
        raise NatureMechanicsError("CONSERVATION_ERROR", "single-component graph must have gc == total")
    if und_e > tot_n * (tot_n - 1) // 2 or gc_e > gc_n * (gc_n - 1) // 2:
        raise NatureMechanicsError("CONSERVATION_ERROR", "undirected simple edges exceed complete graph K_n bound")

    c2_n = require_exact_int(live_graph_metrics["two_core_nodes"], "two_core_nodes", min_value=0, max_value=gc_n)
    c2_e = require_exact_int(live_graph_metrics["two_core_edges"], "two_core_edges", min_value=0, max_value=gc_e)
    if c2_n == 0:
        if c2_e != 0 or gc_e != gc_n - 1:
            raise NatureMechanicsError("CONSERVATION_ERROR", "empty 2-core requires 0 2-core edges and acyclic tree gc_e == gc_n - 1")
    elif c2_n < 3 or c2_e < c2_n or c2_e > c2_n * (c2_n - 1) // 2:
        raise NatureMechanicsError("CONSERVATION_ERROR", "impossible simple-graph 2-core")

    hub_id = require_non_empty_str(live_graph_metrics["top_hub_id"], "top_hub_id")
    hub_deg = require_exact_int(live_graph_metrics["top_hub_degree"], "top_hub_degree", min_value=1, max_value=gc_n - 1)
    s_terms = require_exact_int(live_graph_metrics["schur_terminal_count"], "schur_terminal_count", min_value=2, max_value=gc_n)
    s_res = require_exact_fraction(live_graph_metrics["schur_max_residual"], "schur_max_residual", min_value=Fraction(0, 1))
    r_intact = require_exact_fraction(live_graph_metrics["reff_warp_bayt_intact"], "reff_warp_bayt_intact")
    r_cut = require_exact_fraction(live_graph_metrics["reff_warp_bayt_after_direct_edge_cut"], "reff_warp_bayt_after_direct_edge_cut")
    if r_intact <= 0 or r_cut <= 0:
        raise NatureMechanicsError("RANGE_ERROR", "effective resistances must be > 0")

    rem_comp = require_exact_int(live_graph_metrics["aletheia_removal_components"], "aletheia_removal_components", min_value=1, max_value=gc_n - 1)
    rem_gc = require_exact_int(live_graph_metrics["aletheia_removal_residual_giant"], "aletheia_removal_residual_giant", min_value=1, max_value=gc_n - 1)
    if rem_gc + rem_comp - 1 > gc_n - 1:
        raise NatureMechanicsError("CONSERVATION_ERROR", "residual_giant + (components - 1) > gc_nodes - 1")
    if rem_comp > hub_deg:
        raise NatureMechanicsError("CONSERVATION_ERROR", "hub removal components exceed top_hub_degree")

    sa = require_exact_int(live_graph_metrics["sched_a_active_edges"], "sched_a_active_edges", min_value=1, max_value=gc_e)
    sb = require_exact_int(live_graph_metrics["sched_b_active_edges"], "sched_b_active_edges", min_value=1, max_value=gc_e)
    inter = require_exact_int(live_graph_metrics["sched_ab_inter_edges"], "sched_ab_inter_edges", min_value=0, max_value=min(sa, sb))
    union = require_exact_int(live_graph_metrics["sched_ab_union_edges"], "sched_ab_union_edges", min_value=max(sa, sb), max_value=gc_e)
    if sa + sb - inter != union:
        raise NatureMechanicsError("CONSERVATION_ERROR", "sched_a + sched_b - inter != union")

    sched_jaccard = Fraction(inter, union)
    residual_core_frac = Fraction(rem_gc, gc_n - 1)

    live_schur_exact = s_res == 0
    edge_cut_increases_reff = r_cut > r_intact
    hub_removal_fragments_yet_preserves_core = rem_comp > 1 and residual_core_frac > Fraction(1, 2)
    source_pair_sensitivity_disclosed = sched_jaccard < Fraction(1, 2)

    live_passed = (
        live_schur_exact
        and edge_cut_increases_reff
        and hub_removal_fragments_yet_preserves_core
        and source_pair_sensitivity_disclosed
    )

    return {
        "synthetic_benchmarks": synth,
        "live_graph": {
            "total_nodes": tot_n,
            "directed_edges": dir_e,
            "undirected_simple_edges_all": und_e,
            "connected_components": n_comp,
            "giant_component_nodes": gc_n,
            "giant_component_edges": gc_e,
            "two_core_nodes": c2_n,
            "two_core_edges": c2_e,
            "top_hub_id": hub_id,
            "top_hub_degree": hub_deg,
            "schur_terminal_count": s_terms,
            "schur_max_residual": frac_pair(s_res),
            "schur_max_residual_exact": frac_str(s_res),
            "reff_warp_bayt_intact": frac_pair(r_intact),
            "reff_warp_bayt_intact_dec6": format_exact_decimal(r_intact),
            "reff_warp_bayt_after_direct_edge_cut": frac_pair(r_cut),
            "reff_warp_bayt_after_direct_edge_cut_dec6": format_exact_decimal(r_cut),
            "aletheia_removal_components": rem_comp,
            "aletheia_removal_residual_giant": rem_gc,
            "aletheia_removal_residual_core_frac_exact": frac_str(residual_core_frac),
            "aletheia_removal_residual_core_frac_dec6": format_exact_decimal(residual_core_frac),
            "sched_a_active_edges": sa,
            "sched_b_active_edges": sb,
            "sched_ab_inter_edges": inter,
            "sched_ab_union_edges": union,
            "schedule_backbone_jaccard_exact": frac_str(sched_jaccard),
            "schedule_backbone_jaccard_dec6": format_exact_decimal(sched_jaccard),
            "live_schur_exact_zero": live_schur_exact,
            "edge_cut_increases_reff": edge_cut_increases_reff,
            "hub_removal_fragments_yet_preserves_core": hub_removal_fragments_yet_preserves_core,
            "source_pair_sensitivity_disclosed": source_pair_sensitivity_disclosed,
            "passed": live_passed,
        },
        "passed": synth["passed"] and live_passed,
    }


# =============================================================================
# Pillar 3: Flora & Simple Life Deterministic Optimality (N3a Integral vs Prop, N3b Phyllotaxis)
# =============================================================================


def evaluate_integral_vs_proportional_control_exact(
    a0=Fraction(1, 2),
    k_r=Fraction(1, 2),
    k_b=Fraction(1, 1),
    alpha_gain=Fraction(1, 2),
    dt_geom=Fraction(1, 1),
    step_u=Fraction(1, 4),
    kp_prop=Fraction(2, 1),
    steps=10,
):
    """N3a: Exact pure-Q Barkai-Leibler / Yi-Doyle integral feedback vs proportional float-valve droop."""
    verify_no_floats(
        {"a0": a0, "kr": k_r, "kb": k_b, "ag": alpha_gain, "dt": dt_geom, "su": step_u, "kp": kp_prop, "s": steps},
        "n3a",
    )
    a_init = require_exact_fraction(a0, "a0", Fraction(0, 1), Fraction(1, 1))
    kr = require_exact_fraction(k_r, "k_r")
    kb = require_exact_fraction(k_b, "k_b")
    ag = require_exact_fraction(alpha_gain, "alpha_gain")
    dt = require_exact_fraction(dt_geom, "dt_geom")
    du = require_exact_fraction(step_u, "step_u")
    kp = require_exact_fraction(kp_prop, "kp_prop")
    n_steps = require_exact_int(steps, "steps", min_value=4, max_value=60)

    if kr <= 0 or kb <= 0 or kr >= kb or ag <= 0 or dt <= 0 or du <= 0 or kp <= 0:
        raise NatureMechanicsError("INVALID_PARAMS", "invalid N3a control parameters")

    a_star = kr / kb
    m_base = (a_star - a_init) / ag

    def _clip01(x):
        if x < 0:
            return Fraction(0, 1)
        if x > 1:
            return Fraction(1, 1)
        return x

    def _sim_integral(dt_val, gain_val, dist_u, n_st):
        m = m_base
        a_t = _clip01(a_init + gain_val * (m - dist_u))
        init_err = abs(a_t - a_star)
        for _ in range(n_st):
            m = m + dt_val * (kr - kb * a_t)
            a_t = _clip01(a_init + gain_val * (m - dist_u))
        return a_t, m, init_err, abs(a_t - a_star)

    # 1. Exact deadbeat (dt * kb * ag == 1) -> EXACT 0/1 error in 1 step!
    dt_deadbeat = Fraction(1, 1) / (kb * ag)
    a_db, _, _, err_db = _sim_integral(dt_deadbeat, ag, du, 1)
    deadbeat_zero_error = err_db == 0 and a_db == a_star

    # 2. Geometric contraction (0 < dt * kb * ag < 2): exact decay factor |1 - dt*kb*ag|^T
    loop_gain = dt * kb * ag
    if loop_gain >= Fraction(2, 1):
        raise NatureMechanicsError("INVALID_PARAMS", "nominal dt_geom * k_b * alpha_gain must be < 2")
    a_geo, _, err_geo_init, err_geo_final = _sim_integral(dt, ag, du, n_steps)
    expected_geo_err = (abs(Fraction(1, 1) - loop_gain) ** n_steps) * err_geo_init
    geometric_exact_match = err_geo_init > 0 and err_geo_final == expected_geo_err and err_geo_final < err_geo_init

    # 3. Exact proportional-only float-valve contrast (al-Jazari): A_p = A_star + ag * (K_p*(A_star - A_p) - du)
    # Closed-form steady state: A_p* = A_star - (ag * du) / (1 + ag * K_p)
    a_prop_star = a_star - (ag * du) / (Fraction(1, 1) + ag * kp)
    prop_balance_res = a_prop_star - (a_star + ag * (kp * (a_star - a_prop_star) - du))
    prop_droop = a_star - a_prop_star
    proportional_has_exact_droop = prop_balance_res == 0 and prop_droop > 0

    # 4. Must-fail instability control: dt_instab * kb * ag = 5/2 > 2 -> error amplifies!
    dt_instab = Fraction(5, 2) / (kb * ag)
    # Use small disturbance so step 1 stays unsaturated inside [0, 1] and strictly amplifies by factor 3/2!
    small_du = min(du, Fraction(1, 20))
    _, _, err_in_0, err_in_1 = _sim_integral(dt_instab, ag, small_du, 1)
    instability_amplifies = err_in_0 > 0 and err_in_1 == Fraction(3, 2) * err_in_0

    # 5. Must-fail saturation windup control: huge disturbance pins A_t = 0 so m winds up linearly!
    huge_du = Fraction(100, 1)
    a_sat, m_sat, _, err_sat = _sim_integral(dt, ag, huge_du, n_steps)
    expected_m_windup = m_base + n_steps * dt * kr
    saturation_windup_verified = a_sat == 0 and m_sat == expected_m_windup and err_sat == a_star

    return {
        "setpoint_a_star_exact": frac_str(a_star),
        "loop_gain_exact": frac_str(loop_gain),
        "deadbeat_error_exact": frac_str(err_db),
        "geometric_init_error_exact": frac_str(err_geo_init),
        "geometric_final_error_exact": frac_str(err_geo_final),
        "geometric_final_error_dec6": format_exact_decimal(err_geo_final),
        "proportional_steady_droop_exact": frac_str(prop_droop),
        "proportional_steady_droop_dec6": format_exact_decimal(prop_droop),
        "proportional_balance_residual_exact": frac_str(prop_balance_res),
        "instability_step0_err_exact": frac_str(err_in_0),
        "instability_step1_err_exact": frac_str(err_in_1),
        "saturation_windup_m_exact": frac_str(m_sat),
        "deadbeat_zero_error": deadbeat_zero_error,
        "geometric_contraction_exact": geometric_exact_match,
        "proportional_nonzero_droop": proportional_has_exact_droop,
        "instability_amplifies_control": instability_amplifies,
        "saturation_windup_control": saturation_windup_verified,
        "passed": (
            deadbeat_zero_error
            and geometric_exact_match
            and proportional_has_exact_droop
            and instability_amplifies
            and saturation_windup_verified
        ),
    }


def circular_gaps_exact(alpha, n_points):
    """Exact sorted circular gap lengths of {n * alpha mod 1 : 0 <= n < N} in pure Q."""
    a = require_exact_fraction(alpha, "alpha")
    n = require_exact_int(n_points, "n_points", min_value=2, max_value=500)
    if a <= 0 or a >= 1:
        raise NatureMechanicsError("RANGE_ERROR", "alpha must lie strictly in (0, 1)")
    pts = sorted((k * a) % 1 for k in range(n))
    gaps = [pts[i + 1] - pts[i] for i in range(n - 1)]
    gaps.append(Fraction(1, 1) + pts[0] - pts[-1])
    return gaps


def evaluate_phyllotaxis_hurwitz_three_distance_exact(n_max=55):
    """N3b: Exact pure-Q Three-Distance Theorem & Hurwitz-Markov minimax packing spectrum.

    Computes exact H(alpha; n_max) = min_{2 <= N <= n_max} N * d_min(N, alpha) across
    high-denominator convergents (denom > n_max, zero finite-denominator collision cheat):
      golden 89/144 > silver 70/169 > bronze 33/109 > pi-3 (15/106) > 0 (rationals 1/3, 2/5, 3/7).
    """
    n_lim = require_exact_int(n_max, "n_max", min_value=10, max_value=80)
    angles = {
        "golden_89_144": Fraction(89, 144),
        "silver_70_169": Fraction(70, 169),
        "bronze_33_109": Fraction(33, 109),
        "pi_minus_3_15_106": Fraction(15, 106),
        "rational_1_3": Fraction(1, 3),
        "rational_2_5": Fraction(2, 5),
        "rational_3_7": Fraction(3, 7),
    }
    three_dist_all_ok = True
    gap_sum_all_ok = True
    hurwitz_minimax = {}
    summary = {}
    for name, ang in angles.items():
        worst_norm = None
        worst_n = None
        max_distinct = 0
        for n in range(2, n_lim + 1):
            gaps = circular_gaps_exact(ang, n)
            if sum(gaps, Fraction(0, 1)) != Fraction(1, 1):
                gap_sum_all_ok = False
            distinct_pos = len({g for g in gaps if g > 0})
            if distinct_pos > max_distinct:
                max_distinct = distinct_pos
            if distinct_pos > 3:
                three_dist_all_ok = False
            norm_min = n * min(gaps)
            if worst_norm is None or norm_min < worst_norm:
                worst_norm = norm_min
                worst_n = n
        hurwitz_minimax[name] = worst_norm
        summary[name] = {
            "angle_exact": frac_str(ang),
            "max_distinct_positive_gaps": max_distinct,
            "hurwitz_minimax_exact": frac_str(worst_norm),
            "hurwitz_minimax_dec6": format_exact_decimal(worst_norm),
            "worst_n": worst_n,
        }

    spoke_collisions_confirmed = (
        hurwitz_minimax["rational_1_3"] == 0
        and hurwitz_minimax["rational_2_5"] == 0
        and hurwitz_minimax["rational_3_7"] == 0
    )
    hurwitz_spectrum_ordered = (
        hurwitz_minimax["golden_89_144"] > hurwitz_minimax["silver_70_169"]
        and hurwitz_minimax["silver_70_169"] > hurwitz_minimax["bronze_33_109"]
        and hurwitz_minimax["bronze_33_109"] > hurwitz_minimax["pi_minus_3_15_106"]
        and hurwitz_minimax["pi_minus_3_15_106"] > Fraction(0, 1)
    )

    return {
        "n_max": n_lim,
        "per_angle_hurwitz_summary": summary,
        "three_distance_theorem_verified": three_dist_all_ok and gap_sum_all_ok,
        "rational_spoke_collisions_confirmed": spoke_collisions_confirmed,
        "hurwitz_spectrum_strictly_ordered": hurwitz_spectrum_ordered,
        "passed": (
            three_dist_all_ok
            and gap_sum_all_ok
            and spoke_collisions_confirmed
            and hurwitz_spectrum_ordered
        ),
    }


def audit_deterministic_optimality_exact(n3a_params=None):
    """Pillar 3: Combined flora & simple-life deterministic optimality (N3a, N3b)."""
    p3a = evaluate_integral_vs_proportional_control_exact(**(n3a_params or {}))
    p3b = evaluate_phyllotaxis_hurwitz_three_distance_exact()
    passed = p3a["passed"] and p3b["passed"]
    return {
        "n3a_integral_vs_proportional_control": p3a,
        "n3b_phyllotaxis_hurwitz_three_distance": p3b,
        "passed": passed,
    }


# =============================================================================
# Pillar 4: Cryptographically Bound Audit Certificate & Full Re-Derivation
# =============================================================================


def certify_nature_mechanics_audit_exact(
    mode,
    live_graph_recounted,
    pinned_sha256s,
    operator_labels,
    primary_source_ids,
    pillar1_result,
    pillar2_result,
    pillar3_result,
    five_axis_checks,
):
    """Pillar 4: Fail-closed cryptographic certificate re-deriving Pillars 1-3 from raw inputs."""
    verify_no_floats(
        {
            "mode": mode,
            "live": live_graph_recounted,
            "pins": pinned_sha256s,
            "labels": operator_labels,
            "src": primary_source_ids,
            "p1": pillar1_result,
            "p2": pillar2_result,
            "p3": pillar3_result,
            "axes": five_axis_checks,
        },
        "pillar4",
    )
    clean_mode = require_non_empty_str(mode, "mode")
    if clean_mode not in ("live_graph_recount", "standalone_fixture_replay"):
        raise NatureMechanicsError("INVALID_MODE", f"unsupported mode {clean_mode}")
    live_flag = require_exact_bool(live_graph_recounted, "live_graph_recounted")
    if live_flag != (clean_mode == "live_graph_recount"):
        raise NatureMechanicsError("MODE_MISMATCH", "live_graph_recounted contradicts mode")

    if not isinstance(pinned_sha256s, dict) or len(pinned_sha256s) == 0:
        raise NatureMechanicsError("MISSING_PROVENANCE", "pinned_sha256s must be non-empty dict")
    clean_pins = {}
    for k, v in sorted(pinned_sha256s.items()):
        pk = require_non_empty_str(k, "pin_path")
        if pk.startswith("/") or "\\" in pk or ".." in pk or "://" in pk:
            raise NatureMechanicsError("UNSAFE_PIN_PATH", f"unsafe pin path {pk}")
        if pk in clean_pins:
            raise NatureMechanicsError("DUPLICATE_PIN_PATH", f"duplicate pin path {pk}")
        if not isinstance(v, str) or not HEX64_RE.fullmatch(v) or v == "0" * 64:
            raise NatureMechanicsError("INVALID_SHA256", f"invalid sha256 for {pk}")
        clean_pins[pk] = v

    if not isinstance(primary_source_ids, (list, tuple)) or tuple(primary_source_ids) != EXPECTED_PRIMARY_SOURCE_IDS:
        raise NatureMechanicsError("INVALID_PROVENANCE_IDS", "primary_source_ids must match all 10 NAT-N0-01..10 IDs")

    label_guard = enforce_law5_label_hygiene(operator_labels)

    req_axes = (
        "colony_governance_bifurcation_and_switching",
        "synthetic_kirchhoff_schur_and_rerouting",
        "live_cross_pollination_schur_and_sensitivity",
        "integral_control_vs_proportional_droop",
        "phyllotaxis_three_distance_and_hurwitz",
    )
    if not isinstance(five_axis_checks, dict) or set(five_axis_checks.keys()) != set(req_axes):
        raise NatureMechanicsError("INVALID_AXES", "five_axis_checks keys mismatch")
    clean_axes = {ax: require_exact_bool(five_axis_checks[ax], f"axes.{ax}") for ax in req_axes}

    if (
        not isinstance(pillar1_result, dict)
        or not isinstance(pillar2_result, dict)
        or not isinstance(pillar3_result, dict)
    ):
        raise NatureMechanicsError("INVALID_PILLAR", "pillar results must be dicts")

    # Full cryptographic re-derivation of Pillars 1, 2, 3
    re_p1 = audit_colony_governance_exact()
    if re_p1 != pillar1_result:
        raise NatureMechanicsError("PILLAR_CONTRADICTION", "pillar1_result does not match exact re-derivation")

    lg = pillar2_result.get("live_graph")
    if not isinstance(lg, dict):
        raise NatureMechanicsError("PILLAR_CONTRADICTION", "pillar2 missing live_graph dict")
    rebuilt_lg = {
        "total_nodes": lg.get("total_nodes"),
        "directed_edges": lg.get("directed_edges"),
        "undirected_simple_edges_all": lg.get("undirected_simple_edges_all"),
        "connected_components": lg.get("connected_components"),
        "giant_component_nodes": lg.get("giant_component_nodes"),
        "giant_component_edges": lg.get("giant_component_edges"),
        "two_core_nodes": lg.get("two_core_nodes"),
        "two_core_edges": lg.get("two_core_edges"),
        "top_hub_id": lg.get("top_hub_id"),
        "top_hub_degree": lg.get("top_hub_degree"),
        "schur_terminal_count": lg.get("schur_terminal_count"),
        "schur_max_residual": lg.get("schur_max_residual"),
        "reff_warp_bayt_intact": lg.get("reff_warp_bayt_intact"),
        "reff_warp_bayt_after_direct_edge_cut": lg.get("reff_warp_bayt_after_direct_edge_cut"),
        "aletheia_removal_components": lg.get("aletheia_removal_components"),
        "aletheia_removal_residual_giant": lg.get("aletheia_removal_residual_giant"),
        "sched_a_active_edges": lg.get("sched_a_active_edges"),
        "sched_b_active_edges": lg.get("sched_b_active_edges"),
        "sched_ab_inter_edges": lg.get("sched_ab_inter_edges"),
        "sched_ab_union_edges": lg.get("sched_ab_union_edges"),
    }
    re_p2 = audit_physarum_kirchhoff_schur_exact(rebuilt_lg)
    if re_p2 != pillar2_result:
        raise NatureMechanicsError("PILLAR_CONTRADICTION", "pillar2_result does not match exact re-derivation")

    re_p3 = audit_deterministic_optimality_exact()
    if re_p3 != pillar3_result:
        raise NatureMechanicsError("PILLAR_CONTRADICTION", "pillar3_result does not match exact re-derivation")

    expected_axes = {
        "colony_governance_bifurcation_and_switching": re_p1["passed"],
        "synthetic_kirchhoff_schur_and_rerouting": re_p2["synthetic_benchmarks"]["passed"],
        "live_cross_pollination_schur_and_sensitivity": re_p2["live_graph"]["passed"],
        "integral_control_vs_proportional_droop": re_p3["n3a_integral_vs_proportional_control"]["passed"],
        "phyllotaxis_three_distance_and_hurwitz": re_p3["n3b_phyllotaxis_hurwitz_three_distance"]["passed"],
    }
    if clean_axes != expected_axes:
        raise NatureMechanicsError("AXIS_CONTRADICTION", "five_axis_checks contradicts re-derived pillars")

    all_axes_ok = all(clean_axes.values())
    all_passed = all_axes_ok

    body = {
        "schema_version": SCHEMA_VERSION,
        "audit_id": AUDIT_ID,
        "mode": clean_mode,
        "live_graph_recounted": live_flag,
        "novelty_classification": "N0_prior_art_operators_with_N1_live_graph_audit",
        "primary_source_quarantine_ids": list(EXPECTED_PRIMARY_SOURCE_IDS),
        "pinned_input_sha256": clean_pins,
        "law5_label_hygiene_guard": label_guard,
        "five_axis_audit_checks": clean_axes,
        "all_five_axes_passed": all_axes_ok,
        "pillar1_colony_governance": re_p1,
        "pillar2_physarum_kirchhoff_schur": re_p2,
        "pillar3_deterministic_optimality": re_p3,
        "verdict": "AUDITED_NATURE_MECHANICS_EXACT_OPERATORS" if all_passed else "REJECTED_GATE_FAILED",
        "all_gates_passed": all_passed,
    }
    body["certificate_sha256"] = canonical_sha256(body)
    return body
