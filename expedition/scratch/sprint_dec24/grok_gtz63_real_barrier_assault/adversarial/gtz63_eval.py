"""Evaluator for GtzWeighted 6 3, matched to gtz_repo Lean (not the README rounding).

Two objectives, both read off the same weighted design.

Domination (Gtz.Dominates / GtzWeighted 6 3)
    S_C = sum_{i in C} g_i g_i^T          # unweighted, no 1/6
    Phi = max_{|C|=3} lambda_min(S_C)
    The conjecture says Phi >= 1 on every real design.

Chart (Gtz.chartObjective)
    P_cd = sqrt(t_c t_d) <g_c, g_d>,   W = P - diag(t)
    G   = max_{|C|=3} lambda_min(W[C])
    ChartGtz says G >= 0.  Equivalent to Phi >= 1:
    W[C] = diag(sqrt(t_C)) (Gram_C - I) diag(sqrt(t_C)),
    and a positive diagonal congruence preserves the Loewner order.
    When the three weights inside C are equal to t, this collapses to
    lambda(W[C]) = t * (lambda(S_C) - 1), so G = t * (Phi - 1).
    At the uniform trine, t = 1/6 and G = (Phi - 1)/6.

There is no extra global 1/6 in either objective.  The factor 1/6 appears
only as the uniform weight of the trine, the icosahedron, and the
coordinate-diagonal design.

Complex trine (Gtz.trineDesign, Gtz.windowChartValue):
    Phi = 3 - sqrt(5)
    G   = (2 - sqrt(5))/6 = 1/3 - sqrt(5)/6
    which is the root of 36 v^2 - 24 v - 1 = 0 that lies in (-4/27, 0).
    The README's printed "-0.0137" does not equal this constant
    (-0.03934466291663157...).  Reproduce G to 50+ digits via `trine_mp`.
"""

from __future__ import annotations

import itertools
from dataclasses import dataclass

import numpy as np

TRIPLES = list(itertools.combinations(range(6), 3))  # 20, lexicographic
N_TRIPLES = 20
SQRT5 = float(np.sqrt(5))
SQRT3 = float(np.sqrt(3))
SQRT2 = float(np.sqrt(2))
PHI_GOLDEN = (1.0 + SQRT5) / 2.0

# Lean windowChartValue = (2 - sqrt(5))/6.  Sharper complex chart value.
TRINE_CHART = (2.0 - SQRT5) / 6.0
TRINE_PHI = 3.0 - SQRT5
# Padded SIC (Gtz.paddedDesign), a weaker complex design than the trine.
# Phi = 20/9 - 20*sqrt(3)/27, chart = 11/40 - sqrt(3)/6 ≈ -0.013675.
# The README decimal -0.0137 matches this chart to four digits.
# The kernel sentence with those digits is the KKT-mean gap of
# UniformShareTwoPairSumLaw (UniformShareOneCross.lean), a different object.
PADDED_PHI = 20.0 / 9.0 - 20.0 * SQRT3 / 27.0
PADDED_CHART = 11.0 / 40.0 - SQRT3 / 6.0
FLOOR_BAND = -4.0 / 27.0  # ChartValueBandExclusion floor


def triples():
    return TRIPLES


def lambda_min_symmetric(block: np.ndarray) -> float:
    """Smallest eigenvalue of a real symmetric or complex Hermitian 3x3."""
    return float(np.linalg.eigvalsh(block)[0])


def subset_sum(atoms: np.ndarray, triple) -> np.ndarray:
    """S_C. atoms is (6, 3) real or complex."""
    i, j, k = triple
    return (
        np.outer(atoms[i], np.conjugate(atoms[i]))
        + np.outer(atoms[j], np.conjugate(atoms[j]))
        + np.outer(atoms[k], np.conjugate(atoms[k]))
    )


def domination_value(atoms: np.ndarray) -> float:
    """Phi = max_C lambda_min(S_C). Threshold 1. No 1/6."""
    best = -np.inf
    for triple in TRIPLES:
        best = max(best, lambda_min_symmetric(subset_sum(atoms, triple)))
    return float(best)


def domination_spectrum(atoms: np.ndarray) -> np.ndarray:
    """lambda_min(S_C) for all 20 triples, lexicographic."""
    out = np.empty(N_TRIPLES)
    for n, triple in enumerate(TRIPLES):
        out[n] = lambda_min_symmetric(subset_sum(atoms, triple))
    return out


def frame_operator(atoms: np.ndarray, weights: np.ndarray) -> np.ndarray:
    acc = np.zeros((3, 3), dtype=atoms.dtype)
    for c in range(6):
        acc += weights[c] * np.outer(atoms[c], np.conjugate(atoms[c]))
    return acc


def parseval_residual(atoms: np.ndarray, weights: np.ndarray) -> float:
    """Frobenius distance of sum t g g* to I_3, plus |sum t - 1|."""
    op = frame_operator(atoms, weights)
    return float(np.linalg.norm(op - np.eye(3), ord="fro") + abs(np.sum(weights) - 1.0))


def projection_chart(atoms: np.ndarray, weights: np.ndarray) -> np.ndarray:
    """P_cd = sqrt(t_c t_d) <g_c, g_d>. Hermitian, trace 3, idempotent on a design."""
    scale = np.sqrt(np.asarray(weights, dtype=float))
    # u_c = sqrt(t_c) g_c, rows of a 6 x 3 matrix. P_cd = <u_c, u_d>.
    U6 = atoms * scale[:, None]
    # P = U6 @ U6^H but with the inner product on C^3, so P_cd = <u_c, u_d>
    # <u_c, u_d> = conj(u_c) · u_d? Lean uses star(atom_c) · atom_d, i.e. conj on the first.
    # numpy vdot conjugates the first argument.
    P = np.empty((6, 6), dtype=U6.dtype)
    for c in range(6):
        for d in range(6):
            P[c, d] = np.vdot(U6[c], U6[d])
    return P


def chart_objective(projection: np.ndarray, weights: np.ndarray) -> float:
    """G = max_C lambda_min( (P - diag t)[C] ). Threshold 0."""
    gap = projection.copy()
    np.fill_diagonal(gap, np.diag(projection) - weights)
    best = -np.inf
    for triple in TRIPLES:
        idx = list(triple)
        block = gap[np.ix_(idx, idx)]
        # numerical Hermitian symmetrization
        block = 0.5 * (block + block.conj().T)
        best = max(best, lambda_min_symmetric(block))
    return float(best.real)


def chart_spectrum(projection: np.ndarray, weights: np.ndarray) -> np.ndarray:
    gap = projection.copy()
    np.fill_diagonal(gap, np.diag(projection) - weights)
    out = np.empty(N_TRIPLES)
    for n, triple in enumerate(TRIPLES):
        idx = list(triple)
        block = gap[np.ix_(idx, idx)]
        block = 0.5 * (block + block.conj().T)
        out[n] = lambda_min_symmetric(block)
    return out


def chart_of_design(atoms: np.ndarray, weights: np.ndarray) -> float:
    return chart_objective(projection_chart(atoms, weights), weights)


def active_triples(spectrum: np.ndarray, tol: float = 1e-8):
    """Indices of triples whose lambda_min sits within tol of the maximum."""
    m = spectrum.max()
    return [TRIPLES[i] for i in range(N_TRIPLES) if spectrum[i] >= m - tol]


def whiten(atoms: np.ndarray, weights: np.ndarray, eps: float = 1e-14):
    """Replace g by F^{-1/2} g so the frame operator becomes I. Real atoms."""
    op = frame_operator(atoms, weights).real
    op = 0.5 * (op + op.T)
    evals, evecs = np.linalg.eigh(op)
    if np.min(evals) < eps:
        return None
    inv_sqrt = evecs @ np.diag(1.0 / np.sqrt(evals)) @ evecs.T
    return atoms @ inv_sqrt.T


def batch_chart_objective(projections: np.ndarray, weights: np.ndarray) -> np.ndarray:
    """Vectorized chart objective. projections (N,6,6), weights (N,6) -> (N,)."""
    n = projections.shape[0]
    vals = np.empty((n, N_TRIPLES))
    for k, triple in enumerate(TRIPLES):
        idx = list(triple)
        block = projections[:, idx][:, :, idx].copy()
        for a, atom in enumerate(idx):
            block[:, a, a] -= weights[:, atom]
        block = 0.5 * (block + np.swapaxes(block, -1, -2))
        vals[:, k] = np.linalg.eigvalsh(block)[:, 0]
    return vals.max(axis=1)


def batch_domination(atoms: np.ndarray) -> np.ndarray:
    """atoms (N,6,3) real -> Phi (N,)."""
    n = atoms.shape[0]
    vals = np.empty((n, N_TRIPLES))
    for k, triple in enumerate(TRIPLES):
        acc = np.zeros((n, 3, 3))
        for atom in triple:
            v = atoms[:, atom, :]
            acc += v[:, :, None] * v[:, None, :]
        vals[:, k] = np.linalg.eigvalsh(acc)[:, 0]
    return vals.max(axis=1)


# ---------------------------------------------------------------------------
# Named designs
# ---------------------------------------------------------------------------

def tetra_atoms() -> np.ndarray:
    """Gtz.tetraAtom, leverage 3. Four vertices; caller pads to 6 if needed."""
    return np.array(
        [
            [1.0, 1.0, 1.0],
            [1.0, -1.0, -1.0],
            [-1.0, 1.0, -1.0],
            [-1.0, -1.0, 1.0],
        ],
        dtype=float,
    )


def split_tetra(split_a: float = 0.125, split_b: float = 1.0 / 12.0):
    """Gtz.splitTetraDesign. Exact tie: Phi = 1, chart = 0, for splits in (0, 1/4)."""
    dirs = tetra_atoms()
    index = [0, 1, 2, 2, 3, 3]
    atoms = dirs[index]
    weights = np.array(
        [0.25, 0.25, split_a, 0.25 - split_a, split_b, 0.25 - split_b], dtype=float
    )
    return atoms, weights


def icosa_atoms() -> np.ndarray:
    """Gtz.icosaAtom at leverage 3. Real equiangular ETF(6,3), squared cosine 1/5."""
    radius = 3.0 * SQRT5 / 5.0
    short = np.sqrt((3.0 - radius) / 2.0)
    long = np.sqrt((3.0 + radius) / 2.0)
    return np.array(
        [
            [short, long, 0.0],
            [-short, long, 0.0],
            [0.0, short, long],
            [0.0, -short, long],
            [long, 0.0, short],
            [long, 0.0, -short],
        ],
        dtype=float,
    )


def icosa_design():
    return icosa_atoms(), np.full(6, 1.0 / 6.0)


def coordinate_diagonal_design():
    """Gtz.coordinateDiagonalDesign. Scale sqrt(3/2), uniform weight 1/6."""
    pattern = np.array(
        [
            [1.0, 1.0, 0.0],
            [1.0, -1.0, 0.0],
            [1.0, 0.0, 1.0],
            [1.0, 0.0, -1.0],
            [0.0, 1.0, 1.0],
            [0.0, 1.0, -1.0],
        ],
        dtype=float,
    )
    return np.sqrt(1.5) * pattern, np.full(6, 1.0 / 6.0)


def uniform_tie_qsqrt5():
    """Gtz.uniformTieDesign / splitTieBAtom. Uniform weight 1/6, field Q(sqrt(5)).

    Apex of the (5,3) parent split into a parallel pair. Leverages 5/3, 5/3,
    11/3, 11/3, 11/3, 11/3. Proved tie in UniformWeightTie.lean.
    """
    s = np.sqrt
    atoms = np.array(
        [
            [s(3) * s(5) / 3, 0.0, 0.0],
            [s(3) * s(5) / 3, 0.0, 0.0],
            [-(s(2) * s(3) / 3), s(3), 0.0],
            [s(2) * s(3) / 3, 0.0, s(3)],
            [s(2) * s(3) / 3, s(3), 0.0],
            [-(s(2) * s(3) / 3), 0.0, s(3)],
        ],
        dtype=float,
    )
    return atoms, np.full(6, 1.0 / 6.0)


def split_tie_c():
    """Gtz.splitTieCAtom. Uniform 1/6, three light atoms on one line. Q(sqrt(3), sqrt(15))."""
    s = np.sqrt
    atoms = np.array(
        [
            [2.0, 0.0, s(3) / 3],
            [0.0, 0.0, -(s(15) / 3)],
            [1.0, s(3), -(s(3) / 3)],
            [0.0, 0.0, s(15) / 3],
            [-1.0, s(3), s(3) / 3],
            [0.0, 0.0, s(15) / 3],
        ],
        dtype=float,
    )
    return atoms, np.full(6, 1.0 / 6.0)


def split_tie_d():
    """Gtz.splitTieDAtom. Uniform 1/6, two parallel pairs. Q(sqrt(2), sqrt(3), sqrt(5))."""
    s = np.sqrt
    a = s(2) * s(3) * s(5) / 6
    b = s(2) * s(3) / 2
    atoms = np.array(
        [
            [a, b, 0.0],
            [a, -b, 0.0],
            [a, -b, 0.0],
            [a, b, 0.0],
            [2 * s(3) / 3, 0.0, s(3)],
            [2 * s(3) / 3, 0.0, -s(3)],
        ],
        dtype=float,
    )
    return atoms, np.full(6, 1.0 / 6.0)


def repeated_basis_design():
    """Three coordinate lines, each doubled, scaled so uniform 1/6 is Parseval."""
    e = np.eye(3)
    atoms = np.vstack([e, e]) * np.sqrt(3.0)
    return atoms, np.full(6, 1.0 / 6.0)


def window_chart():
    """Gtz.windowChartProjection and windowChartWeight.

    Real symmetric idempotent of trace 3. Stationary on four triples at
    (2-sqrt(5))/6, but inadmissible: the chart objective (the max) is strictly
    larger. Returns (P, t).
    """
    core = np.array(
        [
            [-1, -1, 1, 1, 1, 0],
            [-1, 0, -1, -1, 1, -1],
            [1, -1, 0, -1, 1, 1],
            [1, -1, -1, 1, 0, -1],
            [1, 1, 1, 0, 1, -1],
            [0, -1, 1, -1, -1, -1],
        ],
        dtype=float,
    )
    projection = 0.5 * np.eye(6) + (SQRT5 / 10.0) * core
    light = 1.0 / 6.0 - SQRT5 / 30.0
    heavy = 1.0 / 6.0 + SQRT5 / 15.0
    weights = np.array([light, light, light, heavy, heavy, light], dtype=float)
    return projection, weights


def trine_atoms() -> np.ndarray:
    """Gtz.trineAtom over C. g_j = (sqrt(2), 0, w^j), g_{3+j} = (0, sqrt(2), w^j)."""
    omega = np.exp(2j * np.pi / 3.0)
    atoms = np.zeros((6, 3), dtype=np.complex128)
    for j in range(3):
        phase = omega**j
        atoms[j] = (SQRT2, 0.0, phase)
        atoms[3 + j] = (0.0, SQRT2, phase)
    return atoms


def trine_design():
    return trine_atoms(), np.full(6, 1.0 / 6.0)


def padded_sic_design():
    """Gtz.paddedDesign: four scaled SIC atoms in the xy-plane plus two real spikes."""
    omega = np.exp(2j * np.pi / 3.0)
    top = SQRT2
    side = np.sqrt(2.0 / 3.0)
    wave = np.sqrt(4.0 / 3.0)
    sic = np.array(
        [
            [top, 0.0],
            [side, wave],
            [side, wave * omega],
            [side, wave * omega**2],
        ],
        dtype=np.complex128,
    )
    scale = np.sqrt(10.0 / 9.0)
    atoms = np.zeros((6, 3), dtype=np.complex128)
    for c in range(4):
        atoms[c, 0] = scale * sic[c, 0]
        atoms[c, 1] = scale * sic[c, 1]
    spike = np.sqrt(10.0)
    atoms[4, 2] = spike
    atoms[5, 2] = -spike
    weights = np.array([9 / 40, 9 / 40, 9 / 40, 9 / 40, 1 / 20, 1 / 20], dtype=float)
    return atoms, weights


def real_shadow_of_trine():
    """Real and imaginary parts of the trine, as 6 vectors in R^4, then dropped.

    The imaginary parts all lie on the third axis, so the configuration spans a
    real 4-plane (e0, e1, e2_re, e2_im). Returned as (6, 4) real matrix.
    """
    atoms = trine_atoms()
    real = atoms.real
    imag = atoms.imag
    # coordinates: x, y, z_re, z_im
    out = np.zeros((6, 4))
    out[:, 0] = real[:, 0]
    out[:, 1] = real[:, 1]
    out[:, 2] = real[:, 2]
    out[:, 3] = imag[:, 2]
    return out


# ---------------------------------------------------------------------------
# Invariants that see R versus C
# ---------------------------------------------------------------------------

def gram_matrix(atoms: np.ndarray) -> np.ndarray:
    """G_cd = <g_c, g_d> with conjugation on the first argument."""
    g = np.empty((6, 6), dtype=atoms.dtype)
    for c in range(6):
        for d in range(6):
            g[c, d] = np.vdot(atoms[c], atoms[d])
    return g


def bargmann_invariants(atoms: np.ndarray):
    """For every triple, T = <a,b><b,c><c,a>, modulus budget pieces, phase defect.

    Over R, Im T = 0 and |T| = sqrt(m_ab m_bc m_ca) exactly.
    Over C the defect |T|^2 - (Re T)^2 = (Im T)^2 can be positive.
    """
    gram = gram_matrix(atoms)
    rows = []
    for triple in TRIPLES:
        a, b, c = triple
        tab = gram[a, b]
        tbc = gram[b, c]
        tca = gram[c, a]
        tee = tab * tbc * tca
        mab = float(np.abs(tab) ** 2)
        mbc = float(np.abs(tbc) ** 2)
        mca = float(np.abs(tca) ** 2)
        modulus = np.sqrt(max(mab * mbc * mca, 0.0))
        defect = float(np.abs(tee) ** 2 - np.real(tee) ** 2)
        rows.append(
            {
                "triple": triple,
                "T": complex(tee),
                "ReT": float(np.real(tee)),
                "modulus": float(modulus),
                "phase_defect": defect,
                "real_gap": float(modulus - abs(np.real(tee))),
            }
        )
    return rows


def vech_symmetric(matrix: np.ndarray) -> np.ndarray:
    """6 independent entries of a real symmetric 3x3, unnormalized."""
    return np.array(
        [
            matrix[0, 0],
            matrix[1, 1],
            matrix[2, 2],
            matrix[0, 1],
            matrix[0, 2],
            matrix[1, 2],
        ],
        dtype=float,
    )


def vech_hermitian(matrix: np.ndarray) -> np.ndarray:
    """9 real coordinates of a 3x3 Hermitian matrix."""
    return np.array(
        [
            matrix[0, 0].real,
            matrix[1, 1].real,
            matrix[2, 2].real,
            matrix[0, 1].real,
            matrix[0, 2].real,
            matrix[1, 2].real,
            matrix[0, 1].imag,
            matrix[0, 2].imag,
            matrix[1, 2].imag,
        ],
        dtype=float,
    )


def veronese_det_g7(atoms: np.ndarray, extra: np.ndarray) -> float:
    """det of the 7x7 Gram of vech(g_i g_i*) together with vech(extra extra*).

    Real atoms live in Sym_3 (6 real dimensions), so any 7th real rank-one
    matrix makes the Gram determinant identically 0. Complex Hermitian atoms
    live in a 9-dimensional real space and the determinant can be positive.
    """
    herm = np.iscomplexobj(atoms) or np.iscomplexobj(extra)
    cols = []
    for c in range(6):
        atom = np.outer(atoms[c], np.conjugate(atoms[c]))
        cols.append(vech_hermitian(atom) if herm else vech_symmetric(atom.real))
    extra_atom = np.outer(extra, np.conjugate(extra))
    cols.append(vech_hermitian(extra_atom) if herm else vech_symmetric(extra_atom.real))
    mat = np.column_stack(cols)
    # If real, mat is 6 x 7: Gram is mat.T @ mat, which is 7x7 of rank <= 6.
    gram = mat.T @ mat
    return float(np.linalg.det(gram))


def trine_overlap_squared() -> np.ndarray:
    """Exact integer K_ij = |<g_i, g_j>|^2 of the trine. Diagonal 9, within-arm 3, cross 1."""
    k = np.ones((6, 6))
    for arm in (range(3), range(3, 6)):
        for i in arm:
            for j in arm:
                k[i, j] = 9.0 if i == j else 3.0
    return k


def trine_sign_lifts(tol: float = 1e-8):
    """All 2^10 gauge-fixed real sign lifts of sqrt(K).

    Gauge: signs of pairs (0, j) for j=1..5 are fixed to +1 by flipping atoms
    1..5. The C(5,2)=10 signs among {1,2,3,4,5} are free.

    Returns counts and the minimal max-|4x4 minor| among the PSD lifts.
    A real frame in R^3 would be PSD of rank <= 3.
    """
    modulus = np.sqrt(trine_overlap_squared())
    np.fill_diagonal(modulus, 3.0)  # leverage, not sqrt(9) wait: |<g,g>|=3, and sqrt(K_ii)=sqrt(9)=3. OK.
    # K_ii = 9, sqrt = 3 = leverage. Good. Off-diagonal sqrt(K) is the overlap modulus.
    pairs = [(i, j) for i in range(1, 6) for j in range(i + 1, 6)]
    assert len(pairs) == 10
    n_psd = 0
    n_rank3 = 0
    min_minor_psd = np.inf
    # 4x4 principal minors: C(6,4)=15
    fours = list(itertools.combinations(range(6), 4))
    for mask in range(1 << 10):
        gram = modulus.copy()
        for bit, (i, j) in enumerate(pairs):
            sign = 1.0 if (mask >> bit) & 1 else -1.0
            gram[i, j] = sign * modulus[i, j]
            gram[j, i] = gram[i, j]
        # pairs with 0 stay positive (gauge)
        evals = np.linalg.eigvalsh(gram)
        if evals[0] >= -tol:
            n_psd += 1
            minor = max(abs(np.linalg.det(gram[np.ix_(f, f)])) for f in fours)
            min_minor_psd = min(min_minor_psd, minor)
            if evals[3] <= tol:  # rank <= 3: 4th-smallest (index 3) ~ 0, since evals ascending
                # eigvalsh ascending: rank<=3 means evals[3] == evals[4] == evals[5] wait no.
                # 6 eigenvalues ascending. Rank <= 3 means the three smallest are 0,
                # i.e. evals[2] ~ 0? No: three zero eigenvalues means evals[0]=evals[1]=evals[2]=0.
                # PSD rank<=3 means evals[2] <= tol (only 3 positive).
                pass
            if evals[2] <= tol:
                n_rank3 += 1
    return {
        "n_lifts": 1024,
        "n_psd": n_psd,
        "n_psd_rank_le_3": n_rank3,
        "min_max_abs_4minor_among_psd": None if n_psd == 0 else float(min_minor_psd),
    }


# ---------------------------------------------------------------------------
# High precision
# ---------------------------------------------------------------------------

def trine_mp(dps: int = 60) -> dict:
    """Reproduce the complex trine to `dps` decimals with mpmath.

    Confirms Phi = 3 - sqrt(5) and G = (2 - sqrt(5))/6 on all 18 mixed triples,
    and G = -1/6 on the two coplanar triples. Chart objective is the max, so
    G = (2 - sqrt(5))/6.
    """
    import mpmath as mp

    mp.mp.dps = dps
    omega = mp.exp(2j * mp.pi / 3)
    sqrt2 = mp.sqrt(2)
    atoms = []
    for j in range(3):
        phase = omega**j
        atoms.append((sqrt2, mp.mpc(0), phase))
        # placeholder, fill properly below
    atoms = [None] * 6
    for j in range(3):
        phase = omega**j
        atoms[j] = (sqrt2, mp.mpc(0), phase)
        atoms[3 + j] = (mp.mpc(0), sqrt2, phase)

    def outer(g):
        m = mp.matrix(3)
        for a in range(3):
            for b in range(3):
                m[a, b] = g[a] * mp.conj(g[b])
        return m

    def eigvals_herm(m):
        # charpoly of a 3x3 Hermitian, roots via companion / mp.polyroots
        # Use mp.eigsy after splitting real/imag into a real symmetric 6x6? 
        # mpmath has no Hermitian eigensolver. Characteristic polynomial:
        a = m[0, 0]
        b = m[1, 1]
        c = m[2, 2]
        d = m[0, 1]
        e = m[0, 2]
        f = m[1, 2]
        # det(zI - M) = z^3 - tr z^2 + σ z - det
        tr = a + b + c
        # principal 2x2 minors sum
        s2 = (a * b - d * mp.conj(d)) + (a * c - e * mp.conj(e)) + (b * c - f * mp.conj(f))
        det = (
            a * (b * c - f * mp.conj(f))
            - d * (mp.conj(d) * c - e * mp.conj(f))
            + e * (mp.conj(d) * f - b * mp.conj(e))
        )
        # monic charpoly λ^3 - tr λ^2 + s2 λ - det
        roots = mp.polyroots([1, -tr, s2, -det])
        return sorted((mp.re(r) for r in roots), key=lambda z: float(mp.re(z)))

    phi_vals = []
    chart_vals = []
    weight = mp.mpf(1) / 6
    worst_phi_err = mp.mpf(0)
    worst_chart_err = mp.mpf(0)
    target_phi = 3 - mp.sqrt(5)
    target_chart = (2 - mp.sqrt(5)) / 6
    coplanar = {frozenset((0, 1, 2)), frozenset((3, 4, 5))}
    for triple in TRIPLES:
        block = outer(atoms[triple[0]]) + outer(atoms[triple[1]]) + outer(atoms[triple[2]])
        ev = eigvals_herm(block)
        lam = ev[0]
        phi_vals.append(lam)
        # uniform weight: chart eigenvalue = (λ - 1)/6
        chart_vals.append((lam - 1) / 6)
        if frozenset(triple) in coplanar:
            worst_phi_err = max(worst_phi_err, abs(lam - 0))
            worst_chart_err = max(worst_chart_err, abs((lam - 1) / 6 - (mp.mpf(-1) / 6)))
        else:
            worst_phi_err = max(worst_phi_err, abs(lam - target_phi))
            worst_chart_err = max(worst_chart_err, abs((lam - 1) / 6 - target_chart))
    chart_obj = max(chart_vals)
    phi_obj = max(phi_vals)
    return {
        "dps": dps,
        "phi": mp.nstr(phi_obj, dps, strip_zeros=False),
        "phi_exact": "3 - sqrt(5)",
        "phi_abs_err": mp.nstr(abs(phi_obj - target_phi), 10),
        "chart": mp.nstr(chart_obj, dps, strip_zeros=False),
        "chart_exact": "(2 - sqrt(5))/6",
        "chart_abs_err_vs_active": mp.nstr(worst_chart_err, 10),
        "phi_abs_err_vs_catalog": mp.nstr(worst_phi_err, 10),
        "readme_minus_0_0137_discrepancy": mp.nstr(chart_obj - mp.mpf("-0.0137"), 20),
        "inside_band": bool(mp.mpf("-4") / 27 < chart_obj < 0),
        "band_floor": mp.nstr(mp.mpf(-4) / 27, 30),
    }


def factor_frame(projection: np.ndarray) -> np.ndarray:
    """Return (6, 3) real vectors u_c with sum u u^T = the 3-frame of P, P = Gram(u)."""
    evals, evecs = np.linalg.eigh(0.5 * (projection + projection.T))
    # largest 3 eigenvalues should be 1
    order = np.argsort(evals)[::-1]
    Q = evecs[:, order[:3]] * np.sqrt(np.clip(evals[order[:3]], 0, None))
    # Q is 6 x 3, rows are u_c, and P ≈ Q Q^T, sum of outer(u) in R^3 is Q.T Q = diag(evals)
    # We want vectors in R^3 whose Gram is P: the rows of Q.
    return Q


@dataclass
class DesignReport:
    name: str
    phi: float
    chart: float
    parseval: float
    n_active_phi: int
    n_active_chart: int
    active_phi: list
    weight_sum: float


def report_design(name: str, atoms: np.ndarray, weights: np.ndarray, tol: float = 1e-8) -> DesignReport:
    phi_spec = domination_spectrum(atoms)
    chart_spec = chart_spectrum(projection_chart(atoms, weights), weights)
    return DesignReport(
        name=name,
        phi=float(phi_spec.max()),
        chart=float(chart_spec.max()),
        parseval=parseval_residual(atoms, weights),
        n_active_phi=sum(phi_spec >= phi_spec.max() - tol),
        n_active_chart=sum(chart_spec >= chart_spec.max() - tol),
        active_phi=[TRIPLES[i] for i in range(20) if phi_spec[i] >= phi_spec.max() - tol],
        weight_sum=float(np.sum(weights)),
    )


if __name__ == "__main__":
    atoms, weights = trine_design()
    print("trine phi", domination_value(atoms))
    print("trine chart", chart_of_design(atoms, weights))
    print("trine parseval", parseval_residual(atoms, weights))
    print("exact chart", TRINE_CHART, "exact phi", TRINE_PHI)
    print(trine_mp(50))
