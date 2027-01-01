"""
M2 Phase-1 Discovery probes — arXiv 2602.00361v2 "Quantum Generator Kernels" (QGK)
Sanity-check key equations with exact small-numpy computation.
"""
import numpy as np
import itertools, math

rng = np.random.default_rng(42)
results = []

def check(name, ok, detail=""):
    results.append((name, bool(ok), detail))
    print(f"[{'PASS' if ok else 'FAIL'}] {name} {detail}")

# ---------------------------------------------------------------
# 1. Generalized Gell-Mann generator basis (Appendix C, Def C.1-C.3, Eq 12-15)
# ---------------------------------------------------------------
def gell_mann_basis(N):
    """Return list of traceless Hermitian N x N generators (generalized Gell-Mann)."""
    gens = []
    E = lambda r, c: np.zeros((N, N), dtype=complex) | 0
    def Eunit(r, c):
        M = np.zeros((N, N), dtype=complex); M[r, c] = 1.0; return M
    # Symmetric off-diagonal: h^(S)_{r,c} = E_rc + E_cr  (r<c)
    for r in range(N):
        for c in range(r+1, N):
            gens.append(Eunit(r, c) + Eunit(c, r))
    # Antisymmetric off-diagonal: h^(A)_{r,c} = -i(E_rc - E_cr)
    for r in range(N):
        for c in range(r+1, N):
            gens.append(-1j * (Eunit(r, c) - Eunit(c, r)))
    # Diagonal Cartan: h^(D)_k = sqrt(2/(k(k+1))) (sum_{m<k} E_mm - k E_kk)
    for k in range(1, N):
        M = np.zeros((N, N), dtype=complex)
        for m in range(k):
            M[m, m] = 1.0
        M[k, k] = -float(k)
        M *= math.sqrt(2.0 / (k * (k + 1)))
        gens.append(M)
    return gens

for eta in (1, 2, 3):
    N = 2 ** eta
    H = gell_mann_basis(N)
    check(f"eta={eta}: |H| = 4^eta - 1 = {4**eta - 1}", len(H) == 4**eta - 1, f"(got {len(H)})")
    # Hilbert-Schmidt orthogonality Tr(h_i h_j) = 2 delta_ij  (Eq 15)
    G = np.array([[np.trace(a @ b) for b in H] for a in H])
    target = 2.0 * np.eye(len(H))
    check(f"eta={eta}: Tr(h_i h_j) = 2 delta_ij", np.allclose(G, target), f"(max err {np.abs(G-target).max():.2e})")
    # all traceless & Hermitian
    check(f"eta={eta}: all traceless Hermitian",
          all(abs(np.trace(h)) < 1e-12 and np.allclose(h, h.conj().T) for h in H))

# eta=1 recovers Pauli
H1 = gell_mann_basis(2)
sx = np.array([[0,1],[1,0]], dtype=complex)
sy = np.array([[0,-1j],[1j,0]], dtype=complex)
sz = np.array([[1,0],[0,-1]], dtype=complex)
check("eta=1: basis == {sx, sy, sz} (up to order)",
      any(np.allclose(h, sx) for h in H1) and any(np.allclose(h, sy) for h in H1) and any(np.allclose(h, sz) for h in H1))

# ---------------------------------------------------------------
# 2. VGG group-count formula  g = 3*2^eta - 6*(eta mod 2) + 3   (Eq 2)
# ---------------------------------------------------------------
for eta, expect in ((2, 15), (4, 51), (5, 93)):
    g = 3 * 2**eta - 6 * (eta % 2) + 3
    check(f"eta={eta}: g formula = {expect}", g == expect, f"(got {g}); |H|={4**eta-1}, Gamma_eta={ (4**eta-1)/g }")

# ---------------------------------------------------------------
# 3. Frobenius mass of grouped generator: ||H_hat_i||_F^2 = 2 |G_i|   (Eq 23)
# ---------------------------------------------------------------
eta = 2; N = 2**eta
H = gell_mann_basis(N)
D = len(H)  # 15
# strict partition into g groups (stride assignment)
g = 3 * 2**eta - 6 * (eta % 2) + 3
# simple contiguous partition for the probe
groups = [[] for _ in range(g)]
for idx, h in enumerate(H):
    groups[idx % g].append(idx)
ok = True
for gi, grp in enumerate(groups):
    Hhat = sum((H[j] for j in grp), start=np.zeros((N, N), dtype=complex))
    lhs = np.real(np.trace(Hhat @ Hhat))          # ||H_hat||_F^2 = Tr(H_hat^2) (Hermitian)
    rhs = 2.0 * len(grp)
    if not abs(lhs - rhs) < 1e-9:
        ok = False
check("Eq 23: ||H_hat_i||_F^2 = 2|G_i| for all groups", ok)

# grouped operators linearly independent (Prop F.1) -> rank of stacked matrix = g
M = np.zeros((D, g))
for gi, grp in enumerate(groups):
    for j in grp:
        M[j, gi] = 1.0
check("Prop F.1: grouping matrix rank = g", np.linalg.matrix_rank(M) == g, f"(rank {np.linalg.matrix_rank(M)}, g {g})")

# ---------------------------------------------------------------
# 4. QGK feature map + fidelity kernel (Eq 3-4); rank(K) <= 4^eta; PSD
# ---------------------------------------------------------------
def hadamard_state(eta):
    N = 2**eta
    psi = np.ones(N, dtype=complex) / math.sqrt(N)   # H^{⊗eta}|0> = uniform superposition
    return psi

def expm_hermitian(A):
    """exp(-i A) for Hermitian A via eigendecomposition."""
    w, V = np.linalg.eigh(A)
    return (V * np.exp(-1j * w)) @ V.conj().T

eta = 2; N = 2**eta
H = gell_mann_basis(N)
D = len(H)
g = 3 * 2**eta - 6 * (eta % 2) + 3
groups = [[] for _ in range(g)]
for idx in range(D):
    groups[idx % g].append(idx)
Hhats = [sum((H[j] for j in grp), start=np.zeros((N, N), dtype=complex)) for grp in groups]
psi0 = hadamard_state(eta)

def qgk_state(phi):
    A = sum((phi[j] * Hhats[j] for j in range(g)), start=np.zeros((N, N), dtype=complex))
    U = expm_hermitian(A)
    return U @ psi0

# random inputs through affine map phi = W x + b
d, n = 3, 40
W = rng.normal(size=(g, d)); b = rng.normal(size=g)
X = rng.normal(size=(n, d))
PHI = X @ W.T + b
states = [qgk_state(PHI[i]) for i in range(n)]
K = np.array([[abs(np.vdot(states[j], states[i]))**2 for j in range(n)] for i in range(n)])
check("Eq 4: kernel matrix symmetric", np.allclose(K, K.T))
ev = np.linalg.eigvalsh(K)
check("Eq 4: kernel PSD (min eigenvalue >= -1e-9)", ev.min() >= -1e-9, f"(min {ev.min():.2e})")
r = np.linalg.matrix_rank(K, tol=1e-8)
check(f"Rank bound: rank(K) <= 4^eta = {4**eta}", r <= 4**eta, f"(rank {r}, n {n})")
check("kernel diagonal = 1 (fidelity of state with itself)", np.allclose(np.diag(K), 1.0))

# ---------------------------------------------------------------
# 5. Expressibility decomposition E_n = log(n/r) + E_act   (Eq 22, 24-26)
# ---------------------------------------------------------------
lam = np.linalg.eigvalsh(K)
lam = np.clip(lam, 0, None)
lam_norm = lam / lam.sum()
r = int((lam > 1e-9).sum())
E_n = float(np.sum(lam_norm * np.log(n * lam_norm + 1e-300)))
lam_pos = lam_norm[lam_norm > 1e-12]
lam_pos = lam_pos / lam_pos.sum()
E_act = float(np.sum(lam_pos * np.log(len(lam_pos) * lam_pos)))
lhs = E_n
rhs = math.log(n / r) + E_act
check("Eq 26: E_n = log(n/r) + E_act", abs(lhs - rhs) < 1e-8, f"(E_n={lhs:.6f}, log(n/r)+E_act={rhs:.6f}, r={r})")
check("Prop F.4: E_n >= log(n/r)", E_n >= math.log(n / r) - 1e-9, f"(E_n={E_n:.4f} >= log(n/r)={math.log(n/r):.4f})")
check("Prop F.4: E_n >= log n - eta log 4", E_n >= math.log(n) - eta * math.log(4) - 1e-9)

# ---------------------------------------------------------------
# 6. Theorem F.5 bound shape: balanced groups lower the upper bound
#    upper ~ sum |G_i|^2 / sum |G_i|   (Eq 27)
# ---------------------------------------------------------------
def upper_bound(group_sizes):
    gs = np.array(group_sizes, dtype=float)
    return float((gs**2).sum() / gs.sum())
def lower_bound(group_sizes, r):
    gs = np.array(group_sizes, dtype=float)
    return float(gs.sum() / (np.sqrt(gs).sum()**2)) / r

# balanced vs unbalanced partition of D=15 into g=5 groups
bal = [3,3,3,3,3]
unbal = [11,1,1,1,1]
check("Thm F.5: balanced groups give smaller upper bound than unbalanced",
      upper_bound(bal) < upper_bound(unbal),
      f"(bal {upper_bound(bal):.3f} vs unbal {upper_bound(unbal):.3f})")
# Paper: "Balanced groups minimize the lower bound ... whereas large anisotropic
# groups increase the upper bound" -> BOTH bounds smaller for balanced = more uniform spectrum.
check("Thm F.5: balanced groups MINIMIZE lower bound (paper claim)",
      lower_bound(bal, r) < lower_bound(unbal, r),
      f"(bal {lower_bound(bal,r):.4f} < unbal {lower_bound(unbal,r):.4f})")

# ---------------------------------------------------------------
# 7. Affine reweighting m_i(W) = |G_i| * ||W_i||^2  (Eq 34-35) sanity
# ---------------------------------------------------------------
Ws = rng.normal(size=(g, d))
m = np.array([len(groups[i]) * np.dot(Ws[i], Ws[i]) for i in range(g)])
check("Eq 34: reweighted mass m_i = |G_i| ||W_i||^2 >= 0", np.all(m >= 0), f"(sum {m.sum():.3f})")

print()
npass = sum(1 for _, ok, _ in results if ok)
print(f"QGK PROBES: {npass}/{len(results)} passed")
for name, ok, detail in results:
    if not ok:
        print("  FAILED:", name, detail)
