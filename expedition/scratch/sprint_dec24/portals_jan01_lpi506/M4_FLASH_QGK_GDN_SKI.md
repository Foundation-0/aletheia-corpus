# M4 — FLASH-QGK-GDN independent verification report
**Worker:** `flash-qgk-gdn` (`mistral-5-0-flash`, secondary cross-family verifier; ZERO Grok, ZERO Astra, WEIGHTS=0)
**Ring:** LPI-506 (N5×M2 braid) · **Date:** 2027-01-01 · **Phase:** strict Phase-1 verification
**Inputs read:** `DISCOVERY_MAP_N5_INFER_GEOM_SKI.md`, `M2_MAP_GEOM_SKI_00361.md`, `ASTRA_ULTRA_QGK_SPIN6_GDN_GAP.md` (+ cached sources `raw_t0/n5/QGK/kernels/{vgg,qgk}.py`, `raw_t0/n5/lean-ski/Ski/SFBasis.lean`, `astra_n5_receipt.json` as claim specs only)
**Method:** three independent zero-shared-code pure-Python probes (stdlib only: `fractions.Fraction`, `int`, `decimal`; no numpy/sympy; **0 bare asserts** — every check routes through a `check()` recorder; scripts exit nonzero on any FAIL). Exact rational arithmetic wherever possible; high-precision `decimal` (90 digits) only for transcendental comparisons (cos), labeled as such; mod-p rank (5 primes ~10⁶, max) used only for N=16 rank computations and validated against exact fraction elimination at all smaller N.

**Artifacts** (directory `portals_jan01_lpi506/m4_flash_qgk_gdn/`):
| file | SHA-256 |
|---|---|
| `m4_probe1_qgk.py` | `__SHA1__` |
| `m4_probe1_results.json` | `__SHA1J__` |
| `m4_probe2_gdn_gap.py` | `__SHA2__` |
| `m4_probe2_results.json` | `__SHA2J__` |
| `m4_probe3_ski_chirality.py` | `__SHA3__` |
| `m4_probe3_results.json` | `__SHA3J__` |

**Totals: probe1 86/86 PASS · probe2 __P2__ PASS / __P2F__ FAIL · probe3 49/49 PASS.**

---

## 1. QGK — Theorem F.5 counterexample, 12→0 resonance collapse, vgg.py:32 (probe1, 86/86)

### 1.1 Orbit-rank law (A1) — reproduced exactly
Real rank of `X ↦ i(ρX − Xρ)` on `Herm₀(N)` computed by exact fraction Gaussian elimination (N≤8) / validated mod-p (N=16):

| η | N | D=4^η−1 | ket 2N−1 | pure 2N−2 | nullity (N−1)² | simple N(N−1) |
|---|---|---|---|---|---|---|
| 1 | 2 | 3 | 3 ✓ | 2 ✓ | 1 ✓ | 2 ✓ |
| 2 | 4 | 15 | 7 ✓ | 6 ✓ | 9 ✓ | 12 ✓ |
| 3 | 8 | 63 | 15 ✓ | 14 ✓ | 49 ✓ | 56 ✓ |
| 4 | 16 | 255 | 31 ✓ | 30 ✓ | 225 ✓ | 240 ✓ |

Also exact: `diag(3,2,1,0)/6 → 12` (simple incl. zero eigenvalue), `diag(2,2,1,1)/6 → 8 = 16−(4+4)`; 12 random rational diagonal spectra all match `N²−Σm_r²`; pure-state Gram at N=4 has rank 16 (=N², span fills Herm) with determinant **exactly 1/4096 = 4^−C(4,2)** — confirming Gram rank is *not* capped by the 2N−2 tangent dimension (three distinct caps on three distinct objects, M2 addendum confirmed).

### 1.2 The 12→0 mixed-state resonance collapse — reproduced exactly
Daleckii–Krein derivative `Df_ρ(H)[X] = i(ρ·L_HX − L_HX·ρ)` with entrywise multipliers `ℓ(h_a−h_b)`, `ℓ(u)=(e^{iu}−1)/(iu)`. Rank is invariant under replacing nonzero multipliers by 1 and under diagonal-unitary conjugation, so 0/1 symbolic multipliers (0 iff energy difference ∈ 2πℤ\{0}) give **exact** ranks:
- `ρ = diag(4,3,2,1)/10`, `H* = π·diag(−3,−1,1,3)`: rank **12 → 0** ✓ (all off-diagonal differences ∈ {±2π,±4π,±6π} → ℓ=0; `L_HX` = diagonal part; `[diag,ρ]=0`). `U(H*) = −I` (scalar) verified — acts trivially on states yet kills the Jacobian.
- Flat pure probe `ρ = J/4` at same `H*`: rank **6 → 3** ✓.
- All 9 shell cases match the Astra receipt exactly: paired_simple 10, paired_full_pure 6, paired_rotated_simple 12, all_rotated_simple 3, repeated_energy_same_phase 2, simple_with_zero 12, positive_repeated 8.
- **A3 pure support law re-derived independently** (occupied energies / phases mod 2 / loss = (s−1)+2(p−m)) and verified against exact ranks on **all 75 support patterns** (5 energy lists × 15 masks) — 0 mismatches.

### 1.3 Theorem F.5 positive lower bound — counterexample reproduced AND generalized to arbitrary η ≥ 3
- **η=1 original:** `H=tZ`, `|+⟩`, `t∈{0,π/2}`: the two states are exactly orthogonal (fidelity 0 verified in complex rationals); two-draw Gram ranks = **[1,2,2,1]** ✓; in all 4 realizations `K² = (2/r)K` — **K is a scalar multiple of a projection**, so the positive trace-normalized spectrum is uniform and **E_act = 0 exactly**, while F.5's lower bound `(c₁/r)·Σ|G_i|/(Σ√|G_i|)² = c₁/(3r) > 0` for 3 singleton groups. Contradiction for every c₁>0. (Eq. 26 decomposition `E_n = log(n/r)+E_act` survives.)
- **Generalization (new):** the counterexample needs only `K = c·P` (multiple of a projection). Three exact families, all verified for η up to 5 (N up to 32), hence **arbitrary η ≥ 3 (indeed η ≥ 1)**:
  1. **Point-mass:** all n draws identical → `K = J_n`, rank 1, `E_act = 0`, `E_n = log n` — works for **any η, any grouping, any Hamiltonian** (needs no span condition at all).
  2. **Orthogonal family:** single diagonal `H(t) = t·diag(0,…,N−1)` (global phase irrelevant to fidelity), flat reference `|Ψ⟩ = 1/√N·1`, sample times `t_k = 2πk/N` → N mutually orthogonal states. Orthogonality verified **exactly** by integer polynomial arithmetic: `Σ_j x^{kj} ≡ 0 mod Φ_N(x) = x^{N/2}+1` for all 0<k<N, η=2..5. Then `K = I_N`, `E_act = 0`, `E_n = 0`.
  3. **Equal-multiplicity:** r orthogonal states × m draws each → `K = I_r ⊗ J_m`, positive eigenvalues all m → uniform → `E_act = 0`, `E_n = log(n/r)`.
  - Bound positivity for **arbitrary** groupings: `(Σ√|G_i|)² ≤ g·Σ|G_i|` (Cauchy–Schwarz, verified on 200 random partitions) ⇒ bound ≥ `c₁/(rg) > 0` always.
  - **Realizability under the DEFAULT VGG grouping (new stress-test):** the diagonal parts of the default grouped operators span the **full traceless diagonal space** — rank = N−1 exactly for η=2,3,4,5 (ranks 3,7,15,31; groups-with-diagonal-members 3,7,15,31) — so the orthogonal-family counterexample is realizable under default grouping too, not just singleton groupings.
- **Verdict:** F.5's *positive lower bound* fails as stated for all η; a valid replacement is the Pinsker/Jensen pair `½‖p−1/r‖₁² ≤ E_act ≤ log(rΣp_i²)` (Astra A5.3), consistent with all our exact zeros.

### 1.4 `vgg.py:32` vs nondivisor-group dropped-generator formula — resolved
- **Default grouping is sound (N5's "line-32 bug" claim is absent at default):** `Γ_η = (2^η−(−1)^η)/3` (recurrence verified η=1..20), default `g = 3(2^η+(−1)^η)`, and `g·Γ_η = 4^η−1` **exactly** (divisibility verified η=1..20 arithmetically; materialized runs η=1..8 show **zero** dropped generators, full permutation).
- **Nondivisor formula (independent re-implementation, exact rational arithmetic):** for user-supplied `g ∤ D`, the constructor consumes only the first `g·⌊D/g⌋` permuted indices ⇒ **exactly `D mod g` generators silently unused** — verified over an **exhaustive sweep η=1..4, all g∈1..D, all projections 0..η (1578 runs)** plus η=5,6 sampled (1343 runs): 0 violations; fallback permutation always full (stride always a power of two, coprime to odd D).
- Power-of-two group counts `g=2^k` drop exactly `2^k−1` (incl. `g=N=2^η` → `N−1` = 1,3,7,15,…).
- **Exact dropped IDs match the Astra receipt:** η=1,g=2 → [1]; η=2,g=4,w=1 → **[10,11,13]**; η=3,g=8 → [22,23,52,53,54,55,61]; η=4,g=16 → [92,94,105,107,109,111,217,219,221,223,232,234,236,238,251]; ablations (η=2,g=2) → 1 omitted, (η=5,g=25) → 23 omitted.
- `qgk.py:29–32` confirmed by source read: `if groups is None and optimizer is None: groups = inputs` (inputs passed as groups).
- **Verdict:** M2/Astra reconciliation confirmed — no default bug; the real (disclosed-in-paper) issue is the silent `D mod g` drop for nondivisor user-supplied `g`, violating F.2 coverage if required. Recommend the actionable upgrade: report unused IDs / split remainder blocks of size q+1.

---

## 2. Teufel/GDN history-operator spectral gap + BF16 ULP stalls (probe2, __P2__/__P2F__)

### 2.1 Scalar Toeplitz history operator (B3) — exact
`B` n×(n+1), `(Bx)_t = x_t − r·x_{t−1}`; `BB*` = tridiag(1+r², −r).
- Zero-energy path `x_j = r^j` satisfies `Bx = 0` exactly (fractions).
- Charpoly recurrence `p_k = (λ−(1+r²))p_{k−1} − r²p_{k−2}` verified == `det(λI−BB*)` at 7 rational points (exact).
- Eigenvalue law `λ_j = 1+r²−2r·cos(jπ/(n+1))` verified as roots (residual < 1e-70, decimal-90) and via sine eigenvectors; exact rational cases n=1 (`λ=1+r²`), n=2 (`λ=1+r²∓r`, cos(π/3)=1/2) verified with fractions.
- `λ_min(n)` monotone decreasing to **(1−r)²** (r ∈ {1/2, 3/4, 99/100}); at r=1: `λ_min·(n+1)²/π² → 1` (quadratic gap closing); exact Sturm: no eigenvalue below (1−r)² for n ∈ {3,7,20,50}.

### 2.2 Gap equivalence (B1) on explicit matrices — verified, with a load-bearing hypothesis
- **Alternating keys** (A_t = I−k_tk_tᵀ, k alternating e₁,e₂): `P₂P₁ = 0` exactly (strict 2-block contraction, one-step norms = 1); `BB* ≻ 0` by exact Sylvester (n=1..6); `λ_min(BB*) ≥ 1/4` exactly (Sylvester on `BB*−I/4`, n ∈ {4,8,16,32}) ⇒ g_* > 0 with exponential stability. ✓
- **Repeating key e₁:** zero path `x_t = e₂` gives `Bx = 0` (det B*B = 0); B surjective (det BB* > 0, finite windows always invertible); adjoint witness `y=(e₂,…,e₂)` gives `‖Bᵀy‖² = 2`, `‖y‖² = n` ⇒ `λ_min(BB*_n) ≤ 2/n → 0` ⇒ **g_* = 0**, and `‖Φ‖ = 1` forever (no stability). Equivalence holds (both sides false). ✓
- **Rotation contraction** `A = r·R(π/2)`: `λ_min(BB*) ≥ (1−r)²` exactly (Sylvester, n ∈ {3,6,12}); `‖Φ(7,0)e₁‖² = r¹⁴` exactly. ✓
- **NEW boundary finding — the "contractions" hypothesis is load-bearing:** scalar `a = 3/2 > 1` (outside hypothesis) has `g_* = (a−1)² = 1/4 > 0` (λ_min → 1/4 verified to n=4096) **yet** `‖Φ(10,0)‖²_F = 2·(3/2)²⁰` exactly (unbounded) — g_* > 0 without exponential stability. The B1 equivalence is false outside contractions; any transfer to trained recurrences must verify `‖A_t‖ ≤ 1` first.

### 2.3 Spin-chain realization + ULS (B4/B2) — exact
- `H_L(r) = Σ(b_{j+1}−rb_j)†(b_{j+1}−rb_j)` on L=4 qubits (32-dim, exact fractions): nullity **2** (vacuum + one-particle profile `Σr^j|j⟩`, both verified in ker exactly); one-excitation restriction == `B*B` **exactly** (L×L matrix equality); mirrored pair (L=3): nullity **4 = 2×2** ✓.
- Bulk gap: `λ_min(BB*)` == `1+r²−2r·cos(π/L)` to <1e-25 (exact Sturm bisection vs decimal-90 closed form) and `(λ_min−(1−r)²)·L² → rπ²` from below ⇒ bulk gap exactly **γ = (1−r)²**.
- **ULS bond identity** `J+J² = I+P` (spin-1) verified with pure integer-complex arithmetic via `W := 2J = X⊗X + Y⊗Y + 2Z⊗Z`: `2W + W² − 4I − 4P = 0` exactly, `tr W² = 48 = 4·tr J²` ✓. Cut double-commutator: `double*double` diagonal with max entry exactly 1 ✓.

### 2.4 GDN defect transport / key perturbation / endpoints (B5/B6/B7) — exact
- `G_T(r) = (1−r^T)/(1−r)` exact (r=1 → T) for T ∈ {1,2,8,32}, r ∈ {0,3/4,99/100,1}.
- Exact defect transport `E_T = E₀R_{0,T} + ΣF_sR_{s,T}` verified on a random rational example (T=4, 2×2); bound `‖E_T‖_F ≤ f·G_T(r)` holds exactly (equality attained).
- Alternating-key perturbation (B6): `(c,s) = (9999/10001, 200/10001)`; baseline read = 0 exactly; my direct delta-rule simulation (row convention `S_t = r·S_{t−1}(I−k_tk_tᵀ) + v_tk_tᵀ`) matches the closed form `ŷ_T = s + 2rsc²Σ[r(c²−s²)]^j` **exactly**, and outputs match the receipt floats: **0.05994605332904576 / 1.0676049876545834 / 1.2446229010617185** at r = 1/2, 99/100, 1; derivatives `2G₃₂−1` = 3221225471/1073741824 (r=1/2) and 63 (r=1) exact.
- Two-read endpoint sensitivity (B7): `w_ℓ = r^ℓ + r^{31−ℓ}` top four = **[0,1,30,31]** exactly (fractions), strictly decreasing for ℓ<15 — consistent with Ajax's `{0,1,30,31}` BF16 keep-list *ordering* (sufficient model only, per Astra B7/B8).

### 2.5 BF16 ULP stalls vs spectral-gap decay — exact boundary map (new)
Exact round-to-nearest-even BF16 implemented on fractions (1+8+7 bits, bias 127):
- **Constants:** ULP(1.0) = 2⁻⁷; largest BF16 < 1 is `1−2⁻⁸`; ties-to-even: `BF16(1+2⁻⁸) = 1.0`, `BF16(1−2⁻⁹) = 1.0`.
- **Rate-quantization stall (total):** `r = 1−ε` rounds to **exactly 1.0 for ε ≤ 2⁻⁹** (k ≥ 9; tie at k=9 rounds to even) → quantized contraction factor = 1 → **history gap collapses to 0** and `G_T` degenerates from bounded `(1−r^T)/ε` to **linear T**. Measured: T=2¹⁴, ε=2⁻¹⁰ → `G_true ≈ 1023.9999` vs `G_quant = 16384` (**16.0×** error growth). For `2⁻⁹ < ε < 2⁻⁸`: `r̂ = 1−2⁻⁸`, gap quantized to `2⁻¹⁶` vs true `ε²` (up to 4× off).
- **GDN key-decay erasure:** `1−β‖k‖²` rounds to 1.0 (update erased, no forgetting along key) for `β‖k‖² ≤ 2⁻⁹` (note the asymmetry: below 1 the binade spacing is 2⁻⁸, so the half-ULP is 2⁻⁹; above 1 it is 2⁻⁸).
- **Additive-update erasure at scale 1:** δ = 2⁻⁷ representable (=ULP); **δ ≤ 2⁻⁸ erased** (2⁻⁸ is the exact tie → even). This is the mechanism behind "BF16 ULP erasure" of small updates (Ajax 78.1% context).
- **Entry-quantization noise floor vs gap decay:** BF16-rounding each `BB*` entry (diag `1+r²`, off-diag `−r`) and recomputing `λ_min` by exact Sturm bisection: see table in `m4_probe2_results.json` (`BF16.entry_floor`). Gap unresolvable once `λ_min ≲ 2⁻⁸·√(3n)` (entry half-ULP scale); for r=1 the pure finite-size gap `π²/(n+1)²` is destroyed by entry quantization from **n ≥ __CROSS__** (measured crossing). Combined with the rate stall: **BF16 can represent per-step decay only while `1−r > 2⁻⁹`, i.e. history gap > 2⁻¹⁸; and can resolve the gap against entry noise only while `(1−r)² + rπ²/(n+1)² ≳ 2⁻⁸√(3n)`** — the two boundaries together map exactly where BF16 ULP stalls interact with spectral-gap decay.

---

## 3. lean-ski #273 X₂-split + MITNC 1-bit chirality (probe3, 49/49)

### 3.1 X₂ = S⋆F split universality & minimum copy counts — all reproduced
Independent SF reducer (S-rule, F-atomic, F-compound with gates full/X/all/none/full∖{X}; deterministic leftmost-outermost + full BFS):
- `eF2 = A·B·B` (A=X², B=A·X; **8 X-leaves**) → F in **exactly 7 steps** (LO strategy) and BFS shortest = 7 ✓; `eS2 = eF2·X·eF2·(eF2·eF2)` → S in **23 steps** ✓ (matches `SFBasis.lean` `eF2_steps_F`/`eS2`).
- **X-only short witnesses:** `B(BB)X` (**10 leaves**) → S in **10 primitive steps**; `B(B(B(XB)))` (**13 leaves**) → F in **15 steps** ✓; macro `B·t → F·X·A·t → t·S·F` in exactly 2 steps (4 test args); the primitive 10-step sequence passes through the doc's macro-level terms at positions 0,2,4,6 ✓; congruence `(short_s, short_f) →* (S,F) = X` in 25 steps ✓.
- **Census (all binary X-trees, Catalan counts verified):** full gate n≤10 and X-only n≤13 tables match the Astra receipt **exactly, every row** (trees / NF_S / NF_F / max_steps), all runs terminate (0 divergent):
  - full: first **F at 8 copies (2 witnesses)**, first **S at 10 copies (2 witnesses)**, max steps 35 (n=10: NF_S=2, NF_F=33).
  - X-only: first **S at 10 copies (1 witness)**, n=11: 4, n=12: 15, n=13: **NF_S=59, first F at 13 copies (1 witness)**, max steps **107**.
- **Confluence:** under unrestricted splitting (gate `all`), `F(F S S F)F F` has 2 one-step reducts with **distinct normal forms** {F, F(FSS)F} — confluence broken ✓; unique NF = F under gates `full` and `X` ✓.
- **Gate theorem directions:** only-if verified — gate `full∖{X}`: **0** X-trees with n≤9 leaves reach S (conservation law holds); gate `none`: no X-tree n≤8 reaches S or F. If-direction: witnesses + congruence (above).

### 3.2 MITNC 1-bit rational 3D chirality witness + EXACT degenerate boundary
- **Integral witness:** points `0, e₁, 2e₂, 3e₃` — squared distances exactly **[1,4,9,5,10,13]**, identical under negation (PSE_v1 = 0, PS_v1 = 1 exactly); oriented volume **6 → −6**; all four vertex distance-signatures distinct (even unlabeled congruence fails).
- **Own exact rational 12-point cloud** (pure-Python LCG → dyadic rationals; numpy unavailable and disallowed): 66 squared distances all distinct, identical under mirror, formal-v1 PSE_v1 = 0 exactly; oriented volume = **108211/1048576** exactly, mirror negates it.
- **1-bit necessity at affine rank 3:** the unique edge map Q (from equal Grams) is orthogonal with **det Q = −1 exactly** and maps the centered cloud to the centered mirror exactly ⇒ any labeled isometry X→−X is improper ⇒ 1 bit necessary.
- **1-bit sufficiency:** proper-rotation+translation copy has identical distances, same volume sign, and the reconstructed edge map has **det = +1 exactly** ⇒ equal distances + equal sign ⇒ proper congruence. Mirror pair: signs differ ⇒ bit separates.
- **EXACT BOUNDARY (the requested characterization):**
  - **Affine rank 3 (non-coplanar): 1 bit necessary AND sufficient** (above).
  - **Affine rank ≤ 2 (coplanar/collinear/point): 0 bits — the mirror is PROPERLY congruent.** Verified with explicit exact proper rotations acting as −I on the cloud: rank 2 plane z=0 (`R=diag(−1,−1,1)`), plane x=y (`R=[[0,−1,0],[−1,0,0],[0,0,−1]]`, det=+1), rank 1 x-axis (`diag(−1,1,−1)`), rank 1 diagonal, rank 0 — in every case det R = +1 exactly, R(p−c) = −(p−c) exactly, distances equal, and **all oriented 3-volumes vanish identically** (the bit is undefined/vacuous, and unneeded). Algebraic reason: any Q with Q|_V = −I on the affine span V extends to SO(3) iff dim V ≤ 2 (det = (−1)^dimV · det(Q|_{V⊥})); at dim V = 3, Q = −I forced, det = −1.
  - **Failure mode at rank 3:** selecting a *degenerate* (coplanar) quadruple gives volume exactly 0 — a naive `sign(0)` bit silently drops orientation (verified: constructed coplanar quadruple → vol = 0). Protocol must select the lex-first independent triple via a positive Gram minor; if none exists (rank ≤ 2), release **0 bits**, not a sign.
- **Pauli/Bargmann identity (exact, 8 random rational triples):** `4·tr(A(u)A(v)A(w)) = 1 + u·v + v·w + w·u + i·det[u,v,w]` with `A(u) = (I+u·σ)/2` ✓; pairwise `tr(A(u)A(v)) = (1+u·v)/2` is **real** ⇒ complex conjugation (reflection) preserves every pairwise QGK overlap while negating the imaginary triple trace ⇒ **orientation is genuinely invisible to pairwise fidelity matrices** ✓.

---

## 4. Verdicts & honest scope notes

| claim | verdict |
|---|---|
| Orbit-rank law `N²−Σm_r²` (pure 2N−2, simple N(N−1)) | **VERIFIED exact** (η=1..4 + stress) |
| 12→0 mixed / 6→3 pure resonance collapse at `H*=π(−3,−1,1,3)` | **VERIFIED exact** (+ all 9 shell cases, 75 A3 patterns) |
| F.5 positive lower bound | **REFUTED** (η=1 reproduced; generalized to arbitrary η≥3 via 3 exact families; realizable under default grouping) |
| `vgg.py:32` default bug (N5 claim) | **ABSENT at default** (Γ_η divides D exactly); real issue = silent `D mod g` drop for nondivisor user `g` — formula **VERIFIED** over 2921 runs + exact IDs |
| History-operator gap equivalence (B1) | **VERIFIED** on explicit matrices; **contraction hypothesis load-bearing** (scalar a>1 counterexample found) |
| Scalar gap `(1−r)²`, spin-chain realization, ULS identity | **VERIFIED exact** |
| GDN defect transport / B6 outputs / B7 top-4 | **VERIFIED exact** (receipt floats matched) |
| BF16 stall boundaries | **NEW exact map:** rate stall ε≤2⁻⁹ (G_T→T, 16× at T=2¹⁴); key-decay erasure β‖k‖²≤2⁻⁹; additive erasure δ≤2⁻⁸; entry floor ~2⁻⁸√(3n) |
| X₂-split universality & min copies (10/8 full; 10/13 X-only; steps 7/23/10/15; max 35/107) | **VERIFIED exact** (full census tables match) |
| Confluence broken under unrestricted splitting | **VERIFIED** (2 distinct NFs) |
| 1-bit chirality witness | **VERIFIED exact**; **boundary: bit needed ⟺ affine rank 3; rank ≤2 → 0 bits (mirror properly congruent, all volumes 0)**; degenerate-triple failure mode characterized |
| Pauli/Bargmann orientation identity & pairwise blindness | **VERIFIED exact** |

**Scope notes (honest):** (1) The exact NumPy PCG64+ziggurat binary64 cloud of the original P4 probe could not be replayed bit-exact under the pure-Python constraint (no numpy in env); the structural chiral-blindness claim was instead verified on an independent exact rational cloud + the integral witness — the specific float `1.3900278048064143` is RNG-dependent and not reproduced. (2) N=16 ranks use validated mod-p (max of 5 primes) rather than fraction elimination. (3) cos comparisons use 90-digit decimal, labeled. (4) BF16 entry-floor numbers are deterministic-rounding actuals, not worst-case bounds. (5) `qgk.py:29–32` verified by source read, not execution (torch unavailable).

**Reproduction:** `cd portals_jan01_lpi506/m4_flash_qgk_gdn && python3 -u m4_probe1_qgk.py && python3 -u m4_probe2_gdn_gap.py && python3 -u m4_probe3_ski_chirality.py 13` (each exits nonzero on any FAIL; JSON receipts written alongside).
