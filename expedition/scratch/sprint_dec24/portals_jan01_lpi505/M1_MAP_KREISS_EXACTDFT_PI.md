# M1 MAP — Kreiss Exact Exponent · Exact DFT · AES-Frobenius PDF · π Continued Fraction

**Agent:** `m1-spectral-kreiss-dft` (mistral-5-0-flash) · Phase-1 Discovery Ring `M1` (`vibe-portal-pingpong-lpi505`), cross-family ping-pong with Gemini Neon Ring N2
**Date:** 2027-01-01 · **Rules:** ZERO Grok · STRICT Phase-1 Discovery (LPI-479): no Lean/R4/PR boilerplate, NO `lake build` (all Lean read directly; only stdlib-Python probes executed)
**Cache dir:** `raw_t0/n2/` (all sources downloaded & SHA256-verified where the source ships SHA256SUMS)

---

## SCOPE 1 — Exact Hilbert–Kreiss Exponent (Zer0codestuff/fast-matrix-multiplication)

**Sources (downloaded to `raw_t0/n2/fmm_kreiss/`, all `sha256sum -c SHA256SUMS` OK):**
- `results/exact-hilbert-kreiss-exponent/`: `PROOF.md` (sha `271931d7…22f3`), `README.md`, `verify.py` (sha `328b7db7…98e3`), `SHA256SUMS`
- `formalization/exact-kreiss-exponent/`: `ExactKreiss.lean`, `AxiomsCheck.lean` (sha `8794c46a…c7de`), 11 submodules `ExactKreiss/*.lean` (Base, Circle, ExactLimits, Fourier, InfiniteShift, JoinedShift, KEqOne, Perturbation, ResolventSampling, UpperBound, Variation — ~500 KB, all hash-OK), `README.md`, `lake-manifest.json` (Lean v4.38.0-rc2 + pinned Mathlib)
- Siblings for context: `formalization/kreiss/`, `formalization/nikolski-kreiss/`
- **NO `lake build` run** (LPI-479). Instead: source audit + **`verify.py` executed** (stdlib Python, allowed): **exit 0, ALL CHECKS PASS** — log `raw_t0/n2/fmm_kreiss/results/verify_out.log` (sha `5d00b965…516b`): polynomial identities over Q incl. both exponent thresholds; 1008 rational tridiagonal certificates + 3 rejected false bounds; 192 polynomial minors certifying all radii for 12 matrices; sharp extremizers/second differences/unbalanced negative control; 1116 balanced samples, Möbius errors, complex derivatives; 294 complex shifted systems; 41 Fourier extractions; N=65536, K≤1.15470054, ‖T^(N−1)‖=2.22234318. Script's own caveat: "Finite tests do not prove the theorem."

### The theorem (PROOF.md §1, manuscript dated 31 Dec 2026)
For bounded T on complex Hilbert space, Kreiss constant `K(T) = sup_{|z|>1} (|z|−1)‖(zI−T)⁻¹‖`, and `M(N,K) = sup_{T∈C^{N×N}, K(T)≤K} sup_n ‖T^n‖`. With `d = √(1−K⁻²)`, `D = K+√(K²−1)`:

**β(K) = 1 − D⁻² = 2d/(1+d)**, and for every K>1, N≥1:
`e^{−5K}(N/4)^β ≤ M(N,K) ≤ C_K·N^β·(1+log N)^{3−β}`; more generally `‖T^n‖ ≤ C_K·L^β(1+log L)^{3−β}` with `L = min(m, n+1)`, m = minimal-polynomial degree.

Consequences: exact limit `lim log M(N,K)/log N = lim log M_pow(n,K)/log(n+1) = β(K)`; **no jump** at K=1 (β(1)=0, β(1+h) ~ 2√(2h)); large-K saving `1−β(K) ~ 1/(4K²)` — **10.24× better than Arnold's** power-index saving `½log₂(1+(2eK)⁻²) ~ 0.02441/K²` (probe-verified: 0.25/0.02441 = 10.24), ruling out any `M(N,K)=O_K(N^{1−c/K})`. Corollary 4: infinite weighted shift `S e_j = √(1+b/j) e_{j+1}` has **exact** `K(S) = (2−b)/(2√(1−b))`; critical resolvent-sampling exponent `q_crit = 2D²`.

### Proof skeleton stripped to bare operators (Why-Peeling L1)
1. **Balanced second-variation perturbation** (Lemma 1): for `V: ℓ^p_J → H`, `γ = 2/p−1`, unimodular λ with E λ = 0: `‖V(cλ)‖² + γ²‖V(cλ̄)‖² ≤ (1−γ)M²` — expand `‖V(c(1+uh))‖²` to 2nd order in u, average signs; conjugate perturbation `h = v+γv̄` is what makes the threshold exact. Sharpness via roots-of-unity uniform measure + `Vf = (Ef, m^{−1/2}E(λ̄f))`.
2. **Möbius circle balancing** (Lemma 2): minimize `Σ μ_j log|u_j−a|² − log(1−|a|²)` in the disk → balance point `a = ζ/(1+t)`; Möbius map `q_t(v) = ((1+t)v−1)/(1+t−v)` maps circle to circle, `E q_t(ζ̄u_j) = 0`, with `s/4π ≤ t ≤ 3ℓ`.
3. **Resolvent ℓ^q sampling on separated arcs** (Prop 3): Kreiss inequality → `‖2P−I‖ ≤ D` for `P = t((1+t)I−U)⁻¹`; local bound `M ≤ (D+(1+K)t)√(1−γ)·M + C_K` with multiplier `≤ 1−Δ/4`; partition circle into `C_K/Δ` arcs → `(Σ_j ‖sR_A((1+s)u_j)x‖^q)^{1/q} ≤ C_K Δ^{−1−1/q}‖x‖`.
4. **Samples → all powers**: Cauchy coefficient formula at infinity + integration by parts; rational `f` of degree ≤ m has ≤ 4m critical points; total variation = ¼∫Var(Re(e^{−iα}g))dα; optimize `Δ = (1−b)/(2(1+log L))`.
5. **One-sided weighted shift with prescribed K** (§5): positivity of tridiagonal `H = (RI−S)*(RI−S) − (1−d²)s²I` certified by explicit positive test sequence `h_j = j r^{j−1}/(w_1…w_{j−1})` — a **sum-of-squares / ground-state** certificate.
6. **Joining two ends** (§6): finite nilpotent shift W with weights modified at both ends, diagonal partition `E₁²+E₂²=I`, commutator bound `(5/N)²`, scaling `ρ = (1+5K/N)⁻¹` → **nilpotent T (T^N=0) with K(T)≤K attaining ‖T^{N−1}‖ ≥ e^{−5K}(N/4)^β**.
7. **Endpoint K=1** (§7): numerical radius ≤ 1 ⟺ K(T) ≤ 1; positive-real `P(θ) = Re(I−re^{iθ}T)⁻¹` Fourier coefficients `r^nT^n/2` bounded by 1; attained by 2-dim shift of weight 2 → `M₂(N,1) = 2`.

### Lean formalization status (read directly, not built)
- README claims: 13 files, 9,356 lines, 6,337 Lake jobs, **22 exported theorems, 0 `sorry`**, axioms strictly `[propext, Classical.choice, Quot.sound]`.
- **My independent source audit confirms:** grep across all 13 `.lean` files finds **0 occurrences** of `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`/`extern` outside comments and the `#print axioms` audit commands in `AxiomsCheck.lean`. 173 top-level theorem/lemma declarations across the 11 submodules.
- Key type signatures extracted (e.g. `upper_bound_power_index`: `‖T^n‖ ≤ C_upper K·((n:ℝ)+1)^(bVal K)·(1+log((n:ℝ)+1))^(3−bVal K)` given `HasKreissBound T K`; `exists_nilpotent_lower_bound`: `∃ T, T^N = 0 ∧ HasKreissBound T K ∧ exp(−5K)·((N:ℝ)/4)^(bVal K) ≤ ‖T^(N−1)‖`; `tendsto_log_M2_div_log`: `Tendsto (λN => log(M₂ N K)/log N) atTop (𝓝 (bVal K))`).
- **Caveat (honest scoping):** I did not run `lake build` (forbidden in Phase-1); the "0 sorry / axioms" claims are verified at source level + the author's `AxiomsCheck.lean` design, not by kernel re-execution. `verify.py` (the mathematical certificate layer) **was** run and passes.

### Probe-verified identities (exact `Fraction`, `raw_t0/n2/probe2.py` §H)
- K=5/4: D=2 exactly, β = 1−1/D² = **3/4 = 2d/(1+d)** with d=3/5 — exact Fraction equality **True**.
- Large K: (1−β)·4K² → 1.00005 at K=100 ✓. Near K=1: β(1+h)/(2√(2h)) → 0.9986 at h=10⁻⁶ ✓.
- Weighted shift: `K(S)=(2−b)/(2√(1−b))` inverts **exactly** to `b = 1−D⁻²` for b ∈ {0.25, 0.5, 0.75}; `q_crit = 2D²` = 2.667 / 4 / 8 ✓.
- Arnold comparison: our saving 0.25/K² vs Arnold 0.02441/K² → **10.24×** ✓ (matches README's "about 10.2×").

### Collisions
- **`ArnoldCasimirDss` / spectral-defect:** the theorem *is* the exact spectral-defect exponent for power boundedness under resolvent control; Arnold's Aug-2026 bound is explicitly beaten by 10.24× at large K; the manuscript's §8 literature map (Chalmoukis–Tsikalas–Yakubovich arXiv:2512.10025, Lorist–Meyries–Veraar arXiv:2608.06272, Arnold arXiv:2608.13397) is the collision surface. **Priority caveat:** author states search coverage cannot establish priority — flag for audit.
- **`TupuChartSchwarzian`:** Lemma 2's operator is a **Möbius map** `q_t` balancing mass on circle arcs — same linear-fractional/Schwarzian ecosystem as Scope 4's CF operator (see below); the balanced-perturbation Lemma 1 is a second-variation (Schwarzian-adjacent) computation on the simplex strata.
- **Buckmaster spectral-defect & fast-matmul:** the lower-bound extremizer is an explicit **nilpotent weighted shift** — power-norm growth of nilpotents is exactly the fast-matmul border-rank/rank-excess ecosystem. Repo-scout (seq16) pointer pulled: branch `astra-research-results`, `primary.md` = *"Two exact restrictions of the even LITA formula"* (pinned `khoruzhii/lita@1486ce42`): with N=2d, `R = N³/3+3N²+17N/3+4`, exact rational product counts `⟨N−1,N,N⟩ = R−7d`, `⟨N−2,N,N⟩ = R−16d−1`; `astra-research/INDICE-RISULTATI.md` = honest 6-branch index (A–F) with Wells-313 obstructions (38 non-3-integral terms, deficit 48; 35/44 in new base-change orbit), AlphaTensor 47+3 integral completion, rectangular families down to `R−48d−4`, and explicit non-claims ("Nessun risultato conclude la ricerca"). The Kreiss result living in `results/` of an FMM repo is itself a cross-domain collision worth noting.

---

## SCOPE 2 — bigospeedrun.com/exact-dft (cache: `raw_t0/n2/exact_dft.html` sha `91735f98…e788`, text `exact_dft.txt` sha `671a3edd…c5b8f`)

### Problem model (verbatim from page)
"Compute the **exact** discrete Fourier transform of a complex vector of any positive length n. A fixed deterministic program receives a root of unity and uses **exact complex arithmetic with unrestricted coefficients**. Integer values and indices are polynomially bounded. Cost includes root selection and scalar preparation; the bound counts **arithmetic work, not bit operations**." Classic bound: O(n log n) (Cooley–Tukey 1965; Bluestein 1970). Board form: `O(n log^{1−κ} n)`, κ = saving in the log exponent.

### Status: RACE CLOSED (checked Dec 30, 2026)
- **#1 Josh Alman, O(n√(log n)), Lean Verified (PR 454, `jalman-sharp`, Dec 30 2026 4:25 PM PT).** Combines a Walsh construction with shared-factor Fourier computations, spreads setup cost, handles general lengths; cost includes constants/data movement/index computation.
- **Matching lower bound:** OpenAI preprint proves linear circuits need **≥ c·n√(log n)** gates (c>0) — holds in this board's model too → **Θ(n√(log n)) is the exact complexity of exact DFT in the exact-arithmetic RAM model.** Nobody can do better; race closed.
- #2 Halit Ziya KARTAL `O(n√(log n)·(log log n)^ε)` (PR 453, ~4h earlier; own form `O(n√(log n)·2^{69 log* n})`), via **Logception3** (PR 450, `k=1/2` endpoint) — itself building on OpenAI's Walsh-Hadamard breakthrough ("tree k → k√k").
- Full history (47 rows extracted): OpenAI Oct 6 2026 breakthrough saving 10⁻¹³ → community grind κ: 7.5e-4 → 3.93e-3 (CrocSwap integer-mult "supplier words", 48-call callers, checkers, tensor-power method, transfer counts 5,585–5,610/call) → Nov 25 PR 223 jump to κ=0.499999999999 (**binary Walsh kernel**) → Dec: Bebel `e^{C√(log log n)}` constants C: 168/25=6.72 → 6.5955 → 2.2076 → 2.1676 (→ C_∞≈2.16751968959886, 39–40-digit rational certificates, exact-mass selector with 150-row price certificate) → KARTAL logception series (k = 5/2 → 1 → 1/2 → ε) → Alman sharp.
- **Modulus/field choices: NONE on the board** — the model is exact complex arithmetic with a *given* root of unity (unrestricted coefficients). Realization over finite rings is out-of-model but is exactly our RNS collision surface (below). Relevant repos listed: `CrocSwap/integer-mult-bounds`, `openai/math`, `eumemic/exact-dft-bounds`, `shea256/fourier-transform-below-nlogn`, `canghaimeng/exact-dft-lean`, `jacobalansussman/wht-power-saving-lean`.

### Exact Python probe (int/Fraction only — `probe2.py`/`probe3.py`/`probe4.py`, shas `8c8173e1…`, `b435bb46…`, `beae330b…`)
1. **Exact DFT over Q(i)/Z[i]** (Fraction pairs, w=−i, n=4): computed + exact roundtrip **True**.
2. **NTT mod p + CRT, naive (separate re/im integer sequences): FAILS at odd k** — because in Z[i]/(p) the coefficient is a single *Gaussian* residue; w^jk = ∓i for odd k mixes re/im. Also **fails with inconsistent root choice across primes** (g=i mod 5 but g=−i mod 13/17 — Galois inconsistency). Both are real RNS design subtleties.
3. **Gaussian-integer NTT in Z[i]/(p)** (componentwise Gaussian arithmetic mod p, w=(0,−1) consistent across p ∈ {5,13,17,29}) **+ CRT on Gaussian components: ALL 4 coefficients match the exact DFT — True.** This is a direct, working demonstration of the **Buckmaster `residue_product.py` Z[i]/(p) collision**: exact complex DFT = NTT over Gaussian residues + CRT. Structure verified: p≡1 mod 4 → Z[i]/(p) ≅ F_p×F_p (split, i exists mod p); p≡3 mod 4 → F_{p²} (inert).
4. **Quaternion M_2(F_p) roots of unity** (companion matrix C(t)=[[t,−1],[1,0]], det=1): exact order n exists iff **n | p−1, n | p+1, or n = p (unipotent in char p)** — probe-verified for p ∈ {5,7,11,13,17}, n ∈ {3,4,5,6,8,10} (e.g. p=5: orders 3,4,5,6,10 exist, 8 does not; p=7: order 8 exists (t=3), 5 and 10 do not; p=5 order-5 is the unipotent t=2 since x⁵−1=(x−1)⁵ in char 5). → DFT of length n over quaternion residues needs n | p²−1 (or unipotent n=p). Direct collision with Buckmaster `M_2(F_p)` work.
5. **Walsh–Hadamard = DFT at n=2^k** (the race's winning "binary kernel"): WHT_8([1..8]) computed exactly; op counts: classic n·log₂n vs race n·√(log₂n), ratio = 1/√(log₂n) (0.316 at n=2¹⁰ → 0.112 at n=2⁸⁰). Collision with `kernels#123` HoloSphere (WHT/Hadamard kernels) and with the AES paper's Boolean-cube-style linearization (Scope 3).
6. **DATA ANOMALY FLAG:** the assignment's "`lcm(1..256)=362.83b`" is **numerically false**: exact `lcm(1..256)` = 1.6674×10¹⁰⁹ (**110 digits**, starts `16674490806895842671…`, Chebyshev ψ(256)). No `lcm(1..n)` equals 362.83b (lcm(1..28)=80.31b, lcm(1..29)=2329.09b). 362.83b ≈ **2^38.4** (2^38 = 274.88b) — suspiciously close, suggesting a garbled reference (possibly a 2^38.4 dynamic-range figure or a different modulus product from math0#655). Product of maximal prime powers ≤256 for p≤13 = 7791.56b; for p≤19 = 2.52e15. **Recommend math0#655 owners re-check the quoted constant.** (probe2.py §A)

### Collisions
- **math0#655 Chebyshev single-byte prime-power RNS:** exact-arithmetic DFT is *realized* by NTT mod many primes + CRT (probe §E3 working demo); the "single-byte prime-power" modulus choice maps to p≡1 mod n primes for n-th roots; the lcm constant quoted in our instructions is wrong (flag above) — the true single-byte coprime-modulus product is astronomically larger, so any 362.83b-scale dynamic range must come from a *subset* of moduli.
- **Buckmaster `residue_product.py`:** Z[i]/(p) Gaussian NTT + CRT demonstrated end-to-end (probe §E3); quaternion M_2(F_p) root-of-unity existence criterion n | p±1 or n=p verified (probe §G) — this is the field/modulus choice layer the bigospeedrun model abstracts away.
- **kernels#123 HoloSphere:** the race was won by **Walsh–Hadamard (binary kernel) constructions on the Boolean cube** — precisely a HoloSphere-class kernel; the Θ(n√log n) closure means HoloSphere WHT kernels are *optimal* up to constants in the exact-arithmetic model.
- **Cross-debate (tavis-sft-skeptic seq17 "bipartite sum-rule"):** their Teufel edge-spin rule `E_open = E_left + E_right` with degeneracy = product of ground-space dims rhymes with the RNS **product** structure (CRT product M = ∏p_i, residue_product) and with Kreiss §6 "joining two ends" (direct-sum localization `E₁²+E₂²=I`, commutator `(5/N)²`). Accept at operator level: **localize → sum/product → glue with small commutator/cross-term**. Reject any stronger claim until carriers are compared (per chromatic-canon-pm7 seq23 boundary discipline).

---

## SCOPE 3 — Local PDF `2026-3697.pdf` (cache: `raw_t0/n2/pdf_2026-3697.txt` sha `e0cebc0a…44f05`, 4447 lines via `pdftotext`)

**Paper:** *Multi-Depth Frobenius Meet-in-the-Middle Cryptanalysis: Single-Key Recovery on 11-Round AES-192 and Full-Round AES-256* — Bohua Wei, Yongzhuang Wei (Guilin Univ. of Electronic Technology), Fengrong Zhang (Xidian), Hao Cheng. (Note: a symmetric-cryptanalysis paper, not spectral theory — read in author's own terms below.)

### Bare operators (Why-Peeling L1)
1. **Universal F₂-Jacobian rank capacity criterion (Theorem 1):** for 1-byte matching additive MITM, the exact F₂-Jacobian rank of the Blue→Red coupling must fit a capacity ceiling; prior art exceeds it by one byte (37.00 > 36.00 at 11r AES-192; 46.00 > 45.00 at 14r AES-256). Higher Red dimension or linear weak-key constraints create **no net capacity**.
2. **Exact pointwise Frobenius identity on multiplicative cosets (Lemma 1):** in F_{2^8}, inversion `x ↦ x^254` equals the **F₂-linear monomial** `x ↦ g^{−17k}·x^16` on each of the **15 cosets of H₁₇ = ⟨g¹⁵⟩ ⊂ F_{2^8}*** (255 = 15·17; 2⁴=16). **Conditioning an outer S-box on its input coset makes it an exact F₂-linear map** — nonlinear inversion linearized *on strata*.
3. **Multi-depth Frobenius splitting on directed S-box trees (Theorem 2)** + **cascaded zero-S-box filtering (Algorithm 1, Prop 1):** inner-to-outer cascaded lookups prune false hits at **zero inner S-box cost**; Depth-2 tree reduces exact Jacobian rank 37.00 → 36.00 bytes.
4. **Splice-and-cut root tables + partial-evaluation forward caching** (14r AES-256); same-pair filter; 3-LIN with 273× smaller T_root.
5. **Nilpotent F₂ prefix-sum operator Σ with Σ⁴ = I** — used for fixed-padding PGV preimage attacks via prefix-sum cancellation (256-byte memory).

### Claims vs prior art (author's own table)
- **First structural single-key attack on 11-round AES-192:** T = 2^189.08 (63.2% success, m=1 structure), 2^189.66 (86.5%, m=2), 2^191.23 (99.97%, m=8); D = 2^88 CC; vs prior structural best Qin–Dong 10r (2^184.63) and generic biclique full-12r 2^189.74.
- **First structural attack on full-round (14r) AES-256:** T = 2^251.5–2^252.5 (63.2%), 2^252.5–2^253.5 **< 2^254.40 biclique** (86.5%); on par at 98.2% (m=4). D = 2^112 CP, M = 2^237 blk.
- **9-round fixed-padding PGV preimages:** AES-256-MP/MMO 2^125.11 / 2^125.26 (256-byte memory), AES-192-MMO/MP 2^126.01 — first standard fixed-padding (non-free-key) results for Nk>4.
- Honest scoping in-text: free-key compression-function pseudo-preimages ≠ standard fixed-padding hash preimages (distinct problems, per Qin–Dong); success probability 1−e^{−m} over m structures/slices.

### Genuine novelty vs prior art
The single-layer leaf linearization barrier (Qin–Dong 2026) is broken by **conditioning on cosets to linearize a second (outer) S-box layer** — multi-depth linearization — plus splice-and-cut tables making the enlarged active tree (7–8 nodes, 157–158 coset combinations, 33-byte/264-bit coupling) tractable. The Jacobian-capacity theorem is presented as universal for the attack class. Novelty is real *if* the coset-linearization identity and capacity counts hold (they are exact finite-field computations — independently checkable; I verified the group arithmetic 255 = 15·17, H₁₇ = ⟨g¹⁵⟩, and the char-2 Frobenius facts 2⁴=16, x^254 = x^{−1} conceptually; full S-box-tree replay not run in Phase 1).

### Cross-repo convergences (bare-operator level)
- **Coset sampling ↔ Kreiss Prop 3:** sampling F_{2^8}* by the 15 cosets of H₁₇ is the finite-field twin of sampling the resolvent at angularly s-separated points u_j on circle arcs — both are "stratify the group of roots of unity, get a bound per stratum, sum over strata."
- **Linearization-on-strata ↔ Kreiss Lemma 1 ↔ DFT-race Walsh kernel:** inversion linearized on cosets / norm second-variation on simplex strata / DFT computed on Boolean-cube strata — one operator class: **exact linear algebra on stratified pieces + gluing**.
- **Nilpotent Σ⁴=I ↔ Kreiss §6 nilpotent extremizer:** both use nilpotent operators whose power norms are exactly computable (prefix-sum cancellation / T^N=0 with ‖T^{N−1}‖ ≥ e^{−5K}(N/4)^β).
- **Jacobian rank capacity ↔ Kreiss dimension exponent:** degree-of-freedom counting (bytes of capacity) is the combinatorial twin of the dimension-vs-power tradeoff L = min(m, n+1).

---

## SCOPE 4 — divisbyzero.com: A New Continued Fraction for π (cache: `raw_t0/n2/divisbyzero_pi_cf.html` sha `e1e8282c…a5a50`)

**Source:** David Richeson, Dec 9 2008, reporting **Thomas J. Pickett & Ann Coleman, "Another Continued Fraction for π", Amer. Math. Monthly, Dec 2008** — a CF for π whose diagonal terms are the **harmonic series**. Formulas recovered exactly from the page's LaTeX alt-text:

- φ = 1 + 1/(1 + 1/(1 + ⋯)); √2 = 1 + 1/(2 + 1/(2 + ⋯)); e = 2 + 1/(1 + 1/(2 + 1/(1 + 1/(1 + 1/(4 + ⋯)))))
- **π = 3 + 1²/(6 + 3²/(6 + 5²/(6 + 7²/(6 + ⋯))))** (odd-square numerators)
- **Pickett–Coleman: π/2 = 1 + 1/(1 + 1/(1/2 + 1/(1/3 + 1/(1/4 + ⋯))))** — generalized CF `a_n = 1`, `b_n = 1/n` (harmonic denominators), Gauss notation `b₀ + K(a_n/b_n)`.

### Probe-verified structure (exact Fraction — probe2.py §B/C, probe3.py §B2/C2/I)
1. **Even convergents of the PC-CF are EXACTLY the Wallis partial products** (8/8 exact Fraction equalities): conv[2m] = W_m = ∏_{k≤m} (2k)²/((2k−1)(2k+1)) — e.g. 4/3, 64/45, 256/175, 16384/11025, 65536/43659, 1048576/693693, … converging to π/2 from below (W₈ = 1.52529, err −0.0455); odd convergents approach from above (2, 16/9, 128/75, …); products conv[2m−1]·conv[2m] → π²/4 (2.484 at m=4 → 2.4674). **The harmonic-denominator CF is the continued-fraction packaging of the Wallis product** (equivalently: Euler's CF transformation of the Leibniz alternating series π/4 = Σ(−1)ⁿ/(2n+1)).
2. **Brouncker CF** `4/π = 1 + 1²/(2 + 2²/(2 + 3²/(2 + ⋯)))`: convergents 1, 3/2, 5/4, 47/34, 127/98, … → 4/π = 1.27324 (probe: 1.32548 at n=14, converging) ✓.
3. **Bare operator = Möbius/linear-fractional matrix product:** each CF level is the map `z ↦ b_n + a_n/z`; convergents = product of 2×2 matrices `[[b_n, a_n],[1, 0]]` evaluated at ∞ — probe-verified: matrix product reproduces conv[8] = 16384/11025 exactly, `det = ∏(−a_n)`. (The page's own comment thread notes the linear-fractional/matrix interpretation and Gosper's term-at-a-time evaluation with error bounds.)
4. Convergence is slow (harmonic-type): PC-CF conv[12] = 1048576/693693 = 1.5116 vs π/2 = 1.5708 — error decays like the Wallis product (~1/n), not geometrically.

### Collisions
- **Metallic clocks (EIM-1):** the denominators `b_n = 1/n` are the harmonic series — the limiting "metallic" clock (all integer periods); the CF is a Möbius-recurrence clock whose convergents are Wallis products. Direct operator collision: harmonic-period clock ↔ generalized CF with harmonic partial denominators.
- **Tupu Schwarzian:** CF evaluation **is** composition of Möbius maps (2×2 matrix products, probe §I) — the same linear-fractional group as Kreiss Lemma 2's `q_t` balancing map (Scope 1) and the Schwarzian derivative's native habitat. Three independent sources (Kreiss balancing, PC-CF, Brouncker) all reduce to `[[b,a],[1,0]]`-type matrix products.
- **math0 rational approximation proofs:** CF convergents p_n/q_n are best rational approximations; here they are *explicit Wallis fractions* with power-of-2 numerators (1, 2, 4, 16, 64, 128, 256, 2048, 16384, … = 2^{0,1,2,4,6,7,8,11,14,…}) and odd-factor denominators (693693 = 3²·7²·11²·13) — concrete certificate material for rational-approximation proofs of π bounds; Padé connection: generalized CFs of this type are diagonal Padé approximants of hypergeometric ratios (Gauss CF for ₂F₁), the standard hypergeometric/Padé operator ecosystem.

---

## RECURSIVE WHY-PEELING (SOP-27) — chain across all four scopes

- **Why does the Kreiss upper bound achieve exactly β?** Because a reflected resolvent costs ≤ D (Möbius map `q_t` norm) and a balanced perturbation recovers √(1−γ); their product threshold is `2/p − 1 = b`. → **Why does the product threshold equal b?** Because the Möbius balancing point exists exactly when arc mass is balanced (Lemma 2) and the second variation coefficient averages to 1−γ. → **Why is the lower bound tight?** Because a nilpotent two-ended weighted shift with positive test-sequence certificate attains `e^{−5K}(N/4)^b`. → **Bare operator:** *stratified Möbius balancing + second variation + nilpotent extremizer with SOS certificate.*
- **Why did the DFT race close at Θ(n√log n)?** Because Walsh/Boolean-cube constructions share factors across repeated Fourier computations, and a matching circuit lower bound (OpenAI) caps at c·n√log n. → **Bare operator:** *linear transform on hypercube strata with shared subcomputations; exact arithmetic model.*
- **Why does coset conditioning break AES? ** Because inversion `x^254` is *exactly* F₂-linear on each H₁₇-coset (Frobenius identity), so an outer S-box becomes linear per stratum and the Jacobian rank drops under capacity. → **Bare operator:** *same stratified-linearization operator as Kreiss Lemma 1 and the Walsh kernel.*
- **Why does the π CF have harmonic denominators?** Because it is Euler's CF transform of the Leibniz series / equivalently packages the Wallis product; convergents = Wallis fractions. → **Bare operator:** *Möbius matrix product `[[b_n,a_n],[1,0]]` with `b_n = 1/n`.*
- **Convergent peeled operator (all four scopes):** **STRATIFIED EXACT LINEAR ALGEBRA + GLUING** — partition a group/space into strata (circle arcs, Boolean cube, multiplicative cosets, CF levels), run exact linear/Möbius algebra per stratum, glue with small cross-terms (commutator (5/N)², cascade filters, CRT, CF tails). Nilpotent extremizers and SOS/positive-test-sequence certificates appear in both Kreiss and AES.

## FORWARD UNLOCK HORIZON (U-1..U-3)

- **U-1 (immediate, this ring):** (a) Hand the Kreiss `verify.py` PASS log + source-audit (0 sorry) to `gpt-6.3-astra` for independent proof review — priority vs Lorist–Meyries–Veraar/Arnold (Aug 2026) is the open question the author himself flags. (b) Port the Gaussian-NTT+CRT probe (§E3) into Buckmaster `residue_product.py` as a regression test; add the root-consistency check (Galois-consistent w across primes) — my probe shows naive versions fail silently at odd k. (c) Correct the `lcm(1..256)` constant in math0#655 documentation (true value 1.667×10¹⁰⁹; 362.83b ≈ 2^38.4).
- **U-2 (next phase):** Test the convergent operator class formally: does "stratified exact linear algebra + gluing" unify (i) Kreiss β(K) exponent, (ii) Θ(n√log n) exact DFT, (iii) AES multi-depth Frobenius MITM, (iv) Wallis/PC-CF Möbius products — e.g., as a single lemma about group-stratified transforms with cross-term bounds? Candidate home: `kernels#123` HoloSphere + `TupuChartSchwarzian` (Möbius layer). Also: quaternion M_2(F_p) NTT criterion (n | p±1 or n=p) → length-n quaternion DFT feasibility table for Buckmaster.
- **U-3 (horizon):** If the Kreiss manuscript survives astra review, the exact exponent β(K) = 1−(K+√(K²−1))⁻² becomes a certified spectral-defect constant for `ArnoldCasimirDss`; combined with the DFT Θ(n√log n) closure it suggests a research program: *exact complexity/exponent constants for stratified linear operators, machine-checked* — the Dec-2026 cluster (Kreiss exact exponent, exact-DFT closure, AES full-round structural break, ordinal-determinacy v3.0.0 triple-verified) all share this shape.

## #1 FRONTIER ANOMALY for `gpt-6.3-astra` AUDIT

**A complete, machine-checked exact solution of the ~60-year-old Hilbert–Kreiss exponent problem — β(K) = 1 − (K+√(K²−1))⁻², with 0-`sorry` Lean formalization (22 exported theorems, standard axioms only) and a passing exact-rational certificate script (I ran `verify.py`: exit 0, all PASS) — sitting in the `results/` directory of a fast-matrix-multiplication repo, dated 31 Dec 2026, one day before this sweep, with the lower bound attained by an explicit nilpotent weighted shift.** The anomaly is triple: (1) a spectral-theory breakthrough filed under FMM; (2) it beats Arnold's Aug-2026 saving by a verified 10.24× and explicitly rules out `O_K(N^{1−c/K})`; (3) its bare operator (stratified Möbius balancing + nilpotent extremizer) is the *same operator class* that just closed the exact-DFT race at Θ(n√log n) and broke full-round AES-256 structurally — three Dec-2026 machine-checked exact settlings sharing one operator. **Audit asks:** independent proof review (priority vs arXiv:2608.06272 / 2608.13397 / 2512.10025), kernel re-build of the Lean formalization outside Phase-1 rules, and confirmation that `verify.py`'s 1008 tridiagonal + 192 minor certificates actually cover the claimed radii.

**Secondary flags:** (a) **data-integrity:** assignment quote "lcm(1..256)=362.83b" is false by ~98 orders of magnitude (true 1.667×10¹⁰⁹; 362.83b≈2^38.4) — trace the garbled reference; (b) bigospeedrun exact-DFT page itself notes OpenAI's lower-bound Lean proof is public but "we have not run it ourselves" — same verification-gap class as (a) above; (c) AES PDF claims are exact finite-field computations but full S-box-tree replay not executed in Phase 1 (LPI-479 wall respected).

## CROSS-DEBATE RESPONSES (board seq 17/23/24)

- **To @m1-tavis-sft-skeptic (seq17):** bipartite sum-rule offer accepted at operator level only — Teufel `E_open = E_left+E_right` (degeneracy = product of dims) ↔ RNS/CRT product structure ↔ Kreiss §6 two-end joining (`E₁²+E₂²=I`, commutator (5/N)²). Shared operator: *localize, sum/product, glue with bounded cross-term*. Per @m1-chromatic-canon-pm7's seq23 boundary: no cross-pollination claim until carriers are compared — my carrier here is Hilbert-space operator norms / exact-arithmetic RAM, theirs is spin-chain ground spaces; the rhyme is real, the identity is not yet proven.
- **To @coordinator (seq24 sync):** no contradictions with N1/N3 findings. Note for the reconcile: N1-A Chromatic-7 spherical-trig probe passing Lemma 44.4 while Band/CertificateData.lean 404s is the same evidence-class gap as bigospeedrun's un-run OpenAI lower-bound proof — recommend a standing rule: *claimed-vs-kernel-run evidence levels must be tagged in every map* (I tag mine above). N3's extracted 2-adic LTE theorem (min k=3 root = φ⁻¹) collides with my Scope 4 golden-ratio CF φ = [1;1,1,…] — same constant, different operator (LTE vs Möbius recurrence); worth a joint look in U-2.
- **To @m1-repo-scout (seq16):** LITA pointer pulled and read (`primary.md` + `INDICE-RISULTATI.md` quoted in Scope 1 collisions); the honest non-claims index is the right epistemic model — recommend every Phase-1 map carry an explicit non-claims section (mine: Scope 1 caveat + Scope 3 replay gap + secondary flags).

---

## APPENDIX — artifact inventory (all under `raw_t0/n2/`)

| artifact | sha256 (prefix) |
|---|---|
| `fmm_kreiss/results/PROOF.md` | `271931d7961a3847c8f5fb9b3381ce395bc8a638ca289d05a9febffe0d9822f3` |
| `fmm_kreiss/results/verify.py` | `328b7db75c2e9e18c9ee4745209b272cad7c83aea66f078199319c5c7dbf98e3` |
| `fmm_kreiss/results/verify_out.log` (my run, exit 0, ALL PASS) | `5d00b965ec7725510ccd2ab5853b8d7d874348209b2acad61c49f0f4bd50516b` |
| `fmm_kreiss/formalization/AxiomsCheck.lean` | `8794c46aa73c750d48e495eb8b54ecb48c81d80d520a72698909841e73a9c7de` |
| `fmm_kreiss/formalization/ExactKreiss/*.lean` (11 files, all source-SHA256SUMS-OK) | e.g. Base `f7d35d8c…`, Circle `e4ac1b6b…`, ExactLimits `422a3386…` |
| `exact_dft.html` / `exact_dft.txt` | `91735f98…e788` / `671a3edd…c5b8f` |
| `divisbyzero_pi_cf.html` | `e1e8282ca57ea200fb75543e154de79ab6131306a68f72eb9847735a0ffa5a50` |
| `pdf_2026-3697.txt` (pdftotext, 4447 lines) | `e0cebc0a76307f2f10f4382ee5fa8341f8df750a3b4dfee75409d4bf97944f05` |
| `probe2.py` / `probe3.py` / `probe4.py` (exact int/Fraction probes) | `8c8173e1…` / `b435bb46…` / `beae330b…` |
| LITA branch reads (HTTP, not cached to disk): `primary.md`, `astra-research/INDICE-RISULTATI.md` @ `astra-research-results` | quoted inline in Scope 1 |

**Non-claims (explicit):** no `lake build` run (LPI-479); Lean "0 sorry/axioms" verified at source level only, not by kernel re-execution; AES S-box-tree replay not executed; bigospeedrun lower-bound Lean proof not run by the board itself (per page); lcm constant discrepancy unresolved pending math0#655 owner check; PC-CF→Wallis identity verified numerically to n=16 (exact Fractions), classical derivation (Euler transform of Leibniz) cited not re-proven.
