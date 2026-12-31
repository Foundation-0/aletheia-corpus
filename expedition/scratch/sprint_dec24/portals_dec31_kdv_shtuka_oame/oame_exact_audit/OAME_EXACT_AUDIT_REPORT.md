# OAME master equations: exact audit

Source: [`OAME_POSTER_EQUATIONS_T0.md`](../OAME_POSTER_EQUATIONS_T0.md) (transcription; the underlying papers were not available).
Verifier: [`verify_oame_equations.py`](verify_oame_equations.py), stdlib only, 85 checks, 0 failed, about 1 s.

## Verdict

**The algebra on the poster is almost entirely right.** Every series, bound, factorization and graph count checked out exactly.
The problems lie in the hypotheses and tags:

1. **One [E] inequality is false as written.** Entropy *generation* does not obey Landauer's floor (§3.1).
2. **The de Sitter window needs `c > 0`, but the poster's Casimir line has the opposite sign.** With `c = -c_Cas < 0` there is no minimum (§1.2).
3. **The polarizable-vacuum metric is not a vacuum solution of GR.** It needs a phantom scalar source, and it is a wormhole. Neither is stated (§1.1).
4. **"d = 6: max MUBs = 3" is a recent computer-assisted claim**, not settled textbook knowledge (§2.1).
5. **`Lambda_Lock`, `t_0 = 1 s` and the 144/181/13/17³ chain have no derivation.** One proposed link is obstructed: 181 does not split the d = 6 SIC field (§2.2).

## Scorecard

The five labels are those of the brief. I added `UNVERIFIABLE` for items whose inputs are not on the poster.
"+gap" means the formula is right but a needed hypothesis is missing.

| § | Item | Poster tag | Status |
|---|---|---|---|
| 1.1 | Redshift split through U⁵ | E/P | `EXACT_PASS` |
| 1.1 | Isotropic light-speed split through u⁴ | E/P | `EXACT_PASS`, but coordinate-dependent |
| 1.1 | Null-cone factorization | E | `EXACT_PASS` +gap: needs dt > 0 |
| 1.1 | R_min, C_max, R_ph, b_c (+4.63%) | E/P | `EXACT_PASS` as geometry |
| 1.1 | γ = β = 1; deflection 4u + 4πu² (+6.67%) | E/P | `EXACT_PASS` |
| 1.1 | PV metric as "[E]" | E | `TAG_INFLATION` |
| 1.1 | Kerr limit, "error < 10⁻¹⁴" | E | `UNVERIFIABLE` |
| 1.2 | `R_6D + T_TEGR` | E/P/T | `UNVERIFIABLE`: sign convention decides its meaning |
| 1.2 | Window: L⁻⁴ and a² bounds | E | `EXACT_PASS` (if and only if) |
| 1.2 | ΔV_mid = (5√5−11)/32 · b²/c | E | `EXACT_PASS` +gap: which midpoint |
| 1.2 | Casimir limit −c_Cas L⁻⁸ beside c > 0 | E | `ALGEBRA_ERROR` (sign conflict), unless other terms make the net c positive |
| 1.2 | Jordan action, Einstein-frame kinetic term | E | `EXACT_PASS` |
| 1.2 | ρ_DE + p_DE | E | `EXACT_PASS` |
| 1.2 | Λ_braid,0 = 1.091e−52 m⁻² | E | `TAG_INFLATION`: restates measured Ω_Λ, H₀ |
| 1.2 | G_eff, Δψ_ACT, m_ψ bound | P | `UNVERIFIABLE` (unit conversion of m_ψ passes) |
| 2.1 | Welch values 1/13, 1/7 | E | `EXACT_PASS` |
| 2.1 | d = 6 SIC, overlaps 1/7 | E/T | `EXACT_PASS`, re-proved exactly |
| 2.1 | d = 6 max MUBs = 3 | E/T | `OPEN_CONJECTURE_TAGGED_E` (see §2.1) |
| 2.1 | 144 = 24 × 6 | T | `NUMEROLOGY_UNMOTIVATED` |
| 2.2 | F₁₈₁ factorizations; G₁₃ counts | E | `EXACT_PASS` |
| 2.2 | (5,3) weights: 186, λ = 28, optimum; 17³ torus λ = 26 | E | `EXACT_PASS` |
| 2.2 | Λ_Lock, t₀ = 1 s, ω₁ | E | `NUMEROLOGY_UNMOTIVATED` (arithmetic passes) |
| 2.3 | η ≤ 0.95 · 2/λ_max | E | `EXACT_PASS` |
| 2.3 | "Transcendence invariants" Λ_Lock, 1/13, 1/7 | E | `TAG_INFLATION`: all three are rational |
| 2.3 | D(2), Hⁱ = 0 for i ≥ 3 | E | `UNVERIFIABLE`: space and sheaf not named |
| 3.1 | Power ledger R = 0; k_BT ln 2 value | E | `EXACT_PASS` |
| 3.1 | Σ T S_gen ≥ Landauer floor | E | `ALGEBRA_ERROR` |
| 3.2 | u_EM = ū_B | E | `EXACT_PASS` (magnetostatic) |
| 3.2 | η_pump identity and ≤ 1 | E | `EXACT_PASS` +gap: needs Q_H, P ≥ 0 |
| 3.3 | \|J\| ≤ 1; F_total ∈ [0,1] | E | `EXACT_PASS` +gap: needs E_hard ≥ 0 |
| 3.3 | U(a) monotone | T | `EXACT_PASS`; normalization looks off |

## Paper I

### 1.1 Polarizable-vacuum metric

**Series.** With u = Σ nⁿ⁻¹Uⁿ/n!, one gets e^{−u} = 1 − Σ (n−1)ⁿ⁻¹Uⁿ/n!, hence

- redshift: −U³/6 − U⁴/2 − 151U⁵/120 **− 109U⁶/36** + …
- light speed: −u²/4 + 2u³/3 − 43u⁴/48 **+ 103u⁵/120** + …

The bold terms extend the poster. The light-speed split compares two spacetimes at equal isotropic coordinate, so it is not an observable. The redshift split uses areal radius and is.

**Strong field.** The impact parameter is b = R/√(−g_tt) = r e^{2M/r}. This is both r K and R K^{1/2}, so the two conventions in the brief agree. Its minimum at r = 2M gives R_ph = 2√e M and b_c = 2eM, which is 4.6267% above 3√3 M. The areal radius r e^{M/r} has its minimum eM at r = M.

**Deflection to all orders.** Using ρ = r n(r) and Lagrange inversion, with I_k = ∫₀^{π/2} cosᵏθ dθ,

> α_PV(b) = 2 Σ_{k≥1} (2k)ᵏ/k! · I_k · (M/b)ᵏ = 4u_b + 4πu_b² + 48u_b³ + …

The series converges exactly for b > 2eM = b_c. The same code applied to GR gives 4, 15π/4, 128/3, 3465π/64, the known values. The 2PN excess is exactly 1/15 and the **third-order excess is exactly 1/8**. Direct numerical quadrature of the orbit integral agrees for both metrics.

**What is hidden.** R^μ_ν = diag(0, −2M²e^{−2M/r}/r⁴, 0, 0). The null energy condition fails, and the source is a scalar with negative kinetic energy. For r < M the areal radius grows again, so the geometry is a traversable wormhole, as shown by [Boonserm et al. 2018](https://arxiv.org/abs/1805.03781). "Horizonless" is correct but incomplete. The metric is established as a definition and in its weak-field limit, not as physics.

**Tests against GR**

| Observable | PV | GR | Reach |
|---|---|---|---|
| 1PN (γ, β) | 1, 1 | 1, 1 | No discrimination |
| 2PN deflection | 4π u² | 15π/4 u² | 0.73 µas at the solar limb |
| Non-rotating shadow | 5.4366 M | 5.1962 M | EHT Sgr A*: δ = −0.08 ± 0.09 (VLTI), −0.04 +0.09/−0.10 (Keck) |

The [EHT values](https://arxiv.org/abs/2311.09484) sit about 1.4σ and 1σ below the PV value of +0.046. That is mild disfavour, not exclusion. I took δ from secondary quotations of the EHT paper. Spin is ignored, and the poster offers no rotating PV solution.

### 1.2 Six-dimensional reduction and the de Sitter window

**Window.** At a critical point a = 2bx − 4cx³, so V = x²(b − 3cx²) and V″ = 12c(x² − b/6c). A positive local minimum exists **if and only if** b/6c < L⁻⁴ < b/3c. On that interval a² = 4x²(b − 2cx²)² is strictly decreasing, so the a² window (4/27, 8/27)·b³/c is equivalent. Its ends are discriminant loci: 8/27 for V′ and 4/27 for V/x.

**Which midpoint.** The poster's barrier belongs to the midpoint in **L⁻⁴**: L⁻⁴ = b/4c, so **a² = b³/4c**. It does not belong to the midpoint in a², which is 6/27 = 2b³/9c.

| Point | a² (b³/c) | ΔV (b²/c) |
|---|---|---|
| L⁻⁴ midpoint | 1/4 | (5√5 − 11)/32 = 0.0056356 |
| a² midpoint | 2/9 | 0.0119086 |

At the poster's point V_min = b²/16c, so the barrier is only φ⁻⁵ = 9.0% of V_min. This is a shallow well.

**Missing physics**

- **Sign of c.** If the L⁻⁸ term is −c_Cas with c_Cas > 0, then V″ < 0 everywhere and no minimum exists. With c > 0, V → **+∞** as L → 0. The repair is to state which matter content makes the net Casimir coefficient positive.
- **Origin of b.** By scaling, Λ₆ gives x, curvature or codimension-2 tension gives x², two-form flux gives x³, and 6D Casimir energy gives x⁴. A flat T² has no curvature. The −bx² term therefore needs another source, such as negative-tension objects, and none is named.
- **Other moduli.** Only L is tested. Stability in the torus shape directions, including χ, is not shown.

**Kinetic term.** K̃ = K/F + (3/2)(F′/F)² = (1 + 2χ²)/(2(1 − χ²)²) ≥ 1/2, with equality only at χ = 0. This is in the normalization (M²/2)(−K̃(∂χ)²). The steelman holds up better than the poster claims: the Jordan coefficient 1/(2√(1−χ²)) is **exactly** what R₆ gives on the torus γ = [[1,χ],[χ,1]]. Fixing φ₁ = φ₂ = 1 is still an assumption, since their field equations impose a further constraint unless a potential holds them.

**Dark energy.** The ρ_DE + p_DE formula follows from the Euler–Lagrange equations with v = √(1−χ²). Absence of ghosts does not fix its sign, so apparent phantom crossing is allowed.

**`R_6D + T_TEGR`.** If R = −T + B, this sum is a total derivative with no bulk dynamics. If R = T + B, it counts GR twice. The poster should write one or the other, or state separate coefficients.

**Parameters.** Λ_braid,0 follows from H₀ = 67.4 and Ω_Λ = 0.685, so it is an input. Δψ_ACT has no units. Read as radians it is −0.100° ± 0.040°, about half the ACT DR6 rotation of 0.20° ± 0.08° quoted in [Diego-Palazuelos & Komatsu](https://arxiv.org/abs/2509.13654). An error bar on a "prediction" suggests a fit. That reading is my inference.

## Paper II

### 2.1 Frames

- **Welch.** (N−d)/(d(N−1)) = 1/(d+1) at N = d². The 1,260 pairs are *ordered*; there are 630 unordered.
- **SIC, d = 6.** All 35 displacement overlaps equal 1/7 exactly, in the ring over √21, √3, √(−6−2√21), a cubic root and i. This is stronger than the poster's 10⁻¹² tolerance. The fiducial comes from our Door-63 file (Zauner's data); the calculation shares no code with it. Existence in *every* dimension remains Zauner's conjecture.
- **MUBs, d = 6.** An explicit triple is verified over Z[ζ₁₂], so the maximum is at least 3.

**The brief's "open, not proven" needs updating.** Two preprints from autumn 2026 claim the upper bound 3: [OpenAI's](https://github.com/openai/math), conditional on stated binary64 arithmetic and compiler assumptions, and [Cárdenes Wuttig & Tindall](https://arxiv.org/abs/2611.06917), using interval arithmetic. The exact certificates I found give only ≤ 5. I replayed neither computation and found no evidence of completed peer review. I therefore keep the label `OPEN_CONJECTURE_TAGGED_E`, meaning "not yet established". Suggested wording: *"3 ≤ M(6) ≤ 5 by exact certificates; M(6) = 3 claimed by computer-assisted preprints (2026)."*

### 2.2 Arithmetic, graphs and the "lock"

**True.** 181 is prime and both factorizations hold. G₁₃ has 13 vertices, 42 edges and Tr A² = 84. Reading (5,3) as shell and hub weights reproduces 186 = 30·5 + 12·3. All 4,095 cuts give λ = 28, and (5,3) is the *unique* integer optimum for λ ≥ 26. The 17³ torus has λ = 26 by Mader's theorem, with max-flow confirmation on 5³.

**Not motivated**

- **181.** The least prime splitting both polynomials is **61**. 181 is the least prime ≡ 1 mod 180, which is the best available motivation.
- **181 and the d = 6 SIC.** The SIC base field is Q(√21), and 21 is a non-residue mod 181. The d = 6 SIC therefore has **no degree-one reduction to F₁₈₁**. For d = 12 the base field Q(√13) does split, which is necessary but not sufficient.
- **Λ_Lock = 3722/2705.** About 2.2 million reduced fractions of this height lie in each unit interval, so seven matching digits carry no evidence. No source for the number is given.
- **t₀ = 1 s.** Discrete scale invariance is periodic in ln t, with the *dimensionless* frequency 2π/ln Λ = 19.6867. Multiplying by one second makes an ordinary clock whose rate depends on the choice of unit.
- **2m = 26.** No theorem is named. Mod-13 orientation by Lovász–Thomassen–Wu–Zhang would need edge-connectivity 36, which 28 does not reach. That 3³ − 1 = 2·13 is a coincidence of small numbers.

Under Law 2 the repaired version is a list of correct, independent finite facts. Under Law 5 no map connects them, so the chain should not be presented as a derivation.

### 2.3 Guards

- **Diffusion.** ‖x‖² − ‖(I−ηL)x‖² = η xᵀL(2I − ηL)x, so the step is non-expansive exactly when η ≤ 2/λ_max. This is classical (`N0`). At the 0.95 cap the top mode is multiplied by −0.9 each step: stable but oscillating. Monotone decay needs η ≤ 1/λ_max.
- **Transcendence.** Λ_Lock, 1/13 and 1/7 are rational, and Λ_Lock^{1/12} is algebraic of degree 12. The transcendental numbers here are ln Λ_Lock (Lindemann) and 2π/ln Λ_Lock (Gelfond–Schneider).

## Paper III

**3.1 Landauer: error and repair.** Take one bit erased reversibly, in units of k_BT ln 2. Then T dS_state = −1 and Q_bnd = −1. The poster's ledger gives Π_gen = 0, which is below its claimed floor of 1. Landauer bounds the *heat released*:

> −Q̇_bnd = Π_gen − T Ṡ_state ≥ Ṅ_erase k_B T ln 2.

The poster's version holds only if the memory's entropy drop is left out of S_state, and that must be stated.

**3.2 Entropy pump.** 1 − η_pump = (1 − η_C)(1 − ξ) + T_C Ṡ_gen/(Q̇_H + P_EM) ≥ 0. Equality holds only for Q̇_H = 0 and Ṡ_gen = 0, given T_C > 0. The condition "Q̇_H + P_EM > 0" is not enough: Q̇_H = −1, P = 2, T_C/T_H = 1/2 gives ξ = 2 and η = 3/2. State Q̇_H, P_EM ≥ 0 and 0 < T_C ≤ T_H. In physical terms Ẇ_out − P_EM = η_C Q̇_H − T_C Ṡ_gen. Work passes through at efficiency 1 and heat converts at Carnot, so there is no gain beyond Carnot (`N0`).

**3.3 Bounded suture.** For any unit states, with c_n = ∏ d_nm and b_n = c_n⟨Ξ_t|K_n|Ξ_h⟩,

> 1 − |J|² = Σ_{i<j}|w̄_i b_j − w̄_j b_i|² + Σ(1−c_n²)|⟨Ξ_t|K_nΞ_h⟩|² + Σ(‖K_nΞ_h‖² − |⟨Ξ_t|K_nΞ_h⟩|²) + (1 − Σ‖K_nΞ_h‖²).

Every term is non-negative, so |J| ≤ 1 for **all** unit states. The bound is attained, for example by K_n = w̄_n I with identical states. The poster lists only E_hard ≤ ε_hard. With E_hard = −1, F_total = e > 1, so E_hard ≥ 0 must be added.

**U(a).** The factors 10/3 and 1/8 give U = 10 for eight entries equal to 3, but the sum runs over ten, which gives 11.18. Either the 8 or the 10 is probably a slip.

## Bridges to our own work

| Operator | Our artifact | What transfers | Obstruction |
|---|---|---|---|
| d = 6 SIC, Welch equality | Door-63 SIC/MUB report (verifier rerun: pass); `math0` Sidon–Gramian study (d = 2) | Exact certificate replacing the 10⁻¹² check | Our equiangular-line results at 1/7 use *cosine* 1/7 in real space. SIC has *squared* overlap 1/7. They are different objects |
| Split primes | Door-63 split-prime method | 613 splits the full d = 6 tower | 181 fails at √21 |
| b_c, photon sphere | Schwarzschild geodesic certificates (rerun: pass) | Same null-orbit calculation, PV as a non-vacuum comparison | PV is not Ricci-flat, so vacuum lemmas do not apply |
| de Sitter window | `continuum` PR #103/#104 | Both are exact-inequality windows | Ours bounds surface-gravity ratios in black-hole interiors. It is **not** a moduli window, and no theorem carries over |
| Ghost-free kinetic map | `continuum`, `gravity` | Reusable rational test: K/F + (3/2)(F′/F)² | Checks one field direction only |
| Sheaf step cap | `NimbusSheaf.CellularSheafNormality` (Lean, BᵀB ⪰ 0) | Next lemma: 2I − ηBᵀB ⪰ 0 ⇒ non-expansive | Varying sheaves need this at every step |

**Correction to the brief.** The local `physics0` clone, on every fetched branch, contains no de Sitter, sheaf or spectral-diffusion results in its Markdown, Python or Lean files. The relevant work is in `continuum`, `gravity` and the certificate repositories.

**Best reusable result.** For V = ax − bx² + cxᵐ with a, b, c > 0 and m ≥ 3, a positive local minimum exists if and only if

> 2b/(m(m−1)c) < x^{m−2} < b/((m−1)c).

The endpoint ratio is m/2. The poster is m = 4 and two-form flux is m = 3. The proof is two lines and probably folklore, so I claim no novelty. It is a good small Lean target.

## Verification record and limits

- `-I -B`, `-I -O -B` and `-I -B -W error` give identical output with exit 0. There are no bare asserts. All 16 deliberate source mutations were rejected.
- Checks marked `[dec]` use 60-digit decimals. Those marked `[float]` are sanity checks: two deflection quadratures and one non-zero norm.
- Matrix, thermodynamic and Kraus checks are exact on finite samples. The general statements rest on the identities displayed above.
- Mader, Lovász–Thomassen–Wu–Zhang, Lindemann and Gelfond–Schneider are cited, not re-proved.
- SHA-256 of the verifier: `9f97a3f3975b7f552ba4d1360f31a0f06b2364a86ea7077a3a0423693c771d0f`
