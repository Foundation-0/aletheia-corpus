# SOP-25 × SOP-27 Unified Why-Peel — DAZE Obstructions & the Continuum Seam

**LPI-165/166/167/168 · 2026-12-19 ·** Dedicated recursive Why-peel with the explicit T1–T4 false-bedrock sieve. SOP-25 = future-back inversion (start from the desired conclusion, demand each preceding implication). SOP-27 = recursive layer peel L0→L5 with the four-test false-bedrock sieve. Law 3 (honest kills, zero unchecked peer math), Law 4 (matched nulls / kill gates), Law 5 (exact typed objects only, zero vocabulary smuggling). All kernel receipts in [`DAZE_VERIFY_DUMP.txt`](DAZE_VERIFY_DUMP.txt); full synthesis in [`DAZE_DEEP_LAYER_PEEL_EMERGENCE.md`](DAZE_DEEP_LAYER_PEEL_EMERGENCE.md).

---

## 1. Recursive Why-Peel (SOP-25 future-back chain)

**Goal (future): RH for ζ via DAZE.** Invert backward, demanding each implication:

- **W1 — Why would confinement finish RH?** Because a nonzero occupied state with a strictly-signed conserved current forces `σ = 1/2` (`conserved_current_confinement`: `0 = Σ_p (1−p^{1−2σ})|η_p|²`, every coefficient strictly one-sign off the line). *Peel result: exact, kernel-checked.* But it applies only to an **already occupied** state.
- **W2 — Why should a zero produce an occupied state?** The paper routes the divisor through the normalized inlet: `(B−Q)x_ρ = E₀b*(ρ)e₀`, `(x_ρ)₀ = 1`, `b* = ζ(s)/ζ(s+1)`. At a strict-right zero, `b*(ρ) = 0`. *Peel result:* `schur_inlet_dichotomy` + `schur_inlet_inlet_one_false` prove that under {injective `B−Q`, finite `E₀`, normalized inlet} the state **must** vanish — the implication as stated is **false**; one hypothesis must be dropped or replaced. **FALSE_BEDROCK identified at W2** (the assumption that the normalized section survives the zero).
- **W3 — Why not bypass the state entirely (counting pivot)?** The peer's pivot: count inputs and outputs; if every zero going in is on-line coming out, nothing is off-line. Exact shortfall `N − C = 2R + (N₀ − C) ≥ 2R` (`count_squeeze`); `N − C ≤ 1` at unbounded heights forces `R = 0` with **no off-line state needed**. *Peel result: the logic is exact and kernel-checked as finite arithmetic.* The obligation moves to: a **sound, locally finite** output count `C` plus an **independent lower bound** `C > N − 2`.
- **W4 — Why doesn't the literal output count work?** The uncut `completedNativeABReturn` has occupied crossings at `t_{p,k} = (arg ω_p + 2πk)/log p` for **every** prime and every `k` — spacing `2π/log p → 0`, hence **dense in every open interval**, raw count infinite, a proved overcount for the diagonal return. The piecewise strip return additionally **jumps at the line** (`Θ_r(z) − z = r(z²−1)/(1−rz)` ≠ 0 already at `p=2`), so it is not a holomorphic Fredholm family through the line. *Peel result:* TRUE_BEDROCK obstruction — the literal return cannot supply the count; a selection/subtraction with its own arithmetic soundness proof is required.
- **W5 — Why must any successful argument be zeta-specific?** Future-back from RH: the preceding implication (state production or sound count with lower bound) must fail for inputs that have off-line zeros. **Davenport–Heilbronn** (certified simple zero near `0.80851718 + 85.69934849i`, no Euler product, symmetric completion) and **Henriksson degree-25** (unit-circle local roots at every prime, full Selberg axioms + FE, strict-right zero, prime-varying parameter) both satisfy every *universal* premise DAZE checks. *Peel result:* any argument using only Selberg S1–S5 + unit local roots + FE symmetry is **refuted** as a universal proof; the distinguishing zeta-specific lemma is the single remaining proof obligation.
- **W6 — Why doesn't the continuum seam close it for free?** The exact operator matches (M1–M7 in the emergence report) transfer local algebra; the breaks (B1–B5) block the global bridges: no PT–Krein intertwiner exists off the line (`dissipative_eigenvalue_im_neg`), the prime metric is not Hilbertian (`prime_log_star_no_embedding`), and the HasFullNorm profile-inner defect has no DAZE transfer theorem. *Peel result:* the seam is real but local; it sharpens the interface of the missing lemma rather than supplying it.

**Chain verdict:** `RH ⟸ (zeta-specific state production at b*=0  OR  sound count with N−C≤1) ⟸ MISSING LEMMA`. Everything below the missing lemma is kernel-verified; everything above it is open.

---

## 2. T1–T4 False-Bedrock Sieve

### T1 — Prototype / capacity / bug split

| Candidate limitation | Split verdict |
|---|---|
| "Archimedean completion fails" | **Prototype/presentation issue — PEELED.** The classical `ξ(s)=ξ(1−s)` reflection with nonvanishing multiplier in the strip is sound; the helicoid preload `exp(−π)` is compatible. The apparent barrier was a false bedrock (LPI-163 peel L1). |
| "Determinant-line complications block the natural order" | **Prototype issue — PEELED.** Moving to the determinant-free natural order changes presentation, not the obligation; milestones 13–14 still owe the same globalization. |
| "Normalized inlet survives `b*=0`" | **CAPACITY bug in the proof architecture — TRUE BEDROCK.** `schur_inlet_dichotomy`/`inlet_one_not_divisible` certify the incompatibility exactly; this is not a fixable bug but a genuine wall under the stated hypotheses. |
| "Raw crossing count is infinite/dense" | **CAPACITY wall — TRUE BEDROCK.** Proved overcount; no bug in the peer's code, the *definition* cannot serve as a counter. |
| "Local Julia/Cayley algebra" | **Not a limitation at all — TRUE BEDROCK (working).** Kernel-verified and independently probe-verified (residuals ≤ `4.5e-16`). |

### T2 — Basis / metric / representation swap

| Swap | Result |
|---|---|
| DAZE as isometry + diagonal propagation (`U = WZ`) vs Schur elimination + scalar inlet (`M = B−Q`) | **Same obstruction in both bases.** The strict-sign defect and the injectivity wall are representation-invariant; the Henriksson polynomial exhibits the identical Möbius identity while allowing real coefficient perturbations. No basis swap dissolves W2. |
| Contour count vs line count vs product vs quotient (counting route) | Contour retains hidden pairs; the symmetric **product** on the line has zero phase derivative (hides pairs from all sign tests); the **quotient** `B_T` resolves one signed `−2π` turn per pair (`N − N₀ = 2R = −(1/π)Δarg B_T`); the raw diagonal return adds dense extra events. Only the quotient/negative-squares reading (`ind₋ K_{1/B_T} = R`) is faithful — and it is diagnostic, constructed from already-known zeros. |
| Hilbert-space embedding of the prime metric | **Blocked at the metric level:** `prime_log_star_no_embedding` — three primes at `log p` heights cannot embed isometrically in any real inner-product space. TRUE_BEDROCK. |
| PT–Krein pseudo-Hermitian representation | **Blocked off the line:** `dissipative_eigenvalue_im_neg` — strictly dissipative spectrum is not conjugation-closed, so no invertible `η` with `ηM = M†η` exists in finite dimension. Transfers only on `σ = 1/2`, where the defect vanishes. TRUE_BEDROCK off-line. |
| HasFullNorm digit-profile representation (abc-lean) | **CONDITIONAL.** Exact profile isometry `‖X.digitPoint a V‖² = profileInner a a` exists on their side; no map from DAZE prime/cutoff data to digit profiles preserving inlet and current has been constructed. FALSE_BEDROCK_SUSPECT — open boundary, not yet certified either way. |

### T3 — Dual / quotient / inversion flip

| Flip | Result |
|---|---|
| Invert the target: demand a nonzero `η` at every hypothetical right zero | Forces the missing lemma into the open: finite holomorphic `E₀` with `f₁ = E₀b*`, normalized `x_ρ`, and a transport preserving nonzero state and current — or the fixed-metric limit with witness survival. The zeta-specific input must appear in this derivation. |
| Quotient flip (Blaschke ratio `B_ρ` vs event factor `A_{γ,δ}`) | PDF (12.26): `A_{γ,δ}(t)·B_ρ(1/2+it) = 1` exactly at matching center/width — the paper already carries the opposite `+2π` turn. The `−2π` pair-turn lives in the **quotient**, and even global innerness of `B_ρ` permits the right zero (`1−|B_ρ(s)|² = 4xδ/|s−ρ*|² > 0` for `x = Re s − 1/2 > 0`). Contractivity alone cannot exclude the pair. |
| Inversion flip on the Schur side (`y = x/b` renormalization) | Probe §7 Laurent trichotomy: regular `M` kills `x` at `b=0`; `y = x/b` is nonzero finite **exactly when `a = k`** (ord `E₀` = pole order of `M⁻¹`), independent of `b`. The renormalized state survives only through a pole/zero order match — a precise, checkable interface for any proposed fix. |
| Dual flip: negative squares (`K_{1/B}`) | One inverse Blaschke factor = exactly one negative square; telescoping gives `ind₋ K_{1/B_T} = R` and `N − N₀ = 2·ind₋ K_{1/B_T}`. A concrete interface to continuum PTKrein Schur transport — proposed as experiment E1, not yet formalized. |

### T4 — Explicit true-bedrock certificate or FALSE_BEDROCK_SUSPECT open boundary

| Claim | T4 verdict | Certificate |
|---|---|---|
| Local Julia/Cayley/conserved-current algebra | **TRUE_BEDROCK (works)** | 9 theorems `DazeConservedCurrent.lean` + 17 `DazeContinuumSeam.lean` + 6 `DazeCounting.lean`, all `leanchecker -v` PASS `v4.36.0`, axioms ⊆ `[propext, Classical.choice, Quot.sound]`; probe 3× R4 PASS |
| Schur-inlet wall at `b*=0` under {injective, finite `E₀`, normalized inlet} | **TRUE_BEDROCK (obstruction)** | `schur_inlet_dichotomy`, `schur_inlet_inlet_one_false`, `inlet_one_not_divisible` (kernel-checked) + probe §7 Laurent trichotomy (exact) |
| Dense raw prime crossings of `completedNativeABReturn` | **TRUE_BEDROCK (obstruction)** | Proved overcount: crossings at `(arg ω_p + 2πk)/log p` dense in every interval; piecewise return jumps at the line (`r(z²−1)/(1−rz)`) |
| Universal Selberg-class closure of DAZE milestones | **TRUE_BEDROCK (refuted)** | Henriksson `degree25_counterexample` (unconditional Lean deposit, Zenodo 25378276) + Davenport–Heilbronn certified zero near `0.80851718 + 85.69934849i` (stdlib Rouché enclosure) |
| Fixed-`t` Henriksson product (`1 < t ≤ 12/11`) as Selberg example | **TRUE_BEDROCK (refuted)** | Noninteger singular order `t` at `s=1`: `∏_p P_t(p^{−σ})⁻¹ = ζ(σ)^t H(σ)`, `H(1) ∈ (0,∞)`; probe §6 off-circle control at `12/11` |
| Integral rigidity of the cell family | **TRUE_BEDROCK (works)** | `integral_cell_iff` (kernel-checked) + `SelbergNonIntegrality.integral_coefficients_iff` / `integral_unit_circle_rigidity` (math0#198) |
| Continuum PT–Krein / Hilbert bridges off the line | **TRUE_BEDROCK (obstruction)** | `dissipative_eigenvalue_im_neg`, `prime_log_star_no_embedding` (kernel-checked) |
| Zeta-specific state-production or sound-count lemma | **FALSE_BEDROCK_SUSPECT — open boundary** | No certificate exists in either direction; this is the single remaining proof obligation. Kill gates E1–E3 in the emergence report §5.1 govern the search. |
| HasFullNorm → DAZE digit-profile transfer | **FALSE_BEDROCK_SUSPECT — open boundary** | Norm saturation supplies no transfer theorem (LPI-163 peel §3); unexplored, not refuted. |

---

## 3. SOP-27 Verdict

- **FALSE_BEDROCK_PEELED:** the Archimedean-completion barrier; the determinant-line presentation issue; the hope that a basis/representation swap dissolves the inlet wall; the hope that the raw return supplies a finite count.
- **TRUE_BEDROCK (working):** all local DAZE algebra, the counting shortfall identity, the continuum seam matches M1–M7, integral rigidity of the cell family.
- **TRUE_BEDROCK (obstruction):** the Schur-inlet closed-state wall under stated hypotheses; dense raw prime crossings + line jump; Davenport–Heilbronn and Henriksson degree-25 as universal-closure refutations; non-Hilbertian prime metric; no off-line PT–Krein intertwiner.
- **FALSE_BEDROCK_SUSPECT (open boundary):** the zeta-specific missing lemma (state production at `b*=0` or sound count with `N−C≤1`); the HasFullNorm digit-profile transfer.

**One-sentence posture:** DAZE's local machine is exact and kernel-verified; its global closure hangs on exactly one arithmetic lemma whose interface is now precisely localized — and post-`abc` posture says hunt that lemma as an arithmetic-compatibility object, not as an analytic bridge.
