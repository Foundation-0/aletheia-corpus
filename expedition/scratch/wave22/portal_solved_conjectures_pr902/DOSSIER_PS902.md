# Wave-22 Portal Excavation Dossier: `1337isnot1337/solved-conjectures#902` (*Pomerance–Sárközy Fluctuation Limits*) & Author Portfolio (`SOP-9` / `SOP-10` / `SOP-18`)

- **Scout ID:** `w22-ps902-scout` (0-context ephemeral Wave-22 Portal Excavation Scout)
- **Primary Portal:** [`1337isnot1337/solved-conjectures#902`](https://github.com/1337isnot1337/solved-conjectures/pull/902) (`head = ee5321fb8227ba7fc24474ee86e5795718e5bb83`, merged to `main` via `2dfd2a211bb83ca10d33d20eaad608777e74c91d` at `2026-11-26T20:03:29Z`, `+4683/-42`, `40` files, `Refs #897 & #900`)
- **Governance & Honesty Classification (Laws 3–5):**
  - **`N0` (Quarantined Classical & External Art):** Erdős–Pomerance–Sárközy (*Proc. AMS* 101, 1987, §3, pp. 5–6) definition $g(n) = \#\{1 \le m \le n : n < m + \omega(m)\}$ & normal order $\log\log n$; Kubilius/Ford/Mangerel finite-shift prime independence techniques; Cinna Davis / `6.2-astra` written proofs (`PROOF.md`, `PROCESS.md`, `DEVIATIONS.md`) and Lean 4.35.0 formalizations (`#900`, `#901`, `#902`); `integer-factoring` ($\alpha = 1/2$ via Rudich–Rousseau + Anthropic App. B); Alpöge's `alpo.ge/remark.pdf` (`riemann-hypothesis-solved`); `lsernau/grh-lean@72fead102f` (`riemann-hypothesis-minimal`); classical Thābit ibn Qurra, Ibn al-Haytham, and Kamāl al-Dīn al-Fārisī arithmetic.
  - **`N1` (Scout Cryptographic Verification, Verifier Differential Audit, Exact-Operator Bridges & `EXP-Q46*` Synthesis):** Byte-exact SHA-256 verification across all `105` `receipt.json` inputs + `0`-hit axiom/sorry/escape regex audit across `99` `Conjectures.PomeranceSarkozy*` Lean modules; structural trust-boundary diff between `TargetAudit.lean` (`legacy private-import mode`), `alpoge-rh-replay` (`Comparator`+`nanoda`+`landrun`), and `Foundation-0/aletheia` (`R1..R7`, `R12`/`R13b`, `validate_comparator_config`); exact-operator & obstruction mapping to `Foundation-0/math0` (`Track S22a/b/c`, `Track S25`, `AUDIT-098`) and `Foundation-0/bayt-al-hikma` (`SOP-16` gap: al-Fārisī's *Tadhkirat al-aḥbāb*); four steelmanned falsifiable `EXP-Q46a..EXP-Q46d` proposals.

---

## 1. Deep Audit of `solved-conjectures#902` (`ee5321fb`) & Open Companion `#901` (`352cbb27`)

### 1.1 Exact Lean Endpoints & Verifier Receipt Integrity

Verification of local staged files against [`verification/source-fluctuations/receipt.json`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/portal_solved_conjectures_pr902/receipt.json) and raw commit `ee5321fb8227ba7fc24474ee86e5795718e5bb83` establishes:

1. **Cryptographic & Axiom Hygiene (`PASS`):**
   - **Schema / Toolchain:** `target-complete-closure-verification-v1`, `leanprover/lean4:v4.35.0` (Mathlib `v4.35.0` in [`raw/pr902/lean/lakefile.toml`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/portal_solved_conjectures_pr902/raw/pr902/lean/lakefile.toml)), `manifest_sha256 = 02e7d705d4ea86c9cfdc22f5eceb2b5bbe5a2c14806c1f3b0f6f1c251c6f2953`, `full_repository_gate = "not run by this target-scoped helper"`.
   - **Input & Module Closure:** `105 / 105` `input_sha256` entries (`99` `Conjectures.PomeranceSarkozy*` Lean modules + `lake-manifest.json`, `lakefile.toml`, `lean-toolchain`, `audit_lean_all_owned.py`, `replay_lean.py`, `verify_lean_target.py`) match raw files at `ee5321fb` with **`0` mismatches, `0` missing files**.
   - **Regex Hygiene Scan:** Scanning all `99` `PomeranceSarkozy*` `.lean` files for `\bsorry\b`, `\badmit\b`, `\baxiom\b`, `native_decide`, `bv_decide`, `ofReduceBool`, `ofReduceNat`, `Lean\.trustCompiler`, and `\bunsafe\b` yields **`0` hits**.
   - **All-Owned Axiom & Replay Footprint:** `receipt.json` `all_owned_audit` records `modules = 99`, `declarations = 837`, `theorems = 701`, `private_declarations = 321`, `raw_declarations = 837`, `required = 2`, `allowed_axioms = ["propext", "Classical.choice", "Quot.sound"]`, `status = "PASS"`. `replay_lean.py` executes `leanchecker -v Conjectures` over hardlinked `.olean`, `.olean.server`, `.olean.private` artifacts in an isolated temporary directory, and `verify_lean_target.py` builds with `lake env lean -j1 -DwarningAsError=true`.

2. **Exact Source Definitions & Headline Statements (Zero Hidden Hypotheses):**
   - In [`PomeranceSarkozyOffsets.lean`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/portal_solved_conjectures_pr902/raw/pr902/lean/Conjectures/PomeranceSarkozyOffsets.lean#L12-L16):
     ```lean
     def distinctPrimeCount (m : ℕ) : ℕ := m.primeFactors.card
     def sourceG (n : ℕ) : ℕ := ((Icc 1 n).filter fun m => n < m + distinctPrimeCount m).card
     ```
     This matches Erdős–Pomerance–Sárközy (1987, §3, pp. 5–6) literally: $g(n) = \#\{1 \le m \le n : m + \omega(m) > n\}$.
   - In [`PomeranceSarkozySourceSample.lean`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/portal_solved_conjectures_pr902/raw/pr902/lean/Conjectures/PomeranceSarkozySourceSample.lean#L29-L49), `sourceFullSample X` is the uniform `ProbabilityMeasure ℕ` on `Finset.Icc 1 (max X 1)` (equals `[1, X]` for all $X \ge 1$) and `sourceWindowSample X` is uniform on `Finset.Icc ⌈Real.sqrt (X : ℝ)⌉₊ X`.
   - In [`PomeranceSarkozySourceFluctuations.lean`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/portal_solved_conjectures_pr902/raw/pr902/lean/Conjectures/PomeranceSarkozySourceFluctuations.lean#L16-L51):
     ```lean
     theorem source_arithmetic_quarter_gaussian :
         Tendsto (fun X : ℕ ↦ (sourceFullSample X).map (fun n : ℕ ↦
           ((sourceG n : ℝ) - Real.log (Real.log n)) / (Real.log (Real.log n)) ^ (1 / 4 : ℝ)))
           atTop (𝓝 (⟨gaussianReal 0 (Real.toNNReal (1 / Real.sqrt Real.pi)), inferInstance⟩ :
             ProbabilityMeasure ℝ))

     theorem source_sqrt_converges_in_probability (ε : ℝ) (hε : 0 < ε) :
         Tendsto (fun X : ℕ ↦ (((Finset.Icc 1 X).filter fun n ↦
           ε < |((sourceG n : ℝ) - Real.log (Real.log n)) / Real.sqrt (Real.log (Real.log n))|).card : ℝ) /
           X) atTop (𝓝 0)
     ```
     **Audit Check on Hypotheses & Totalization:** `source_arithmetic_quarter_gaussian` has **zero** assumptions; `source_sqrt_converges_in_probability` assumes only `(ε : ℝ) (hε : 0 < ε)`. In Lean's totalized real functions, `Real.log (Real.log n) ≤ 0` for $n \le 15$ (`⌈e^e⌉ = 16`, with $L(n)=0$ for $n=1,2$ making $x/0=0$), which contributes $O(1/X) \to 0$ total-variation mass inside `RestoreSample` (`sourceWindow_ceil_sqrt_fraction`) and never touches any asymptotic limit.

### 1.2 Coverage Boundaries (`Partial` Rating in `docs/lean-status.md`)

[`docs/lean-status.md`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/portal_solved_conjectures_pr902/raw/pr902/docs/lean-status.md#L267) honestly marks Pomerance–Sárközy **`Partial`**, and [`FORMALIZATION.md`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/portal_solved_conjectures_pr902/FORMALIZATION.md) enumerates exact unformalized boundaries:

| Component | Status in `#902` (`ee5321fb`) | Exact Status / Provenance |
|---|---|---|
| Quarter-root Gaussian $\mathcal{N}(0, 1/\sqrt{\pi})$ (`source_arithmetic_quarter_gaussian`) | **Formalized (unconditional)** | `PomeranceSarkozySourceFluctuations.lean` |
| $\sqrt{\log\log n}$ convergence in probability (`source_sqrt_converges_in_probability`) | **Formalized (unconditional)** | Refutes Erdős's $\sqrt{L}$ nondegenerate fluctuation conjecture; confirms smaller scale |
| Explicit density-one set `sourceFluctuationSet` (`\|g(n)-L(n)\| <= L(n)^(3/8)` & `=o(sqrt(L(n)))`) | **Unmerged (`#901`)** | Open **PR #901** on `research` (`review/ps-density-one-897 @ 352cbb27944c`), via `PomeranceSarkozyDensityOneSet.lean` + `PomeranceSarkozyMovingTail.lean` (`source_moving_cutoff_zero_density`) |
| Second-moment asymptotic $\mathbb{E}[(g(n) - \log\log n)^2] \sim \sqrt{\log\log X}/\sqrt{\pi}$ (`PROOF.md §5`) | **Written proof only** | Requires proving $\|g - g_0\|_2 = O(\log L) = o(L^{1/4})$ via $L^2$ tail/Kubilius bounds (`PROOF.md` §5) |
| Correlation-scale $C([-T,T])$ process `K(t-s)=E[(N-\|t-s\|)_+]` & Brownian limit (`PROCESS.md`) | **Criteria/covariance only** | Lean formalizes abstract Prokhorov/fourth-moment tightness and Gaussian process covariance helpers, not full arithmetic transfer for $F_X(t) = (g(n+j)-L)/L^{1/4}$ |
| Speed-$\sqrt{L}$ rare-deviation LDP `I(x)` (`DEVIATIONS.md`) | **Bernoulli core only** | Lean formalizes Bernoulli cumulant $\Lambda(t)$, Legendre rate $I(x) \sim \sqrt{\pi}x^2/2$, and exponential tilting helpers, not arithmetic exponential-accuracy coupling |
| Exact collisions $F(X) = \#\{m,n \le X : m+\omega(m)=n+\omega(n)\}$, extrema, $g(n)=1$ i.o. | **Out of scope / Open** | Explicitly excluded in `AUDIT.md` & `PROOF.md` |

### 1.3 Complete 6-Stage Analytic Number Theory Mechanism

The central mathematical innovation explaining why Pomerance–Sárközy beats fixed-window Erdős–Kac / Mangerel shifts lies in **jointly scaling the offset window $H(X) = \lfloor 10 L\rfloor$, prime band $(y, z]$, and Kubilius inclusion–exclusion rank $R(X) = \lfloor L^3\rfloor$** (`L = psL X = Real.log (Real.log X)`):

1. **Window Localization (`PomeranceSarkozyRestoreSample`, `PomeranceSarkozySourceNormalization`):**
   - Pass from `[1, X]` to `W(X) = Finset.Icc ⌈Real.sqrt X⌉₊ X` with TV discrepancy `≤ ⌈√X⌉/X → 0` (`sourceFullSample_window_event_error`).
   - On `W(X)`, `window_loglog_bounds` establishes `psL X - Real.log 2 ≤ Real.log (Real.log n) ≤ psL X`, and `quarterNormalization_dist_le` bounds $|(a-x)/x^{1/4} - (a-y)/y^{1/4}| \le R \cdot c/(x-c) + c/(x-c)^{1/4}$ (`c = log 2`), lifting weak convergence at `psL X` to pointwise `Real.log (Real.log n)` via Prokhorov compactness (`sourceWindow_normalization_weak_limit`).

2. **Two Elementary Shifted Factorial Tail Bounds (`PomeranceSarkozyFiniteSieve`, `PomeranceSarkozyDiscardedOffsets`, `GrowingDiscardedOffsets`, `OmittedPrimeMass`/`Event`):**
   - Instead of second-moment prime independence, `shifted_prime_tail_reciprocal` proves purely combinatorially that for any finite prime set `P` and offset `h`, the count of $n \in [L, L+N)$ with $n - h \ge 1$ and $\omega_P(n-h) \ge a$ satisfies:
     $$\frac{\#\{n : \omega_P(n-h) \ge a\}}{N} \le \frac{\mu_P^a}{a!} + \frac{1}{N} \dots \quad (\text{and divisor-sum bound }\le 2 \mu_P^a / a!).$$
   - Choosing cutoffs in [`PomeranceSarkozyGrowingCutoffs.lean`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/portal_solved_conjectures_pr902/raw/pr902/lean/Conjectures/PomeranceSarkozyGrowingCutoffs.lean#L14-L25):
     `psH X = ⌊10 * psL X⌋₊`, `psY X = ⌊psL X ^ 6⌋₊`, `psZ X = X ^ (1 / psL X ^ 6)`, `psR X = ⌊psL X ^ 3⌋₊`, `psPrimes X = (Ioc (psY X) ⌊psZ X⌋₊).filter Nat.Prime`, `psRate X = ∑ p ∈ psPrimes X, p⁻¹`:
     - **Offset $h = 0$:** always contributes `1` whenever `n > 1` (`sourceG_truncation_bounds`).
     - **Far offsets $h > H$:** Mertens' bound (`primeReciprocalSum_logLog_bounded`) gives $\mu_{\le X} \le 2L$, so $\sum_{h > 10L} (2L)^h / h!$ decays geometrically (`growing_discarded_offset_probability`).
     - **Omitted primes $p \notin (y, z]$:** `psOmittedPrimeMass_bound` shows $\mu_{\mathrm{omit}} \le C \log L$ (since $\sum_{p \le L^6} p^{-1} \approx 6\log L$ and $\sum_{z < p \le X} p^{-1} \approx \log(L^6) = 6\log L$), killing offsets with omitted prime count $> B = \lceil (\log L)^2\rceil$ (`omitted_prime_event_tendsto`).

3. **Growing-Window Truncated Kubilius CRT (`PrimeCRT`, `ResidueWindow`, `ArithmeticTV`, `GrowingCRT`, `GrowingEvent`):**
   - On the incidence rectangle $I = [1, H] \times \mathcal{P}_{y,z}$ (`|I| = M ≤ H · z`), any subset $S \subseteq I$ containing two offsets $h_1 \neq h_2$ sharing the same prime $p$ (`compatible` fails) requires $p \mid (h_1 - h_2)$, impossible because $p > y = \lfloor L^6\rfloor > H = \lfloor 10 L\rfloor$ (`incidenceWindow_incompatible`)!
   - Every compatible $S$ determines a unique congruence class $n \equiv r_S \pmod{\prod_{(h,p)\in S} p}$ (`incidenceWindow_eq_residueWindow`), with discrepancy $\le 1/N$ (`residueWindow_count_error`).
   - Rank-$R$ truncated Bonferroni inclusion–exclusion (`arithmetic_model_window_l1`) bounds total variation between arithmetic vectors $(1_{p \mid n-h})_{(h,p)\in I}$ and independent Bernoulli indicators $\mathrm{Bern}(1/p)$ by terms dominated in `growing_crt_card_error_tendsto` (`((4 * M + 4) : ℝ) ^ (psR X + 1) / psLength X → 0`). Crucially:
     $$(R + 1)\log(4Hz + 4) \approx L^3 \cdot \frac{\log X}{L^6} = L^{-3}\log X \ll \frac{1}{2}\log X \approx \log(\mathrm{psLength}\,X),$$
     explaining **why** $y = L^6$, $z = X^{1/L^6}$, $R = L^3$ yields $o(\sqrt{X})$ total-variation error even though dimension $H \sim 10 L$ grows without bound.

4. **Independent Bernoulli $\to$ Poisson(`psRate X`) & Near-Threshold Band (`ModelBandProbability`, `ArithmeticTruncation`):**
   - Comparing categorical indicators to independent $\mathrm{Po}(\mathrm{psRate}\,X)$ vectors costs $\le \sum_{h=1}^H \sum_{p\in \mathcal{P}} p^{-2} + \dots \ll H^2 / y \approx 100 L^2 / L^6 = O(L^{-4}) \to 0$.
   - The near-threshold band $h - B \le Z_h \le h + B$ (`nearThresholdBandCount`) sums over $h \in [1, H]$: $\sum_{h=1}^H \Pr(|Z_h - h| \le B) \le 2B + 1 = O((\log L)^2) = o(L^{1/4})$ (`poisson_band_count_probability_le`, `sourceTruncation_error_tendsto`). Thus $(g(n) - (1 + \sum_{h=1}^H \mathbf{1}_{Z_h > h})) / L^{1/4} \xrightarrow{\mathbb{P}} 0$.

5. **Exact $1/\sqrt{\pi}$ Variance via Tail-Cross Identity (`PomeranceSarkozyTailCross`, `PoissonDifferenceChar`/`Moment`, `GaussianAbsolute`, `ModelThresholdVariance`):**
   - Writing $p_h = \Pr(Z > h)$ ($Z \sim \mathrm{Po}(b)$ with $b = \mathrm{psRate}\,X \sim L$), the Bernoulli variance is $\sum_{h \ge 1} p_h(1 - p_h)$.
   - `tail_cross_tsum` proves combinatorially for i.i.d. $Z_1, Z_2$:
     $$\sum_{h \ge 1} \mathbf{1}_{Z_1 \le h < Z_2} = (Z_2 - Z_1)_+, \qquad \sum_{h \ge 1} p_h(1 - p_h) = \frac{1}{2}\mathbb{E}[|Z_1 - Z_2|].$$
   - `normalizedPoissonDifference_tendsto` proves $(Z_1 - Z_2)/\sqrt{b} \Rightarrow \mathcal{N}(0, 2)$ via characteristic functions `charFun_poissonDifferenceLaw` ($\exp(2b(\cos t - 1))$), while `normalizedPoissonDifference_secondMoment` fixes $\mathbb{E}[((Z_1 - Z_2)/\sqrt{b})^2] = 2$ (uniform integrability!). Hence `normalizedPoissonDifference_abs_moment_tendsto` converges to `centered_gaussian_two_absolute_moment`:
     $$\int |x|\,d\mathcal{N}(0, 2) = \frac{2}{\sqrt{\pi}} \implies \frac{\mathrm{Var}(G_X)}{\sqrt{b}} \longrightarrow \frac{1}{2}\cdot\frac{2}{\sqrt{\pi}} = \mathbf{\frac{1}{\sqrt{\pi}}}.$$
   - `BoundedCharacteristic` + `GrowingModelGaussian` complete the Lindeberg CLT to $\mathcal{N}(0, 1/\sqrt{\pi})$.

6. **Density-One Witness (`#901`, `PomeranceSarkozyDensityOneSet` + `PomeranceSarkozyMovingTail`):**
   - `sourceFluctuationSet := {n | |(sourceG n : ℝ) - psL n| ≤ psL n ^ (3/8 : ℝ)}`. Because $1/4 < 3/8 < 1/2$, choosing moving threshold $L(n)^{3/8} / \sqrt{L(n)} = L(n)^{-1/8} \to 0$ makes $n \notin S$ zero-density by `source_sqrt_converges_in_probability` at $\varepsilon \to 0$ (`source_moving_cutoff_zero_density`), yielding $|g(n) - \log\log n| = o_S(\sqrt{\log\log n})$.

---

## 2. `SOP-9`, `SOP-10` & `SOP-18a/b` Portfolio Sweep (`1337isnot1337` / Cinna Davis)

Live GitHub REST enumeration confirms **`44` public repositories** under [`1337isnot1337`](https://github.com/1337isnot1337) (`homepage = https://itsdavis.com/`, `35` shelf entries in `1337isnot1337.github.io/scripts/public_projects.json`) and **`0` Hugging Face repos** authored by `1337isnot1337`/`cinnadavis`/`itsdavis` (HF disambiguation: `6.2-astra` hits unrelated `oroboros-labs/gpt-astra-6.2` and `crosbylegal/gpt-6.2-astra`; `alpoge` hits third-party `lvwerra/alpoge-proof-explorer`).

### 2.1 `solved-conjectures` Non-`main` Branches (`13` total) & Recent PRs (`#889..#924`)

- **Three `ps*` branches already ancestors of `research @ 5a383d4c5efc`:** `review/ps480-discarded-offsets` (`+0/-170`), `review/ps-arithmetic-truncation-897` (`+0/-166`), `review/ps-growing-event-897` (`+0/-169`).
- **Two `ps*` branches diverged from `research`:**
  - `review/ps-density-one-897 @ 352cbb27944c` (`+3/-124`, open **PR #901**, `+234/-0`, 5 files — supplies `PomeranceSarkozyDensityOneSet.lean` + `MovingTail.lean`).
  - `review/ps-model-threshold-897 @ 8d9f9c22d23a` (`+2/-159` — carries unmerged `PomeranceSarkozyWindowTruncatedGaussian.lean` `window_truncated_quarter_gaussian`).
- **`audit @ ea2862253a92` (`+9/-40` vs `main`):** Hosts `AUDIT.md` & provenance corrections aligned with merged **PR #891** (`d5dfad5148d8`, correcting seven prior-resolution credits, incl. `PrincipiaMathOrg/math-solutions@34b8b155` for Athanasiadis–Chapoton, Kovalev Conj. 1.2, Rowland–Sistos Barrón Conj. 5.3, and `the-omega-institute/trureturing/pull/33676` for González D'León–Wachs Q7.1).
- **Five Other `review/*` Conjecture Branches on `solved-conjectures`:**
  - `review/ma-tang-lean-core-1859 @ ab99854e099a` (`+21/-628` vs `research`; note Ma–Tang core is listed `Complete` on `main` in `docs/lean-status.md:262`).
  - `review/hegyvari-floor-doubling-transport @ fcaf206ebb05`: 8 core Lean binary-mark transport / integer-carry lemmas for two-ray floor-doubling completeness.
  - `review/feray-conjugate-power-word-fibers @ 042170e34ad7`: core Lean explicit bijection on fibers of $\sigma\tau\sigma^2\tau^2 = X^2 Y^{-1} X Y$.
  - `review/ferreira-simon-stochastic-order @ 6a5a28647a1c`: deterministic reciprocal-power norm comparison conditional on summability.
  - `review/malek-slice-20261124-2028 @ 6926283e4756`: scalar cubic/radical slice certificates for subpermanents $\sigma_k(A) \ge \sigma_k((nJ_n-A)/(n-1))$.
- **Notable Recent PRs Outside `#902`:**
  - **PR #890 (open, `main`, `5be7521de201`, `+270/-0`, 11 files) & PR #889 (open, `research`, `0cb9aacecdea`, `+182/-71`, 4 files):** Corrects Bachoc–Moustrou–Vallentin–Zimmermann (`arXiv:2502.08819v2` §5 Table 3) Leech lattice Gaussian cold-spot limiting deep-hole type from $A_{24}$ to **$E_8^3$** (`24.32239537548`, integer-bisection interval `[24.322395375, 24.322395378)`), ahead of runner-up $D_{24}$ (`[24.428925067, 24.428925068)`) and $D_{16}E_8$ (`[24.559839820, 24.559839822)`). Pure Python interval `verify.py` passes (`python3` & `python3 -O`); **no Lean formalization**.
  - **PR #908 (open):** Claesson–Dukes–Steingrímsson Conj. 2.4; **PR #915 (open):** Cioba–Savvas shutout number Lean; **#911/#912/#914/#917/#919/#921/#924 (merged 2026-11-26):** general position & pinned-distance graph conjectures.

### 2.2 Sibling Mathematical & Verification Repositories (`1337isnot1337`)

| Repository | Branches / Key Commits | Core Mathematical / Verification Artifacts |
|---|---|---|
| [`integer-factoring`](https://github.com/1337isnot1337/integer-factoring) | `main @ 1b331929bb77` + `7` `research/deepseek-*` branches (`8` total) | Certified deterministic TM factoring `sqrtLogLog_factoring` (`alpha = 1/2`, $\exp(O(n/\sqrt{\log n}))$, `HalfTheorem.lean`, rebuilt at `e91442d3` with Lean+`nanoda` by `bigospeedrun/verifier`) fusing Anthropic App. B clique evaluator & Rudich–Rousseau multiplication network; `FactoringK6/Certified.lean` ($\alpha=1/30$); `research/INDEX.md` (`1,811` lines) & `REVIEW_LEDGER.md` (`2,899` lines) cataloging bounded-spin traces, Pfaffian quartic truncations, `q8` floors (`5/7 > 1/sqrt(2)`, `3/4`), trace-dual Teichmüller counts, 2-adic `g^(2^L)` projections, and `polynomial-digit-fibres` (`3,651` tiny factorizations) |
| [`riemann-hypothesis-minimal`](https://github.com/1337isnot1337/riemann-hypothesis-minimal) | `main @ a035fea0c2` | Compacts `lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207` into single-line `OneLineRH.lean` (`7,663,685` B, `1` line) |
| [`riemann-hypothesis-solved`](https://github.com/1337isnot1337/riemann-hypothesis-solved) | `main @ 6193bb5ef6` | Mirrors Alpöge's Lean 4.33.1 release (`archive SHA-256 9631b4f0...`) + [`alpo.ge/remark.pdf`](https://alpo.ge/remark.pdf) ($\sqrt{X}$-length chained theta lifts; footnote 3 Weil–Deligne path-quadric idea); `Main.lean` + `Statements.lean` (5 endpoints incl. `RiemannHypothesis`, `DirichletLZerosOnLine`) |
| [`alpoge-rh-replay`](https://github.com/1337isnot1337/alpoge-rh-replay) | `100+` branches (`main`, `port/*`, `fix/*`, `obs/*`) | Crowd replay (`500`-task Google campaign: `29,797` distinct project modules built, full `Main` fresh-kernel audit pending); `audit/README.md` checks Mathlib-only `ExpectedStatements.lean` vs `Main`; `comparator_README.md` fixes `#8271` elaborator/initializer spoofing via `leanprover/comparator` + `landrun` + `lean4export` + `nanoda` |
| [`quasi-riemann`](https://github.com/1337isnot1337/quasi-riemann) | `11` branches (`10` `research/*-20261031`) | Zero-free half-planes for Dirichlet $L$-functions (`airy-jacobi`, `cubic-direct-target`, `ratio-jacobi-pell`, `transport-087`) |
| [`verifier`](https://github.com/1337isnot1337/verifier) | `7` branches | Fork of `bigospeedrun/verifier`: isolated Comparator + `nanoda` judging (`catalan-exponent`, `matroid-scalar`, `block-sensitivity`) |
| `integer-mult-bounds` (`100+`), `matrix-mult-bounds` (`4`), `sextics` (`3`, `hodge.computer`), `3-SAT` (`7`), `conway-99` (`4`), `erdos-99` (`4`), `van-der-waerden-refinement` (`2`), `catalan-constant` (`1`) | Active research forks/repos | Conditional $\kappa > 2^{-15}$, matrix exponents, sextic fourfolds, Conway 99-graph, Erdős 99 |

---

## 3. Exact-Operator Bridges (`Law 5`: Zero Language Smuggling, Explicit Obstructions)

### 3.1 Bridge A: `Foundation-0/math0` (`Track S22a/b/c`, `Track S25`, `AUDIT-098`)

1. **`AUDIT-098` (`stream-alpoge-deligne-audit098r`) $\leftrightarrow$ `riemann-hypothesis-solved` + `alpoge-rh-replay`:**
   - [`AUDIT_098_ALPOGE_DELIGNE_REPORT.md`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/portal_solved_conjectures_pr902/raw/math0_audit098_report.md) audits `hexagonmath.org/2611.00789v1` (`deligne_sign_only_v5.tex`), which explicitly lifts Alpöge's `alpo.ge/remark.pdf` footnote 3 (`qN = M^k + R` path-quadric trace cancellation) into a weight-free proof of Deligne's Weil II bound.
   - **Exact Operator & Erratum Bridge:** `AUDIT-098` isolates three Lean-ready `N1` components (`HS-01/02` rational generating function, `HS-03` finite-field Parseval bound $K_i K_i^* = Q^d I$, `AD-03` $2\times 2$ indecomposable Kummer counterexample refuting the Hexagon diff's false claim about Lafforgue `Corollaire VII.8`, plus perverse-sheaf elimination `AD-02b`). Pairing `AUDIT-098`'s weight-free core with `alpoge-rh-replay`'s `ExpectedStatements.lean` + Comparator infrastructure closes an unformalized gap between `alpo.ge/remark.pdf` (chain of $\sqrt{X}$ lifts) and `2611.00789v1` (sign-only Frobenius).
2. **`Track S22a` $\Theta_{\Lambda_{24}} = E_4^3 - 720\Delta$ $\leftrightarrow$ `solved-conjectures#889/#890` (Leech Cold Spots):**
   - [`PERFECT_QUASI_MODULAR_REPORT.md`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s22a-perfect-quasi-modular-e2-e4-bridge/PERFECT_QUASI_MODULAR_REPORT.md) certifies pure-$\mathbb{Z}$ Leech shell counts `[1, 0, 196560, 16773120, 398034000]` via $\Theta_{\Lambda_{24}} = (7 E_4^3 + 5 E_6^2)/12$. Meanwhile `#889/#890` optimizes the inhomogeneous shifted Leech theta function $\sum_{x\in \Lambda_{24}} e^{-\pi \alpha \|x - z\|^2}$ at large $\alpha$ near deep holes ($E_8^3$ vs $D_{24}$).
   - **Law-5 Obstruction:** Homogeneous $\Theta_{\Lambda_{24}}(q)$ counts shells around $0$ (weight-12 modular form); shifted cold spots probe deep-hole shifted coset theta shells $\Theta_{\Lambda_{24} - c}(q)$ governed by Weyl vectors / affine Dynkin marks rather than a single weight-12 cusp projection.
3. **`Track S22b/S25` $\omega(m) / \Phi_d(p) / \sigma_1(m)$ $\leftrightarrow$ `PomeranceSarkozy#902` & `integer-factoring`:**
   - Both `PomeranceSarkozyOffsets` (`distinctPrimeCount m = m.primeFactors.card`) and [`ODD_PERFECT_CYCLOTOMIC_REPORT.md`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s22b-odd-perfect-cyclotomic-spoofs/ODD_PERFECT_CYCLOTOMIC_REPORT.md) / [`ALIQUOT_TRANSFER_REPORT.md`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s25-catalan-dickson-aliquot-transfer/ALIQUOT_TRANSFER_REPORT.md) operate over prime-divisor supports and multiplicative prime powers (`S22b` $\omega(N)\ge 5$, solitary-10 $\omega(m)\ge 7$, `S25` $s(n) = \sigma_1(n) - n$ Markov drift `0.9686 < 1` vs `integer-factoring` rough-input polynomial fibers & parity-refined cyclotomic bounds).
   - **Law-5 Obstruction:** Multiplicative abundancy $I(m) = \sigma_1(m)/m = \prod_{p^a \parallel m} \frac{1-p^{-a-1}}{1-p^{-1}}$ is dominated by **small primes** ($p=2,3,5$) and 2-adic LTE valuations ($v_2(\sigma_1)$), whereas `sourceG(n)`'s Gaussian limit is governed by **intermediate primes** $(L^6, X^{1/L^6}]$ (`psPrimes X`) after deliberately truncating out $p \le L^6$ (`psOmittedPrimes`) so CRT correlations vanish!

### 3.2 Bridge B: `Foundation-0/aletheia` (`R1..R7`, `audit-check --lean-audit`) $\leftrightarrow$ `#902` Verifier & `alpoge-rh-replay`

Comparing [`TargetAudit.lean`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/portal_solved_conjectures_pr902/raw/pr902/results/pomerance-sarkozy-fluctuations/verification/source-fluctuations/TargetAudit.lean) + [`audit_lean_all_owned.py`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/portal_solved_conjectures_pr902/raw/pr902/scripts/audit_lean_all_owned.py) + [`replay_lean.py`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/portal_solved_conjectures_pr902/raw/pr902/scripts/replay_lean.py) against [`Foundation-0/aletheia`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/portal_solved_conjectures_pr902/raw/f0_aletheia/LAWS_AND_GATES.md) (`audit_check.py`, `lean_r13b.py`) and [`alpoge-rh-replay/comparator_README.md`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/portal_solved_conjectures_pr902/raw/alpoge-rh-replay/comparator_README.md) reveals **strict complementarity**:

| Security / Integrity Vector | `solved-conjectures#902` Stack | `Foundation-0/aletheia` Stack | Exact Residual Gap / Fusion |
|---|---|---|---|
| **All-owned + Private decl axioms** | **Strong:** `TargetAudit.lean` (`legacy private-import mode`) walks ALL `837` serialized `rawNames` (`321` private decls) + `collectAxioms` | Not yet walking `.olean.private` serialized symbol sets when importing `Mathlib` projects (`lean_r13b` targets source AST + manifest) | Port `#902`'s `rawNames`/`privateToUserName?` completeness check as a post-build verifier module |
| **Adversarial Elaborator / `initialize` Spoofing (`#8271` / `poc/cheat`)** | **Vulnerable in principle:** `TargetAudit.lean` uses `run_cmd` INSIDE a Lean process importing `Conjectures.*`; `leanchecker -v` has NO axiom allowlist | `validate_comparator_config` enforces `enable_nanoda: true`, `Challenge` $\not\leftarrow$ `Solution`, strict JSON (`allow_float=False`), `R6` pinned rules, `R7` measured bytes | Run `TargetAudit`'s axiom walk under `withImportModules` with `loadExts := false` (as in `alpoge-rh-replay` `IndependentAudit.lean`) + `leanprover/comparator` + `landrun` + `nanoda` |
| **Lean `4.36.0` `bv_decide` LRAT & Manifest/R13b Escapes** | Absent: `#902` uses regex/build flags (`-DwarningAsError=true`), no `W13-OBS-BVDECIDE` / `W10-OBS-32` lexer/numeric blanking or `lake-manifest.json` hash lock | **Strong (`R13b`):** detects `bv_decide`, `«bv_decide»`, `1bv_decide` (`W10-OBS-32`), `_native.bv_decide.ax_*`, `Std` umbrella imports, & `lakefile`/`lake-manifest` pins | Zero conflict: `#902` passes `aletheia` R13b regex check (`0` hits); uniting R13b pre-build scan + `Comparator` + `rawNames` completeness closes every known Lean 4 bypass |
| **Gate Self-Audit (`R1..R7`)** | Partial: `receipt.json` measures hashes (`R7`-like), lacks `R5` mutation suite or `R3` canonicalization controls | **Full (`R1..R7`):** fail-closed default reject, omission monotonicity, 2-dir R3, 3-mode Python `-I/-O/-B` parity (`R4`), single-site mutation isolation (`R5`), `R6/R7` | Harden `verify_lean_target.py` against `R1..R5` mutation killers |

### 3.3 Bridge C: `Foundation-0/bayt-al-hikma` (`SOP-16`) — Classical Divisor-Sum & Amicable Arithmetic Gap

Inspecting [`BAYT_AL_HIKMA_POLYMATH_REPORT.md`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave22/portal_solved_conjectures_pr902/raw/f0_bayt/POLYMATH_REPORT.md) and [`Track S90` `REPORT.md`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s90-heritage-exact-operators-lean4/REPORT.md) confirms:
- **What IS formalized in `Foundation-0/bayt-al-hikma` & `Track S90`:** **Thābit ibn Qurra**'s amicable theorem (`n=2` $\to (220, 284)$, `n=4` $\to (17296, 18416)$, composite `n=3` $r=287=7\cdot 41$, plus pure-`Init` Lean 4.36.0 universal divisor-sum identity in `HeritageExactOperators.lean`), **Ibn al-Haytham**'s optical mirror quartic (*Kitāb al-Manāẓir*), and **Kamāl al-Dīn al-Fārisī**'s rainbow optics (*Tanqīḥ al-Manāẓir* in `README.md` & `S90`).
- **Exact `SOP-16` Gap Discovered (`0` hits for `Tadhkirat` / `17296` in `raw/f0_bayt/`):**
  1. **Kamāl al-Dīn al-Fārisī's *Tadhkirat al-aḥbāb fī bayān al-taḥābb* (c. 1300 CE):** Proved Thābit's rule and discovered $(17{,}296, 18{,}416)$ by establishing prime-power factorization existence/uniqueness foundations and general multiplicativity $\sigma_1(\prod p_i^{a_i}) = \prod \sigma_1(p_i^{a_i})$ — the exact same prime-factorization lattice (`m.primeFactors`) underlying `distinctPrimeCount m` (`PomeranceSarkozyOffsets`) and `Track S22b` cyclotomic $\sigma(q^a)$!
  2. **Ibn al-Haytham's Number-Theoretic Treatises:** *Maqāla fī al-aʿdād al-mutaḥābba* (amicable numbers) and *Qawl fī masʾala ʿadadiyya* (simultaneous congruences $N \equiv 1 \pmod m$ for $2 \le m \le p-1$ solved constructively via $(p-1)! + 1$, giving Wilson's theorem $\sim 750$ years before Lagrange) sit completely unformalized in `bayt-al-hikma`, and directly link **CRT residue-window solvability** (cf. `PomeranceSarkozyPrimeCRT.lean` / `ResidueWindow.lean`) with **al-Fārisī's divisor factorization**.

---

## 4. Four Steelmanned Falsifiable Experiment Candidates (`EXP-Q46a`–`EXP-Q46d`)

*(Note: `EXP-Q45a..d` are already queued in [`EXPERIMENTATION_QUEUE.md`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md#L127-L130); next open slots are **`EXP-Q46a..d`**.)*

| ID | Bridge / Exact Operator & Hypothesis | Required Positive & Negative Controls | Quantitative Kill Gates |
|---|---|---|---|
| **`EXP-Q46a`** | **al-Fārisī–Pomerance–Sárközy Divisor-CRT Bridge (`SOP-16` + `Track S22a/b/S90` $\times$ `#902/#901`):** (1) Formalize al-Fārisī's *Tadhkirat al-aḥbāb* multiplicativity $\sigma_1(\prod p_i^{a_i}) = \prod \sigma_1(p_i^{a_i})$ + $(17{,}296, 18{,}416)$ & Ibn al-Haytham's $(p-1)!+1$ CRT congruences in pure-$\mathbb{Z}/\mathbb{Q}$ and Lean `4.36.0` (with zero `Classical.choice` where decidable); (2) Test finite-$X$ convergence ($X \le 2\times 10^5$) of `#902` truncated `g_H(n)` variance against $1/\sqrt{\pi}$ vs shifted abundancy exceedance $g_I(n) := \#\{m\le n : m + c\cdot (\sigma_1(m)/m - 1) > n\}$ to expose Law-5 small-prime $p=2,3$ obstruction vs `psY = L^6` truncation. | **Pos:** $(220,284)$ & $(17296,18416)$ exact amicable closure; Wilson primes $p \in \{5,7,11,13\}$ satisfy $p \mid (p-1)!+1$; exact `sourceG` replay matches $\mathbb{E}[g(n)] \approx L$. **Neg:** composite $n=3$ Thābit ($r=287=7\cdot 41$ fails), composite Wilson $m=4,9,15$ fail $m \mid (m-1)!+1$, and un-truncated $p\le 5$ shifts show $O(1)$ correlation bias $\gg 1/\sqrt{\pi}$. | **Kill Gate:** Fail & reject if (a) Lean 4.36.0 al-Fārisī/Haytham theorems depend on any non-standard axiom or `sorry`, (b) small-prime $I(m)$ shift empirically produces $\mathcal{N}(0, 1/\sqrt{\pi})$ (disproving small-prime Law-5 obstruction), or (c) `aletheia gate-v2`/`R5` mutation test `< 100%`. |
| **`EXP-Q46b`** | **Hardened Lean 4 Verifier Fusion (`aletheia` `R1..R7` + `R13b` $\times$ `#902` `TargetAudit` $\times$ `alpoge-rh-replay` Comparator):** Combine pre-build R12/R13b AST/manifest scan (`lean_r13b.py`), isolated `withImportModules (loadExts := false)` + serialized `ModuleData.constNames` private-declaration completeness check (`TargetAudit.lean` model), and `validate_comparator_config` (`enable_nanoda: true`, `Challenge` $\not\leftarrow$ `Solution`) into an R5-hardened verifier kernel benchmarked on `#902` subset + adversarial bypasses. | **Pos:** `#902` source subset + benign Lean 4.36.0 pure-`Init` witnesses (`HeritageExactOperators.lean`) pass with `0` false positives (`αbv_decide` allowed). **Neg:** `#8271`/`poc/cheat` `command_elab` axiom-hiding spoof, `1bv_decide` numeric-adjacent LRAT axiom (`W13-OBS-BVDECIDE`), unpinned `lake-manifest.json`, and weakened spec (`ε_0 > 0` mismatch vs `Challenge`) must all be **rejected**. | **Kill Gate:** Fail & reject if **any** adversarial bypass (`command_elab`, `initialize`, `1bv_decide`, or private-module axiom) exits `0`, or if `R4` 3-mode (`-I`, `-I -O`, `-I -OO`) parity or `R5` single-site refusal mutation kill rate `< 100%`. |
| **`EXP-Q46c`** | **`AUDIT-098` Weight-Free Étale Core & `integer-factoring` Cyclotomic-Parity Obstruction (`math0` $\times$ `rh-solved` $\times$ `integer-factoring`):** (1) Formalize in Lean 4.36.0 `HS-03` (`path_parseval_bound` $K_i K_i^* = Q^d I$), `SG-08` sign-only $qN = M^k + R$ telescoping, and `AD-03` $2\times 2$ indecomposable Kummer extension counterexample over $\mathbb{F}_5$; (2) Cross-test `integer-factoring` smooth/rough parity-refined cyclotomic bounds (`Pfaffian` $\mathbb{F}_2$ creation floor & `odd-quotient-relations`) in pure $\mathbb{Z}/\mathbb{Q}$ against `Track S22b` $\Phi_d(p)$ / `Track S22c` $\mathbb{F}_2[x]$ derivative obstructions. | **Pos:** Exact Parseval matrix identity $K_i K_i^* = q^d I$ verified over $\mathbb{Q}(\zeta_p)$ cyclotomic integers for $p \in \{3,5,7\}$ and Kummer $2\times 2$ Jordan-block non-splitting over $\mathbb{F}_5$. **Neg:** Dropping nondegeneracy in $b_i$ (`HS-03`) or choosing semisimple diagonal matrix instead of Kummer Jordan block fails invariance / triggers counterexample check. | **Kill Gate:** Fail & reject if pure-$\mathbb{Q}(\zeta_p)$ Parseval residual $\neq 0$, Lean 4.36.0 theorems require unproved étale axioms for `HS-03`/`AD-03`, or parity-refined cyclotomic `integer-factoring` floor fails to recover `5/7` (`q8` prefix floor) exact rational threshold. |
| **`EXP-Q46d`** | **Leech Deep-Hole Cold-Spot $\times$ `Track S22a` $\Theta_{\Lambda_{24}}$ Pure-$\mathbb{Q}$ Certifier (`solved-conjectures#889/#890` $\times$ `S22a` / `SiliQuant`):** Unify `S22a` homogeneous $\Theta_{\Lambda_{24}} = E_4^3 - 720\Delta$ (`[1,0,196560,16773120]`) with pure-$\mathbb{Q}$ / interval-certified shifted shell bounds separating all `23` Niemeier deep-hole types ($E_8^3 \approx 24.322395375 < D_{24} \approx 24.428925067 < D_{16}E_8$, refuting Bachoc et al.'s fixed-hole $A_{24}$ claim under $\alpha \to \infty$ moving minimizers), and audit whether `E_8^3` vs `A_{16}`/`D_{24}` deep-hole gaps alter optimal shifted lattice Voronoi quantizer bias in `SiliQuant` / `HoloSphere`. | **Pos:** Exact integer bisection proves disjoint rational brackets for top-5 deep holes (`E_8^3`, `D_24`, `D_16 E_8`, ...) + matches shifted theta shell truncation up to squared norm `<= 16`. **Neg:** Evaluating *without* the $O(1/\alpha)$ moving minimizer (`y = alpha(z-c)`) reproduces Bachoc et al.'s fixed-point ordering (`A_24` minimal), confirming the exact moving-point separation mechanism. | **Kill Gate:** Fail & reject if **any** pair among the 23 deep-hole types overlaps under rational interval bisection at precision $10^{-12}$, or if shifted-point `E_8^3` Hessian fails strict positive definiteness ($R_5$ / sign-flip negative controls must reject synthetic wrong runner-up `A_24`). |
