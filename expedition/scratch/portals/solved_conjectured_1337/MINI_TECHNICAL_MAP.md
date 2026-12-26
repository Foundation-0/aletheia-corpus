# LPI-192 Mini Technical Map — `1337isnot1337/solved-conjectures`

Scope: `origin/research` branch diff vs `origin/main`, top rank-1 solved results, and Dec 19–20 partial Lean PRs. No `lake build`, no Mathlib download. Verifier `verify_reduction.py` run safely (`python3 -I -B`) — **passes**.

---

## 1. `origin/research` — BSS Permanent Lower Bound (`research/bss-permanent-graph/`)

### Exact mechanism (PROOF.md, 10 sections)

Chain of inequalities, each step explicitly accounted:

```
decision-tree cost T
  │  Lemma 2 (division-safe, one graph-generic accepting path,
  │  numerator/denominator pairs (A,B)); extract ONE nonzero multiple E of g_m
  ▼
EC(g_m) ≤ 4T+3                    (exclusion complexity)
  │  Bürgisser factor theorem, graph case Remark 1.4(1):  L̲(y−φ(x)) ≤ C_B·M(d²)·EC,  d = m
  ▼
L̲(f_m) ≤ C_B·M(m²)(4T+3)+1       (approximative / border SLP complexity)
  │  Lemma 3 gate conversion (Kenshinnō, issue #994):  S̄(h) ≤ 3·L̲(h)+2
  ▼
S̄(f_m) ≤ K·m²·log₂(m+1)·(T+1)    (5.4)  ← loss is ONLY polynomial in m
  │  compare with imported result (A)
  ▼
T ≥ 2^{b·(log₂ m)^{4/3}},  b = a/3
```

- **Imported result A** (the actual source of `4/3`): Anthropic pinned paper `11b6c7e3`, Theorem 1.4 / `Paper.thm_approx`: `S̄(per_m) > 2^{a·(log₂ m)^{4/3}}` with witness **`a = 1/1600²`**. Appendix labels Definition N.1 / Theorem N.5.
- **Imported result B**: Bürgisser, *Complexity of Factors*, corrected arXiv:1812.06828v1, Thm 1.3 + Remark 1.4(1) + Cor 1.5. Over ℂ, `M(q) ≤ C_M·q·log₂(q+1)` via radix-2 DFT (proved in-repo, (2.1)).
- **Lemma 2** is the repo's own division-safe decision→exclusion step (avoids Bürgisser's coefficient-one Lemma 1.1 convention). Key trick: follow one graph-generic path, shrink a nonempty Zariski-open `U ⊆ G_m`; if every branch numerator vanished identically, a point off the graph would be accepted — contradiction. So some branch numerator `E = AD−CB` is a nonzero ambient polynomial with `g_m ∣ E`, computed in `≤ 4T+3` division-free ops. Multiplicity of the multiple is never bounded or expanded.
- **Section 7** (independent route): general factor theorem with schoolbook `M(q) ≤ C(q+1)²` and `γ=3` gives loss `K'·m¹⁰(T+1)` — still preserves `4/3`. No fast multiplication or best ω needed.
- **Section 8**: uniform BSS machine with arbitrary fixed complex constants unrolls to a tree of height `≤ k_M·(t_M(m²+1)+1)` ⇒ `G ∉ P_ℂ`.
- **Section 9**: nonscalar-cost convention conversion, loss `K'''·m⁴·log m·(q+1)²`, still `4/3`.

### Where the `4/3` wall lives — and why this repo does NOT own it

**The `4/3` exponent is 100% imported.** It comes from the Anthropic paper's border lower bound (`thm_approx`), full stop. This repo contributes only the *transfer*: a decision tree of cost `T` yields a border circuit of size `≤ K·m²·log m·(T+1)`, i.e. polynomial loss in `m`, so the imported `2^{a(log m)^{4/3}}` border bound converts to a `2^{b(log m)^{4/3}}` decision-tree bound with `b = a/3`. The repo never re-derives, analyzes, or attempts to improve the `4/3` — the Milnor–Thom / degree / rank argument that produces `4/3` (and the reason it stops there) is entirely inside the Anthropic paper and is **not present in this repository**. Breaking the `4/3` wall means attacking `Paper.thm_approx` upstream, not anything here.

### Bottlenecks / gaps
- **No Lean formalization** of the deduction; no independent formal verification of either imported theorem. Both are taken as valid under the repo's *standing research assumption* (AGENTS.md).
- `b = a/3 = 1/(3·1600²)` is existentially quantified; no practical explicit threshold `m₁`.
- Membership of the graph language in `NP_ℂ` / `P_ℂ ≠ NP_ℂ` is explicitly **not** claimed (issue #248 campaign).

---

## 2. `origin/research` — VP ≠ VNP Transfer (`research/vp-vnp-bounded-occurrence-3cnf/`)

### Exact reduction map

Weighted bounded-occurrence 3-CNF → directed Hamiltonian-cycle polynomial, valid in **every characteristic including 2**:

1. **Permutation variables** `b_{p,j}` (positions `p=2..n`, vertices `j=2..n`): exactly-one per row/column via pairwise negative clauses (at-most-one) + binary Tseitin OR-chains (at-least-one). Satisfying `b` assignments = permutations `(v₂,…,vₙ)` of `{2..n}`.
2. **Edge indicators** `e_{ij}` via Tseitin equivalence gates: `e_{1j}↔b_{2j}`, `e_{i1}↔b_{ni}`, `e_{ij}↔⋁_p (b_{pi}∧b_{p+1,j})`. AND-equivalence `z↔(x∧y)` = `(¬z∨x)(¬z∨y)(z∨¬x∨¬y)`.
3. **Occurrence-splitting** to ≤3 occurrences: replace `r` occurrences of `v` by fresh `v₁..v_r` plus directed implication cycle `(¬v₁∨v₂)∧…∧(¬v_r∨v₁)` forcing all copies equal. Each copy occurs once in an original clause + once as antecedent + once as consequent = **≤3 total**.
4. **Projection** `π_n`: assign `X_{ij}` to exactly one occurrence-copy of each `e_{ij}`; substitute `1` into every other weighted variable. Each directed Hamiltonian cycle has a unique written representation starting at vertex 1 ⇒ **coefficients exactly 1, even in char 2**.

Result: `W_{Φ_n}(π_n(X)) = HC_n(X)`, with `N_n = O(n³)` variables, `O(n³)` clauses, `log N_n = Θ(log n)`. VNP membership via explicit `Q_n(z,a)`; VNP-hardness via Valiant's all-field HC p-projection completeness.

### Verifier — RUN, PASSES
`PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_reduction.py`:
```
n=3  orig 16v/38c → split 78v/116c, max-occ 3, monomials 2/2 ✓
n=4  orig 51v/138c → split 300v/438c, max-occ 3, monomials 6/6 ✓
n=5..8 structural checks passed (772/1590/2850/4648 vars) ✓
```

### Exact dependency
- Quantitative border bound `size̲_K(W_{Φ_n}) ≥ exp(c_K(log n)^{4/3})` is **entirely imported** from Anthropic's pinned `vp-vnp` (same `4/3` source as §1). Not independently proved.
- VNP-completeness of `HC_n`: Valiant STOC 1979 + Fournier et al.
- **No Lean formalization, no third-party review, no novelty claim** (stated explicitly).

### Comparison with `track-s82-vpvnp-cross-field-propagation`
`track-s82` (REPORT.md) propagates six *mechanisms* `M1–M6` extracted from `anthropics/formal-math/vp-vnp` across pure-ℤ/ℚ/𝔽₂ pillars with 13 kernel-checked Lean 4.36 theorems — Meixner crossing-wires/CAT(0) curvature, flat-vs-contracting + Strassen rerouting, 𝔽₂ rank-1 shear → 1D CNOT compiler (184 verified circuits) + real-shear obstruction `κ₂=φ²`, Laurent cutoff `N=2^LΔ` / scale-shift `σ_r` + BF16 underflow boundary, weighted-Cheeger lift + heavy-tail collapse, dual-kernel trust gates. It documents **exact non-commutativity obstructions** when lifting operators across fields.

The repo's `vp-vnp-bounded-occurrence-3cnf` is a **different artifact**: an explicit checked *encoding* + quantitative lower-bound *transfer*, no Lean, no cross-field operator propagation. **Zero collision — strictly complementary.** s82 operates at the mechanism/operator level; the repo note operates at the reduction/encoding level.

---

## 3. Top Rank-1 Solved Results

### 3a. Steinke–Zakynthinou agnostic threshold learner — the `300` nats

- **Lean**: `lean/Conjectures/SteinkeZakynthinou.lean:81` — `(shiftedTreeLearner hn).cmi D ≤ 300`; line 116/132 — single constant `1024` covers both nats and bits; empirical excess `≤ 512/√n` (line 107). **0-`sorry`**, standard axioms only, kernel-replayed (retired workflow `lean-steinke-zakynthinou.yml`).
- **Where 300 comes from**: integrating the pool KL divergence `∫ poolKL T dpoolMeasure` over the iid pool `T`, for the *rational-branch-rule + label-first-rounding* learner (`ConditionalKernel.lean`, `JointKL.lean`). It is the Lean proof's accounting constant.
- **Is 300 loose? YES — drastically.** The *written* proof (`results/steinke-zakynthinou-thresholds/PROOF.md`) already achieves **< 21 nats** via a private-tag construction (`C_I < 9`, `256/η+8 < 2056`); `EFFICIENCY.md` gets **< 23 nats** polynomial-time finite-coin; `DETERMINISTIC.md` **< 7000 nats** deterministic. The companion-paper fixed-pairing bound is `19 712` nats; the local-reconstruction bound is `197 120d + 32k` nats. **The sharpened constants (21, 23) exist as written proofs but have NO Lean endpoint** — the 300-nat Lean theorem uses a different, looser learner. Sharpening 300 → ~21 in Lean is a concrete, bounded PR target (port the private-tag accounting into the existing `JointKL`/`Averaging` infrastructure).

### 3b. Ruzsa Fourier-uniform sets / 4-AP density (`results/ruzsa-uniform-progressions/`)

- **Lean verified 13 Dec 2026** (`lean/Conjectures/RuzsaUniform.lean`): `Ruzsa.coloring`, `Ruzsa.uniformProgressions`, `Ruzsa.ruzsa`.
- **Construction is NOT Behrend/Bohr/Gowers-U³.** It is a **coloring** approach: color `[1,N]` with `≤ exp(C_H·log N/log log N)` colors so any nonconstant `(H+1)`-progression has **at most one equal-color unordered pair** (Boolean-lattice coordinate assignment; squared norms turn two equal-color pairs into an ordered comparison). This proves the Deng–Tidor–Zhao symmetric coloring conjectures and gives a subpolynomial bound for **Erdős 160**. Density theorem: sets of size `⌈αN⌉` in `ℤ/Nℤ` with centered `U^{k-2}` norm → 0 and pattern density `≤ α^{c_A·log log(1/α)}` — settles **Ruzsa Problem 3.2**, rules out **Green Problem 13** lower bound. Method: four choices of cuts + polynomial-coefficient selection at each cyclic order.
- **Explicit 4-term bound** (`four-term.md`): `ρ₄(α) ≤ 2(16·13³)³·α⁶` for `α ≤ 1/(80·13³)`, via **three digits in base 13** + cubic field norm `P` represented in `[0,p)`, `m = 13³p`. Finite checker `verify.py` at `p=5` (500 cells).
- **Intersection with `bsd-further` Issue #2**: `bsd_further_1337/repo/OAI/NumberTheory/Transcendence/TensorRate/Triangle.lean` imports mathlib `Combinatorics.Additive.AP.Three.Behrend` (`ThreeAPFree`) for coordinate restriction on tensor triples; `RankCircuits/Window/Thin/Behrend.lean` builds Behrend maps. This is **3-AP-free Behrend sets for tensor width** — a different object from Ruzsa's Fourier-uniform 4-AP *density* construction. Direct overlap is minimal (shared additive-combinatorics toolkit only). The genuinely open target both could feed: the **precise growth rate of `h(N)`** for Erdős 160 (currently `log h(N) = O((log N)^{13/14} log log N)`), where finite-`N` Fourier/Hankel tools apply.

### 3c. Fast Johnson–Lindenstrauss (`results/fast-johnson-lindenstrauss/`)

- **Written proof only — NO Lean verification** (stated explicitly). Issue #1726.
- **Construction is NOT standard FJLT / sparse Hadamard.** It is **Walsh transforms on blocks of increasing size with permutations and signs between layers**:
  1. `power.md`: orthogonal circuit of order `N` in `O(N log N)` ops; w.h.p. every `s×s` submatrix has norm `≤ C(s/N)^{1/128}` (sparse-wire partition argument reduces support `s → s²/N` per scale).
  2. `embedding.md`: nine compositions of `VᵀDV` (fresh sign matrix `D`) boost the exponent `(3/2)⁹/128 = 19683/65536 > 1/4`; then three more sign matrices give a subgaussian estimate; fresh signs per block + stopping time.
- **Theorem**: `k ≤ C·min(d, ε⁻² log n)`, application time `O(d log(2k))`, probability `≥ 5/6`, all constants universal. Also RIP for **all** sparsities `s`: `k = O(min(d, δ⁻² s log(ed/s)))`. Answers Fandina–Høgsgaard–Larsen ICML 2023 p.9690 and Jain–Pillai–Sah–Sawhney–Smith §5.
- **Intersection with our toolkit**: the construction is *literally* built on **Walsh–Hadamard transforms on blocks** — direct intersection with finite-`N` FWHT. The `1/128 → 19683/65536` exponent-boosting iteration and the `C(s/N)^{1/128}` submatrix norm are concrete sharpenable constants. No Lean endpoint exists — a formalization PR is wide open.

---

## 4. Dec 19–20 Partial Lean PRs — `sorry`-Hotspot Map

Main-branch `lean/` has exactly **one** `sorry` (`ProofAudit.lean`, an audit marker); same on `origin/research`. The real gaps are **explicit hypotheses standing in for unformalized published theorems** — each `FORMALIZATION.md` names them precisely:

| # | Module | Gap (exact) | Our math0 advantage |
|---|--------|-------------|---------------------|
| 1 | `LeQiuOrderRatio.lean` | `KneserHypothesis` enters as **explicit hypothesis** for upper bound `g_le` and the asymptotic `g(ℤ/nℤ)=√(n/3)+O(n^{1/4})`; lower bound `le_g` unconditional; classification `n≥10` + finite check (<4096) not formalized | **Kneser/sumset tools** — direct hit |
| 2 | `APNInverseDistance.lean` | `WeilBound` + `KloostermanBound` (**Mathlib lacks Weil**) enter as explicit hypotheses; they feed `two_ell_le`, the `n≥11` case of `d≥ℓ+2`, and the asymptotic `d ≥ Q/3 − 9Q^{3/4}` | **Exact rational certificates + character-sum machinery** |
| 3 | `ShiuHarmonicDenominators.lean` | `EmsalemHyperplaneBound` is the **only** unformalized input (transcendence: `dim_ℚ(V∩ℒ^d) ≤ d(d−1)`); Kronecker's theorem *is* proved in-module; exact rational check `check_example.py` reproduces interval 54–87 | **Hankel/Stieltjes moments + exact rational certificates** for the denominator/lcm accounting |
| 4 | `NihoFourValues.lean` | Ranto–Rosendahl four-value spectrum restriction is an explicit hypothesis; **both infinite classification theorems** (`t=√q` maximal fourth value; exclusion of `r` a signed power of two) and the bounded C++ sieve (`m≤24`) are **not formalized** — only the parity test is | **𝔽₂ character sums / Witt-jet rank walls** |
| 5 | `EFXAdditiveGoods.lean` | Rank-two → normalized-line reduction and the two-ray transfer (normalized endpoint columns vs original matrix columns) **not formalized**; no published hypothesis — all own argument, 0-`sorry` | Exact integer/rational certificates for the determinant/exchange arguments |

---

## 5. Ranked Top 3 Frontier Research / Layer-Peeling Unlocks

1. **Break the `4/3` exponent at its true source.** The `4/3` in both the BSS-permanent bound and the VP≠VNP transfer is inherited verbatim from Anthropic's `Paper.thm_approx` (witness `a=1/1600²`). This repo only *transports* it with polynomial loss. The highest-value frontier move is to attack the border lower bound's degree/Milnor–Thom argument upstream (in `anthropics/formal-math/vp-vnp`) — e.g. via our Witt-jet/Cauchy-skew rank walls or Hankel/Stieltjes moment machinery — since any improvement there propagates *for free* through both `research/bss-permanent-graph/` (Sec 5–6) and `research/vp-vnp-bounded-occurrence-3cnf/` (border-transfer paragraph) with **zero Law-5 smuggling** (the transfer lemmas are already division-safe and characteristic-agnostic).

2. **Sharpen Steinke–Zakynthinou `300 → ~21` nats in Lean.** The written private-tag proof already achieves `<21` nats (`C_I<9`); the Lean theorem sits at `300` because it uses the looser rational-branch learner. Porting the private-tag KL accounting into the existing `JointKL.lean`/`Averaging.lean`/`ConditionalKernel.lean` infrastructure is a bounded, high-visibility constant-sharpening with a clear acceptance criterion (`cmi D ≤ 21`), zero new axioms, and it directly serves the COLT bounty interpretation.

3. **Formalize Fast JL's Walsh-block circuit + exponent boost in Lean (0 → 1).** `fast-johnson-lindenstrauss` is written-proof-only. Its core object — an orthogonal `O(N log N)` circuit from Walsh blocks with `s×s` submatrix norm `≤ C(s/N)^{1/128}`, boosted to `19683/65536 > 1/4` by nine `VᵀDV` compositions — is a natural fit for our finite-`N` FWHT toolkit and Pure-`Init` exact-certificate discipline. A Lean endpoint here is a genuinely unique contribution (no existing formalization anywhere in the repo) and intersects `math0#287` cancellation/quotient dichotomy directly.

---

## 6. Ranked Top 3 Concrete High-Value Upstream PR Targets

1. **`lean/Conjectures/LeQiuOrderRatio.lean` — discharge `KneserHypothesis`.**
   - *Missing*: Kneser's addition theorem enters as an explicit hypothesis for `g_le` and `g_asymptotic`; the `n≥10` two-point classification and the `<4096` finite check are unformalized.
   - *Effort*: medium. Formalize Kneser for `ZMod n` (stabilizer of `(t−1)A`, periodic sets `iA+H`) — the module already sets up the stabilizer machinery in `large_set_bound`; only the Kneser input itself is missing. Our Kneser/sumset tools map one-to-one.
   - *Collision*: none — issue #1426 tracks it, no open PR claims the Kneser discharge.

2. **`lean/Conjectures/ShiuHarmonicDenominators.lean` — replace `EmsalemHyperplaneBound` hypothesis or sharpen the finite certificate.**
   - *Missing*: `EmsalemHyperplaneBound` (transcendence hyperplane bound `d(d−1)`) is the sole unformalized input; the exact rational-arithmetic check (interval 54–87) is not replayed in Lean.
   - *Effort*: low–medium for the finite-certificate replay (exact `Rat.den`/`lcmUpTo` computation, pure-`Init` friendly); high for discharging Emsalem itself (transcendence — likely out of scope, but the *special case* with real normal vector in `logSpan` may admit a direct argument via `log_primes_indep`, already proved in-module).
   - *Collision*: none — issue tracked, independent internal review done, no open PR on the hypothesis.

3. **`results/fast-johnson-lindenstrauss/` → new `lean/Conjectures/FastJohnsonLindenstrauss.lean`.**
   - *Missing*: entire Lean endpoint (written proof only). Highest-value first milestone: the `power.md` Proposition 1 submatrix-norm bound `C(s/N)^{1/128}` for an explicit small `N` (finite, exactly checkable), then the `(3/2)`-exponent-boost lemma.
   - *Effort*: medium–high, but finite-`N` instances are exactly verifiable with our FWHT/exact-certificate tooling; Pure-`Init` style matches repo conventions.
   - *Collision*: none — issue #1726, no Lean file exists, no open PR.

---

*Prepared for LPI-192. All file paths relative to `scratch/portals/solved_conjectured_1337/repo` unless absolute. Verifier executed: `verify_reduction.py` passes (n=3,4 exact; n=5–8 structural).*
