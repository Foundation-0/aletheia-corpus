# LPI-192 Receipt — `solved-conjectures` Mini Audit

**Repo:** `scratch/portals/solved_conjectured_1337/repo` · **Branch:** `origin/research` vs `origin/main` · **No build, no Mathlib download.**

## `origin/research` findings
- **BSS permanent** (`research/bss-permanent-graph/PROOF.md`): decision tree `T` → Lemma 2 (division-safe, one graph-generic path) `EC(g_m) ≤ 4T+3` → Bürgisser graph factor theorem → `S̄(f_m) ≤ K·m²·log m·(T+1)` → compare imported bound → `T ≥ 2^{b(log m)^{4/3}}`, `b=a/3`. **The `4/3` is 100% imported** from Anthropic `Paper.thm_approx` (witness `a=1/1600²`); this repo only transports it with polynomial loss. No Lean; both imports under standing research assumption. Breaking `4/3` = attack the Anthropic paper upstream, not this repo.
- **VP≠VNP transfer** (`research/vp-vnp-bounded-occurrence-3cnf/`): explicit weighted ≤3-occurrence 3-CNF `W_{Φ_n}` (N=O(n³)) → directed HC polynomial `HC_n` via p-projection; Tseitin gates + implication-cycle occurrence splitting; coefficients exactly 1 even in char 2. **`verify_reduction.py` RUN — PASSES** (n=3: 2/2, n=4: 6/6 monomials; n=5–8 structural). Quantitative bound imported from same Anthropic `4/3` source. **Zero collision with `track-s82`** (s82 = mechanism-level M1–M6 cross-field propagation, 13 Lean theorems; this = encoding-level reduction, no Lean — complementary).

## Top solved results
- **Steinke–Zakynthinou `300` nats** (`SteinkeZakynthinou.lean:81`): loose Lean artifact (rational-branch learner, pool-KL integral). Written proof already at **<21 nats** (private-tag, `C_I<9`); efficiency `<23`; deterministic `<7000`. **300 is drastically sharpenable; the sharp constants lack Lean endpoints.** 0-sorry, kernel-replayed.
- **Ruzsa 4-AP** (`ruzsa-uniform-progressions/`, Lean-verified Dec 13): construction is **coloring-based** (Boolean lattice, `exp(C_H log N/log log N)` colors, ≤1 equal-color pair per progression) — NOT Behrend/Bohr/U³. Settles Ruzsa 3.2, Erdős 160 subpolynomial. 4-term explicit: `ρ₄(α) ≤ 2(16·13³)³α⁶` (base-13, 3 digits + cubic norm). bsd-further `TensorRate/Triangle.lean` uses mathlib Behrend `ThreeAPFree` for tensor width — different object, minimal overlap. Open target: precise growth of `h(N)`.
- **Fast JL** (`fast-johnson-lindenstrauss/`, **written proof only, no Lean**): Walsh blocks of increasing size + permutations/signs; `s×s` submatrix norm `≤ C(s/N)^{1/128}` boosted to `19683/65536 > 1/4` via nine `VᵀDV`; `k ≤ C min(d, ε⁻² log n)`, time `O(d log k)`. Direct intersection with finite-N FWHT toolkit.

## Dec 19–20 `sorry` hotspots (explicit hypotheses, not literal `sorry`)
1. `LeQiuOrderRatio.lean` — `KneserHypothesis` unformalized (upper bound + asymptotic); classification n≥10 not formalized.
2. `APNInverseDistance.lean` — `WeilBound`+`KloostermanBound` unformalized (Mathlib lacks Weil).
3. `ShiuHarmonicDenominators.lean` — `EmsalemHyperplaneBound` sole unformalized input; Kronecker proved in-module.
4. `NihoFourValues.lean` — both infinite classification theorems + C++ sieve not formalized (only parity test is).
5. `EFXAdditiveGoods.lean` — rank-two→line reduction + two-ray transfer not formalized.

## Top 3 Frontier Unlocks
1. **Break `4/3` at its source** (Anthropic `thm_approx`) — propagates free through both research notes via existing division-safe, char-agnostic transfer lemmas. Zero Law-5 smuggling.
2. **Sharpen Steinke–Zakynthinou `300 → ~21` nats in Lean** — port private-tag KL accounting into existing `JointKL`/`Averaging` infra; clear acceptance criterion.
3. **Formalize Fast JL Walsh-block circuit in Lean (0→1)** — finite-N FWHT fit; `1/128 → 19683/65536` boost is a sharpenable constant; no formalization exists anywhere.

## Top 3 PR Targets
1. `LeQiuOrderRatio.lean` — discharge `KneserHypothesis` (medium; stabilizer machinery already in `large_set_bound`; zero collision, issue #1426).
2. `ShiuHarmonicDenominators.lean` — replay exact rational certificate (54–87) in Lean / attack Emsalem special case via in-module `log_primes_indep` (low–med; zero collision).
3. New `lean/Conjectures/FastJohnsonLindenstrauss.lean` — finite-N submatrix-norm proposition first (med–high; zero collision, issue #1726, no existing file).

Full detail: `MINI_TECHNICAL_MAP.md`.
