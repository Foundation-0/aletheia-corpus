# LPI-332 · Law-5 Stage A→B — Alan Turing's Mathematical Works × Our ML Inference & Math Frontiers

**Date:** 2026-12-24 · **Discipline:** Aletheia Law-5 (strip the noun, state the exact operator, check prior art honestly `N0/N1/N2`, kill anything superseded or physically blocked) · **Compute budget for surviving tests:** `$0.00` local, cached `Qwen/Qwen2.5-1.5B` (`8faed761…`, model SHA-256 `a961db72…`).

**Grounding read (bounded slices):** `LPI332_TURING_CONVERGENCE_BRIEF.md`; `MASTER_INFERENCE_CEILING_BLUEPRINT_DEC24.md`; `LPI331_GRAPH_INFERENCE_BRIEF.md`; `SUMMARY_LPI329_PERM_BLOCK_PROBE.md` + `LPI329_PERM_BLOCK_REPORT.md`; `coordinator_crystal.md` (Slot 1 verbatim formulae); `PORTALS_2_3_5_TURING_BELTRAMI_DARBOUX_STAGE_B.md` + `weft/tangent.py`.

**Verified model facts (hard):** `Qwen2.5-1.5B` `hidden_size=1536`, `vocab_size=151936`, `tie_word_embeddings=true`, `model.embed_tokens.weight = [151936,1536] BF16`. Therefore the tied `lm_head` (`E_0`) HBM read is `151936 × 1536 × 2 = 466,747,392 B ≈ 466.7 MB`. The brief's "`151,936 × 2,560`, `778 MB`" is `Qwen3-4B` (`hidden_size=2560`): `151936 × 2560 × 2 = 777,912,320 B ≈ 777.9 MB`. Both are treated below.

---

## 0. Scorecard (the whole answer, up front)

| Portal | Turing's exact operator | Transfer to our stack | Verdict |
|---|---|---|---|
| **T1** 1948 *Rounding-off errors in matrix processes* | `N(A)=(1/n)‖A‖_F‖A⁻¹‖_F`, `M(A)=n·max‖aᵢⱼ‖·max‖(A⁻¹)ᵢⱼ‖`; triangular-elimination backward-error growth | `N(R)=(1/n)√(tr H · tr H⁻¹)` for the Cholesky factor `R` of the GPTQ Hessian → zero-cost Q2-error-amplification + `LPI-330` epistasis predictor | **N1 · SURVIVE** (equilibration/pivoting alone = N0) |
| **T2a** 1941 Banburismus sequential weight-of-evidence + SVD-ordered streaming | Sequential Cauchy-Schwarz upper bound `s_v⁽ᵏ⁾ + ‖h_tail‖·‖e_v,tail‖` → exact `argmax` branch-and-bound pruning of `E_0` | Cut the 466/778 MB `lm_head` HBM read with `KL=0.0000` | **N1 · SURVIVE as `$0` falsifier** (predict the `>75%` claim is FALSIFIED) |
| **T2b** Good-Turing `P₀=N₁/N` OOV tail mass | unseen-token risk for 16K drafter vs full-152K `E_0` | exact unigram coverage already available (known vocab) | **N0 · KILL** |
| **T2c** 1940 Bombe diagonal-board transitive closure | involution-symmetric constraint propagation | subsumed by CDCL / arc-consistency (Verge blame) | **N0 · KILL** |
| **T3** 1952 *Chemical basis of morphogenesis* | `M = I⊗J − L⊗D`; instability iff `δ(μ_k)=d_ud_vμ_k²−(d_vj₁₁+d_uj₂₂)μ_k+det J < 0` | differential-diffusion FFN-tile regularizer to break `LPI-329` expander isotropy | **N0 · KILL** (coupon-collector wall + all-or-none) |
| **T4** 1948 *Intelligent machinery* A/B-type nets | switchable-edge Boolean graph + P-type training | vs `LPI-325` passive ternary bulk + MCP, `03-lop3-net` LUTs | **N0 · KILL** |
| **T5** 1953 *Riemann zeta* Turing's method | sign-change zero counting + phase-average bounds | vs `[REDACTED_SECRET:private_org_ref]` root isolation / QNN arg-max stability | **N0 · KILL** |
| **T6** 1945 ACE "optimum coding" | periodic mercury-delay-line latency scheduling | vs Triton/CUDA software pipelining, split-K wave quantization | **N0 · KILL** |

**Bottom line: exactly two survivors, both `$0` on the cached 1.5B.** (1) **T1** — Turing's `N(R)` Frobenius condition number of the Cholesky factor as a *free* per-layer/epistasis certificate for the `Q2 {−3,−1,+1,+3}` Cholesky-GPTQ path. (2) **T2a** — the SVD-ordered sequential Cauchy-Schwarz `lm_head` prune, run as a *necessary-condition gate* (spectral concentration) before the full forward pass. Everything else is absorbed (`N0`) or physically blocked.

---

## 1. T1 — Turing (1948) Matrix Condition Number → Cholesky-GPTQ `Q2`

### Stage A (exact original operator)
Turing defined two non-spectral condition measures of `A` (`B=A⁻¹`):
`M(A)=n·maxᵢⱼ|aᵢⱼ|·maxᵢⱼ|bᵢⱼ|`, `N(A)=(1/n)‖A‖_F‖B‖_F`, and proved the relative backward error of Gaussian/Cholesky triangular elimination is bounded by a polynomial in `N(A)`/`M(A)`. For an SPD `A=RᵀR` this simplifies exactly:

`N(R)² = ‖R‖_F²·‖R⁻¹‖_F²/n² = tr(RᵀR)·tr(R⁻ᵀR⁻¹)/n² = tr(A)·tr(A⁻¹)/n²`,

hence **`N(R) = (1/n)√(tr A · tr A⁻¹)`** — a *trace-only* (Frobenius, no eigendecomposition) condition number.

### Stage B (exact transfer)
GPTQ is literal triangular elimination: it forms the Hessian proxy `H`, Cholesky-factors `H=RᵀR` (after `H+λI` damping + `actorder` column reorder), then quantizes columns in elimination order, compensating the residual `δWⱼ` forward through the triangular factor. The output perturbation is `‖δW x‖`; the **amplification** of a per-column quantization error through the remaining triangular chain is governed exactly by `‖R⁻¹‖_F` — i.e. by `N(R)`. This is the one term Turing's certificate controls.

The clean decomposition: `LPI-330`'s epistasis `I(l,m)=KL(do(l,m))−δ_l−δ_m` is *by definition* the non-additive interaction term. The additive per-column error `δ_l` is set by the `Q2` lattice (`{−3,−1,+1,+3}`, fixed per-channel scales — a **source** term independent of `N(R)`); the residual that `N(R)` bounds is the **amplification/redistribution** term, which is precisely the interaction piece. So `N(R_l)` is a natural *a-priori* predictor of `I(l,m)`, and it costs nothing beyond `H` (which GPTQ already forms): `tr H` is free, and `tr H⁻¹=‖R⁻¹‖_F²` is one triangular inversion per layer (or a Hutchison trace estimate).

### Ruthless novelty check
- **Equilibration/pivoting** (the brief's other T1 hook) = **N0**: Osborne `xGEBAL`, `xPOEQU`, and AWQ's per-channel scale factors already implement scaling equilibration; for SPD Cholesky the growth factor is `≤1` (Wilkinson) so pivoting adds nothing.
- **The overlooked variant that survives** = **N1**: the *trace-only* `N(R)=(1/n)√(tr H·tr H⁻¹)` as a **free, closed-form, per-layer "quantization-difficulty / epistasis" certificate**. Standard GPTQ/AWQ pick `λ` by grid search and assign mixed precision by `tr H` (diagonal) or spectral `HAWQ`; nobody in our stack uses the Frobenius **inverse** trace to certify *amplification*. `N(R)` is strictly cheaper than `HAWQ` (no eigen-decomposition) and captures the inverse/amplification side that `tr H` alone cannot.

**Falsifiable `$0` gate (local 1.5B, `~<1 min`):** reuse LPI-325/329 activation harvest → per-layer `H`; compute `N(R)` per layer; measure actual `Q2 {−3,−1,+1,+3}` output MSE vs FP16 per layer and `I(l,m)` from LPI-330 Gate-0A. **Kill unless** `N(R)` correlates with measured Q2 error *and* with `I(l,m)` at `ρ ≥ 0.7`, **and** beats the diagonal-only null (`tr H` alone), proving it captures the amplification/interaction term, not just scale.

---

## 2. T2a — SVD-ordered sequential Cauchy-Schwarz `lm_head` pruning

### Stage A (exact operator)
Thin SVD `E_0=UΣVᵀ`, `V∈R^{d×d}` orthogonal, `σ₁≥…≥σ_d`. Rotate `c_v=Vᵀe_v`, `h̃=Vᵀh`. Then `z_v=hᵀe_v=Σᵢ h̃ᵢc_{v,i}`. Split at `k`:

`z_v = S_v + T_v`, `S_v=Σ_{i≤k} h̃ᵢc_{v,i}` (cheap), `T_v=Σ_{i>k} h̃ᵢc_{v,i}` (expensive).

Cauchy-Schwarz on the tail: `|T_v| ≤ B_v := ‖h̃_{k+1:d}‖₂·‖c_{v,k+1:d}‖₂`. Precompute per-row tail norm `n_v=‖c_{v,k+1:d}‖₂` (one float/row ≈ 0.6 MB); per-token `H̄=‖h̃_{k+1:d}‖₂`.

**Branch-and-bound is provably lossless:** keep the best guaranteed lower bound `L=max_v(S_v−H̄ n_v)` (or the exact score `z_{v*}` of the current best partial row, tighter); prune `v` iff `S_v+H̄ n_v < z_{v*}`. Any pruned row has `z_v < z_{v*}` ⇒ not `argmax`. **`KL=0.0000` is unconditional.** Only the *fraction pruned* is at stake.

### Stage B (the math that decides the fraction)
Two independent concentration effects, both hostile to the `>75%` claim:

1. **Query tail is ~95% of the norm.** For any `h` isotropic in the right-singular basis, `‖h̃_tail‖/‖h‖=√((d−k)/d)`. `k=154, d=1536 → 0.9486`; `k=256, d=2560 → 0.9487`. Unless the final hidden state *already lives in the top-`k` singular subspace* (a strong, unproven prior), `H̄≈0.95‖h‖`.
2. **Row tails are large unless the spectrum is concentrated.** `E_v[‖c_{v,tail}‖²]=(1−ρ_k)E[‖e_v‖²]`, with spectral concentration `ρ_k=Σ_{i≤k}σ_i²/Σ_iσ_i²`. Real LLM embedding matrices are high-effective-rank: I predict `ρ_{154}≈0.2–0.4` for 1.5B (a handful of dominant common-token directions + a long flat bulk). Hence `n_v≈0.8–0.9‖e_v‖` on average.

Putting them together, the *typical* bound half-width is
`B_v/(‖h‖‖e_v‖) ≈ 0.9486² ≈ 0.900`, i.e. the Cauchy-Schwarz interval is ~90% of the full dot-product scale. But the top-1 score itself is an extreme-order statistic of a near-Gaussian inner product with per-coordinate std `1/√d`:
`z_{v*}/(‖h‖‖e_v‖) ≈ √(2 ln V)/√d = 4.885/39.19 ≈ 0.125` (d=1536, V=151936).

**Decisive ratio:** `B_v / z_{v*} ≈ 0.900 / 0.125 ≈ 7.2×`. The certified interval around *every* row is ~7× wider than the entire top-1 signal, and Cauchy-Schwarz is loose by `√(d−k) ≈ 37×` (1536) / `48×` (2560) whenever tail vectors are near-orthogonal (measure-concentration, guaranteed in high `d`). Therefore certified pruning is bounded by the *tail-norm distribution alone*: only rows with anomalously small `n_v` (low row energy) can be pruned, and those carry little score mass.

**Necessary condition (clean, cheap):** exact `>75%` pruning requires `ρ_k` close to 1 (top 10% of singular directions carrying most energy) *and* `H̄` small. If `ρ_{154} < 0.5`, the `>75%` claim is mathematically dead **before any forward pass**.

### Verdict
**N1, but the specific `>75%` claim is predicted FALSIFIED.** The transfer survives as a *certified, lossless* read-cut (whatever fraction survives the bound is real, free, `KL=0` HBM savings — even 15–30% of a 466/778 MB read matters), and it definitively answers whether SVD ordering beats the default token ordering. It is not a `4×–8×` magic cut, because the residual tail norm and Cauchy-Schwarz looseness (`√(d−k)`) kill the bound in `d≈1500–2500`.

---

## 3. T3 — Morphogenesis → FFN block sparsity (the honest kill)

Exact Turing operator (already Stage-A/B-formalized in `PORTALS_2_3_5…`): `M=I⊗J−L⊗D`, mode-`k` instability iff `δ(μ_k)<0`; **O2.1** equal coupling `D=dI` never breaks symmetry; **O2.2** band-hit is spectral-aliased and non-monotone; **O2.3** on dense/complete tile graphs the *linear* operator picks **no** specialization direction (all-or-none).

Transfer target: a differential-diffusion regularizer on the 64-channel FFN tile Laplacian to shatter `LPI-329`'s isotropic expander into hardware-aligned sparse blocks. It is killed by two hard, already-measured facts:

1. **Coupon-collector wall (`B≥8`).** LPI-329: 40%-routing tile-64 token-fit union is `93.6%` at `B=8`, `99.86%` at `B=32`. A *static* block-sparse structure must activate a stable subset of tiles; the batch union says no such stable subset exists — across a batch almost every tile is touched. Differential diffusion can concentrate a *single* pattern, but it cannot make the *per-token* union small.
2. **Per-token fine-grained routing.** Neuron-oracle RSE at 6400 channels is `0.0016–0.0029`, versus `0.077–0.104` for the best static block (tile-64 energy) — a **30–60×** gap. The optimal routing is token-dependent and fine-grained; a reaction-diffusion symmetry-breaking pattern is, by construction, a *fixed* spatial mode (O2.3: which mode is set by nonlinearity/noise, not by the operator). No fixed 64-wide pattern can close a 30× gap against per-token top-k.

**Cross-pillar note (Weft).** The nearest thing to "lateral inhibition" already shipped is `weft/tangent.py` `TangentBetaEdit`: symmetric sibling-key cross-pack null-space projection + `1/L` per-layer splitting + worst-case radial-`η` cap. That *is* a short-range-reinforcement / long-range-inhibition operator, but in **adapter weight space** (orthogonalizing specialist packs), not on the FFN tile graph, and it does not touch `LPI-329`'s routing wall. No new inference kernel, structured-sparsity, or speculative primitive falls out. **N0.**

---

## 4. N0 kills (one line each, for the record)

- **T2b Good-Turing `P₀=N₁/N`:** the 16K draft vocab is a *known*, fixed set; its OOV mass is the exact unigram tail CDF, so smoothing is unnecessary. Absorbed by Katz/Kneser-Ney. **N0.**
- **T2c Bombe diagonal board:** involution-symmetric transitive closure is arc-consistency on a small domain; CDCL/conflict analysis (Verge) is strictly more general. **N0.**
- **T4 A/B-type machines:** switchable-edge Boolean graphs are trainable connection graphs; `03-lop3-net` 3-input LUTs and `LPI-325` ternary bulk already dominate the kernel space. **N0.**
- **T5 Turing's ζ-method:** zero-counting via `Z(t)` sign changes uses the ζ functional equation + Riemann–Siegel phase; there is no exact isomorphism to QNN arg-max stability (handled by CROWN/IBP interval bounds) or to `Foundation-0` root isolation (Sturm/Descartes). **N0.**
- **T6 ACE optimum coding:** periodic delay-line scheduling is modulo scheduling / software pipelining, fully subsumed by Triton `num_stages` + `cp.async` double-buffering and split-K wave quantization. **N0.**

---

## 5. Top surviving `$0` experiments (exact, falsifiable)

### Exp-1 (primary) — T2a spectral-concentration gate + certified prune ratio
**Stack:** cached `Qwen2.5-1.5B`, `E_0=[151936,1536]` BF16. Offline, `$0.00`.

- **Stage A (no forward, `<10 s` GPU):** `G=E_0ᵀE_0` (1536²), `eigh` → `σ_i`, `V`; compute `ρ_k` for `k=154` and the `n_v` distribution. **Gate A:** if `ρ_154 < 0.5`, `>75%`-pruning is falsified (report `ρ_154` and stop). If `ρ_154 ≥ 0.9`, proceed.
- **Stage B (forward a few tokens):** rotate `E_0→C`, get real `h`, rotate `h̃`; run branch-and-bound with the *exact* top-1 threshold; report certified prune fraction and HBM bytes saved vs full read. **Pass/kill:** `>75%` exact (`KL=0`) prune = claim confirmed; otherwise report the measured certified fraction (predicted 5–30%) and the `√(d−k)` looseness.

### Exp-2 (secondary) — T1 `N(R)` amplification/epistasis certificate
**Stack:** reuse LPI-325/329 activations → per-layer `H`; `tr H` free, `tr H⁻¹` via one triangular inversion per layer; `N(R)=(1/n)√(tr H·tr H⁻¹)`. Correlate `N(R)` vs measured `Q2` per-layer MSE and vs `I(l,m)`. **Pass/kill:** `ρ≥0.7` *and* beats `tr H`-only null ⇒ genuine amplification certificate (N1); else kill.

<!-- SUMMARY -->

## Summary (≤12 lines)

- **SHA-256 (report body, above this summary):** `8dccec87b0f64985c03ae01bcb2f2d756ff5ee93f37b36bc484637007a7e416b`
- **T1** (1948 condition number): **N1 · SURVIVE** — `N(R)=(1/n)√(tr H·tr H⁻¹)` is a free trace-only Cholesky-factor certificate predicting `Q2` error amplification and `LPI-330` epistasis `I(l,m)`; equilibration/pivoting itself = N0.
- **T2a** (SVD-ordered seq. Cauchy-Schwarz `lm_head` prune): **N1 · SURVIVE as falsifier** — lossless (`KL=0`) unconditionally, but `>75%` exact prune is **predicted FALSIFIED**: `B_v/z_{v*} ≈ 0.90/0.125 ≈ 7.2×`, looseness `√(d−k)≈37–48×`, needs `ρ_k≳0.9`.
- **T2b** Good-Turing `P₀=N₁/N`: **N0 · KILL** (known vocab, exact coverage available).
- **T2c** Bombe diagonal board: **N0 · KILL** (⊂ CDCL/arc-consistency).
- **T3** morphogenesis → FFN block sparsity: **N0 · KILL** (coupon-collector `B≥8` union `99.86%` + all-or-none; neuron-oracle gap `30–60×`; Weft `TangentBetaEdit` already does adapter-level lateral inhibition).
- **T4** A/B-type machines: **N0 · KILL**. **T5** ζ-method → QNN stability: **N0 · KILL**. **T6** ACE optimum coding: **N0 · KILL** (⊂ modulo scheduling/pipelining).
- **Top `$0` test (primary):** on cached `Qwen2.5-1.5B` `E_0=[151936,1536]` — Stage-A `ρ_154` spectral-concentration gate (`<10 s`, no forward; kill if `ρ_154<0.5`); Stage-B forward + exact-threshold branch-and-bound to report the *certified* prune fraction and HBM saved.
- **Top `$0` test (secondary):** T1 `N(R)` per-layer vs measured `Q2` MSE and `I(l,m)`; pass if `ρ≥0.7` and beats `tr H`-only null.
