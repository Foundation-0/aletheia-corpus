# SOP-25 x SOP-27 Why-Peel: CrystalSpinor v2 `B1` Kill (`LPI-345` / `LPI-347`)

> Scope: CPU-only, zero GPU, zero Claude (H4), zero git push. Exact-ℚ oracle `verify_b1_peel_q.py` (0 shared code, `fractions.Fraction` only, 0 floats, 0 asserts): **10 groups / 142 checks / 0 failures**, byte-identical stdout under `3x -I -B`, `-I -O -B`, `-I -B -W error` (sha256 `cdeba56e…`).

## Plain-English intuition

The `B1` "kill" is **not** a broken operator — it is two different benchmarks answering different questions. The exact synthetic oracle certifies `B1` on **distinct orthogonal addresses with a hard overwrite** (the `R8 = 1732076671/2147483648` survival law), and it passed within `0.82` SE. The learned recall gate measures a **repeated-label, single-query** regime where the model is trained for only `48` AdamW steps and all three arms sit at `~10%` recall — barely above chance. The two-query gap that tripped the gate (`balanced 78` vs `delta 80` of `768`) is `z² = 1536/54431 ≈ 0.028` (≈`0.17σ`), a coin flip. The honest split: `B1` is a **true algebraic obstruction** for *repeated collinear writes* (its two-sided attenuation erases earlier same-value bindings by `s` per later duplicate), but a **FALSE_BEDROCK_SUSPECT** for *distinct-address associative memory* (there its algebra is exactly right).

## T1 — Prototype / Capacity / Under-training / Bug split

| Probe | Answer | Witness |
|---|---|---|
| (a) under-trained / collinear? | **Under-trained, not collinear.** `48` AdamW steps, `lr=3e-3`, `39,346` params. Aggregate repeated-label recall: `delta 80`, `delta_scaled 80`, `balanced 78` of `768` (`10.4%`) vs shuffled `64` (`8.3%`) vs chance `48` (`6.25%`). No collinearity metric is recorded; in `48`-dim the addresses are a priori near-orthogonal — exactly where `balanced ≈ delta`. | `STAGE1_VERDICT.json` `verdict.B1.clean_repeated_correct` |
| (a) is the `80 vs 78` kill real? | **No — noise.** Pooled rate `p = 79/768`, `Var(Δ) = 2·768·p(1-p)`, `z² = (80−78)²/Var = 1536/54431 < 1`. The gate compares a `0.17σ` gap. | `verify_b1_peel_q.py` T1 group |
| (b) same-pair attenuation bug? | **No bug.** Same address-value pair amplifies **identically**: delta `g(2−g)`, balanced `g(1+s²) = g(2−g)`. The `s` attenuation only fires when the *same value* is written at a *different* address (`g·s` vs delta's `g`). | oracle "duplicate-label attenuation" + exact re-derivation |
| (c) `Q1.15` 0 active VJPs? | **Missing straight-through estimator, not a B1 defect.** `CausalPrecision.linear` re-quantizes the *output* for Q1.15 (`self.activation(result)`) with `.round()/.clamp()` — zero gradient everywhere; W8A8 leaves the output unquantized so 23 VJPs survive. Inference-only fixed point. | `crystalspinor_v2.py:48-69` |

## T2 — Basis / Metric / Representation swap (exact SNR, `ρ = ⟨u₁,u₂⟩`, unit u,v)

| Regime | delta (one-sided) | balanced (two-sided) | Verdict |
|---|---|---|---|
| (i) repeated identical address-value (`u₁=u₂`, `v₁=v₂`) | `g(2−g)v` | `g(1+s²)v = g(2−g)v` | **equal** |
| (ii) orthogonal distinct (`ρ=0`, `v₁⊥v₂`) | `g vⱼ` (read `uⱼ`) | `g vⱼ` | **equal** — the oracle's regime |
| (ii′) orthogonal, same value (mult. 2) | `g v` at both | `g v`, `g s v` (first occurrence) | **delta wins by `g(1−s)`** |
| (iii) correlated `ρ=3/5`, distinct values | `g(1−gρ²)v₁ + gρ v₂` | `g(1−(1−s)ρ²)v₁ + gρ v₂` | **balanced wins by `g·s(1−s)ρ²`** (equal crosstalk) |
| (iii′) correlated, same value | `g[1+ρ(1−gρ)]v` | `g[s+ρ(1−s(1−s)ρ)]v` | **delta wins by `g(1−s)(1−ρ²)`** |

Multiplicity `m` (orthonormal addresses, same value): delta first-address read `g`, balanced `g·s^(m−1)`; sum-query delta `g·m`, balanced `g(1−s^m)/(1−s)`. Balanced caps the operator norm at `1` but *pays* for the collision by attenuating the earlier slots.

## T3 — Dual / Quotient / Inversion flip (exact boundary)

For soft gate `g∈(0,1)`, `s=√(1−g)`:

- **`B1 balanced` strictly dominates unnormalized delta** ⟺ **distinct (orthogonal) values** AND `ρ ≠ 0` — margin `g·s(1−s)ρ² ≥ 0` (retains more of the earlier *distinct* binding, identical crosstalk).
- **`B1 balanced` strictly loses** ⟺ **repeated value (multiplicity `m≥2`)** AND `|ρ| < 1` — margin `g(1−s)(1−ρ²) ≥ 0` (its last-occurrence erasure removes the earlier same-value binding).
- **Coincidence** at `ρ²=1` (collinear) or `g∈{0,1}` (trivial/hard), and at `ρ=0` for distinct values.
- Minimal structural recommendation: **decouple** `A3 + fp_loss + BoundedLLG` (all three PASS and are orthogonal to the write rule) from `B1`. The recall benchmark needs a **one-sided delta** (or a multiplicity-aware `v/√m` scaled store with charged read gain `√m`); the unit-ball `B1` belongs where bounded-norm unit-gain binding is the requirement (distinct addresses, exact overwrite, contraction guarantee).

## T4 — True-bedrock certificate vs `FALSE_BEDROCK_SUSPECT`

Certified exactly (0 shared code): the `H_w(s)=I−(1−s)ww*` projectors, hard-overwrite corner `N_*u=v`, `N_*ᵀv=u`, `‖N_*‖₂≤1`; gate composition `g+h−gh`; the sharp ball law `c² ≤ (1−a²)(1−b²)` with `c=1−s²` **exactly on the boundary** and the rounded `c=1/2` mutant reaching `17/16 > 1`; the `R8 = 2(16⁸−15⁸)/16⁸ = 1732076671/2147483648` survival identity (plus exact enumerations `K≤4, L≤3`).

**Verdict.** The learned-retention kill is a **T1/T2 benchmark-regime mismatch — `FALSE_BEDROCK_SUSPECT` for distinct-address associative memory** (the synthetic oracle already certifies that regime), and a **true algebraic obstruction only for repeated collinear writes** (last-occurrence semantics erase earlier same-value bindings under single-query readout).

**Go / No-Go.**
1. **GO — `A3 + fp_loss + BoundedLLG`**, shipped cleanly to `Moissanite-Labs/weft` as an `N1` experimental reference + reproducible benchmark (all three passed on 3/3 seeds; `A3` zero prefix leakage, `fp_loss` λ̂ `−1.14…−0.90`, kick recovery `97.3–98.9%`). Document the `Q1.15` no-STE caveat.
2. **NO-GO — `B1` as a recall win.** Do not promote `B1` to a recall claim. Its exact algebra and unit-ball property are certified and belong in the ASTRA synthesis; the recall PR should keep the **one-sided delta** (or multiplicity-aware scaled store) and record `B1` as a certified-but-regime-specific construction.
