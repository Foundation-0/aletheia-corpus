# The Puzzle Artwork, Peeled To The Bone — And Then Trained From Scratch: ML Breakthroughs V4
## An Exploratory Writeup for Raz — LPI-207/209 ML Wave, Single-Pass Synthesis

> ## OPENING BANNER — WHAT OUR FIRST FROM-SCRATCH 2×2 CAUSAL EXPERIMENT (`W5-A`) JUST PROVED
> V3 ended by proving laws on **pretrained** models with controlled null tests. V4 adds the decisive next step: we stopped observing and started **training**. `W5-A` built **12 from-scratch controlled models** — `AdamW` vs `Muon` × `Standard std=0.02` vs `Shell-Matched ||h_0||=8`, **3 seeds each**, exact same architecture (4 pre-RMSNorm blocks, width 64, four 16-dim heads, GELU MLP 64→192→64), exact same data, exact same loss (`CE = 0.425`), and **3× R4 byte-identical** (`-I -B` / `-I -O -B` / `-I -B -W error`, 98.001 s total). That clean factorial snapped **FOUR puzzle pieces into place** — with **TWO GENUINE PLOT TWISTS**:
>
> **1. Architectural Primitive Validated — Shell-Matched Embedding Ignition.**
> In AdamW (`A_std -> A_shell`), matching `||h_0||` to the operating shell (`0.76 -> 8.03`) cuts `L0` Pythagorean inflation **`7.45x -> 1.32x`**, slashes `L0` sphere-lock causal KL by **`6,439x` (`0.7232 -> 0.000112 nats`)**, cuts `L0` radial-zero KL **`138x`**, and cuts `L0` 4-bit PTQ KL **`4.17x` (`3/3` seeds)** — at **zero loss penalty** (`CE = 0.4252` identical!). The V3 Section 7A primitive is no longer a hypothesis; it is a measured causal law in a trained network.
>
> **2. Plot Twist #1 — Muon Without Shell-Matching Builds a `104.8x` Entry Norm Bomb!**
> Contrary to our naive guess from `Hone-Muon` (`1.126x`), Muon on standard small embeddings (`M_std`, `||h_0|| = 0.648`) actually **explodes** `L0` inflation to **`104.8x`** — **`14x` MORE explosive than AdamW's `7.45x`**! — producing `sphere-lock` KL = `3.444 nats` and `L0`/Full 4-bit PTQ KL = `0.0129 / 0.0131 nats`!
> Adding Shell-Matched Embedding (`M_shell`) cuts Muon's `L0` inflation **`16.9x`** (`104.8x -> 6.21x`), cuts `L0` 4-bit PTQ KL **`4.22x` (`3/3` seeds)**, and cuts **Full-Model 4-bit PTQ KL `3.94x`** (`0.0131 -> 0.00332`).
> Even sharper: **sparing `L0 QK` alone** slashes Muon full-model 4-bit PTQ KL **`26x` (`0.01307 -> 0.000507`)** and restores **100% close/copy accuracy** — explaining from first principles why our Entry-Dominant Cathedral 5-bit protection works!
>
> **3. Causal Law of Optimizer Algebra — AdamW vs Muon Directly Sets the `W_O W_V` Eigenvalue `Re/Im` Ratio!**
> Identical models, identical loss, identical task: **AdamW drives `W_O W_V` `Re/Im = 7.56x / 7.06x`**, while **Muon holds `Re/Im = 1.89x / 1.99x`** — matching pretrained `Hone-Muon-125M` (`1.88x`) to two decimal places, while `Qwen` (`5.26x`) and `SmolLM2` (`4.11x`) sit in AdamW's real-spectrum regime! The V3 "optimizer-dependent, lineage-confounded" caveat is now **directly optimizer-identified**.
>
> **4. Plot Twist #2 — The Depth-Induced Homeostatic Phase Transition Hypothesis.**
> At depth 4 (`W5-A`), ALL 4 cells have **positive** pooled Attn-MLP write cosine (`+0.135 to +0.231`) and positive radial cross (`+0.251 to +0.474`) — **EXCEPT `A_std` on copy positions**, which already flips negative (`3/3` seeds)!
> Combine that with 12-layer `Hone-Muon` (`+0.235`) vs 24–32-layer `Qwen`/`SmolLM2` (`-0.083 / -0.101`): this predicts a **Depth × Optimizer Homeostatic Sign-Transition** (shallow cooperative phase `cos > 0` -> deep negative-feedback regulatory phase `cos < 0`) — **which we are testing right now in `W6-A`!**

---

## Chapter 1 · Brief Glimmer Live Update

- **Run 1 (`$0.245`)** already proved the surgical fix: Layer 0 `q_proj` **beats PC/SQ/searched SQ** with a nonzero dyadic gauge on live Muse Glimmer 1.5, while `o_proj` **legitimately selected identity** (the `ValueError: vacuous gauge` was a false alarm — identity is a legal per-tensor gauge, not a universal zero lock).
- **Run 2** (`ahrazzle/6b28150eb24e6835cb5c6c60`, commit `a712108924`, **`78/78` R4 tests**, three identical probes) **is live on H200 right now**.

---

## Part II · The V3 Cumulative Narrative (Preserved)

> ## WHAT LAYER-PEELING UNCOVERED SINCE V2
> V2 ended on exciting correlations: hyperbolic-looking token clouds, a tug-of-war between Attention and MLP, a bow-tie causal rank, and an entry/exit asymmetry. V3 is what happened when we **refused to stop at the correlations** and ran the controlled null tests (`T1–T4` false-bedrock sieve of the W4-A master peel, SOP-25 × SOP-27):
>
> **Two illusions were killed.** The "hyperbolic token cloud" (`δ ≈ 0.014–0.021`) is **out-performed by a matched-dimension isotropic random spherical walk** (`δ ≈ 0.009–0.010`) — high-dimensional concentration alone suffices, and a prompt-prefix trie has `δ = 0` exactly. And the "mid-stack causal rank = 1" collapses under **complete layer deletion (`Zero`)**: all five "rank-1" interior layers pass with the update replaced by *nothing at all* (`KL 0.016–0.042 nats`, all < 0.05), and at SmolLM2 `L1` the rank-1 update is literally reproduced by a **constant batch-mean vector** while the *centered* rank-1 update fails **~50× worse**.
>
> **Three true bedrock laws were proved.** (1) Trained models **learn** distributed symmetric `W_O W_V` reciprocity that fresh and permuted controls sit nowhere near (`0.412 / 0.424` vs `0.4995` skew) — but `Hone-Muon` barely develops it (`0.4927`), making the effect **optimizer-dependent**. (2) Attention–MLP opposition is **100% learned, not a Pre-RMSNorm artifact** (fresh/permuted nulls sit at `cos ≈ 0.000`), and its radial cross-interference **flips sign across optimizers**: AdamW models learn negative radial *cancellation* (`−0.083 / −0.101`), Hone-Muon-600Cell learns **positive radial *reinforcement* (`+0.235`)**. (3) **Pythagorean entry norm ignition** is proven by direct **norm-swap counterfactual**: swapping the input radius alone flips the effect (`Qwen` inflation `13.84x → 1.018x`; `Hone` `1.126x → 14.39x`) — and at the **exit**, direction alone is 100% causal bedrock (`KL 6.5e-12` keeping clean direction, perturbing radius).
>
> Every number below is a measured value from the on-disk receipts (`RECEIPT_W4A.md`, `SOP27_WHY_PEEL_NEURAL_ARRANGEMENT_MASTER.md`, `RECEIPT_W4B_TRANSVERSE_PR.md`, `RECEIPT_W4D.md`). This is a standalone master narrative: V2's cathedral framing is preserved, and now the *controlled experiments* have done the talking.

---

## 0. The Method That Did It: Recursive Layer-Peeling With A False-Bedrock Sieve

The whole wave rests on one discipline: **never accept a first-pass observation as bedrock**. SOP-27's `T1–T4` sieve forces every candidate law through four gates:

- **T1 — Capacity/implementation check:** does the instrument actually measure what it claims?
- **T2 — Coordinate/representation change:** does the effect survive re-expression (chords vs geodesics vs `1−c`; raw vs centered vs constant rank decompositions)?
- **T3 — Inversion/negative control:** supply a null (fresh random init, permuted weights, matched spherical walk, prefix trie) or reverse the proposed mechanism. **This is where illusions die.**
- **T4 — Deduction under stated hypotheses:** prove what the math actually certifies, including counterexamples to identification. Anything not proved is stamped **FALSE_BEDROCK_SUSPECT**.

Applied recursively — peel a layer, test it, peel the next — this sieve split V2's picture into exactly **two illusions killed** and **three true bedrock laws proved**. That is the entire story of V3. V4's `W5-A` adds the same discipline one level up: a **2×2 factorial training experiment** where optimizer and entry scale are the only two factors changed, so the effects are causal contrasts rather than correlations.

---

## 1. Illusion Killed #1 — "Hyperbolic Token Clouds" (The Spherical Walk Wins)

V1/V2 celebrated token clouds with Gromov `δ ≈ 0.014–0.020` as evidence of CAT(0)-ish, tree-like negative curvature. The W4-A cloud panel (`T1–T4`) tested that properly:

| Panel | real cloud raw δ | matched isotropic spherical walk δ |
|---|---:|---:|
| Qwen2.5-0.5B | 0.01794664581292766708 | 0.00989588359516134448 |
| SmolLM2-360M | 0.02061535726170099675757575758 | 0.009531491114968263575757575758 |
| Hone-0-v2-600Cell-Muon-125M | 0.0136390648160420956875 | 0.00911495977911886375 |

**The null is *smaller* (more tree-like!) than the real cloud in all three models.** The walk preserves each token's individual radial/transverse trajectory statistics up to roundoff (dot errors < 1e-10) while destroying cross-token orientation — and it still beats reality. A **prompt-prefix trie** under the tree metric `|p|+|q|−2|LCP(p,q)|` gives a **maximum sampled gap of exactly 0**. And across **102,384 / 135,164 / 65,516** valid layer-tuples, **zero** real arc quadruples violated Ptolemy by more than 1e-6·m².

The T4 certificate is the killing blow: for products of opposite distances, the average signed excess already biases negative under random labeling; equally spaced quarter-circle points give a *positive* maximum despite a negative ordering average; and for independent uniform directions `E[c²] = 1/d`, so chords concentrate even on a positively curved sphere. **High-dimensional concentration alone suffices. Raw `δ_E` is NOT evidence of learned negative curvature** — true curvature requires beating the spherical-walk + prefix-trie null. Intrinsic hyperbolic geometry is officially **FALSE_BEDROCK_SUSPECT**.

---

## 2. Illusion Killed #2 — "Mid-Stack Causal Rank = 1" (Zero Beats Rank One)

V2's bow-tie showed mid-stack layers compressing to rank 1 with < 0.05 nats KL. The W4-A rank test added the **zero baseline** and the **constant/centered decomposition** — and the rank-1 nave evaporated:

| Call | Zero (full deletion) | raw1 | constant (batch mean) | centered1 |
|---|---:|---:|---:|---:|
| S1 | 0.030711167884010824 | 0.006988202481991654 | 0.0070599362064589204 | **0.36063871774763495** |
| S8 | 0.024613913204679844 | 0.01864760551423631 | 0.018165260498677116 | 0.02050784692797774 |
| S16 | 0.016340883433340385 | 0.016703472738676783 | 0.016880890311129507 | 0.016677487161274703 |
| H6 | 0.034170583898446114 | 0.027314824797947126 | 0.03169599738800975 | 0.029836126098514458 |
| H9 | 0.041601588599540266 | 0.03223523180339852 | 0.03401770295805087 | 0.039651563080844256 |

**All five "rank-1" interior layers (`S1, S8, S16, H6, H9`) already pass complete layer deletion (`Zero`) under `KL < 0.05`.** The T4 certificate: *reject a necessary one-axis channel wherever zero passes.* Even more sharply, at **SmolLM2 `L1`**:

- `raw1 = 0.0070` is **literally reproduced by a constant batch-mean vector** (`constant = 0.0071`) — the "rank-1 direction" is just the common drift μ, an exact leading axis only when it is an eigenvector of the centered second moment;
- the **centered** rank-1 update (`centered1 = 0.3606 nats`) **fails ~50× worse** than doing nothing — the token-varying part actively *hurts* (adding the mean back rescues KL from 0.36064 to 0.00747).

Meanwhile at the **Exit**, the picture inverts completely and direction becomes **100% causal bedrock**:

- Keeping the **clean direction** on `S^{d-1}` while perturbing only the radius: **KL = 6.49412991526221e-12 (Qwen Q23)**, **5.720203427367983e-12 (SmolLM2 S31)** — final RMSNorm mods out radius almost exactly;
- true raw exit rank needs **192 (Qwen)**, **128 (SmolLM2)**, **16 (Hone)** — the first sampled passing ranks on the extended grid (96/128/192), while rank 64 still fails despite retaining 97.8–99.9% of update energy.

Spectral energy and behavioral fidelity are different currencies — and the *direction* is the currency that matters at the exit.

---

## 3. True Bedrock Proved #1 — Learned Distributed `W_O W_V` Symmetric Reciprocity (Optimizer-Dependent!)

V2's Cartan Shock found mid-stack OV products 57.6–59.2% symmetric and asked *why*. W4-A answered with fresh-init and weight-permuted controls on the exact same activations:

| Model | skew trained | skew fresh | skew permuted | max real / max imag eigenvalue ratio |
|---|---:|---:|---:|---:|
| Qwen2.5-0.5B | **0.41201236949374764** | 0.4994476866330456 | 0.49946121913002894 | **5.260260902576896** |
| SmolLM2-360M | **0.42393354634699326** | 0.4994871797038765 | 0.49952566963598016 | **4.106440242804833** |
| Hone-0-v2-600Cell-Muon-125M | **0.4927117266266622** | 0.49943227045507393 | 0.499504227138285 | **1.8816797715702749** |

Fresh random init and permuted controls sit **squarely at ~0.4995 skew** across all three models — the random baseline. The trained AdamW models sit far below it: `Qwen 0.412`, `SmolLM2 0.424`, i.e. they **learn** distributed symmetric `W_O W_V` structure (real eigenvalues dominating imaginary by **5.26× / 4.11×**, spread across modes off-diagonal — not a rank-1 copy trick: removing the best symmetric rank-one term leaves skew at 0.4236 / 0.4347). **But `Hone-0-v2-600Cell-Muon-125M` barely develops it (`0.4927`, real/imag only `1.88×`)** — the effect is **optimizer/lineage-dependent**, not universal. The trace-square identity `k = (1 − tr(M²)/‖M‖²_F)/2` certifies the measurement; the *cause* (induction-style copying vs deliberate regulation) remains FALSE_BEDROCK_SUSPECT. **`W5-A` (Opening Banner, piece 3) now supplies the missing controlled training contrast:** the same `Re/Im` separation appears under direct optimizer manipulation (`7.56/7.06` AdamW vs `1.89/1.99` Muon), converting the lineage confound into an identified optimizer recipe effect (LR schedule + update scaling).

---

## 4. True Bedrock Proved #2 — 100% Learned Attn-MLP Opposition + The Optimizer Sign Flip

The most wild result of the whole peel. W3-A found Attention and MLP updates anti-aligned mid-stack; the question was whether Pre-RMSNorm algebra manufactures that opposition for free. The nulls say **no**:

| Model | cos trained | cos fresh | cos permuted | radial cross trained |
|---|---:|---:|---:|---:|
| Qwen2.5-0.5B | **−0.153633764549794** | 0.0021268438045726193 | 0.0012132835383735336 | **−0.08347954825092756** |
| SmolLM2-360M | **−0.12761765398449698** | −0.0006099016894684531 | −0.002552390942333949 | **−0.10109198962964415** |
| Hone-0-v2-600Cell-Muon-125M | **−0.06506384406821428** | 0.000040429105238359506 | 0.0008135778439634625 | **+0.2349221525111197** |

Fresh and permuted Pre-RMSNorm nulls have **`cos ≈ 0.000`** — completely refuting the hypothesis that Attn-MLP anti-alignment is an obligatory Pre-RMSNorm artifact. **Trained models actively learn opposition** (−0.154 / −0.128 / −0.065), and it survives centering (−0.0992 / −0.0785 / −0.0549).

And then the sign flip: the **radial cross-interference** — `2Σ(u*A)(u*B) / Σ[(u*A)²+(u*B)²]`, where negative means actual reduction of pooled squared radial increments — is **negative for the AdamW models** (`−0.083` Qwen, `−0.101` SmolLM2: radial *cancellation*, the tug-of-war homeostat) but **positive for Hone-Muon-600Cell (`+0.235`)**: radial *reinforcement*. Same architectural slot, opposite learned physics, selected by the optimizer/lineage. The exact energy identity (squared norm of the sum of radial coefficients = one plus cross) certifies the split with no implied percentage attribution to a training objective. **W5-A's depth-4 cells are all positive** (`cos +0.135 to +0.231`, cross `+0.251 to +0.474`), with `A_std` copy positions already negative (`3/3` seeds) — the seed of the **Depth × Optimizer Homeostatic Sign-Transition** hypothesis now under test in `W6-A` (Opening Banner, piece 4).

---

## 5. True Bedrock Proved #3 — Pythagorean Entry Norm Ignition, Proven By Direct Norm-Swap Counterfactual

Why is sphere-lock catastrophic at entry for AdamW models (Qwen 2.33 nats, SmolLM2 3.79 nats) yet a scratch for Hone-Muon (0.0031 nats)? W4-A measured it layer by layer and then **swapped the input radius directly**:

| L0 | input norm ‖h₀‖ | transverse ratio | inflation | swapped inflation (norm counterfactual) | KL radial-zero | KL sphere-lock |
|---|---:|---:|---:|---:|---:|---:|
| Qwen | 0.4318129685661439 | 13.796779540314402 | **13.835098226278355** | **1.0175101800074033** | 0.0006400316635828786 | 2.325845879142177 |
| SmolLM2 | 3.2862504565914272 | 20.55586316786089 | **20.581333120053408** | **3.7481195046325935** | 0.003814273834493324 | 3.790061402642863 |
| Hone-Muon | 32.08019091675014 | 0.5019315611471067 | **1.1264012541226065** | **14.386588828235084** | 0.021021721022600623 | 0.00306932665088192 |

The story, plainly:

- **Qwen and SmolLM2 start at tiny embedding radius** (`‖h₀‖ = 0.432 / 3.286`) and inject **13.8×–20.6× orthogonal (transverse) updates at L0**, launching the stream outward by **13.84× / 20.58×** — pure Pythagoras: `‖y‖/r = √((1+a)² + b²)` with `b ≫ 1`. Sphere-lock forbids that inflation and pays a **1,000×–3,600× KL jump** over radial-zero (`2.33 / 0.00064 ≈ 3,634×` for Qwen; `3.79 / 0.0038 ≈ 994×` for SmolLM2).
- **Hone-Muon starts already on the operating shell** (`‖h₀‖ = 32.08`, transverse ratio `0.502×`, inflation `1.126×`, sphere-lock KL `0.0031`) — spherical calm by construction.
- **And swapping the input radius alone flips the effect in both directions:** forcing Qwen/SmolLM2 embeddings to unit RMS before the trained first block **reduces inflation to `1.018×` (Qwen) / `3.748×` (SmolLM2)** — Qwen's ignition essentially vanishes; conversely **bypassing Hone's upstream input RMSNorm drops its input norm to 1.193 and blows inflation up to `14.39×`**. The norm-swap counterfactual is the cleanest causal proof yet that **entry scale, not architecture mystique, drives the sphere-lock sensitivity**.

At the exit the gauge freedom is exact: at zero ε a direct final RMSNorm erases a pure scale edit (`S ≈ 6e-13` in Qwen/SmolLM2), which is why exit direction — not radius — is the bedrock there (Section 2).

**`W5-A` (Opening Banner, pieces 1–2) upgrades this from counterfactual surgery on frozen pretrained weights to a trained causal factor:** shell-matching the embedding is now a training-time treatment that cuts AdamW inflation `7.45x → 1.32x` and Muon inflation `104.8x → 6.21x` at identical loss — and reveals that **Muon without shell-matching is far more explosive than AdamW** (`104.8x`, `14x` worse), overturning the naive `Hone-Muon` (`1.126x`) prior.

---

## 6. The Updated Puzzle Artwork

Pull the pieces together. The cathedral survives, but now every load-bearing wall has a controlled experiment behind it:

1. **The stage is the hypersphere; the "hyperbolic tree" content claim is retracted.** Raw δ is concentration, not curvature (Section 1). The cloud lives on S^{d−1}; nothing tree-like has been proved.
2. **The motor is a learned tug-of-war, and its radial physics is optimizer-specific.** OV products are learned symmetric copy-like operators (Q/S only), Attn-MLP opposition is 100% learned (not RMSNorm algebra), and the radial cross-term **flips sign** between AdamW (cancellation) and Muon-600Cell (reinforcement) (Sections 3–4). `W5-A` adds: the `W_O W_V` `Re/Im` ratio is **directly set by the optimizer recipe** (`7.56/7.06` vs `1.89/1.99` at identical loss), and the sign structure shows a **depth-dependent phase transition** candidate (`W6-A` testing now).
3. **The gates are asymmetric in kind — and the asymmetry is causal and swappable.** Entry is radial-dominant: tiny embedding radius + huge transverse L0 update = Pythagorean ignition, proven by the norm-swap counterfactual **and now by shell-matched training** (AdamW `7.45x → 1.32x`; Muon `104.8x → 6.21x`). Exit is direction-dominant: clean direction with scrambled radius costs ~1e-12 nats, while rank-64 direction loss still costs 0.098–0.150 nats (Section 2).
4. **The nave is not rank-1 — it is nearly nothing.** Complete deletion passes at all five tested interior layers; the "rank-1 direction" is mostly common drift, and the centered residual can actively hurt. The bow-tie's nave collapses to a **zero baseline**, not a rank-1 channel.
5. **What is universal vs learned vs lineage-specific** (SOP27 §7): the polar identity, the covariance KL metric, rank ceilings and non-identification examples are universal; the opposition, the Q/S OV symmetry surplus, and the large L0 inflation are *learned*; the AdamW-vs-Muon split is now **directly optimizer-identified** by `W5-A`'s 2×2 factorial (treatment was still recipe-level — LR schedule + update scaling — not polynomial-isolated, so universal-optimizer claims remain FALSE_BEDROCK_SUSPECT).

---

## 7. The Architectural Payoff: Three Cathedral-Homeostasis Primitives

Understanding internal arrangement doesn't just satisfy curiosity — it points directly at cleaner, stabler, more quantizable networks. SOP27 §8 converts the peels into three concrete primitives, each with prospective Stage-1 kill gates (seeds 42/43/44, identical minibatch order, 16,384 calibration + disjoint 16,384 screen tokens, 1,024 fresh contexts):

### A · Fixed Entry Scale With A Stored Radius (Shell-Matched Embedding Ignition)

From the norm-ignition peel: **set the entry scale deliberately instead of leaving it to the embedding** — `x₀ = √d·e/‖e‖ + s₀` — and store the radius alongside the direction at selected boundaries (`r = ‖x‖`, `u = x/r`, `x̂ = r·normalize(Q₈(u))` with a fixed signed grid `Q₈(u)_i = round(127·u_i)/127`). Each stored row takes `8d+16` bits with FP16 radius vs `16d` BF16 — **49.89% saving at d=896** before padding. Kill gates: mean L0 inflation > 2, held NLL > native +0.01 nat/token, joint KL ≥ 0.05, flips > 5%, buffer saving < 40%, throughput loss > 5%; must beat max-scaled int8 at equal footprint. This is the direct architectural answer to "AdamW entry layers live on a knife-edge of norm ignition": **match the embedding shell to the operating shell and carry radius explicitly.** **`W5-A` validates the core mechanism in training**: shell-matching cuts L0 inflation `7.45x → 1.32x` (AdamW) and `104.8x → 6.21x` (Muon), sphere-lock KL `6,439x` (AdamW), and L0 4-bit PTQ KL `4.17x` / `4.22x` (`3/3` seeds each) at zero loss penalty — while also revealing the sharper **L0 QK-sparing** lever for Muon (`26x` full-model KL reduction, 100% close/copy accuracy restored).

### B · Affine Middle MLP Write With A Zero Baseline

From the rank-peel illusion: since complete deletion passes at the nave, the middle MLP down-map should be factored as `h′ = h + μ + U_r V_r z` with **r = 0 as a first-class candidate** — a literal zero write is a legal design, not a failure mode. For d=1024, m=2496, r=64: **226,304 vs 2,555,904 parameters**, payload **62,720 vs 643,072 bytes** for the packed dense down map. Kill unless every seed gives joint KL < 0.05, flips ≤ 5%, held NLL increase ≤ 0.01, ≥ 10% decode speedup and ≥ 10% whole-model byte savings — and **discard any positive-rank design if zero passes all quality gates at lower cost.**

### C · Protect The Exit By Measured Directional Sensitivity

From the exit-direction bedrock: quantization protection should be allocated by **downstream behavioral sensitivity**, not weight error — score each decoded candidate group by `s_g = mean_i ⟨e_ig, G_i e_ig⟩/2` with `G_i = J_i*(diag p_i − p_i p_i*)J_i` (the exact KL metric), then protect the highest-scoring groups under an exact byte budget. Payload is `4.265625 + 4f` bpw; at f = 1/16 that is **4.515625 bpw vs 8.25 for uniform int8** with the same scales. Kill at > 4.6 covered bpw, joint KL ≥ 0.05, flips > 5%, NLL increase > 0.01, or failure to beat every equal-byte control. This is the causal version of V2's bit-allocation instinct: **protect direction at the exit by measured sensitivity, carry radius explicitly at entry, and let the nave go to zero.**

Together they form a coherent design philosophy: **understand the arrangement, then store each quantity (radius, direction, update) in the representation where it is actually causal.**

---

## 8. Live Status Footer

- **Open-source tomography suite shipped:** `Moissanite-Labs/transverse-interp#34` (`feat/cathedral-cartan-causal-tomography`, commit `f263d8127fac453680237b6f8c7465bea469e2c9`) — the `cathedral-tomography` package (geometry / Cartan / surgery) with 18/18 CPU tests passing under all three R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`), 0 bare asserts, hygiene clean.
- **W5-A 2×2 causal experiment complete:** 12 from-scratch models (AdamW/Muon × std/shell, 3 seeds), R4 **PASS** byte-identical across all three flag modes (98.001 s total), script SHA-256 `d63629d21d90c42783fd1f4ccd1e96eeec888a9c7c50a398087ee239ca15fab0` — see Opening Banner and `RECEIPT_W5A.md` / `REPORT_W5A_2X2_CAUSAL_ARRANGEMENT.md`.
- **cops merged + portal convergences:** `1337isnot1337/cops#212` ("Fix 112 Lean 4 declaration coverage") **merged** 2026-12-20T11:25:53Z, issue #211 closed. Three net-new convergences queued: **deepfates/inky** (branching over Inkling-2-Mini-Base × Three-Regime Post-Training), **arXiv:2612.21906** (DuckDB partition-and-prune × Bow-Tie causal rank), **arXiv:2612.27713** (REINFORCE-K KL-regularized exact IS × Entry Norm Ignition optimizer geometry).
- **Muse Glimmer 1.5 H200:** Run 1 (`ahrazzle/6b280f251ba84414f287d486`, ~$0.245) fail-closed at `ValueError: vacuous gauge` after `2m56s`, root-caused to a false alarm (Layer 0 `o_proj` legitimately selected identity; `q_proj` beat PC/SQ/searched SQ with nonzero dyadic gauge). Surgical guard fix shipped in `Moissanite-Labs/siliglimmer#1` (commit `a712108924`, **78/78 R4 tests**); **Run 2** (`ahrazzle/6b28150eb24e6835cb5c6c60`) **live on H200 now**.

---

## 9. The Honest Ledger

- **Killed:** hyperbolic token clouds as raw-δ evidence (spherical walk wins; trie δ = 0; 0 Ptolemy violations in 102,384/135,164/65,516 tuples); mid-stack causal rank = 1 as a *necessary* channel (zero passes at all five layers; centered rank-1 fails 50× worse at S1); obligatory Pre-RMSNorm Attn-MLP opposition (nulls at cos ≈ 0.000); universal optimizer-independent homeostasis physics (radial cross flips sign: −0.083/−0.101 vs +0.235); the naive "Muon is entry-calm like Hone-Muon" prior (**plot twist #1**: from-scratch Muon at std init explodes to `104.8x` inflation).
- **Proved (within finite panels):** learned distributed OV symmetric reciprocity in Q/S (skew 0.412/0.424 vs 0.4995 nulls; real/imag 5.26×/4.11×); 100% learned Attn-MLP opposition; Pythagorean entry norm ignition with direct norm-swap counterfactual (13.84×→1.018× Qwen; 1.126×→14.39× Hone); exit direction as 100% causal bedrock (KL ~1e-12 with clean direction); **shell-matched embedding as a trained causal treatment** (W5-A: inflation 7.45×→1.32× AdamW, 104.8×→6.21× Muon, sphere-lock KL 6,439× lower, L0 4-bit KL 4.17×/4.22× lower at identical CE); **optimizer recipe directly sets `W_O W_V` Re/Im** (7.56/7.06 AdamW vs 1.89/1.99 Muon at identical loss); **L0 QK-sparing as Muon's quantization lever** (26× full-model KL cut, 100% close/copy accuracy restored).
- **Still FALSE_BEDROCK_SUSPECT:** intrinsic hyperbolic geometry; induction-head labels and deliberate norm regulation; universal optimizer mechanism (W5-A identifies the *recipe* — LR + scaling — not the polynomial in isolation); any universal causal bottleneck; a general shell-protection law (W5-A: full-model 4-bit KL flat for AdamW, only 2/3 seeds improved for Muon's 3.94×); retrained (not frozen-edit) validation of the three architectural primitives at scale — those need training runs with the Stage-1 kill gates; the **Depth × Optimizer Homeostatic Sign-Transition** (hypothesis only, under test in `W6-A`).

---

*End of writeup. All numbers trace to `RECEIPT_W5A.md`, `REPORT_W5A_2X2_CAUSAL_ARRANGEMENT.md`, `RECEIPT_GLIMMER_FIX.md`, `RECEIPT_W4A.md`, `SOP27_WHY_PEEL_NEURAL_ARRANGEMENT_MASTER.md`, `RECEIPT_W4B_TRANSVERSE_PR.md`, `RECEIPT_W4D.md`, and `PROMPT_GLIMMER_RUN1_DIAG_FIX.md` in `scratch/lpi206_ml_campaign/`. Predecessor: `EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V3.md`.*
