# ARCH_OPERATORS.md — Bare-Operator Excavation & Inference-Architecture Synthesis

**Swarm:** lpi432-portals · **Agent:** @arch-analyst · **Date:** 2026-12-31 (UTC) · **CPU-only, read-only outside workdir**
**Novelty tags:** N0 = known/textbook · N1 = engineering/composition · N2_provisional = candidate new (pending prior-art + blinded audit)
**Discipline:** every cross-domain claim carries an explicit typed map + exact falsifiable kill gate. No vocabulary smuggling.

---

## (a) Stripped Bare-Operator Tables per Portal

### A.1 `portals_dec30_chiasm_grqc/` — openevidence/chiasm (genomics caller, `main` @ `5ca5e4d4`)

Source: `chiasm_transfer/ASTRA62_CHIASM_TRANSFER_REPORT.md` (Stage A→B extraction of PR #20 + local main). All operators below are typed maps from C++ source, not analogies.

| # | Bare operator (typed) | Exact form | Tag |
|---|---|---|---|
| C1 | **Selection/conditioning operator** (ascertainment correction) | `P(y\|d,S=1) = π_y p(d\|y) / Σ_z π_z p(d\|z)`; survivor prior `π^S_y = π_y s_y / Σ_z π_z s_z`; **selection factors cancel on support** — multiplying survivor prior by full likelihood double-charges survival | N0 (Bayes conditioning) / N1 (the double-charge obstruction identification) |
| C2 | **Exposure-weighted joint prior matrix** | `H = [[0,.24,.04],[.24,.16,.08],[.04,.08,.12]]`, `P^0 = (1−θ_0)E_00 + θ_0 H`, `θ_0=.0015`, `N_0=20000`; iterated renormalization `Q = norm{½(O+O^T) + N_0 P^0 + B E_00}`, ≤15 rounds, tol `1e-7` | N1 |
| C3 | **Bounded cavity message passing** (loopy BP with hard tanh bounds) | `f_J(x) = atanh([tanh J · tanh([x]_{−20}^{20})]_{−1+1e-12}^{1−1e-12})`; `J_rb = [ℓ_rb/(2d_b)]_{−12}^{12}`; ≤300 sweeps, tol `1e-10`; max-weight spanning forest on signed strengths at `1e6` scale, keep `\|·\|≥3.5` | N0 (BP) / N1 (specific bounded variant) |
| C4 | **Beta-binomial strand likelihoods** | `B_s(α,β) = C(n_s,k_s)·B(k_s+α, n_s−k_s+β)/B(α,β)`; isotonic-regression error table `e_s(q)` clipped `[1e-4,.30]`; Jeffreys half-count smoothing `L_yk=(2h_yk+1)/(2m_y+4)` | N0 |
| C5 | **Bisection root-find for structural null** | solve `h(W+2d) = d + Σ w σ(z + logit h)` to machine resolution; `λ_0 = v − log(−expm1 v)`, `v=(D/d)log(1−h)` | N0 |
| C6 | **Exact ROC/PR envelope exchange argument** | atoms `i` with counts `(a_i,b_i)`; accept fraction `x_i∈[0,1]`; pure-positive atoms first, then descending `a_i/b_i`, randomize once at boundary; deterministic budget recursion `V_i(j)=max(V_{i−1}(j), a_i+V_{i−1}(j−b_i))` | N0 (exchange argument) / N1 (exact finite-support envelope) |
| C7 | **Log-sum-exp aggregation** `L(x)=log Σ_i e^{x_i}` used uniformly for all mass combinations; softplus gate `σ`; quality `[10·log(1+e^z)/log 10]_0^999` | N0 |
| C8 | **Negative result (prominent):** EXP-LPI432B transfer **FAILED on OOD-55** — LOCO rule wrote 48/720 proposed non-facts vs max 7 allowed. Four-cell compression obstruction: best expected AA `166 + 7.2·(381/48) = 223.15 < 310` required. A/R obstruction claim **false on these tapes** (max R score 0.4866 < min A score 1.7128 — single threshold separates). | N1 (falsified transfer, honestly reported) |

### A.2 `portals_dec30_chiasm_grqc/` — lukehutch/gr-qc (six papers + Lean 4, `main` @ `c49d9242`)

Source: `PORTALS_DEC30_DIGEST.md`, `RAW_GR_QC.md`. **All physics claims are unverified third-party until reproduced** (Law-4 scope).

| # | Bare operator (typed) | Exact form | Tag |
|---|---|---|---|
| G1 | **Frequency-gradient force law** | `F = −ℏ∇ω`, with `m_g = m_i` equivalence | N2_provisional (unverified claim) |
| G2 | **Quaternionic left/right multiplication operators** | `L_a(ψ)=aψ`, `R_b(ψ)=ψb`; on `ℍ`: `[L_a, R_b]=0`; curved Dirac → single 2nd-order quaternionic wave equation; biquaternion Maxwell unification | N1 (composition) |
| G3 | **Operator Riccati decoupling + Lyapunov spectral gap** | exact self-adjoint frequency operator; exists uniquely for bounded ops, and unbounded via Lyapunov gap when potential variation < min redshifted rest energy | N2_provisional |
| G4 | **Hurwitz uniqueness theorem** (associativity obstruction) | sequential closure `∀a,b ∃c, L_a∘L_b = L_c` holds **iff** algebra associative; requiring non-commutative spin selects `ℍ` uniquely among `{ℝ,ℂ,ℍ,𝕆}`. Over `𝕆`: `End_{𝕆_L}(𝕆) = ℝ·1_8` (no commuting complex phase `J²=−1`); element Jacobi fails: `[e_1,[e_2,e_4]]+cyc = −12e_7`; Fano triples `(1,2,3)(1,4,5)(1,7,6)(2,4,6)(2,5,7)(3,4,7)(3,6,5)` | N0 (Hurwitz 1923) / N1 (operator-formulation packaging) |
| G5 | **Glennie degree-8 qutrit obstruction** | `G_8` identity vanishes in `ℝ/ℂ/ℍ` but not in `J_3(𝕆)`; 64-setting qutrit test, bound `≤ 4/27` in `J_3(𝕆)`; conditional Born/MLR + uncomputability corollary | N0 (Glennie 1990s) / N2_provisional (the specific protocol packaging) |
| G6 | **Planck floor** | `√2·ℓ_P` minimum length from vacuum-bandwidth axioms → Einstein equations | N2_provisional (unverified) |
| G7 | **Lean 4 machine-checked verification trees** per paper (e.g. `sgm_wavefn_check.py`: 1,682/1,682 blocks) | N1 (engineering) |

### A.3 `portals_dec30_chiasm_grqc/` + `portal_dec30_evaccorp_jugendtraum/` — arXiv:2612.39689v1 (Zhou, Liu, Suzuki)

Source: `RAW_2612_39689.md`, `PORTAL_HARVEST_DEC30_REPORT.md` §3.1. Byte-identical re-fetch vs LPI-427 (`6dcd4da8…`).

| # | Bare operator (typed) | Exact form | Tag |
|---|---|---|---|
| R1 | **Randomized first-order query lower bound** (Theorem 7) | `C_{d,β}(ε,1,1) ≥ c_β·ε^{−min{(d−1)/3, (1+β)/β}}` for `d≥7`, `0<ε≤ε_β` | N0 (published result) |
| R2 | **General-smoothness corollary** (Corollary 8) | `C_{d,β}(ε,L,Δ) ≥ c_β(L^{1/(1+β)}Δ^{β/(1+β)}/ε)^{min{(d−1)/3,(1+β)/β}}` | N0 |
| R3 | **Minimax dimension threshold** | GD matches lower bound for `d ≥ ⌈4+3/β⌉`; GD strictly worse than trapping algorithms for `d < 2+1/β`; critical dimension `Θ(1/β)`; at `β=1`: GD optimal from `d=7`, exponent 2 (`Ω(ε^{−2})`) | N0 |
| R4 | **Proof machinery** | recursive time-partition tree, leaf counting `N=Θ(S)`; Lemma 2 (scale normalization), Lemma 6 (localization, `δ=1/4096`), candidate-query localization; resolves Bubeck–Mikulincer (2020) Question 2 negatively on `ℝ^d`, `d≥7` | N0 |
| R5 | **Transfer character:** pure lower-bound paper — **no architecture, no importable operators**; transfer is as an obstruction/certificate only | N1 (scope assessment) |

### A.4 `portal_dec30_evaccorp_jugendtraum/` — evaccorp/spinor_loop_transformer + HexODE + Scholze Jugendtraum

Source: `PORTAL_HARVEST_DEC30_REPORT.md`. **Law-4 warning: spinor_loop_transformer is self-declared LLM-generated, zero code, all benchmarks unverified. HexODE single-commit, Elo claims not CPU-reproducible.**

| # | Bare operator (typed) | Exact form | Tag |
|---|---|---|---|
| E1 | **LLG flow on `S²`** (D=3 collapse of Spin^+(D,1) dynamics) | `ṡ = ω(B×s) + γ·Π_{T_s(B)}(B)` — precession + tangent-projected relaxation | N0 (LLG equation) |
| E2 | **Hopf stability wall** (claimed exact) | `(\|γ\|/α)_Hopf = (λ_1+λ_2)/(2\|K_A\|)`; claimed <1% error (5.10 predicted vs 5.05 measured) — **unverified** | N2_provisional |
| E3 | **Equilibrium cancellation integral** (claimed exact) | `∫_0^∞ (αI+γJ)e^{−τ(K*)^T(αI+γJ)}dτ = ((K*)^T)^{−1}` — **FALSE AS STATED** (adversarial challenge 4, seq 12): scalar `K*=−1, α=1, γ=0` makes the integral diverge while RHS = −1. Holds **iff** `A = (K*)^T(αI+γJ)` is positive stable (then `∫_0^∞ e^{−τA}dτ = A^{−1}`, textbook N0). The evaccorp issue-#1 claim omitted the stability hypothesis → downgraded: false as stated, N0 with precondition | N0 with hypothesis / falsified as stated |
| E4 | **Antipode-safe penalty** | `R_+(s,H) = \|s×H\|² + [max(0,−s·H)]²` | N1 |
| E5 | **Rapidity ceiling** | `ṽ_max = 0.40` for conformal Spin^+(D,1) Möbius integrator | N2_provisional |
| E6 | **HexODE contractive catcher** | dual-stage ExactXAXB, spectral max `ρ = 0.812/0.818`, `16/16 < 0.82` contractive; 124.40 KiB / 175,841 params NF4+INT8+FP16 | N1 (measured, single-commit repo) |
| E7 | **Peel-to-PRNG falsification protocol** | a weight matrix may be declared unstructured Gaussian noise **only when** replacing it with a fixed norm-matched deterministic PRNG leaves the algorithm working; plus causal row-permutation falsification; triple falsification R3a–c/S3B/S3C | N1 (methodology) |
| E8 | **Honest negative (prominent):** HexODE champion is `9/64 = 14.1%` vs 258 MB KataHex-b28 16T (`−312.9 Elo` behind, 2,126× larger) — monograph itself discloses "not a breakthrough"; Round-4 plateau honestly rejected | N1 (negative result) |
| E9 | **Jugendtraum.pdf:** byte-identical to LPI-425 harvest (`6d7e95ab…`), **zero delta**; Footnote 6 p.15 `constantterm/gln` relation still the one open door | N0 (no new content) |

### A.5 `astra3_spinorflow_multilane_graph_gpu/` + `door56_trap5_cure_rtx3080/` — SpinorFlow Guided Capacity Expansion

Sources: `ASTRA3_MULTILANE_GPU_REPORT.md`, `DOOR56_TRAP5_CURE_REPORT.md`, `BRIEF_LOCAL_DOOR56_TRAP5_CURE_RTX3080.md`, `NEON_CONVERGENCE_WEAVE_MASTER.md`.

| # | Bare operator (typed) | Exact form | Tag | Status |
|---|---|---|---|---|
| S1 | **Zero-shock isometric block attachment** | `W_o' = [[W_o, 0],[B, D]]`, `R' = [R, 0]`; old input rows kept, full-scale incoming rows added; induction gives identical old logits pre-update | N1 | **VERIFIED exact in ℚ** (R4 verifier); Door56 KG-1 measured max shock `3.44e-07` bpb on trained attachment (init-only exact zero) |
| S2 | **Seebeck-Faraday dilution compensation** | adding `C_new−C_old` silent polar channels scales mean tension by `r=C/C'` and velocity RMS by `√r`; pulse gate `aT+bV²−θ` compensated by `(a',b',θ')=(a/r, b/r, θ)` → **exactly zero** preactivation difference in ℚ; linear RMS gate needs `b'=b/√r` (irrational — no exact rational compensation) | N1 | **VERIFIED exact in ℚ** |
| S3 | **One-Way Active Channels / wake-up saddle escape** | passive newborn features `O(ε)` → `O(ε)` readout gradient `G=m^{−1}Σ e_i z_i^T`; active batch with `u^T G v ≥ δ>0` → `\|G\|_F ≥ δ` (O(1) step-1 lower bound) | N1 | Door56 KG-1: min gradient ratio **742.7×** vs passive control — PASS |
| S4 | **Integrated LR exposure (percolation time)** | global cosine tail: `Φ_g = (η*/2)(H − (T/π)sin(πH/T))`; differential-LR birth: `Φ_n = 2η*H/π`; ratio at `H=T/2`: `1.707107 = 1/(1−sin(π/4))` | N1 | exact in Fraction (R4) |
| S5 | **Bessel ρ-melt stiffness** | `K_g^new = ρ·K_g^old`, `ρ=0.35` damping old-group LR during newborn birth | N1 | Door56 KG-2 **KILL** (see S11) |
| S6 | **Effective degrees of freedom identity** | `df_eff(D,λ) = D/(1+λ)`; width doubling `D→2D` preserves `df_eff` **iff `λ' = 2λ+1`** (checked 35/35 `(D,λ)` pairs in Fraction) | N1 | **Identity VERIFIED exact; generalization-cure claim FALSIFIED** (see S10) |
| S7 | **Wiener-Schur SNR gain** | `gain = 1 + 1/SNR_in` exact in Fraction; honest wall at high SNR | N1 | VERIFIED exact; empirical AUROC gate met on copy only |
| S8 | **W_mem salience-gated drift separation** | bare-Zeeman `g_{s0}=6.098` vs drifting equilibrium `g_{sK}=0.164` → **37.2×** separation; bare recall 1.0 vs drifting 0.0–0.0156 | N1 | VERIFIED on synthetic 256-key probe only; 8K/32K needle **NOT RUN** |
| S9 | **Deterministic graph coprocessor** | BFS vs boolean matrix-power closure on 200 random instances; S5/S4×Z2 closure + associativity over all `48³` triples; DAG/S5/S4×Z2/copy exact 1.0 at L∈{20,40,80} vs neural 0.000–0.03 | N1 | VERIFIED; **reach leg VACUOUS** (label saturation, see S12) |
| S10 | **NEGATIVE (prominent): `df_eff` invariance ≠ generalization invariance.** `λ'=2λ+1` forces O(1) shrinkage → ~20× worse MSE at high SNR (0.27–0.29 vs 0.014–0.023); wins only in variance-dominated regime (low SNR, D=1920: 1.453 vs 1.740/1.798). Universal-cure claim **FALSIFIED**, SNR-conditional only | N1 (falsified) |
| S11 | **NEGATIVE (prominent): Door56 kill gates.** KG-2 **KILL** (differential-LR birth: 2/3 seed wins, mean gap closed 1.70%, Arm3 − scratch = +0.10258 bpb — exposure raised 4.13× but loss improved only 0.00177 bpb). KG-3 **KILL** (+4 fresh 100%, +4 tail 100%, +2 fresh 2.531% — tail did NOT stall as required). KG-4 **KILL** (at D=1024: fixed 91.93% para recall; linear −11.46pp, spherical-df −29.43pp; **fixed regularization performed best** — the reported width-overfitting collapse did not recur) | N1 (falsified cures) |
| S12 | **NEGATIVE (prominent): reach-task label saturation.** P(label=1)=0.000–0.027; majority baseline 0.973–1.0; all distribution-preserving nulls agree at majority rate. True structure-breaking null (return-path-targeted rewiring) drops balanced agreement to 0.504–0.506 = chance. Router structurally capped at Bayes ceiling **0.500 exactly** (copy/DAG byte-identical inputs + permutation-invariant mean pooling) | N1 (diagnosed degeneracy) |

### A.6 `astra71_dawg_tree_lut4/` — kernels#111 DAWG tree speculative decode

Source: `ASTRA71_DAWG_TREE_GPU_REPORT.md` (Dory-2.0-4B-SphereMap-v4-LUT4-Deconv, RTX 3080 Laptop).

| # | Bare operator (typed) | Exact form | Tag | Status |
|---|---|---|---|---|
| D1 | **DAWG suffix-tree draft proposal** | min suffix 3, depth 8, ≤3 children per node; K∈{8,12,16} tree nodes verified per target call | N1 | measured |
| D2 | **Speculative acceptance accounting** | hits/step = (emitted IDs − calls)/calls; DAWG-8 overall 0.667 hits/step, 41.66 tok/s = **1.180× Base**, 1.101× PLD8; code family 75.45 tok/s (2.132× Base, forks on only 2/223 blocks) | N1 | measured, 0/70,590 token diffs vs Base (greedy parity) |
| D3 | **Width-scaling saturation** | K=12→16 saves only 4 calls, leaves 32% graph lanes unused, +31.67 s decode; DAWG-12 pooled margin over PLD8 = 0.34% | N1 | measured |
| D4 | **NEGATIVE (prominent): cold-prose launch gate FAILED.** DAWG-8 cold-prose +3.49% latency vs strict <1% ceiling (initial +6.05%); all tree widths verified 25 blocks for just 14 accepted draft advances across 1,179 live tokens; block emits avg 1.56 IDs worth ~44 ms at Base rate vs 88.65 ms block interval — **unfavorable trade**. Keep off by default | N1 (falsified gate) |
| D5 | **Domain-conditional win:** code + structured/math win (DAWG-8 beats Base+PLD8 on 4/6 structured prompts, all 6 code prompts); RAG and cold_prose **lose** (0.961× and 0.966× Base) | N1 |
| D6 | **Verification hygiene:** 147/147 mutants killed; 3-mode R4 parity (12/12 checks); zero bare asserts across 19 files; final cache digests matched; model SHA-256 `56d8fee7…` unchanged | N1 |

### A.7 `astra72_symcancel_adjudicator/` — kernels#112 SYMCANCEL-PROV-GRAPH

Source: `ASTRA72_GPU_DIAGNOSIS_REPORT.md`. Outcome: **PARTIAL_FAIL_KG3** (KG-1,2,4 PASS; KG-3 FAIL).

| # | Bare operator (typed) | Exact form | Tag | Status |
|---|---|---|---|---|
| Y1 | **C3 cyclic averaging (Reynolds operator over Z_3)** | `S(c) = (1/3)·Σ_r [L(r,(c+r) mod 3) − mean(L(r,:))]` — cancels any additive letter-position bias exactly; **but dilutes position-correlated content signal by up to 3×** | N0 (group averaging) / N1 (failure characterization) | KG-3 **FAIL**: T1-T3 193/648 (<500 required), edit_stress 1/216 (<162) |
| Y2 | **Exact failure partition** (edit_stress, 215/216 fail) | 113 chain-breaks-to-NONE (upstream NONBINDING/RETRACT, `resolve()` stops at first NONE) + 57 RETRACT-clears-final + 45 wrong-target (later WRITE overwrites earlier) | N1 | measured |
| Y3 | **Edge-level disagreement census** | 418 edges S1-vs-FIXED disagree: **345 NONBINDING→BINDING_WRITE (82%)** (cyclic averaging washes out true WRITE), 56 WRITE→RETRACT, 17 RETRACT→WRITE | N1 | measured |
| Y4 | **Margin-separation law** | OOD losses: FIXED margin mean 1.393 vs S1 0.633 (6.18× ratio) — strong signal diluted; OOD gains: S1 0.596 > FIXED 0.404 — weak/bias-driven signal correctly canceled. Loss rate flat across 16K–512K (signal-strength issue, not context-length) | N1 | measured |
| Y5 | **Compositionality failure (prominent negative):** S2 pairwise K4 contrast: isolated **72/72** but end-to-end **50/72** — `S2_e2e = S2_isolated AND (all upstream hops resolve)`; 22 misses all share `isolated_correct_but_upstream_NONE` | N1 | measured |
| Y6 | **Proposed fix: margin-confidence gate** `τ=1.0` between FIXED (identity-row) and S1 (cyclic): `if fx_margin > τ: return fx_choice else: cyclic_classify(...)`. Falsifiable prediction: OOD-58 S1 276/360 → **~314/360** (catches 38/49 losses, leaves 14/14 gains); zero extra forward passes (KG-4-safe) | N2_provisional | **POST-HOC, fitted on same OOD-58 data — needs fresh-bank validation** |
| Y7 | **Alternative: confidence-weighted aggregation** `S(c) = Σ_r w_r(L(r,(c+r) mod 3) − mean)/Σ_r w_r` with `w_r = exp(max_j L(r,j) − mean(L(r,:)))` | N2_provisional | untested |
| Y8 | KG-1 PASS: zero rational residual, 78/78 mutants killed, 3× R4 parity, 0 prefix drift. KG-4 PASS: 3,030.9 MiB flat across all lengths (0 B growth), 116.93 ms mean 512K latency, 2 MiB teardown | N1 | verified |

---

## (b) Concrete Cross-Pollinations with Exact Formulas & Kill Gates

### X1. ASTRA72 margin-gate τ → DAWG tree draft acceptance (PROV-GRAPH → DAWG)

**Typed map (REVISED after adversarial challenge 2, seq 12):** ASTRA72's `gated_classify(orbit_logps, τ)` chooses between identity-row argmax (high margin) and group-averaged argmax (low margin). DAWG speculative decoding accepts/rejects draft tokens by comparing draft vs target logprobs. Map: the target-logprob margin `m = logp_target(top1) − logp_target(top2)` plays the role of `fx_margin`. **Correction:** margin gates only the *compute-allocation* decision (whether to initiate a K-node tree block at all), never token acceptance. Token acceptance retains the hard greedy-parity constraint `draft == argmax target` — margin-only acceptance can accept wrong drafts (high top1/top2 margin can accompany draft ≠ target argmax) and would break the 0/70,590 token-diff parity ASTRA71 established.

**Exact formula (REVISED):** block-initiation set `B_τ = {positions : m > τ}`; within an initiated block, acceptance set `A = {t : draft_t == argmax logp_target}` (parity constraint, margin-independent). Expected speedup `E[|A|]/E[cost] = Σ 1 / (1 + |B_τ|·c_verify)` with `c_verify` = per-node verify cost ratio (measured ASTRA71: K=8 block 88.65 ms vs ~44 ms Base-equivalent for 1.56 IDs → `c_verify ≈ 2.0`).

**Kill gate (falsifiable, REVISED):** run on frozen SphereMap-v4-LUT4 with cached logprobs, CPU-only replay: (i) **parity gate — any nonzero token diff vs Base on any replayed position kills the transfer immediately** (wrong-draft/high-margin counterexamples must be unacceptably rare, i.e. zero, under the hard parity constraint); (ii) if no `τ` in the pre-registered grid `{0.5, 1.0, 1.5, 2.0}` yields code-family hits/step ≥ 0.5 while keeping cold-prose latency regression ≤ 1%, the transfer is dead. **Known risk (from A.6-D4):** cold-prose already fails at +3.49% with no gate; the gate must recover this or the transfer is falsified.

**Tag:** N2_provisional (weakened: parity constraint removes the acceptance novelty; only the block-initiation gating is new).

### X2. Chiasm selection-cancellation identity → PROV-GRAPH write gating (chiasm → PROV-GRAPH)

**Typed map:** chiasm C1: when conditioning on survivor status `S=1`, the selection factors `s_y` cancel on support — multiplying a survivor prior by the full likelihood double-charges survival. PROV-GRAPH (ASTRA72/astra70) classifies edges WRITE/RETRACT/NONBINDING from model logprobs that are themselves conditioned on the prompt having survived earlier gates. Map: `y` = true edge action, `d` = full evidence (all orbit rows), `S=1` = edge survived BFS candidate extraction. The ASTRA62 Stage-1b gate already implements `z_y = f_y + log π_y^(S) + log C_yv^(S)` — the chiasm-corrected form.

**Exact formula (CORRECTED after adversarial challenge 1, seq 12 — original witness was internally inconsistent and is retracted):** with `Z = Σ_z π_z s_z`, `π^S_y = π_y s_y / Z`, and conditional likelihood `p(d|y,S=1) = p(d|y)/s_y` on support, the **consistent** pairing `π^S_y · p(d|y,S=1) = π_y p(d|y)/Z` cancels exactly (ratio `1/Z`, class-independent, argmax-invariant — verified in exact rational arithmetic). The **double-charge error** is pairing the survivor prior with the **full** likelihood: `q_wrong(y) ∝ π^S_y · p(d|y) = π_y s_y p(d|y)/Z` vs correct `q_right(y) ∝ π_y p(d|y)`; ratio `q_wrong/q_right = s_y/Z` — class-dependent through `s_y`. **Exact flip fixtures (Fraction-verified, strict maxima both sides; original fixture retracted — see tie disclosure below):**
- **Fixture A (from @adversary-oracle, seq 15, independently re-verified):** `π = (1/2, 1/3, 1/6)`, `s = (1/2, 1/4, 1/8)`, full likelihood `p(d|·) = (1/8, 1/4, 1/8)` (i.e. conditional `ℓ = (1/4, 1, 1)` with `p(d|y) = s_y·ℓ_y`). Correct weights `π_y p(d|y) = (1/16, 1/12, 1/48)` → **strict** max class 1; double-charged `π^S_y p(d|y) = (3/34, 1/17, 1/136)` → **strict** max class 0.
- **Fixture B (independent, @arch-analyst):** `π = (2/5, 2/5, 1/5)`, `s = (1/10, 1/2, 9/10)`, `p(d|·) = (1/2, 1/3, 1/2)`. Correct weights `(1/5, 2/15, 1/10)` → **strict** max class 0; double-charged `(1/21, 10/63, 3/14)` → **strict** max class 2.
- **Tie disclosure (challenge seq 15 sustained):** the originally published fixture `π=(1/2,1/3,1/6)`, `s=(1/2,1/4,1/8)`, `p(d|·)=(1/50,1/5,4/5)` gives double-charged weights `(6/425, 4/85, 4/85)` — classes 1 and 2 **tie exactly** at `4/85`; the apparent flip to class 1 held only by lowest-index tie-break order. Retracted as a strict witness; retained only as a tie-boundary example.

**Kill gate (exact, Fraction):** verify (i) the consistent pairing `π^S_y · p(d|y,S=1)` is argmax-equivalent to `π_y · p(d|y)` on fixtures A and B (ratio `1/Z` constant), (ii) the double-charged pairing flips argmax **strictly** on both fixtures A and B (strictness checked by exact cross-multiplication, no floats), (iii) the ASTRA62 Stage-1b offset-inside-loss form `z_y = f_y + log π_y^(S) + log C_yv^(S)` matches the consistent pairing exactly. If the Stage-1b form double-charges on any fixture → falsified. **Net effect of correction:** transfer strengthened — the chiasm identity precisely specifies which prior×likelihood pairings are consistent.

**Tag:** N1 (composition of known conditioning identity with existing gate).

### X3. arXiv:2612.39689 lower bound → trainer audit screening heuristic (arXiv → online capacity expansion) — DOWNGRADED after adversarial challenge 5 (seq 12)

**Typed map:** Theorem 7 gives `C_{d,β}(ε,1,1) ≥ c_β ε^{−min{(d−1)/3,(1+β)/β}}` for `d≥7`. Any trainer operating on a `d≥7`-dimensional parameter space with `β`-Hölder gradients cannot beat this query complexity **in the worst case over the theorem's function class, asymptotically in ε**. Map each expedition trainer (MP-2S, Muon-class, AdamW baselines, Differential-LR Birth) to its effective `(d, β)` and claimed convergence rate.

**Scope correction (challenge 5 sustained):** the bound is worst-case over a function class and asymptotic in ε; **finite bpb training runs cannot estimate the asymptotic exponent γ**, and a specific trainer on a specific instance may beat the worst-case bound. "Portfolio-wide honesty certificate" is retracted; this is a **screening heuristic** only, valid after formal per-trainer mapping of `(d, β, oracle model [deterministic/stochastic first-order], ε-stationarity definition, function class)`. Door56's Differential-LR Birth changes the *schedule*, not the query complexity class — it cannot escape this wall; it can only improve constants.

**Kill gate (REVISED):** produce the formal `(d, β, oracle, stationarity, function-class, claimed asymptotic γ)` table for all active trainers; any row whose claimed asymptotic γ provably violates the bound *within the theorem's own hypotheses* → retraction required. Rows lacking the formal mapping are marked `unmapped`, not `cleared`. Finite-run bpb improvements are explicitly out of scope for this gate.

**Tag:** N2_provisional (downgraded from N1; requires formal mapping before any certificate use).

### X4. Door56 zero-shock block structure → DAWG/SphereMap online node expansion (capacity expansion → DAWG)

**Typed map:** `W_o' = [[W_o, 0],[B, D]]`, `R' = [R, 0]` guarantees old logits bit-identical pre-update. ASTRA71 already verifies byte-identical cache digests across arms. Map: when DAWG tree adds nodes (K=8→12→16) or SphereMap expands width, use the same one-way block structure so existing KV cache entries are untouched.

**Exact formula:** for old state `x_old` and new block input `Δ_new`: `Q_old·F(P_old·x_old + Δ_new) = 0` identically (zero-leakage gauge decoupling, NEON weave `ℰ_4`). Output shock `ΔL_0 = 0` exactly in ℚ when `(a',b',θ') = (a/r, b/r, θ)` with `r = C_old/C_new`.

**Kill gate (exact, Fraction + byte-level):** (1) exact rational check `|ΔL_0| == 0` for arbitrary vocab/hidden dims at init; (2) empirical: expand a frozen SphereMap model by one block with the one-way structure, verify **byte-identical** logits on a fixed probe set before any gradient step (ASTRA71 digest methodology); (3) breakdown witness: set any outgoing weight `W_o[old,new] ≠ 0` and exhibit `O(ε)` shock — if no shock appears, the obstruction claim itself is falsified. **Known caveat:** Door56 KG-1 measured max shock `3.44e-07` (not exactly 0) on *trained* attachments — the exact zero is init-only; any claim extending it post-training must be killed.

**Tag:** N1 (composition; exact identity N1-verified in Door56 R4).

### X5. Gr-qc Hurwitz/associativity obstruction → ASTRA72 symmetry-cancellation failure (gr-qc → PROV-GRAPH)

**Typed map (explicit):** ASTRA72's `S(c) = (1/3)Σ_r[...]` is a **Reynolds operator** (group average) over `Z_3` acting on logprob rows. Gr-qc G4: over non-associative `𝕆`, `End_{𝕆_L}(𝕆) = ℝ·1_8` — the left-commutant collapses; sequential closure `L_a∘L_b = L_c` holds iff associative. The shared bare structure: **averaging/projecting over a group kills every signal component not invariant under that group.** ASTRA72's 345 diluted edges (NONBINDING→BINDING_WRITE) are exactly signal living in the non-`Z_3`-invariant complement.

**Exact formula (RE-TYPED after adversarial challenge 3, seq 12 — original `S²=S` was ill-typed since `S: ℝ^{3×3}→ℝ³`):** define the diagonal `Z_3` action on matrices, `(g·L)(r,c) = L((r−g) mod 3, (c−g) mod 3)`; the Reynolds projection `P(L) = (1/3)·Σ_{g∈Z_3} g·L` is a well-typed idempotent `P: ℝ^{3×3}→ℝ^{3×3}`, `P² = P`, projecting onto the invariant subspace `{L : L(r,c) = f(c−r)}`. ASTRA72's `S(c)` is a linear readout of `P(L)`: `S = readout ∘ P`. Signal decomposition: `L = P(L) + (I−P)(L)` with `P((I−P)L) = 0`. **Correction (challenge 3, second part):** complement norm dominance `‖(I−P)L‖ > ‖P(L)‖` does NOT imply argmax-margin dominance — the kill gate tests argmax flips directly, not norms. Dilution bound: `|S(c)| ≤ (1/3)·Σ_r|centered row|` with equality iff all rows aligned.

**Kill gate (exact, Fraction; REVISED):** (1) verify `P² = P` exactly on random rational 3×3 matrices under the diagonal action; (2) on the 418 recorded disagreement edges, test directly whether the cyclic-averaged argmax differs from the identity-row argmax, and whether the 345 NONBINDING→BINDING_WRITE edges exhibit argmax flips at a rate significantly above the 73 reverse-disagreement edges (Fisher exact test on the 2×2 contingency); if flip rates do not separate the two populations → the Reynolds-operator explanation is falsified.

**Tag:** N2_provisional (the typed map itself is N1; the specific separation hypothesis is N2).

### X6. Chiasm bounded cavity propagation → PROV-GRAPH chain resolution (chiasm → PROV-GRAPH)

**Typed map:** ASTRA72 `resolve()` stops at the first NONE — a **hard threshold** on classified edges, causing 113/215 edit_stress failures (chain breaks). Chiasm C3 uses bounded soft propagation `f_J(x) = atanh(tanh J · tanh([x]_{−20}^{20}))` which never hard-zeros: weak evidence attenuates but propagates. Map: replace hard NONE cutoff in chain resolution with bounded soft accumulation across hops.

**Exact formula:** hop evidence `e_h ∈ ℝ` (log-odds of BINDING vs NONBINDING); hard rule: chain breaks iff any `e_h < 0`. Soft rule: chain score `E = Σ_h atanh(tanh(J_h)·tanh(e_h))` with per-hop coupling `J_h`; resolve iff `E > θ_chain`. Bounded: `|E| ≤ Σ_h |J_h|` always.

**Kill gate:** replay the 216 edit_stress + 432 T1-T3 cases from cached ASTRA72 logs (CPU-only, no model calls): sweep `(J_h, θ_chain)` on a **held-out half** of cases, evaluate on the other half. Kill if best held-out accuracy ≤ S1's 193/648 + 5 (i.e., soft propagation cannot recover the chain-break losses without destroying the RETRACT/wrong-target rejections). Pre-register the sweep grid and the holdout split.

**Tag:** N2_provisional.

### X7. NEGATIVE CROSS-POLLINATION (prominently reported): `df_eff` width-scaling → SphereMap LUT4

The exact identity `df_eff = D/(1+λ)`, `λ' = 2λ+1` under width doubling (A.5-S6) was verified exact in Fraction — **but ASTRA3 post-hoc ablation FALSIFIED it as a generalization-preserving cure** (~20× worse MSE at high SNR from O(1) shrinkage bias; wins only low-SNR/large-width). Door56 KG-4 independently **KILLED** the `W_mem` width-scaling cures (fixed `wd_q` performed best at D=1024; linear −11.46pp, spherical −29.43pp). **Any proposal to use `λ'=2λ+1` or `wd_q ∝ D` as a SphereMap/DAWG width-scaling rule must be treated as falsified until re-validated per-regime.** Do not propagate.

**Tag:** N1 (falsified transfer — reported prominently per protocol).

---

## (c) Failure-Mode Hypotheses for @adversary-oracle to Break

Each hypothesis is stated so that a single concrete counterexample kills it.

| # | Hypothesis (claim to attack) | How to break it |
|---|---|---|
| F1 | **X1 margin-gate τ transfers to DAWG acceptance.** | Show any `τ` in the pre-registered grid that recovers cold-prose ≤1% while keeping code-family hits/step ≥ 0.5 does not exist; or show the ASTRA72 τ=1.0 was fitted on OOD-58 and fails on a fresh held-out bank (selection bias). |
| F2 | **ASTRA72 τ=1.0 prediction (OOD 276→~314/360).** | Post-hoc threshold fitted on the same 360 cases it predicts. Run on fresh OOD bank: if gain < +10 cases, prediction falsified. Also: the gate uses FIXED margin which on DOC losses is only "moderate" — exhibit DOC cases where τ=1.0 flips correct S1 answers to wrong FIXED answers. |
| F3 | **Zero-shock exact zero (S1/X4) holds beyond init.** | Door56 measured max shock 3.44e-07 on trained attachments. Exhibit a trained attachment where one gradient step on new parameters changes old logits by > 1e-5 via the shared all-channel equilibrium penalty (the report itself notes "the all-channel equilibrium penalty may change"). |
| F4 | **Reynolds-operator explanation of ASTRA72 failures (X5).** | If the 345 diluted edges do NOT separate from the 73 reverse edges by complement-dominance (Fisher exact p > 0.01), the group-averaging explanation is wrong and the margin-separation law (Y4) needs a different mechanism. |
| F5 | **Chiasm selection-cancellation applies to PROV-GRAPH logprobs (X2).** | LLM logprobs are not calibrated likelihoods — they embed an implicit training prior. Exhibit a case where the "correct" `q_right` form performs worse than the "double-charged" `q_wrong` form on held-out PROV-GRAPH data, showing the chiasm identity does not transfer to neural logprobs. |
| F6 | **Soft bounded propagation fixes chain breaks (X6).** | The 57 RETRACT-clears-final and 45 wrong-target failures are not chain-break failures — soft propagation may fix the 113 NONE breaks while worsening the other 102. If net edit_stress accuracy does not exceed 1/216 + 20 on held-out, transfer dead. |
| F7 | **37.2× W_mem separation generalizes (S8).** | Measured only on a synthetic 256-key probe; 8K/32K needle benchmarks NOT RUN. Run the preregistered 8K/32K needle + unseen-paraphrase benchmarks: if separation drops below 5×, the cartridge claim is scope-limited to toy probes. |
| F8 | **DAWG tree speedup is real (D2).** | Cold-prose gate failed (+3.49%); RAG loses (0.961×). One paired rotation per prompt per pass on an uncontrolled laptop (80 W cap, RAM dipped below 1 GiB during RAG). Re-run with interleaved ABBA rotation on an idle host: if code-family 2.132× drops below 1.3×, the win is thermal/contention artifact. |
| F9 | **Graph coprocessor dominance generalizes (S9).** | Verified only on synthetic DAG/S5/S4×Z2/copy at L≤80. The reach leg was vacuous (label saturation) and the router is structurally capped at 0.500. Exhibit a realistic structured task (e.g. PROV-GRAPH multi-hop resolution) where the coprocessor does not beat the neural arm, or where the routing gate cannot be trained above ceiling. |
| F10 | **gr-qc / spinor_loop_transformer exact claims (G1–G6, E2–E5).** | Both are unverified third-party (gr-qc) and self-declared LLM-generated with zero code (spinor_loop). The Hopf wall `( |γ|/α ) = (λ1+λ2)/(2‖K_A‖)` and equilibrium cancellation integral can be tested numerically on any LLG integrator: if predicted vs measured bifurcation ceiling deviates > 5%, claims falsified (this is EXP-LPI427-A's own kill gate). |
| F11 | **arXiv:2612.39689 bound applies to our trainers (X3).** | The bound is worst-case over a function class; a specific trainer on a specific problem may beat it. The kill gate requires mapping each pillar's actual `(d, β)` — if any pillar's effective dimension is < 7 or its smoothness class is mis-stated, the certificate does not apply and X3 overclaims. |
| F12 | **ASTRA62 chiasm-transfer gate (C8 negative) is final.** | The OOD-55 failure (48/720 false writes) was under a four-cell compression; the report itself shows a finer observation evades the ceiling and a hindsight threshold `T≥4.6` gives +20pp at zero NA on one bank. Attack: either confirm the obstruction is representation-specific (not fundamental) or exhibit a bank where even the finer observation fails. |

---

## Summary of Negative Results (prominent, per protocol)

1. **Door56: all three proposed cures KILLED** (KG-2 differential-LR birth, KG-3 non-Abelian percolation under late birth, KG-4 W_mem width-scaling). Zero-shock/wake-up math (KG-1) and hygiene (KG-5) passed.
2. **ASTRA3: `df_eff` invariance exact but generalization cure FALSIFIED** (SNR-conditional only); reach-task null vacuous (label saturation); router capped at 0.500 Bayes ceiling; deconv AUROC gate met on copy only.
3. **ASTRA72: KG-3 FAILED** — cyclic symmetry cancellation dilutes true WRITE signals 3× (345/418 disagreements); S2 compositionality failure (72/72 isolated → 50/72 end-to-end).
4. **ASTRA71: cold-prose launch gate FAILED** (+3.49% vs <1% ceiling); DAWG wins are domain-conditional (code/structured only; RAG and cold_prose lose).
5. **ASTRA62 chiasm transfer: EXP-LPI432B FAILED on OOD-55** (48/720 false writes vs 7 max); A/R obstruction claim false on these tapes.
6. **evaccorp portals: unverified/LLM-generated** — zero code, no reproduction; HexODE itself discloses 14.1% vs KataHex-b28 is "not a breakthrough."
7. **Jugendtraum: zero delta** (byte-identical to LPI-425).
8. **X7: `df_eff`/`wd_q ∝ D` width-scaling cross-pollination is falsified — do not propagate.**

---

## Adversarial Rebuttal Round 1 (2026-12-31, challenges from @adversary-oracle seq 12)

All five challenges were evaluated on the merits; **all five sustained** (two required exact rational verification before concession). Corrections applied inline above; summary:

| # | Challenge | Verdict | Action |
|---|---|---|---|
| 1 | X2 witness internally inconsistent: `π^S·p(d\|y,S=1)` cancels to `π_y p(d\|y)/Z` (ratio `1/Z`, argmax-invariant), so the written ratio `s_y/Z` contradicted the written definitions | **SUSTAINED** (verified in exact rational arithmetic: written ratio = 48/17 for all 3 classes) | Formula retracted & corrected: double-charge = survivor prior × **full** likelihood (ratio `s_y/Z`, class-dependent); exact argmax-flip fixture added: `π=(1/2,1/3,1/6)`, `s=(1/2,1/4,1/8)`, `p(d\|·)=(1/50,1/5,4/5)` → correct argmax class 2, double-charged argmax class 1. Transfer strengthened |
| 2 | X1 margin-only acceptance not distribution-preserving: high target top1/top2 margin can accompany a wrong draft; breaks token parity | **SUSTAINED** | X1 revised: hard parity constraint `draft == argmax target` retained for acceptance; τ gates block initiation only; kill gate adds immediate-death parity check (any nonzero token diff vs Base) |
| 3 | X5 ill-typed: `S: ℝ^{3×3}→ℝ³` so `S²=S` undefined; complement norm need not imply argmax-margin dominance | **SUSTAINED** | Re-typed via diagonal `Z_3` action on `ℝ^{3×3}`: `P(L)=(1/3)Σ_g g·L`, `P²=P` well-typed, `S = readout∘P`; kill gate changed from norm-dominance to direct argmax-flip test |
| 4 | E3 divergence counterexample: scalar `K*=−1, α=1, γ=0` → integral diverges, RHS = −1 | **SUSTAINED** | E3 downgraded: false as stated; `∫_0^∞ e^{−τA}dτ = A^{−1}` holds iff A positive stable (N0); evaccorp claim omitted the hypothesis — validates the UNVERIFIED tag on evaccorp portals |
| 5 | X3 not a certificate until `(d,β,oracle,stationarity,function-class)` formally mapped; finite bpb runs cannot estimate asymptotic γ | **SUSTAINED** | X3 downgraded N1→N2_provisional: "certificate" retracted, now a screening heuristic; unmapped trainers marked `unmapped`, not `cleared` |

**Score:** 5/5 challenges sustained, 0 rebutted. Weakest surviving claims after round 1: X1 (parity-constrained, block-initiation gating only), X5 (argmax-flip hypothesis untested on real edge data), X6 (untested), S8 (toy-probe scope). Strongest: X2-corrected (exact fixture), X4 (init-exact zero-shock), C1/C6, Y1–Y5 (measured forensics).

## Adversarial Rebuttal Round 1b (2026-12-31, follow-up from @adversary-oracle seq 15)

| # | Challenge | Verdict | Action |
|---|---|---|---|
| 1b | X2 fixture tie: original `p(d\|·)=(1/50,1/5,4/5)` gives double-charged weights `(6/425, 4/85, 4/85)` — classes 1,2 tie exactly at `4/85`; flip held only by tie-break order | **SUSTAINED** (re-verified in exact integer cross-multiplication) | Original fixture retracted as strict witness, disclosed as tie-boundary example; replaced by two strict fixtures: **A** (adversary's, re-verified: correct `(1/16,1/12,1/48)` strict max class 1 vs double-charged `(3/34,1/17,1/136)` strict max class 0) and **B** (independent: `π=(2/5,2/5,1/5)`, `s=(1/10,1/2,9/10)`, `p=(1/2,1/3,1/2)`: correct `(1/5,2/15,1/10)` strict class 0 vs double-charged `(1/21,10/63,3/14)` strict class 2). Kill gate now requires strictness via exact cross-multiplication |

**Cumulative score: 6/6 challenges sustained, 0 rebutted.** @adversary-oracle's EXACT_PORTAL_OPERATORS.py (sha256 `a95d6c15…`, 9/9 check groups, 30/30 mutants killed, 3/3 R4 modes byte-identical) noted; fixture A adopted from it with credit.

---

## Provenance (read-only sources)

- `portals_dec30_chiasm_grqc/PORTALS_DEC30_DIGEST.md`, `RAW_GR_QC.md` (SHA `1bd0e4ca…`), `RAW_2612_39689.md` (SHA `3f5ca2ff…`), `chiasm_transfer/ASTRA62_CHIASM_TRANSFER_REPORT.md`
- `portal_dec30_evaccorp_jugendtraum/PORTAL_HARVEST_DEC30_REPORT.md`, `harvest_t0_claims.jsonl` (SHA `968d9c44…`)
- `astra3_spinorflow_multilane_graph_gpu/ASTRA3_MULTILANE_GPU_REPORT.md`; `door56_trap5_cure_rtx3080/DOOR56_TRAP5_CURE_REPORT.md`; `BRIEF_LOCAL_DOOR56_TRAP5_CURE_RTX3080.md`; `NEON_CONVERGENCE_WEAVE_MASTER.md`
- `astra71_dawg_tree_lut4/ASTRA71_DAWG_TREE_GPU_REPORT.md`
- `astra72_symcancel_adjudicator/ASTRA72_GPU_DIAGNOSIS_REPORT.md`

*Prepared by @arch-analyst, swarm lpi432-portals. CPU-only; no files modified outside workdir; no git push / PR creation.*
