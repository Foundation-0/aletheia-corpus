# SOP-25 × SOP-27 | Quantization transfer and the three frozen decisions

**Keep Gemma B3 and Dory v1. LFM3 M2 remains the shipped v2.** The Gemma LUT tie is real. The fused lookup defect did not affect these scores. The NLL weight changed which norm was tested. Its effect on ARC-C relative to the untested KL winner remains unknown.

CPU only, `CUDA_VISIBLE_DEVICES=""`. I verified all 29/26/47 freeze entries for strikes 20/22/23, the S20 evaluation file hashes, S23 A/B3 replay against S17, and S23 cold +R equality on 176/176 logit blocks (max difference 0). All seven S23 curve files are complete despite the earlier report.
Paths below use `Snn` for `../gpu_strikenn_*/deliverable/`, JSON under `results/`, and S23 by default. S23 freeze SHA-256 `5b150fb664d9c171c92fece3899f3f050388657eeb7adf0a5988a85590919ced`.

## A · Strip the labels before transferring the operator

In `repo_math/`, Pnn links to `papers/nn_*/main.tex`. Lean filenames are unique under `lean_bundle/`. For the cited Lean results the trust boundary is the specific arithmetic lemma. For example, the hand-rolled Gram determinant recurrence in `RootSublatticeDeterminantFloor.lean:192–200` needs the paper’s identification with a root basis. I inspected the verifiers and ran independent CPU tests on the quantization side.

| Operator and source | Verdict | Typed map or failed hypothesis |
|---|---|---|
| Projected radius theorem, [P24:519–530](repo_math/papers/24_arithmetic_whitney_numbers_resonance_arrangement_and_root_lattice_bounds/main.tex#L519), `ProjectedLatticeCoveringBounds.lean:104–130` | STRUCTURAL_OBSTRUCTION | Requires nearest points of the infinite lattice P_W ℤʳ for rational W ⊆ 1⊥, dim d. Squared radius ≤ min((r²−1)/(12r), d/6). Signed H₆₄/8 is full rank. Its output need not sum to zero. A scaled finite alphabet lacks lattice closure. |
| Partition radius theorem, [P30:102–119,131](repo_math/papers/30_robin_bessel_splines_cosine_cylinders_and_27q_gates/main.tex#L102), `PartitionCoalescenceAndPipage.lean:114–118,153–156` | STRUCTURAL_OBSTRUCTION | Lπ consists of block constants nⱼ/pⱼ with integer nⱼ summing to zero. The ¼Σ1/pⱼ bound needs this coupling. Sharing one scale leaves 64 independently indexed coordinates. |
| Determinant theorem, [P24:493–510](repo_math/papers/24_arithmetic_whitney_numbers_resonance_arrangement_and_root_lattice_bounds/main.tex#L493), `RootSublatticeDeterminantFloor.lean:152–156` | STRUCTURAL_OBSTRUCTION | det² ≥ c+1 requires a rank-c integral sublattice of Aᵣ₋₁. Covolume alone cannot price distortion or a continuous scale. |
| Same three results on SiliQuant's lattice toolkit | EXACT_TRANSFER | Helmert isometry, r=n+1, W=1⊥ gives `Astar(n)`. Singleton partition gives `An(n)`, also the determinant equality case. Unit-scale nearest-point bounds apply through successful round trips only. See tests below. |
| Difference cover, [P03:172–180](repo_math/papers/03_coalescence_fibring_and_tomography/main.tex#L172), `HarmonicCoalescence.lean:205–208` | STRUCTURAL_OBSTRUCTION | q queries × b landmarks must realize w distinct differences, w≤qb ⇒ 4w≤(q+b)². One nibble directly indexes a centroid. No pair-difference coverage budget exists. |
| Volterra–Jensen theorem, [P14:71–95,143](repo_math/papers/14_volterra_jensen_kangaroo_and_compacted_simt/main.tex#L71), `VolterraKangarooAndCompactedGPUCore.lean:398,562–566` | STRUCTURAL_OBSTRUCTION | √(3π/8) lower-bounds K_avg for uniform offsets in the m=2 continuum Poisson model for bounded-interval discrete-log walks. The 256-entry interpolated inverse CDF samples a distribution. Neither quantity measures reconstruction or maps a nibble to a level. |
| Bellman, [P09:145–155](repo_math/papers/09_variational_rejection_kangaroo_and_jump_oracle/main.tex#L145), `VariationalKangarooAndJumpOracleCore.lean:1249–1261` | STRUCTURAL_OBSTRUCTION | 41/50 belongs to a staged rejection objective with field cost ratios I/M=3, S/M=.85. No equivalent objective for GEMV throughput, shrinkage or activation sparsity. The Python search uses a 100-bin grid. |
| Three passes, [P14:184–186,214–221](repo_math/papers/14_volterra_jensen_kangaroo_and_compacted_simt/main.tex#L184), `VolterraKangarooAndCompactedGPUCore.lean:585–605` | STRUCTURAL_OBSTRUCTION | Dense dequant+GEMV has no conditional second test or skipped commit. The field-operation speed ratio cannot predict CUDA time. |
| Index compaction alone, [P14:184–186](repo_math/papers/14_volterra_jensen_kangaroo_and_compacted_simt/main.tex#L184) | EXACT_TRANSFER | For a sparse mask defined by aᵢ OR bᵢ, partition indices by a, test b only on rejects, scatter accepted IDs once. Requires independent writes or restored order. All 65,536 pairs of 8-bit masks matched the direct union without duplicates on CPU. Kill on any missing, extra or repeated ID. No latency claim. |
| Walsh–Fejér prefix lemma, [P21:252–265](repo_math/papers/21_above_depth2_tc03_division_dags_and_all_order_roabp/main.tex#L252) | EXACT_TRANSFER | For the unsigned fixture take b=6, L=2, x=8·1_[0,2). Then Hx/8=64·hat(1_[0,2)). Non-DC ℓ₁ in paper units is 31/32 ≤ 13/6. The proof's coefficient formula gives the zeros. The inequality alone cannot count them. |
| Projective two-shell theorem, [P37:464–469,540–554](repo_math/papers/37_secant_vpips_projective_walsh_solinas_carry/main.tex#L464), `ProjectiveWalshTwoShell.lean:32–37` | STRUCTURAL_OBSTRUCTION | Needs the finite-field trajectory matrix of rank 2²ᵏ−1 and extra high-shell orthogonality. For k=3, C(7,3)=35 is a subspace dimension, not a count of nonzeros. The fixture’s DC and weight-1 terms lie outside shells 2,3. |
| Dyadic ANF, [P37:672–685](repo_math/papers/37_secant_vpips_projective_walsh_solinas_carry/main.tex#L672), `DyadicShellTruncation.lean:231–247` | STRUCTURAL_OBSTRUCTION | Degree ≤ min(k,ℓ−1) requires 2^ℓ=0 in the coefficient ring. Four bits encode indices, not arithmetic mod 16. Even the integer fixture becomes identically zero mod 2 and retains both values mod 4. |

**Lattice kill gate.** In `~/Projects/siliquant/lattice/lattices.py:5–10,143–184,267–293`, I tested q=16, n=3,63,64, 256 normal vectors per n (seed 17) plus hⱼ=(2j−r+1)/(2r), j=0…r−1, in Helmert coordinates. Reject any non-overloaded squared error above the bound by >10⁻⁹, wrong det²(An)=r or missed Astar deep-hole equality. All passed.
At n=64 the squared-error bounds are 352/65 for Astar and 65/4 for An. The negative control 100G₀ overloaded both and exceeded both bounds. For SphereMap fixed codes c and rotated x, minimizing ‖x−sc‖² gives s=⟨x,c⟩/‖c‖² before rounding (`S20/lut4.py:189–201`). This does not solve the activation-weighted refit.

**Cancellation kill gate.** The unnormalized sum at u is 1+(−1)^(u mod 2). More generally distinct orthogonal ±1 columns agree on exactly half the rows. Flipping one input sign swaps the halves. Reject any count other than 32 zeros for equal-magnitude pairs. All 4,032 signed H64 cases passed, as did all 63 prefix bounds. SiliQuant's separate Sloane H16 gave 8 zeros for all 120 column pairs (`siliquant/codecs/sloane_had16.py:11–31,122–128`).
For SphereMap, the midpoint rule sends each zero to code 7 (−263/2048 before scaling). Deterministic odd decoding requires Q(0)=0, impossible for Gaussian16 at nonzero scale. This is independent of the LUT argument defect (`../portal_enuminous/SOP27_WHY_PEEL_DECODE_FIBER_LINEAGE.md`, S1–S2).

**Python source checks** under `repo_math/verifiers/`
- `verify_coalescence_fibring_and_tomography.py:224–231`, `verify_resonance_whitney_root_lattices.py:632,854–865`, `verify_robin_bessel_cosine_cylinders_27q.py:420–470`
- `verify_volterra_kangaroo_and_compacted_gpu.py:148–191`, `verify_variational_kangaroo_and_jump_oracle.py:169–189`
- `verify_above_depth2_tc03_division_dags_roabp.py:1449–1466`, `verify_secant_vpips_projective_walsh_solinas.py:728,1036–1044`

## B · Gemma's frozen choice and the counterfactuals

Recomputed from `test_0…3.json` for all 19 arms. Split order is Wiki 2K, Wiki 16K, GSM8K, ARC-C. The pool weights 22,528 targets by (1,8,1,1)/11. “16K” totals 32 separate 512-target windows with reset context (`test.py:82–100`). This run cannot establish a 16K dependency effect.

| Arm | Hyper KL | Wiki 16K KL | ARC-C KL | Pooled KL | PPL in split order | KL wins vs A / B3 out of 56 |
|---|---:|---:|---:|---:|---|---:|
| B3 | .04411235 | .05022920 | .04063444 | .047152055 | 83.95 / 69.25 / 11.99 / 23.38 | 55 / 0 |
| J_local_80 | .04464249 | .05028346 | .04169264 | .047066629 | 82.35 / 68.29 / 11.86 / 23.19 | 53 / 26 |
| +R | .04449973 | .05019669 | .04213177 | .047036327 | 80.53 / 66.65 / 11.87 / 23.31 | 53 / 22 |
| J_local_90 | .04482096 | .05035580 | .04026505 | .047079529 | 82.47 / 67.99 / 11.84 / 23.10 | 55 / 24 |
| GS_local_80 | .04480185 | .05035876 | .04055777 | .047087608 | 82.49 / 68.25 / 11.86 / 23.17 | 55 / 27 |

**Yes, both unrefitted alternatives beat B3 on ARC-C, pooled KL and all four PPLs.** Both lose hyper KL, Wiki 16K KL and the 48-win B3 gate. J90 (J_local_90) lost the hyper screen to J80 (J_local_80). GS80 lost selection. Neither can replace the frozen winner (`PROTOCOL.md:13–17`).
+R minus B3 split KL = (−.00160252, −.00003251, −.00090777, +.00149733). Pooling gives −.00011573. ARC-C contributes only 1/11, yet has a separate veto. Its score measures next-token fidelity over text, not multiple-choice accuracy.
ARC retention = (.047964776−.042131771)/(.047964776−.041692636) = **92.9986%**. The 99% retention floor imposed a KL ceiling of .041755357. Pooled retention was 100.2522% ≥99.3%. +R also failed hyper KL, wins vs A/B3 (54/48 required) and the B3 reflection (2 wins, zero required). The A reflection won zero. Both reflections keep the fitted norm and mirror scales only (`lock.py:55–65`).

**Where the loss arose.** J80 already added .00105819 ARC KL vs B3. +R added .00043914 more, worsening 6/8 windows vs J80. Window 0 alone contributes 75.6% of the total +R vs B3 excess. Against J80, +R changed PPL by −1.81985/−1.64365/+.00781/+.11959. Only the two Wiki wins survive the parent comparison.

Audit caveat — `audit.py:130,158` scores P3 with loss change >0 even though lower loss wins selection. P3 fails the four-PPL requirement under either sign. This diagnostic does not drive release.

### Did 0.05 NLL select the wrong readout?

`families.py:22–34`, `lock.py:28–40` and `selection.json` show that hyper KL chose family members and both selection metrics chose J80 among six. The eight hyper and eight selection windows each mix six prose and two code, with roles reversed from B3.
On selection, +R vs J80 gives ΔKL=−.00022690 and .05ΔNLL=−.00100380, hence Δloss=−.00123070. **Pure KL also prefers this +R** (.04243340 vs .04266030 and B3 .04297310). NLL did not flip this final comparison.

It **did** flip the 27-proposal hyper choice (`rank_norm.json`, zero-based). #21 (hinge .05, step 1, penalty .002) wins loss .23357891 with KL .04449973 and NLL 3.781584. #26 (.05, 1.5, .2) wins KL .04300059 with NLL 3.827927 and loss .23439696. The first crossover is λ=.03234818. #26 beats B3 on hyper KL but has no selection or test scores.
`norm.py:7–18,48–80,95–104` also builds .05 into the gradient and curvature. Reranking cannot reproduce a pure-KL fit. The softcap is 30 tanh(z/30) (`engine.py:100–101`).
I checked the hash-pinned J80 and +R tensors in `~/.cache/gemma-e4b-refit/`. All scales match, 2,365/2,560 BF16 norm entries change, and the best scalar α=⟨w,w′⟩/‖w‖²=.981440 leaves ‖w′−αw‖²/‖w′−w‖²=51.58%. A scalar rescaling misses substantial diagonal motion. Prose-specific overfit remains unidentified.

### Why the teacher target lost

On the same B3 trajectory the local residual target is W_f X_s−ŷ_s. J_dc adds W_f(X_t−X_s), asking the same scale basis to predict upstream drift from student inputs. The selected cross-validation ridge index changes on 305/343 projections (`sweep.py:51–76,98–110`, `sweep_J_{local,dc}.json`). Target and regularization move together.
I combined four long chunks by squared L2 and teacher energy, then target-weighted splits and averaged 42 layers (`curves.py:124–177`, `audit.py:11–29,74–101`). MSE uses common B3 inputs. Relative L2 follows each arm's trajectory.

| γ | Wiki 16K ΔKL, dc−local | Window 14 ΔKL (zero-based) | Other 31 mean | Pooled MSE, local → dc | Relative L2, local → dc |
|---|---:|---:|---:|---:|---:|
| 1 | +.000993 | +.047151 | −.000496 | .00244044 → .00256272 | .057711 → .058263 |
| .9 | +.003153 | +.107947 | −.000228 | .00244298 → .00256050 | .057440 → .058798 |
| .8 | +.000824 | +.049097 | −.000734 | .00244995 → .00255788 | .057718 → .058364 |

**One window reverses all three means.** At .9 it moves .062298→.170245. This sensitivity check leaves the registered means intact. Local wins MSE on 42/42 layers at each γ and has lower mean drift, also for chosen J80 vs dc90. No P5 inversion. P1 also fails because .9 vs 1 changes hyper KL by −.00022003 for J and +.00008739 for GS. At .9 the pooled GS/local Jacobi drift ratios are 1.00580 (0–23), 1.00975 (22–23) and .99996 (24–41), so P4 fails too.
For dc vs local at .9, Wiki 16K relative drift at KV producers 22–23 rises .07816→.08219 and at consumers 24–41 rises .06403→.06709. Layers reuse sliding/full KV from 22/23 (`engine.py:68–82`). These aggregate curves cannot locate the trigger inside window 14 or attribute it to KV sharing.

### T1 · Did fused PTX erase the custom tables?

**No.** `inputs.json` pins `~/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4/gemma4_lut4.py` (SHA-256 prefix `6d88c54d7a72`). Its fused function hardcodes levels at lines 52–70, reached only for 1≤m≤4 at 220–232. Larger LUT4 projections use `rows` → `_expand` → `tl.load(LUT+code)` → linear (76–94,104–117,217–218,241–243).
The recorded run used LUT-aware GPU expansion. `sweep.py:27–47`, `ridge.py:63–74`, `engine.py:120–125`, `test.py:157–174` and `curves.py:68–72` bind or read the levels. Test forwards use ≥512 rows and greedy batches all 16 prompts together (`test.py:52–79`). `binding.py:38–50` guards short custom reloads separately. Cold parity covered Gaussian +R only.

**Independent check.** I solved the 16×16 systems from `sweep_books.json` with rational arithmetic and replayed mirrorable FP16 rounding (`levels.py:48–92`). I verified the compared states against `selection.json` hashes and compared their tensor bytes. Global λ=1 pools 95 systems with odd symmetry. Maximum displacement .492154 outward FP16 ULP rounds every entry back to Gaussian.
All 343 scales, the ridge grid, all test rows and all aggregated curves match fixed. Global .01 changes 10/16 levels. Per-projection λ=1 changes 776/1,520 entries across 93/95 tables, λ=.01 changes 1,115 across 95/95. Each arm with changed levels differs from fixed on 176/176 logit block hashes.

**Separate the extra pass.** Fixed already worsens pooled KL vs J80 by .00092283. Per-projection 1 recovers .00019933 vs fixed, wins only the two Wiki splits and gains .00008035 hyper KL < .0002 required. Its pooled MSE improves .00244995→.00243620 vs J80 while drift rises .057718→.058135. Both penalties lose pooled KL to J80 (.04779013/.04756232). The additional scale pass accounts for more KL loss than the tables recover.

## C · Three architectures and the limit of the causal claim

| Frozen comparison | T1 prototype and control | T2 metric swap | T3 inversion or matched null | T4 certificate or unresolved cause |
|---|---|---|---|---|
| LFM3 conv+attention, PROMOTE_V2 | Jacobi M2 starts from S1 with A norm, 153 projections | KL wins 4/4 vs v1, PPL loses 4/4 | 56/56 vs A, 51/56 vs v1, mirror 0/56 | KL gains as points of A equal +5.606/+4.169/+4.476/+6.031. Architecture attribution unresolved. |
| Dory, KEEP_V1 | J85 starts at norm-fitted v1, with 202 LUT4 and 29 INT8 projections. Four visits to the middle 24 layers, 23 Gated DeltaProduct and six full attention layers overall | Local family SSE falls 9.95–24.74%, PPL wins 3/3, KL loses 3/3 | 7/24 vs v1, gains −2.104/−6.282/−2.197 points. Full attention drift also rises on all splits | Local improvement is insufficient. The effect of recurrence remains unmeasured. |
| Gemma transformer, KEEP_V1 | Same J80 hidden curves, only norm differs | ARC ΔNLL vs B3 −.003260, ΔKL +.001497 | Swap comparator to J80 and ARC ΔNLL becomes +.005145 | Norm increment measured. #26 rescue remains untested. |
| Gemma target | Same B3 inputs, different ridge choices | Local MSE and mean drift favor local | Removing one window flips all three means | Uniform degradation refuted. Source of tail error unresolved. |
| Gemma tables | Large batches bypass fused path | Lower MSE can coexist with higher KL | Fixed isolates scale polish, moving tables break equality | Rounding explains this tie. Short custom decode still needs hardware validation. |

Evidence includes S20 `selection.json`, `evaluation.json` and referenced arm files, `PROTOCOL.md:3,21`, `../SHIP_LFM3_V2_RECEIPT.md` relative to S20, plus S22 `decision.json`, `drift.json`, `PROTOCOL.md:17–19,41`. Dory split order omits Wiki 16K. Points = 100(KL_v1−KL_arm)/KL_A.

**Q1 · Exact law.** Fix teacher p. Let q and q′ be the softmaxes of final logits z and z+δ. Subtracting log normalizers yields ΔKL = ⟨q−p,δ⟩ + KL(q‖q′). The second term is the exact nonnegative higher-order remainder. Mean KL falls exactly when mean ⟨p−q,δ⟩ exceeds mean KL(q‖q′). The universal minimum is q=p, invariant to a constant logit shift.
The hidden assumption is that cutting local error preserves compensation. With e=ŷ_s−W_f X_s and u=W_f(X_s−X_t), squared error against the teacher is ‖e‖²+2⟨e,u⟩+‖u‖². Reducing ‖e‖ can erase cancellation (e=−u → 0). Dory’s first fit explicitly included upstream correction (`S16/sweep.py:50–55,72–76`). The cross-term’s size across models was not measured.

**Q2 · Erasure boundary.** At `test.py:115–125` only the two distributions and realized label y remain. ΔNLL−ΔKL = ⟨p−e_y,δ⟩. This signed term explains why fidelity and perplexity can move oppositely in either direction.

**Q3 · Dual test.** The combined objective KL + .05 NLL targets (p+.05e_y)/1.05 in distribution space (`norm.py:53–58`). A single unconstrained prediction cannot minimize both KL and label NLL unless p=e_y. This incompatibility permits, but does not force, a tradeoff on any finite split. The hinge affects proposal generation separately.

**Self-peel.** A universal architecture ranking is `FALSE_BEDROCK_SUSPECT`. Starting norms, codecs, fits, gates and corpus reuse differ. A teacher-target first pass also occurs in LFM3 and Gemma (`S18/factorial.py:18–37`, `S17/cascade.py:65–76`). Three decisions do not establish three independent replications of one intervention.

## Single next strike · Isolate the Gemma readout choice

Preregister one paired 2×2 on fixed J80. Independently set the NLL weight in the fit and in proposal ranking to 0 or .05. Keep the hinge grid, BF16 rounding and softcap fixed. Use zero hinge for the strict KL-only control. Include unchanged J80 and B3, reproduce #21/#26 on the original hyper set as controls, and freeze the KL-only candidate and all diagnostic arms before fresh disjoint evaluation in all four domains. Record per-window KL, NLL, entropy and scalar-only vs diagonal effects.

Reject the ranking explanation if #26 fails to beat #21 on fresh ARC KL. Test the fit effect separately at fixed ranking weight. Kill promotion on any original gate failure (`PROTOCOL.md:17`), including retention, reflection and window counts. Keep the old tests diagnostic. For a kernels hardening PR, guard custom m≤4 dispatch or port `S20/lut4.py:48–80`. Require fused/expand/oracle parity for all 16 codes under π(i)=(5i+3) mod 16 before shipping. No GPU run, PR or release was performed here.
