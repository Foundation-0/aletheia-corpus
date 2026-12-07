## 1. Terse 57-Theorem Matrix

Legend — Scope/proof basis is **statically verified by me**; axiom bucket is **REPORT-claimed** (`†`), not re-executed (read-only, no shell). `A0=[]`, `A1=[propext]`, `A2=[propext,Quot.sound]`. `dec`=kernel `decide`, `ω`=`omega`.

| # | Theorem | Scope/Axiom Profile | Status | Brief Verification Note |
|---|---|---|---|---|
|1|`H16_eq_kron_H4`|∀r,c:Fin 16 · dec · ≤A2†|SOUND|`h16Entry=(-1)^popcount(r&c)` ≡ H4⊗H4; 256 entries.|
|2|`H4_symm`|∀r,c:Fin 4 · dec · ≤A2†|SOUND|`parity4(r&c)` symmetric.|
|3|`H16_symm`|∀r,c:Fin 16 · dec · ≤A2†|SOUND|Same, 256 entries.|
|4|`H4_orthog`|∀r,c:Fin 4 · dec · ≤A2†|SOUND|H4H4ᵀ=4I₄, non-vacuous.|
|5|`H16_orthog`|∀r,c:Fin 16 · dec · ≤A2†|SOUND|H16H16ᵀ=16I₁₆.|
|6|`H16_orthog_left`|∀r,c:Fin 16 · dec · ≤A2†|SOUND|H16ᵀH16=16I₁₆, independent of #5.|
|7|`H4_involution_dyadic`|∀x:Vec4,r · dec+compose · ≤A2†|SOUND|Universal, not pointwise.|
|8|`H16_involution_dyadic`|∀x:Vec16,r · ≤A2†|SOUND|H16(H16x)=16x; feeds #53.|
|9|`H4_inner_scale4`|∀x,y:Vec4 · adj+ω · ≤A2†|SOUND|Via transpose adjoint lemma.|
|10|`H4_parseval_norm_sq`|∀x:Vec4 · =#9 x x · ≤A2†|SOUND|‖H4x‖²=4‖x‖².|
|11|`H16_inner_scale16`|∀x,y:Vec16 · ≤A2†|SOUND|Uses #6; genuine bilinear scaling.|
|12|`H16_parseval_norm_sq`|∀x:Vec16 · =#11 x x · ≤A2†|SOUND|‖H16x‖²=16‖x‖².|
|13|`perturbed_H4_not_orthog`|¬∀ · dec · ≤A2†|SOUND|R5 neg control: (0,0) flip breaks (0,1) entry; non-vacuous.|
|14|`Had163_orthog`|∀r,c:Fin 16 · dec · ≤A2†|SOUND|Hand-checked 30/120 mask-XOR weights all = 8 (rows 9–15 fully).|
|15|`Had163_orthog_left`|∀r,c · dec · ≤A2†|SOUND|Transpose side.|
|16|`Had163_parseval_norm_sq`|∀x:Vec16 · ≤A2†|SOUND|Via #15 + adjoint.|
|17|`hadToBitInt_one`|rfl · A0†|SOUND|(1−1)/2=0; no ediv ambiguity.|
|18|`hadToBitInt_neg_one`|rfl · A0†|SOUND|(1+1)/2=1 exact.|
|19|`bitToHadInt_zero`|rfl · A0†|SOUND|1−2·0=1.|
|20|`bitToHadInt_one`|rfl · A0†|SOUND|1−2·1=−1.|
|21|`bit_had_roundtrip`|h=1∨h=−1 · cases · ≤A2†|SOUND|Both disjuncts satisfiable; no truncation.|
|22|`had_bit_roundtrip`|b=0∨b=1 · cases · ≤A2†|SOUND|Inverse direction, non-vacuous.|
|23|`H16_signedRows_biject_RM14`|∀u:Fin32,j · dec · ≤A2†|SOUND|512 entries; +rows then −rows order matches `rm14Bit`.|
|24|`RM14_biject_signedH16Rows`|∀u,j · dec · ≤A2†|SOUND|Exact inverse, 512 entries.|
|25|`geoRefineMasks_eq_RM14`|∀u,j · dec · ≤A2†|SOUND|Literal 32-mask table ≡ RM(1,4) in natural index order.|
|26|`RM14_injective`|∀u,v · dec · ≤A2†|SOUND|32 distinct codewords.|
|27|`RM14_zero`|∀j · dec · ≤A2†|SOUND|u=0 → all false.|
|28|`RM14_xor_closed`|∀u,v,j · dec · ≤A2†|SOUND|GF(2) linearity via `fin32Xor`.|
|29|`RM14_weight_cases`|∀u:Fin32 · dec · ≤A2†|SOUND|wt = 0/16/8 exactly.|
|30|`RM14_weight_enumerator`|1/30/1 ∧ ∀w:Fin17 · dec · ≤A2†|SOUND|`Fin 17` covers weights 0..16 → complete, no gap.|
|31|`RM14_min_distance`|bound ∧ ∃witness · dec · ≤A2†|SOUND|d_min=8, witness u=1; non-vacuous.|
|32|`RM14_self_orthogonal`|∀u,v · dec · ≤A2†|SOUND|Even overlap; load-bearing for #39.|
|33|`Had163_row9_not_in_RM14`|∀u ∃j · dec · ≤A2†|SOUND|0x17E8 ∉ RM(1,4); separates Had.16.3 from Sylvester.|
|34|`LambdaA_RM14_zero`|witness · ≤A2†|SOUND|u=0,z=0.|
|35|`LambdaA_RM14_neg`|∀v · ω · ≤A2†|SOUND|z′=−z−b_u; no parity needed.|
|36|`LambdaA_RM14_add`|∀v1,v2 · ω · ≤A2†|SOUND|Carry term b(u1)&&b(u2), uses #28.|
|37|`BW16_zero`|witness · ≤A2†|SOUND|sum z=0 even.|
|38|`BW16_neg`|∀v · ω · ≤A2†|SOUND|Requires wt≡0 mod 4 (`RM14_weight_sum_mod4`).|
|39|`BW16_add`|∀v1,v2 · ω · ≤A2†|SOUND|Parity preserved via #32 — derived, not assumed.|
|40|`BW16_int_mul`|∀c:Int · induction · ≤A2†|SOUND|`ofNat` induction + `negSucc` via #38; full Z-module.|
|41|`InBW16_iff_mod2_and_sum_mod4`|∀v iff · ω · ≤A2†|SOUND|ediv exact under `v j%2=b`; sum≡0 mod 4 ⇔ D16 parity. Key bridge.|
|42|`LambdaA_RM24_zero`|∀g:Fin5 · rfl · ≤A2†|SOUND|Mod-2 orthogonality definition.|
|43|`LambdaA_RM24_add`|∀v1,v2 · ω · ≤A2†|SOUND|Mod-2 congruence; `neg` closure absent (P2-12).|
|44|`LambdaA_RM14_subset_RM24`|∀v · dec · ≤A2†|SOUND|RM14⊆RM24 via generator orthogonality.|
|45|`LambdaA_RM14_normSq_mod4`|∀v · ω · ≤A2†|SOUND|(2z+b)²≡b mod 4 + wt≡0 mod 4.|
|46|`LambdaA_RM14_nonzero_coset_normSq_ge_8`|∀u≠0,∀z:Vec16 · ω · ≤A2†|SOUND|Universal over all z∈Z¹⁶; wt≥8 ⇒ norm²≥8. Non-vacuous.|
|47|`LambdaA_RM14_min_norm_sq`|bound ∧ witness · ≤A2†|SOUND|d_min²=4, witness 2e0; splits u=0/u≠0.|
|48|`LambdaA_RM14_minimal_eq_axes`|∀v iff · ≤A2†|SOUND|‖v‖²=4 ⇔ ±2e_k exactly ⇒ τ=32, zero wt-8 contribution. Core catch, genuine.|
|49|`BW16_strict_index2_sublattice`|3-part · ≤A2†|SOUND|⊆ + 2e0∉BW16 + coset cover ⇒ index **exactly** 2.|
|50|`BW16_min_norm_sq`|bound ∧ 2 witnesses · ≤A2†|SOUND|d_min²=8; u=0 case uses normSq z even ⇒ ≥2; witnesses 2e0+2e1 and wt-8.|
|51|`LambdaA_RM24_min_norm_sq`|bound ∧ 2 witnesses · ≤A2†|SOUND|wt∈{0}∪[4,∞) derived from orthogonality; witnesses 2e0, `wt4RM24`.|
|52|`H16_automorphism_BW16`|∀v∈BW16 · constructive · ≤A2†|SOUND|Closed form 2(H16z)=4(qz·1−T); type proves **inclusion**, docstring claims "=" (P2-12).|
|53|`H16_automorphism_BW16_involutive`|∀v∈BW16,r · ω · ≤A2†|SOUND|Q16²=id ⇒ bijectivity; exact ediv under #52.|
|54|`H16_breaks_LambdaA_RM14`|2e0∈ΛA ∧ (H16·2e0)₀=2 ∧ ¬div4 · ≤A2†|SOUND|Genuine separation negative control.|
|55|`hermite_gamma16_exact_values`|Nat literals · dec · A0†|SOUND|Arithmetic only; γ¹⁶ hardcoded, no link to lattice predicates (P2-4).|
|56|`hermite_gamma16_strict_chain`|Nat literals · dec · A0†|SOUND|1<1024<16384<65536<2²²<2²⁴; true but tautological (P2-4).|
|57|`BW16_vs_LambdaRM14_exact_ratios`|Nat literals · dec · A0†|SOUND|16384=128², 4320=135·32, 16·625=10000; τ constants not derived (P2-4).|

---

## 2. Audit Findings by Severity

### P0 — None

No mathematical unsoundness, no Lean loophole/vacuity, no data leakage. I hand-verified all five CVP algorithms as globally exact (see §3), and independently re-derived the Had.16.3 orthogonality, all seven lattice determinants, center densities, γ¹⁶ values, and the three kissing-number formulas.

### P1 (5)

**[P1-1] `REPORT.md:96` — quoted 6-decimal SQNR does not exist in the artifact**
> `on both Gaussian (\`23.338340 dB\`, \`ww=0.2191\`)`

Root cause: transcription error. `results.json:1272` and `:1548` both give `23.337559`; grep confirms `23.338340` occurs **only** in REPORT.md. Impact: a precise numeric claim unsupported by the artifact. The *underlying* invariance claim is genuinely confirmed (none ≡ fwht16 to all 6 decimals, plus identical `out=0.005726`, `cos=0.997691`, `ww=0.219112`), so this does not invalidate a headline — hence P1 rather than P0. Fix: replace with `23.337559 dB`.

**[P1-2] `verify_bw16_had16.py:563,580,592,608,624,640` — "100% exact CVP" is never tested**
> `def _cvp_bw16_int(x: np.ndarray, c14: np.ndarray, chunk: int = 256) -> np.ndarray:`

Root cause: no decoder-output validation anywhere. There is no assertion that `_cvp_d_n` output has even coordinate sum, that `_cvp_bw16_int` output satisfies `mod2 ∈ RM14 ∧ sum ≡ 0 (mod 4)`, that `_cvp_e8_pair` output lies in E8, no `cvp(basis_row) == basis_row` fixed-point check, and no brute-force optimality cross-check. The only guards (`:913–941`) are aggregate SQNR orderings. Impact: `REPORT.md:84`'s "100% exact CVP decoders for every lattice" is an untested assertion; a silent decoder regression would pass. Fix: add fail-closed membership + zero-distance-on-basis-rows + small-case brute-force checks.

**[P1-3] `REPORT.md:35,37` + `verify_bw16_had16.py:53–54,526` — Catch #2 stated as proven from absent evidence**
> `This proves that Selenite's offline \`Pure_BW16\` encoder enforces the $D_{16}$ parity constraint`
> `diluted by \`0.0002 bpw\` from small unquantized norms`

Root cause: `trackb_lossless_5p5bpw_sae64_receipt.json`, `glc_uni_core.c`, `glc_uni_kernels.cu` are **not in the snapshot**; the two bpw values are hardcoded literals (`Fraction(54103,10000)`, `Fraction(54726,10000)`), not parsed. The oracle only computes `5.4726 − 5.4103 = 623/10000`. Impact: 0.0623 ≈ 1/16 is *consistent with* but does not *prove* a parity mechanism; the 0.0002 "dilution" explanation is invented; the external code-line citations and the `209.4 MB` figure are unverifiable locally. Fix: downgrade to "consistent with", vendor the receipt/source or drop the claim, and remove the unsupported dilution attribution.

**[P1-4] `verify_bw16_had16.py:726,772,797` — clipped regime is not range-matched; docstring contradicts code**
> `and lattices scaled by group-64 absmax / 7.5`
> `delta = np.where(amax > 0.0, amax / 7.0, 1.0)` … `bound = 7.5 * vol_root`

Root cause: lattices use `amax/7.0` (not `/7.5`) and clip at ambient `±(7.5/7)·amax = ±1.0714·amax`, while INT4 clips at `±amax`. Note INT4's clip is a **no-op** (`|w| ≤ amax = 7·delta` by construction), so INT4 has zero clipping distortion while lattices do. Impact: the `+0.87 dB over INT4 at equal 4.125 bpw` headline (`REPORT.md:110`) is confounded by an uncontrolled ~7% range advantage; no ablation isolates it. Fix: use a common bound (7.0 or 7.5 for all), correct the docstring, and add a range-matched control run.

**[P1-5] `verify_bw16_had16.py:441–456,476` — `d_min_sq`/`kissing` are asserted constants, never searched**
> `"DualTower_4BW16star": {"vol": Fraction(2 ** 20), "d_min_sq": Fraction(16), "kissing": 4320},`

Root cause: the oracle computes only `det_b` exactly; `d_min_sq` and `kissing` come from `expected_specs`, and the `kiss_*` `_require` compares formulas against those same literals. No minimum-norm enumeration exists. Lean supplies d_min² for RM14/RM24/BW16 only. Impact: `REPORT.md:72–78` presents D16 (d_min²=2, τ=480), E8⊕E8 (2, 480) and DualTower (16, 4320) as independently verified; locally they are unverified textbook constants. Fix: add an exact min-norm/shell search (or cite Lean for the three covered lattices and label the rest as classical inputs).

### P2 (14)

**[P2-1] `REPORT.md:94` — R5-null range endpoints wrong in 4 of 6 cells.** Actual matched-covolume R5: INT4 `22.457307…22.509507` → **22.46–22.51** (report: 22.47–22.52); E8 `23.132262…23.163448` → **23.13–23.16** (report: 23.14–23.18); RM14 `23.292447…23.320955` → **23.29–23.32** (report: 23.30–23.32); RM24 `23.238923…23.298843` → **23.24–23.30** (report: 23.24–23.27). The INT4/E8 cells appear copied from the Gaussian row. BW16 (23.34–23.37, span 0.031947) and NVFP4 (20.47–20.52) are correct. Fix: regenerate ranges from JSON.

**[P2-2] `REPORT.md:72` — Z16 shaping gain.** Report `0.000 dB`; `results.json:2404` = `-0.0042`. Fix: report the measured value or label the cell "exact 0 (theory)".

**[P2-3] `REPORT.md:110` — `1.84x` lower outlier MSE.** `0.102873/0.055688 = 1.8473` → 1.85x. Fix: 1.85x.

**[P2-4] `BW16Hadamard.lean:1684–1717` — §7 is tautological arithmetic.** `def gamma16_LambdaRM14 : Nat := (4 ^ 16) / ((2 ^ 11) ^ 2)` hardcodes d_min² and vol; nothing connects them to `InLambdaA_RM14`/`InBW16`. `D16` and `E8xE8` are never defined in Lean; τ=4320/2272/480/3840 appear only as literals in `480 + 3840 = 4320`. All divisions are exact (no Nat truncation). Fix: state explicitly that §7 is arithmetic-only, or derive vol/d_min² from the predicates.

**[P2-5] `REPORT.md:78,24` — terminology.** DualTower is *similar* to BW16 (scale √2), not "isometric" (G is scale-invariant, so the number is right). Λ16 has vol 16 ≠ 1, so "even unimodular-shell" is misleading; it is even, not unimodular. Fix: "similar (×√2)" / "even, det 256".

**[P2-6] `verify_bw16_had16.py:695–698` — GSR-64 docstring.** Comment says `diag(+-1) * (H_64 / 8)`; code is `gsr64 = h64 * signs[None, :]` (right/column multiply). Both orthogonal; fix the comment.

**[P2-7] `verify_bw16_had16.py:419,305` — two missing oracle assertions.** `had163_in_rm24` is reported but never `_require`d to equal `range(16)` (REPORT §3 asserts it; JSON happens to confirm). The RM(2,4) RREF monomial span is never asserted equal to the brute-force dual `rm24_set`, although the Voronoi sampler uses the former and the decoder the latter. Fix: add both `_require`s.

**[P2-8] `verify_bw16_had16.py:913` — sanity-check comment is wrong.** `# 1. Exact Voronoi shaping gain ordering: Z^16 < Lambda_A(RM(1,4)) < E8^2 < BW_16` — actual gain order is Z16 < E8 (0.6648) < RM14 (0.7835) < BW16 (0.8716); the assertion also omits RM14/RM24 entirely. Fix comment + extend assertion.

**[P2-9] `REPORT.md:29` — sub-significance ordering claim.** G(RM14)=0.069577±0.000145 vs G(RM24)=0.069882±0.000159: Δ=0.000305, combined SE≈0.000215 → **1.4σ** at n=4096. "Outperforming … its own dual" is not established. (RM14 vs E8 is 8.5σ, BW16 vs RM14 6.9σ — those are fine.) Fix: add a significance caveat or raise n.

**[P2-10] `REPORT.md:88–94` / `verify_bw16_had16.py:735–741` — rate labelling.** §4.1 is titled "~4.0 bpw" but the NVFP4 column is 4.5 bpw in both modes; its block scale is idealized float64, not quantized E4M3. Lattice `4.125/4.1875` are *nominal* format budgets, not measured output entropy (my estimate of the actual clipped-box index rates is ≈4.0–4.1 bpw, so the labels are mildly conservative, not wrong). Fix: footnote the NVFP4 rate and the nominal-rate convention.

**[P2-11] `verify_bw16_had16.py:795–798` — clipping breaks lattice membership.** `y = np.clip(y, -bound, bound)` is coordinate-wise, so the clipped output is generally **not** a lattice point (and destroys the mod-2 coset for RM14). "Exact CVP" holds only pre-clip. Fix: document, or re-decode after clipping.

**[P2-12] `BW16Hadamard.lean:1576,690/888` — scope precision.** Docstring claims `Q_16 (BW_16) = BW_16` but #52's type proves inclusion + divisibility only (equality needs #53). `LambdaA_RM24` has `zero`/`add` but no `neg`, so §4's "Subgroup Closure" is incomplete for RM24. Fix docstring; add `LambdaA_RM24_neg`.

**[P2-13] `REPORT.md:46–49,84,118–126` — process/hash claims not reproducible from the snapshot.** `lake build 7/7`, `leanchecker --fresh` RC=0, `aletheia audit-check`, `3x -I` parity, the 9/19/29 axiom split, and all seven file SHA-256 values have no retained logs and cannot be recomputed with read-only tools. Fix: vendor build/audit logs and a hash manifest.

**[P2-14] `REPORT.md:109` — untested recommendation stated as fact.** "the mathematically optimal successor is a 64-dim Kronecker transform H4 ⊗ Had.16.3" — no such experiment exists in `results.json`. Fix: label as hypothesis.

---

## 3. Cross-Checks Summary

**`VerifyAxioms` completeness — PASS.** Exactly **57** `#print axioms` lines (`VerifyAxioms.lean:8–64`), and the set is a **bidirectional exact match** with the 57 non-`private` `theorem` declarations in `BW16Hadamard.lean` (enumerated via grep at lines 387…1711). No omissions, no extras. `lakefile.toml` declares only the two local `lean_lib`s; `lake-manifest.json` has `"packages": []` → **zero Mathlib / zero external deps**. Hygiene grep for `sorry|admit|axiom|opaque|native_decide|ofReduceBool|trustCompiler|Classical|unsafe|implemented_by|extern|partial` returns **only doc-comment mentions** — no forbidden construct. All `decide` uses are kernel-reduced (no `native_decide`). *Not re-executed:* `lake build`, `leanchecker`, and the actual axiom lists (P2-13).

**Integer-division / truncation — CLEAN.** Lean 4 `/`,`%` on `Int` are Euclidean (`ediv`/`emod`), matching `omega`'s model. Every division sits under an exact-divisibility hypothesis: `hadToBitInt` only on `h=±1` (#21/#22); `(v j − b)/2` under `v j % 2 = b` (#41); `sum16 z / 2` under `sum16 z % 2 = 0` (#52); `(H16 v)/4` under `% 4 = 0` (#52/#53). `Nat` subtraction `u.val - 16` is guarded by `¬(u.val < 16)`. §7 `Nat` divisions are all exact powers of two. No truncation pitfall.

**Exact-Q oracle — PASS (exactness), with P1-5 gap.** Every `_require` in `run_exact_q_oracle` operates on `int`/`Fraction`; `_det_fraction` and `_solve_linear_fraction` are pivoting Gauss–Jordan over Q with zero floats. Floats appear only in *display* fields (`gamma_approx`, `nominal_coding_gain_db`, `*_decimal`) — no leakage into checks. Verified: H4/H16/H64 symmetry+orthogonality, FWHT16/64 butterfly ≡ dense matvec, Parseval, Had.16.3 orthogonality+Parseval, RM(1,4)/RM(2,4) WEs `{0:1,8:30,16:1}` / `{0:1,4:140,6:448,8:870,10:448,12:140,16:1}` (sums 32 / 2048 ✓), MacWilliams at two rational points, all 7 determinants, `|det U| = 1` for Q16 on BW16, `B_BW·B_DTᵀ ∈ 4Z^{16×16}`. I independently re-derived: the BW16 basis generates exactly `2D16+RM(1,4)` (membership + det 2¹² ⇒ equality); the dual-tower basis equals `4Z16+2RM(2,4)+{0,1}` (4Z16 ⊆ span via `4·rref[i]` + nonpivot `4e_j`); `Λ_A(RM14)* = ½Λ_A(RM24)`; δ = d²⁸/(4⁸·vol) for all 7 rows; γ¹⁶ = d²¹⁶/vol². Kissing formulas are correct and non-trivial: `kiss_bw16 = 480 + 30·2⁷` (2⁷ not 2⁸ — the D16 parity halves the sign choices ✓), `kiss_dual_tower = 2272 + 2048` (ε=0 shell of Λ_A(RM24) plus the 2048 odd ±1 vectors `1−2c` ✓).

**CVP exactness — algorithms SOUND, validation MISSING (P1-2).** Hand-verified: `_cvp_d_n` flips the max-|err| coordinate with `step = sign(err)`, cost `1−2|err|` — correct direction and correct argmin; single-coordinate flips are the only parity-repair candidates, so it is globally exact; ties are equidistant; handles the 3-D `(chunk,32,16)` shape via `np.nonzero` tuple indexing correctly; no int64 overflow at these magnitudes. `_cvp_e8_pair` = min over `D8` and `D8+½·1` cosets ✓ exact, and matches the sampled basis. `_cvp_lambda_a_rm14`/`_rm24` enumerate all 32/2048 cosets with `2·rint((x−c)/2)+c` ✓ exact. `_cvp_bw16_int` applies exact `D16`-CVP per coset ✓ exact (cosets are disjoint since `c ≡ c' mod 2 ⇒ c = c'`). `measure_voronoi_nsm` uses `G = E‖u−Q(u)‖²/(n·vol^{2/n})` with uniform parallelotope sampling — correct; measured Z16 0.083413 (0.3σ from 1/12), E8 0.071505 (1.0σ from 0.071682), BW16 0.06818 (0.85σ from 0.068299) — all consistent.

**Quantizer & `W_white` parity — NO leakage, NO circularity.** `gram`, `eigvals`, `lam`, `inv_sqrt` are computed from the **original `w` only**; the same operator whitens `w` and `w_hat` ⇒ fair across all lattices/rotations. The top-1% outlier mask uses `np.quantile(|w|,0.99)` on the original, not the reconstruction. Matrices are regenerated per (dist,seed) identically for every method ⇒ paired comparison. Matched-covolume normalization is genuine: `step = delta/vol_root` ⇒ `vol(step·Λ) = delta¹⁶` for all five lattices, and INT4 uses the same `delta`. RNGs are all `default_rng` with fixed seeds (20261203, 3870064, 101…505) ⇒ deterministic. `canonical_sha256` excludes `runtime_diag`, uses `sort_keys=True, allow_nan=False` ⇒ reproducible and NaN-fail-closed; the stored value matches REPORT exactly. bpw arithmetic checks: `4+8/64=4.125`, `4+1/16+8/64=4.1875`, `4+8/16=4.5` ✓. Defects: P1-4 (range mismatch), P2-10/P2-11.

**`REPORT.md ↔ results.json` parity — mostly exact.** All **24 cells × 3 metrics** of §4.2 and all **24 cells** of §4.1 match to the printed precision (spot-verified every one). §3 lattice table matches `exact_q_oracle.lattices` exactly (vol, d_min², τ, γ¹⁶, δ, dB). `canonical_sha256 = 6fbfa5cc…f26f1` ✓, `peak_rss_mib = 54.88` ✓, `wall_s = 9.545`, seeds ✓, `had163_rows_in_rm14 = 0..8` / `in_rm24 = 0..15` ✓, `q16_preserves_lambdaA_rm14 = false` ✓, `had163_preserves_bw16 = false` ✓, `selenite_receipt_bpw_diff = 623/10000` ✓. Derived deltas all reproduce: +1.4358→1.44, +1.5002→1.50, +0.8667→0.87, +2.2800→2.28, +0.2488→0.25, +0.1358→0.14, +0.0222→0.02, 0.8716−0.7835=0.0881→0.088, 4.51545−1.881437=2.634013→2.6340. **Mismatches:** P1-1 (23.338340), P2-1 (R5 ranges), P2-2 (Z16 0.000), P2-3 (1.84x).

**Audit limitation (declared, not a finding):** strictly read-only with `read_file`/`grep_search`/`glob` only — no shell, so `lake build`, `leanchecker`, `#print axioms` output, SHA-256 recomputation, and benchmark re-execution were **not** performed. All 8 files were read completely (Lean 1721/1721, Python 1031/1031, JSON 2421/2421, plus the five small files); the 1720/1030/2420 counts in REPORT are `wc -l` (trailing-newline) conventions and are consistent.

---

**VERDICT: NEEDS-FIX**
**COUNTS: P0=0 P1=5 P2=14**
