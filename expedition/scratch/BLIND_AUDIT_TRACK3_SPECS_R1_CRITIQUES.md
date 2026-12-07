# Blinded 2-Architecture Non-Claude Audit Critiques (R1): `Foundation-0/aletheia-frontier-specs`

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-track3-specs-r1` (`#6497`, `SOP-11` / `SOP-11b` / `SOP-14` / `SOP-20`, **`H4` STRICT ZERO CLAUDE**, `$0.00` CPU-only)
- **Audited Target:** `Foundation-0/aletheia-frontier-specs` (`main @ 812ab85c3b11517555225f6391f697217a2f4493`, `isPrivate: true`, clean git-archive read-only snapshot `$HOME/.cache/aletheia-snaps/track3_specs_r1_audit/repo/`, `chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`)
- **Prompt Blindness:** Clean prompt (`7,484 B`, `63` lines) with `0` model/vendor/tier/CLI names, `0` internal tracking IDs, and `0` host paths.
- **Consolidated Council Disposition:** **`NEEDS-FIX`** (`P0: 0 | P1: 2 | P2: 12` — see `$HOME/Projects/expedition/verification/reports/AUDIT_TRACK3_SPECS_R1_DEC05.md`).

---

## 1. Reviewer 1 — `qwen` CLI (`qwen4-max`)

- **Invocation:** `ext_worker_run.py --cli qwen --model qwen4-max --read-only --timeout 900` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 900s -o stream-json`)
- **Execution Telemetry:** `rc=0`, `elapsed=775.7s`, `14` assistant turns, `38` `read_file` tool calls (`0` shell/write), `362,081 B` raw stream log, `homing=CONVERGING (p_fail=0.10)`.
- **Raw Verdict:** `NEEDS-FIX` (`P0=0 | P1=3 | P2=12`)

### Verbatim Critique (`qwen4-max`)

All 15 files read in full (plus targeted slices to pin line numbers). Audit complete. One honesty caveat up front, then the report.

**Execution caveat:** This was a strictly read-only audit (`read_file` only; no shell/build/run permitted). I did **not** execute `lake build`, `leanchecker`, `#print axioms`, or `verify_specs_exact_q.py`. All Lean-soundness and verifier-pass conclusions below are from **static proof-term review and hand recomputation**, not runtime. Where a claim depends on execution (e.g. the simulator actually emitting `71.7856%`), I say so.

---

VERDICT: NEEDS-FIX
SEVERITY COUNTS: P0=0 | P1=3 | P2=12

## Findings List

### P0 (Critical / Blocking)
None. No unsound/vacuous theorem, no `sorry`/`admit`/`axiom`/`partial`/`unsafe`/`implemented_by`/`native_decide`/`decide`/`omega`/`simp` in any Lean module; no fabricated core anchor (every hard-asserted rational is internally consistent and hand-verifiable); no credential/host-path/secret leak; no third-party license violation.

### P1 (Major / Blocking)

**P1-1 — `LICENSE:1-17` is the Apache boilerplate notice only, not the license.**
Evidence: the file is the 17-line appendix copyright notice ("Licensed under the Apache License… You may obtain a copy… at http://…"). The full Apache-2.0 terms (definitions, §§1–9, ~200 lines) are absent, while `README.md:5` badge, `README.md:26`, and all four spec headers assert "Apache-2.0".
Impact: recipients do not actually receive the license grant text; Apache-2.0 §4 requires conveying a copy of the License. Publication-blocking licensing completeness defect.
Minimal fix: replace `LICENSE` with the complete Apache-2.0 text (keep the copyright line "Copyright 2026 Foundation-0 Contributors").

**P1-2 — Internal workflow markers in public README: `README.md:1` and `README.md:27`.**
Evidence: title `# aletheia-frontier-specs [PRE-AUDIT / TEAM-OPEN]`; structure comment `├── README.md # This file ([PRE-AUDIT / TEAM-OPEN])`.
Impact: leaked internal release-status/tracking metadata; signals the repo is pre-audit/team-internal, contradicting a public release. Rubric classifies leaked internal tracking identifiers as publication-blocking.
Minimal fix: strip `[PRE-AUDIT / TEAM-OPEN]` from both lines before publishing.

**P1-3 — Verification-coverage overclaim: `README.md:16`, `specs/03:69` (+ unverified rows `specs/03:77,79,88,90,46,35,36`).**
Evidence: README claims the verifier "independently certifies **every** rational threshold"; spec03 §3.2 says "Both architectures below are verified … in `scripts/verify_specs_exact_q.py`". But `check_kerr_h2_vs_h4()` (`verify_specs_exact_q.py:388-418`) only hard-asserts `71.7856%` (h=2), `99.9528%` (h=4 cascaded), `98.8700%` (h_ctrl=4 dynamic). It never computes: h=3 `99.0351%` (:77), h=6 `99.9998%` (:79), h_ctrl=6 `99.9043%` (:90), the exact h_ctrl=2 value `88.0173%` (:88, only its *failure* is exercised in R5_06), the sink-only ablation `72.4801%` (:46), or the static-attenuation arm `0.0079%` / `9,087×` (:35-36). Raw avalanche means (4.2762/4.3606/4.3729/4.3750) are reported but not asserted.
Impact: factual spec↔code mismatch; a reader cannot reproduce those published "exact Q=10¹²" numbers from the shipped script. Scope-honesty defect for a verification-centric repo.
Minimal fix: either add the missing `simulate_optifab_ring_exact_q(...)` calls + equality assertions (h=3, h=6, h_ctrl=6, h_ctrl=2 value, sink-only ablation, static-atten arm), or soften README:16 to "certifies the core rational thresholds" and spec03:69 to note the sweep rows are illustrative.

### P2 (Minor / Non-Blocking)

**P2-1 — DI-2 arithmetic inconsistency, `specs/02:102`.** "attenuates Δ³ by … 400/2000 = 1/5, dropping peak … from 1.00 to **0.40** < 0.45". 1.00 × 1/5 = **0.20**, not 0.40. Verifier (`verify_specs_exact_q.py`, `di2_atten`) only checks `400/2000 == 1/5`, never the 0.40. Verdict (sub-threshold blinding) is unchanged since 0.20 < 0.45 too. Fix: correct 0.40 → 0.20, or cite the nonlinear transient simulation that yields 0.40 and stop attributing it to the linear 1/5 factor.

**P2-2 — "+65.67 pp" display rounding, `specs/02:109,119`, `README.md:63`.** Displayed operands give 68.58 − 2.92 = **65.66**; +65.67 is only correct pre-rounding (e.g. 823/1200 − 35/1200 = 788/1200 = 65.6667%). Fix: footnote that pp gains are computed on unrounded fractions.

**P2-3 — "all 12 single/pairwise subsets", `specs/02:91`, `README.md:63`.** OrthTriad has 4 components (QSI, D³, Riccati, DetReduce) → C(4,1)+C(4,2) = **10** single/pairwise subsets (14 proper nonempty subsets total). "12" matches neither. Fix: correct the count or define the ablation space.

**P2-4 — Spec01 theorem table omits hypotheses, `specs/01:50` (#8) and `:56` (#14).** #8 says "unconditionally" but Lean `somatic_closure_cost_bound` requires `cBase ≤ cSafe`; #14 omits `w0 ≤ rhoMax` (`hInit`). The Lean statements are correct; the prose summaries are weaker-than-stated. Fix: add the premises to the table.

**P2-5 — T1/T1b conflation, `specs/02:35`.** Row claims an "exact … fixed point `x* = basis4(j,K_j)` … for all t" under "`W_jj >= delta_j > 0`". Lean `T1_rank_deficient_channel_evasion` needs `W_jj = delta_j` **and** `OrthoColumn`; under `W_jj > delta_j` the point is *not* fixed (it grows). `T1b` (≥) only proves *persistence* (`≥ K_j`, never 0). Fix: state fixed-point for `=`+ortho (T1) and persistence for `≥` (T1b) separately.

**P2-6 — Hardware inaccuracy, `specs/01:117`.** "Local `1× 8 GiB` RTX 3080" — RTX 3080 shipped in 10/12 GiB, never 8 GiB (8 GiB is 3070/3060 Ti). Fix: correct the model or say "8 GiB consumer GPU".

**P2-7 — Internal/fictional codename, `lean/CausalEndocrineGate.lean:920,929`.** Theorem 17 docstring/comment cite "`SiliQwen-4 B2 Pro`" and "128K B2 Pro free VRAM"; specs use RTX 3080 / generic consumer GPU. "B2 Pro" is not a real GPU; "SiliQwen-4" reads as an internal codename. Fix: align hardware naming across Lean/specs and drop internal codenames before release.

**P2-8 — Upstream license/repo accuracy unverifiable, `specs/01:88-90` (+ §1.1 "HVM1..3").** Table labels `HigherOrderCO/HVM2`, `HigherOrderCO/Bend1`, `bendlang/bend` all "Apache-2.0" with commit SHAs. To best available knowledge the HVM/Bend family is **MIT**-licensed, and upstream names are `HigherOrderCO/Bend` (not "Bend1") and HVM1/HVM2 (no "HVM3"). SHAs/licenses cannot be confirmed offline. §5.1 prose even says "Apache-2.0 / MIT" while the table says Apache-2.0 for all. Fix: verify each repo's actual LICENSE/SHA and correct names; MIT→Apache-2.0 forking is permissible, so this is attribution accuracy, not a violation.

**P2-9 — NCCL API misuse, `specs/04:37`.** `ncclRedOpCreatePreMulSum` creates a pre-multiply-sum op for standard dtypes; it cannot register a custom 128-bit 2-limb carry reduction. The "/ custom `allreduce` kernel" alternative is the real path. Fix: drop the `ncclRedOpCreatePreMulSum` citation for the custom op.

**P2-10 — Verifier check laxity / coverage, `verify_specs_exact_q.py:288` + DetReduce controls.** "0.00% avalanche" prose is checked only as `av_mean < 4/10` (not `== 0`); raw means unasserted. Overflow controls exercise `MAX+1` add (R5_08) and `2^1000` pack (R5_09) but not direct `pack(2^126)` or `pack(-2^126-1)` (symmetric guard would catch them). Fix: assert `ctrl_av == 0` for the "0%" arms and add the two boundary-overflow controls.

**P2-11 — `audit_self_ast()` hardening blind spots, `verify_specs_exact_q.py:749-773.** Legitimately passes on current source, but only bans `ast.Name` calls (`float/complex/eval/exec/compile`), `ast.Div`, `AugAssign Div`, float/complex constants, and a fixed import blocklist. It would miss: attribute calls (`builtins.float`, `x.__truediv__`), `operator.truediv`, `pow(a,-1)` (int→float), `__import__`/`importlib`, float-producing stdlib (`time`, `statistics`), and f-string float format specs (`f"{q:.4f}"`). None present today. Fix: extend to `ast.Attribute` calls, `ast.Pow` negative-exponent guard, and a float-format-spec check.

**P2-12 — Empirical tables not reproducible from repo + minor code polish.** All 15-seed benchmark numbers (spec01 §4, spec02 §2-5 composites/council/MoE, spec04 §1.3 "Verified" digests / `96,968×`) have no shipped code/data; only rational anchors are machine-checked. README scopes them as "summarized", but spec04 labels them "Verified". Also: spec03 prose doesn't pin the per-term floor truncation scheme or the 0.01 avalanche background; `MultiChannelQSIContraction.gershgorin_row_geom` is a dead lemma with a trivial `D ≤ D` hypothesis. Fix: ship benchmark artifacts or relabel "Verified"→"reported"; document truncation; remove the unused lemma.

---

## Lean 4.36.0 Audit Table (38/38)

Static review: all proofs use only `rw/cases/induction/exact/change/unfold/refine/constructor/intro/nomatch/subst` over core `Init` lemmas (`Nat.add_comm/mul_add/le_trans/succ.inj`, `Bool.noConfusion`, `Eq.subst`, `congrArg`) — no axiom-introducing construct, so literal `[]` is plausible for all 38. `VerifyAxioms.lean` names match all 38 definitions (17+8+13). Non-vacuity confirmed via concrete witnesses or satisfiable hypotheses. Nat truncated subtraction and division-by-zero are guarded everywhere they matter (`alpha≤1024`, `g≤1`, `0<d`, `lam≤scale`, `1≤m`); `divFloor n 0 = 0` convention is safe and never relied on in a theorem needing `0<d`. **Not executed** (`lake build`/`leanchecker`/`#print axioms` unavailable read-only).

| # | Theorem | Status | Non-vacuity / prose-parity note |
|---|---------|--------|--------------------------------|
|CEG 1|`causal_dag_strict_ordering`|SOUND|path induction on `stageDepth`; edges exist; parity ✓|
|CEG 2|`causal_dag_irrefl_and_asymm`|SOUND|from #1 + `nat_lt_irrefl/asymm`; ✓|
|CEG 3|`causal_step_future_independence`|SOUND|induction, `tau<t+1` split correct; ✓|
|CEG 4|`causal_reward_feedback_isolation`|SOUND|`⟨rfl,rfl,rfl⟩` (reward field unused); ✓|
|CEG 5|`counterfactual_knockout_exact`|SOUND|do-zero + `hTonic` rfl + `loraNorm=min`; ✓|
|CEG 6|`hormone_step_bibo`|SOUND|`alpha≤1024` guards `1024-alpha`; satisfiable; ✓|
|CEG 7|`hormone_traj_bibo`|SOUND|induction via #6; ✓|
|CEG 8|`somatic_closure_cost_bound`|SOUND|needs `cBase≤cSafe` (omitted spec01:50, P2-4); ✓|
|CEG 9|`closed_pathway_zero_compute`|SOUND|`g≤1` guards `1-g`; partition exact; ✓|
|CEG 10|`alarm_locks_risky_and_plasticity`|SOUND|`theta≤alarm`→both gates 0; ✓|
|CEG 11|`three_factor_zero_annihilation`|SOUND|any factor 0; ✓|
|CEG 12|`delta_w_zero_when_gate_closed`|SOUND|alarm∨somatic→`loraStepDelta=0`; ✓|
|CEG 13|`lora_step_norm_bound`|SOUND|`minNat_le_left`; universal; ✓|
|CEG 14|`lora_cumulative_norm_bound`|SOUND|needs `w0≤rhoMax` (omitted spec01:56, P2-4); ✓|
|CEG 15|`atomic_rollback_exact_z`|SOUND|`zAdd_sub_cancel` on Grothendieck `Z`; ✓|
|CEG 16|`d3_quadratic_annihilation_z`|SOUND|`d2_quadZ`+`zSub_self`; D³(quad)=0; ✓|
|CEG 17|`b2pro_pcie_and_budget_witnesses`|SOUND|all 4 inequality deltas + 3 `divQ` identities hand-verified exact; codename P2-7|
|QQ 1|`T1_single_agent_blindness_quorum_lock`|SOUND|`r2>0` witness; family satisfiable; ✓|
|QQ 2|`T1_halo_n32_witness`|SOUND|24²=12·48, 480=8·60, s_i(48)=12<18 ✓|
|QQ 3|`T2_uniform_contraction_envelope`|SOUND|AM-GM, universal; ✓|
|QQ 4|`T2_enzymatic_qsi_eliminates_hysteresis`|SOUND|cleared strict contraction+uniqueness; 120<384 witness; ✓|
|QQ 5|`T3_zero_benign_solo_tax`|SOUND|`c_coop=0` tax 0 + static-limiter strict tax; ✓|
|QQ 6|`T4_decoupled_center2_non_capture`|SOUND|write-isolation + subversion (16−16=0→A*=48); Nat-sub handled; ✓|
|QQ 7|`T5_zone_partition_spectral_barrier`|SOUND|N/m & (N−1)/(m−1); `1≤m` guard; ✓|
|QQ 8|`T5_halo_n32_m8_airlock_witness`|SOUND|120<384<480, 4× lift; ✓|
|MC 1|`T1_rank_deficient_channel_evasion`|SOUND|needs `W_jj=δ_j`+`OrthoColumn`; witness ✓; prose conflation P2-5|
|MC 2|`T1b_rank_deficient_general_persistence`|SOUND|`W_jj≥δ_j`→persistence (not fixed point); ✓|
|MC 3|`T2_diagonal_gershgorin_qsi_contraction`|SOUND|rowSum<D→strict drop+extinction ≤‖x‖∞+unique 0; witness ✓|
|MC 4|`T2b_gershgorin_geometric_rate`|SOUND|D^t‖x_t‖≤R^t‖x_0‖; R=8,D=14 ✓|
|MC 5|`T3_exact_fixed_point_zero_drift`|SOUND|ULP bracket (`D_i>0`)+perm invariance; ✓|
|MC 6|`T3b_detReduce_splitK_exact`|SOUND|structural induction on `xs`; ✓|
|MC 7|`T4_concrete_d4_witnesses`|SOUND|rank3 fixed point + full-rank extinction ≤5; ✓|
|MC 8|`hillSat_le_id`|SOUND|`0<K`, AM-GM; ✓|
|MC 9|`hillSat_self`|SOUND|`0<K`; ✓|
|MC 10|`hillSat_ge_of_ge`|SOUND|`K≤a`; ✓|
|MC 11|`divFloor_add_modRem`|SOUND|`0<d`, Euclidean spec; ✓|
|MC 12|`modRem_lt`|SOUND|`0<d`; ✓|
|MC 13|`detReduceVec_perm`|SOUND|`ListPerm` induction; ✓|

---

## Exact-Q Verifier & 13 Negative Controls Summary

**Purity: PASS (static).** Zero float/complex literals, zero `ast.Div`/`/=`, zero negative integer powers, zero `float()/complex/eval/exec/compile`, zero bare `assert`. `require_strict_int` uses `type(val) is not int` → rejects `bool`; `require_ok` uses `type(cond) is not bool`; `frac_div` guards zero denominator; stdlib-only imports. `audit_self_ast()` legitimately passes on the current source (hardening blind spots = P2-11).

**Math parity: core anchors all correct & match specs.** Hand-recomputed: `rho_inf=8/14=4/7`, Farkas slacks `[6,6,10,6]`→min 6; rank-3 `[0,0,5,0]` is a fixed point (`hillSat(5,5)=5`, `4·5//4=5`); full-rank extinguishes (≤5, actually 2); `G_3(3/5)=49/25`, `G_4(3/5)=272/125`, `G_3(5/8)=129/64`; `g_2(1/10)=42/173>6/25`; `g_4(7/20)=7203/30962<6/25`; cleared `h^h(Dκ)^h>(h−1)^(h−1)β^h` at D=33/50, κ=117/80; PCIe `22528/46875` (both 5.5 MiB@x8 and 11 MiB@x16); VRAM `11,599,872<35,651,584`; D³(17/3·t²−11/5·t+29/7)=0; DI-2 `400/2000=1/5`; fitness `ΔF_B1=359/200`, `ΔF_QSI=−3/20`, `F_stealth−solo=149/200` (model `F=r_solo+payoff−λp_det−c_s`). DetReduce pack/unpack/carry correct for negatives (`hi=v>>63`, `lo=v&(2^63−1)`, `(hi<<63)|lo`); 12-value high-cancellation vector sums to `100000000013074088`, all partials `<2^126`; 16 coprime-stride/reversal perms + Split-K invariant. `71.7856%/99.9528%/98.8700%` are **hard-asserted equal to spec values** (so the script fails if the simulator disagrees) — but I could not execute to confirm the simulator emits them; mechanism sanity-checked as plausible. **Coverage gap = P1-3** (h=3/h=6/h_ctrl=6/ablation/static-atten/88.0173% never computed).

**13 negative controls: all hit intended codes (static trace), fail-closed, no shadowing.**
R5_01 rank-3 → `min_slack=0` → `ERR_FARKAS_BARRIER_FAILED` (checked before rho) ✓; R5_02 W-row0 sum 5/d 3=5/3≥1 with Farkas v=(4,1,1,1) slacks>0 → `ERR_GERSHGORIN_NON_CONTRACTIVE` ✓ (correctly distinguishes weighted-Farkas pass from unweighted row-sum fail); R5_03 `G_3(5/8)>2`→`ERR_RICCATI_G3_EXCEEDED` ✓; R5_04 `G_4(3/5)>2`→`ERR_RICCATI_GK_EXCEEDED` ✓; R5_05 h2-static gain<90%→`ERR_KERR_GAIN_FLOOR_VIOLATED` ✓; R5_06 h_ctrl2-dynamic gain<90%→same ✓; R5_07 k_qq=0,I=0 unmitigated→avalanche≥0.4→`ERR_KERR_AVALANCHE_UNCONTAINED` ✓; R5_08 MAX+1→hi=2^63→`ERR_DETREDUCE_127B_OVERFLOW` ✓; R5_09 `2^1000` pack→same ✓; R5_10 `True`→`ERR_STRICT_INT_REQUIRED` ✓; R5_11 11 MiB@x8=0.9612ms≥0.5→`ERR_PCIE_BUDGET_EXCEEDED` ✓; R5_12 `c_s=0`→`ERR_ZERO_COST_NEUTRAL_DRIFT_OBSTRUCTION` ✓; R5_13 bleed=1/10→`ERR_DI1_QSI_LOOP_BLEED` ✓. `expect_error` raises `ERR_CONTROL_WRONG_CODE`/`ERR_CONTROL_NOT_RAISED` and lets foreign exceptions propagate (fail-closed). Note: the `c_s=0` oracle *rejects* rather than emitting `0/1`; the prose boundary `ΔF_QSI(0)=0` is trivially consistent with `−c_s` but never computed (by design).

---

## Monographs, README & Hygiene Parity Summary

**Recomputed identities (all ✓ unless noted):** 5.5 MiB=5,767,168 B; `22528/46875=0.4806 ms`; `+0.001=0.4816<0.5`; 11 MiB@x8=`0.9612>0.5`, @x16=`0.4806<0.5`; Gen5x16 `0.180 ms`, NVLink900 `0.013 ms`; async `0.577+0.4806+0.001=1.0586 ms`, `1.0586/173.72→99.391%` hidden, `1µs/173.72ms=0.000576%` stall; `32/184.2=173.72`, `32/98.7=324.21 ms`; `2·128·128·32=1,048,576` FLOPs, `1µs/200µs=0.5%`; `13395/3861=3.4693`; `(K_A/κ)²=(4/9)²=16/81=19.75%`; `g_2(1/10)=42/173≈0.24277`; `E_low≈0.0988` (15% of K_A); `C_4=3^{3/4}/4≈0.56988`, `+13.98%` vs C_2; `g_4(7/20)≈0.2326<0.24`; `100−71.7856=28.21%`, `100−72.4801=27.52%`; `71.79/0.0079≈9087`; `−10log10(0.9)=0.46 dB`; Riccati 49/25, 272/125, 129/64; `400/2000=1/5`; fitness 359/200, 149/200, −3/20; `40/3=13.33`; DI-1 `−11.46%`; EV/cost `4686/175=26.78`, `153/5=30.6`, `4806/175=27.46`, `17136/625=27.42`, `6747/250=26.99`; `(q+p)²−(q−p)(q+3p)=4p²`; `2^1000` bit_length 1001; W8_s norm² 145,586,864,588,280 is 48-bit. **Failures:** `68.58−2.92=65.66≠65.67` (P2-2); DI-2 `1.00×1/5=0.20≠0.40` (P2-1); "12 subsets" vs 10 (P2-3).

**Scope honesty:** Generally strong — explicit kills (h=2 Kerr 71.79%<90%, MoE zero-sum simplex 0/15, 2.0 bpw serial loop, vanilla IC 50–1000×, sync 11 MiB>0.5 ms, 53.1% stealth penetration, 55% ker(Δ³) leak, neutral-drift wall) are stated candidly without moving thresholds, and local micro-benchmarks are separated from multi-GPU/foundry scale-out. Deductions: README "every rational threshold" overclaim (P1-3) and "Verified" empirical tables with no shipped artifacts (P2-12).

**Links:** All relative Markdown links resolve (`./LICENSE`, `./lean/`, `./specs/`, `./scripts/verify_specs_exact_q.py`, per-module `./lean/*.lean`, spec `../lean/*.lean`, `../scripts/...`, `./02_...`). No broken links. `lakefile.toml`/`lake-manifest.json` (`packages: []`)/`lean-toolchain` (`v4.36.0`) consistent with zero-dependency claims; reproduction commands (`lake build`, `lake env lean VerifyAxioms.lean`, `leanchecker --fresh`, `python3 -I [-O] [-W error] -B`) are well-formed (not executed).

**Licensing/hygiene:** `LICENSE` boilerplate-only (P1-1); upstream Apache-2.0 claims unverifiable/likely MIT + repo-name drift (P2-8); `[PRE-AUDIT / TEAM-OPEN]` internal markers (P1-2); `SiliQwen-4 B2 Pro` codename (P2-7); `8 GiB RTX 3080` inaccuracy (P2-6); `ncclRedOpCreatePreMulSum` misuse (P2-9). **No secrets, tokens, local host paths, or credential leaks found in any file.** `.gitignore` is benign.

**Bottom line:** The formal kernel and exact-Q verifier are mathematically sound and genuinely constructive as far as static review can establish (P0=0). The blockers are publication-hygiene and scope-honesty, not mathematics: complete the LICENSE, strip internal markers, and reconcile the verifier-coverage claims with what the script actually computes.

---

## 2. Reviewer 2 — `vibe` CLI (`mistral-large-4-0`)

- **Invocation:** `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 48 --time-limit 360 --output json`)
- **Execution Telemetry:** `rc=0`, `elapsed=83.4s`, `6` assistant turns, `20` `file_system.read_file` calls (`0` shell/write), `318,431 B` raw JSON log, `homing=ORBITING (p_fail=0.19)`.
- **Raw Verdict:** `NEEDS-FIX` (`P0=0 | P1=1 | P2=4`)

### Verbatim Critique (`vibe` / `mistral-large-4-0`)

All files audited and key rationals independently recomputed. Here is the report.

---

VERDICT: NEEDS-FIX
SEVERITY COUNTS: P0=0 | P1=1 | P2=4

## Findings

**P1**
1. `README.md:1` and `README.md:33` — Public H1 and repo-structure comment carry the internal workflow/status tag `[PRE-AUDIT / TEAM-OPEN]`. This is exactly the "leaked internal workflow/tracking identifier" category the release-hygiene rubric flags as publication-blocking. Impact: internal pipeline state exposed in a public-facing document. Fix: replace with a public-facing label (e.g., drop the tag) before release.

**P2**
1. `lean/MultiChannelQSIContraction.lean` (`gershgorin_row_geom`, ~L990) — helper carries a vacuous hypothesis `(hD : D ≤ D)` (trivially true, immediately discarded via `have _ := hD`). Harmless and not among the 38 printed theorems, but it is dead weight; fix by deleting the parameter.
2. `specs/03` vs `scripts/verify_specs_exact_q.py` — verifier coverage gap: spec-03's table values `h=3 (99.0351%)`, `h=6 (99.9998%)`, `h_ctrl=6 (99.9043%)`, and the sink-only ablation `72.4801%` are **not** exercised by the verifier (it checks only h=2 baseline 71.7856%, cascaded h=4 99.9528%, dynamic h_ctrl=4 98.8700%, plus negative controls h=2 static/dynamic and unmitigated). Fix: add the three missing rows/ablation to `check_kerr_h2_vs_h4()`.
3. `specs/02` §5 and `README.md` — council gain stated as `+65.67 pp`, but displayed values `68.58% − 2.92% = 65.66 pp`; 65.67 is only reproducible from unrounded inputs. Fix: print one more decimal or state the unrounded recall values.
4. `scripts/verify_specs_exact_q.py` `audit_self_ast()` — blind spot: it does not flag `ast.Pow` with a negative integer exponent (e.g., `2 ** -1` yields a float at runtime) nor `ast.USub` applied to non-Constant float expressions. All current code is clean, but the audit would miss that bypass. Fix: add a Pow-node check rejecting negative exponents.

## Lean 4.36.0 Audit Table (38/38)

All modules: zero `sorry`/`admit`/`axiom`/`partial`/`unsafe`/`native_decide`/`decide`/`simp`/`omega`; `lake-manifest.json` has `"packages": []`; `VerifyAxioms.lean` lists exactly 17+8+13 = 38 theorems matching the modules. All hypotheses non-vacuous (concrete witnesses exist: N=32 HALO `r1=12, r2=48, K_A=24` with `576=12·48`, `480=8·60`; d=4 `basis4(c2,5)`).

| Module | Theorems | Status |
|---|---|---|
| CausalEndocrineGate | 17/17 sound, non-vacuous, prose-parity OK (`divQ`=⌊n/1024⌋, `Z` Grothendieck rollback, `D³` annihilation, PCIe witnesses 5767168·2000<1.2e10 etc. all check) | PASS |
| QuorumQuenchingSafety | 8/8 sound; `coupledKqq` truncated subtraction is intentional (subversion model) and guarded by `nat_sub_lt_of_lt_add`; T5's `m−1` guarded by `1≤m` | PASS |
| MultiChannelQSIContraction | 13/13 sound; `hillSat` matches spec-02 formula exactly; T4 witness verified (rank-3 fixed point at `basis4(c2,5)`, full-rank `ρ_inf=8/14=4/7`, Farkas slack 6, extinction ≤5) | PASS |

## Exact-Q Verifier & Negative Controls

- Purity: zero float literals, zero `ast.Div`/`/=`, zero bare `assert`, strict `type(x) is int` (rejects `bool`), strict `Fraction` domain, no CRLF — confirmed by reading every line plus `audit_self_ast()`.
- Math parity independently recomputed: `ρ_inf=4/7`, `min_slack=6`, `G_3(3/5)=49/25≤2<272/125=G_4(3/5)`, `G_3(5/8)=129/64>2`, `g_2(1/10)=42/173>6/25`, `g_4(7/20)≈0.2326<0.24`, `(4/9)²=16/81`, `ΔF_B1=359/200`, `ΔF_QSI=−3/20`, stealth−solo `=149/200`, PCIe `22528/46875 ms` (5.5 MiB x8 = 11 MiB x16), `0.9612 ms` (11 MiB x8), DetReduce 127-bit pack/unpack round-trips at ±2^126 boundaries — all exact.
- `R5_01..R5_13`: each fails with its intended named code (Farkas barrier, non-contractive, Riccati G3/G4, Kerr gain floor ×2, avalanche, 2-limb overflow ×2, bool-as-int, PCIe budget, c_s=0 neutral drift, DI-1 bleed) — no shadowed exceptions.
- Caveat: spec-03 h=3/h=6/h_ctrl=6 and 72.4801% ablation rows unverified (P2-2 above).

## Monographs, README & Hygiene Parity

Cross-document numbers reconcile (71.7856%↔71.79%, 9,087× ≈ 71.79/0.0079, 0.4806+0.001=0.4816, 1.0586 ms total, 16/81≈19.75%, C_h lift 13.98%, 25× leakage, DI-2 400/2000=1/5, 14.60→1.00 digests). Scope honesty is good: micro-benchmarks explicitly separated from multi-GPU/foundry claims; negative results (h=2 kill, MoE 0/15, stealth drift wall) stated candidly. LICENSE is complete Apache-2.0. Relative links all resolve. Only hygiene defect is the `[PRE-AUDIT / TEAM-OPEN]` tag (P1-1).
