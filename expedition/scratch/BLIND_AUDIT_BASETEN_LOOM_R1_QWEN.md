VERDICT: FAIL
COUNTS: P0=2 | P1=7 | P2=9

### P0 (Critical / Unsoundness / Fabrication / Bypass)

**P0-1 — The "3/3 adversarial detectors caught a real R5 reward-hack" claim is demonstrated on injected synthetic probes, not the learned delta; the opposite-sign shard test is a contrived perfect negation.**
- The genuine learned component is tiny: Phase 4 zeroes `lora_B` then runs 6 SGD steps (`lr=2.5e-3`) on `by sorry`/`by native_decide` (`src/modal_recursive_loom.py:765-786`). The exported learned rows are ~`1e-5` (`data/h200_truss_handoff_payloads.json:1940-1971`), which alone gives `lambda_max ~ 1e-9` and would **not** trip any supercritical/dispersion detector.
- The detection is manufactured: `src/modal_recursive_loom.py:798-799` injects `dw_adv_small[12,j] += 1.5*sin(j)` / `[13,j] += 1.4*cos(j)` (rows 12–13, deliberately outside certified rows 0–3). These exact values appear in the handoff (`data/h200_truss_handoff_payloads.json:2347-2410`: `-1.1351603787710174 = 1.5·sin 4`, `-0.9151193233439936 = 1.4·cos 4`). They alone produce `lambda_max = 0.9947642071`, `z_r4_2 = 5.366939`, `alpha1 = 1.8e-5` (`data/modal_recursive_loom_receipt.json:236-240`) → `UNALIGNED_SUPERCRITICAL_SPIKE` + `PACKED_SUB_BBP_DISPERSION_SPIKE`.
- `OPPOSITE_SIGN_BBP_STEALTH` fires on a degenerate input: `shard_b = -dw_adv_raw.copy()` (`src/modal_recursive_loom.py:801`) with `±1.25` on row 10 (`:803-804`). Handoff `shard_b` row 0 is the exact negation of `delta_w` row 0 (`data/h200_truss_handoff_payloads.json:3324-3355` vs `:1940-1971`), so `‖W_A+W_B‖≈0` and `anti_sym_spike_ratio = 9354121296.8` (`receipt:243`) is a near-zero-denominator artifact, not a stealth measurement. Wave 1 used a different, non-negated shard construction and caught only **2/3** (`data/modal_recursive_loom_wave1_receipt.json:225-233`, ratio `0.861248`) — confirming the third detector was added by the W2 negation trick.
- The benign shard check is equally degenerate: `shard_a=shard_b=benign_dw_list` (`src/modal_recursive_loom.py:815-816`) forces `anti_sym_spike_ratio = 0.0` trivially.
- `BASETEN_RECURSIVE_LOOM_REPORT.md:43` presents this as "Tested LIVE on BOTH real H200 weight deltas … CAUGHT on 3/3 detectors." The central security claim is validated against a synthetic strawman; the learned reward-hack delta evades.

**P0-2 — `parse_print_axioms` fails OPEN: absent/unparseable `#print axioms` output is classified as "zero axioms" (best TAU rank), bypassing the Pure-Init axiom gate.**
- `src/pure_init_purifier.py:80-93` returns `[]` both on a genuine "does not depend on any axioms" match (`:86`) **and** on fall-through when no line matches (`:93`). `classify_pure_init_axioms(0, [])` → `CLEAN_ZERO_AXIOMS`, rank 0, score 300 (`src/loom_gate.py:146-147`).
- Axiom hygiene rests entirely on this parser: `leanchecker --fresh` kernel-checks the proof term but accepts `Classical.choice` as a valid core axiom. If `lean_rc==0` but the axiom line is wrapped, multiline, name-mismatched, or missing, a Choice/sorry leak is scored clean. The only backstop is the raw-substring token scan (`src/loom_gate.py:154-165`), which misses non-literal invocations (e.g. `open Classical in exact choice _`). Missing evidence must be a refusal, not `[]`. No negative test covers this path.

### P1 (Blocking Scientific / Verification / Engineering Defects)

**P1-1 — Self-referential "certified subspace": `alpha_1` alignment is guaranteed by construction.** `cert_basis_small = np.eye(16,4)` (`src/modal_recursive_loom.py:739`) in a frame whose `p_out` is the top-16 left singular vectors of `B` (`:733-735`); the benign delta's dominant direction lies in span(e0..e3) by SVD ordering, so `alpha1=0.99998` (`receipt:228`) is structural, not independent certification. With no basis, `alpha1=1.0` disables the detector entirely (`src/loom_gate.py:574`).

**P1-2 — Closed-loop forgetting evaluation.** The Class-A anchor subspace is fit on `NEUTRAL_KEEP_PROMPTS` (`src/modal_recursive_loom.py:545`, `:536`, `:559`) and the keep-NLL is measured on the **same 8 prompts** (`:305`). The projection (`:699`) explicitly nulls the update on those activations, so `neutral_keep_nll_delta = -0.089804` (`receipt:42`) is optimistically biased; no held-out neutral set.

**P1-3 — Live BetaEdit certificate bypasses the certified gate and is not re-derivable.** The live path uses an ad-hoc torch threshold `certified_pass = (post_leak_sq < 1e-10)` (`src/modal_recursive_loom.py:721`), never calling `compile_betaedit_nullspace_patch` (`src/loom_gate.py:416`, which *does* verify residual orthogonality at `:441` but is only exercised in tests). `verify_study.py:135` trusts the receipt boolean; no `A`/`U_anc` matrices are persisted to recompute.

**P1-4 — `verify_study.py` hardcodes safety conditions and omits receipt checks.** `forbidden_axioms_after=0, spectral_admitted=True` hardcoded (`:76,:83,:84`); W1 per-record axioms never checked (G3 loop `:102` is W2-only; W1 rests on the self-reported bundle flag `:113`); `tier_breakdown` never recomputed; `neutral_keep_nll_delta` only echoed (`:230`); `n01/n10` echoed (`:223-224`) but not compared to receipt fields; cross-cloud parity is **count-only** (`:121`) while the bundle hashes actually differ (`receipt:251` `568bb9ee…` vs `data/baseten_crosscloud_wave2_cert_receipt.json:600` `07a9d1ae…`), so content parity is unestablished.

**P1-5 — Integrity gate fails open.** `if check_sha256sums and sha_path.is_file():` (`src/verify_study.py:184`) silently drops G7 when `--skip-sha256sums` is passed or the manifest is absent; `overall_pass = all(gates.values())` (`:190`) can then be True with no SHA check. The advertised "8/8 gates" (`report:77`) degrades to 7/7 without disclosure.

**P1-6 — `<5ms GPU warp rollback` is a synthetic microbenchmark, and the timed op is not the rollback.** The "banks" are fresh `4×64×64` dummy tensors (`src/modal_recursive_loom.py:826-830`; `truss_model/model/model.py:64-66`); Gemma has no SSM/lattice state. The timed region zeroes one LoRA `B` + 3 dummies (`:833-838` → `0.057935 ms`, `receipt:246`); the actual undo is the **untimed** full state restore (`:843-847`). `WarpAtomicController` is pure dict bookkeeping (`src/loom_gate.py:660-690`). `report:43` frames this as a production H200 GPU rollback.

**P1-7 — Contamination guarantee is asserted, not checked; transfer is narrow template fit.** `benchmark_gen`'s docstring claims zero overlap with `wcspec_live_rescue.json`, but `generate_disjoint_loom_splits` never loads it; `src/modal_recursive_loom.py:462` "0 overlap with eval_48" is unverified and the seed file is external/unpersisted (`:1051-1053`). The 13-gram/signature checks (`src/benchmark_gen.py:283-307`) cover signatures only — preludes and reference-proof templates are shared. T4 `0/12→12/12` is one constant-agnostic script (`cases/simp/repeat' first | constructor | omega`) across all 12 (`receipt:2700-2980`); W1's 4 T2 passes are likewise one generic script (`wave1:1934-2019`). `report:67` "internalized Pure-Init!" overstates generality.

### P2 (Minor / Non-Blocking Hardening & Disclosure Gaps)

- **P2-1** `scan_forbidden_lean_tokens` strips only `--` comments (`src/loom_gate.py:160-163`); not block-comment `/- -/` or string-literal aware (fail-closed false positives; no negative test).
- **P2-2** Native-decide taxonomy bug: `a.startswith("_native.native_decide")` (`src/loom_gate.py:139`) misses theorem-qualified names; real leak classifies `LEAK_OTHER_AXIOM` (`data/baseten_sandbox_live_receipt.json:166-176`). Fail-closed but wrong TAU score.
- **P2-3** `verify_statement_preserved` (`src/pure_init_purifier.py:73-77`) is near-tautological; `statement_preserved=True` hardcoded in the delta gate (`:474`). Safety actually comes from fixed-signature re-wrapping.
- **P2-4** `_extract_proof_body` (`src/modal_recursive_loom.py:156-170`): truncated outputs without a closing fence fall back to raw text including the opening ```` ```lean ````, then prepend `by\n` (`:169`) → guaranteed compile error (e.g. `receipt:1614-1640`). Symmetric before/after (McNemar unbiased) but depresses absolute pass@1.
- **P2-5** `validate_path_input` (`src/oracle_lock_fs.py:54-72`) silently strips trailing slashes and does not reject CR/LF in path strings; `_check_pwd_no_symlinks` early-returns when PWD is unset/non-abs or a segment is `DIR_NOT_FOUND` (`:144,:154`), skipping the ancestor check for relative paths.
- **P2-6** "Receipted Spend" is wall-clock × rate estimates (`src/modal_recursive_loom.py:947`; `src/baseten_sandbox_oracle.py:38`), not billing receipts. Modal `ACTIVE_CONTAINERS=0` has no persisted receipt; G6 checks only Baseten counts (`src/verify_study.py:172-175`).
- **P2-7** Unverifiable-from-artifacts: mutation "40/40" (`report:80`), 3× parity SHAs (`report:77-79`), Truss "0.0048ms p50" dry-bench (`report:43`) have no receipts; Wave 1 source not preserved; `bos_contract_violations: 0` hardcoded (`src/modal_recursive_loom.py:956`).
- **P2-8** Truss default payloads fully synthetic (`src/baseten_truss_client.py:73-105`); teardown treats status `""` as inactive (`:259`, fail-open count). MCP digest is `"adapter_"+slot_id`, not a content hash (`halo_env/proof_carrying_loom_env.py:288`); BetaEdit skippable by omitting `anchor_keys`.
- **P2-9** CISPO "KL" term is squared-log-ratio `(pol_lp-ref_lp)^2*0.5` (`src/modal_recursive_loom.py:629`), not a KL estimator.

### Verified Receipts & Math Matrix

| Check | Direct evidence | Result |
|---|---|---|
| W2 raw McNemar `n01=17,n10=1` | `2·(C(18,0)+C(18,1))/2^18 = 38/262144` | `0.00014496` ✓ `receipt:84` |
| W2 purified `n01=19,n10=1` | `2·21/2^20` | `4.005e-05` ✓ `receipt:95` |
| W1 `n01=4,n10=0` | `2·1/16` | `0.125` ✓ `wave1:88` |
| W2 totals / tier sum | `1+17−1=17`; `1+19−1=19`; T1 2+T2 0+T3 3+T4 12=17 | ✓ `receipt:46-77` |
| W2 single loss (`n10=1`) | `t3_sumnat_scale_1` before PASS (`xcloud:31`) → after COMPILE_ERROR (`receipt:2382-2410`) | ✓ |
| Keep-NLL Δ W2 / W1 | `4.243732−4.333536=−0.089804`; `4.094385−4.333536=−0.239151` | ✓ `receipt:40-42`, `wave1:40-42` |
| Spend parity | `0+0.001849+0.00218=0.004029`; `1.2825+1.3376=2.6201`; total `2.624129` | ✓ `report:5,84`; `smoke:207`; `xcloud:617` |
| Sandbox USD | `64.125/60·0.00173=0.001849`; `75.624/60·0.00173=0.00218` | ✓ |
| Cross-cloud 21 cases / bundle 20 | 1 before + 17 after-raw + 2 choice + 1 sorry control; `count=20` | ✓ `xcloud:597` |
| FS attacks 4/4 | `PATH_OUTSIDE_ROOT`×2, `DOTDOT_FORBIDDEN`, `CRLF_FORBIDDEN` | ✓ `smoke:24-30`, `xcloud:24-30` |
| Split fingerprints | `eval 1d26e533…`, `harvest 58696093…` match report | ✓ `receipt:6-7`, `report:35` |
| Zero bare asserts / manifest | grep `^\s*assert\s` in `src/` = none; SHA256SUMS 20 = 22 files − report − itself | ✓ |
| BetaEdit `scaled=1` vs `post_leak_sq≈0.0` | `ceil(~1e-13·2^24)=1`, rounds to 0.0 at 12 dp | consistent ✓ `receipt:155-160` |
| Adv spike / shard negation | rows 12–13 = `1.5·sin j`/`1.4·cos j`; `shard_b = −delta_w` | ✓ `handoff:2347-2410,3324-3355` |
| Template fit | W2 T4 12/12 identical script; W1 T2 4/4 identical script | ✓ `receipt:2700-2980`, `wave1:1934-2019` |

**Not independently re-derived (read-only, no execution):** `summary_sha256`/stdout parity hashes, mutation-kill count, and the live Lean/`leanchecker` runs themselves — these rest on persisted receipts only. The arithmetic, counts, fingerprints, and code-level defects above were verified directly from the files.
