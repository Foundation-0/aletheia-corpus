# SOP-11 R1 External Adversarial Audit Report — Track S192 (`EXP-Q84c`: Portals 231–233 `ultrametrica` + `kenwu-lab` + `openai/math` `oaM`)

- **Audit Target:** `$HOME/Projects/expedition/track-s192-p231-exact-math/` (`EXP-Q84c`, `10` files, `3,517` lines; `PREREG_W22_S192_P231_MATH.json` `057018f50338daf3fff8234df98e40e1f77b7434b75b8c2a7322a0d47e43b31a`, `STAGE1_VERDICT.json` `e350ac9bac3048c5124777b645a34c27611069220de4fbb77df91a353b0431c4`, `S192_REPORT.md` `d19ab5595d76d63d5c7db81cbcdba2c3c15794ccc83f58c61c77704e11ed5090`, `s192_safe_io.py` `3a29d390596dd147f9916a83419a5c188b7913dd50f8aaa43e4a6ce72db9b13c`, `lean_public_coverage_auditor.py` `c15e19b11352ae0f6f4afae8fbf18836c4ecdc77b75b3416139183bd479df388`, `cs09_small_index_detector.py` `258d6eb915694fcd4a0df7815640b2b25051745d5e2a734146645103555aed7c`, `s192_exact_oracles.py` `fdddb0a1222354cd5a7edde631a2f5178bce7a29a50eb39a78305fb3ac37e70a`, `s192_verify_all.py` `492e1a68be65c25698eae0d51edf7cf4cc113619fb9698f3c6f7dd4141b845ac`, `test_s192_exact.py` `2c2913427c3a522817b0b13826b1a3b2339dfdefad45d5476867527755328a33`, `S192ExactCompanion.lean` `859b9dc185d7451dd591a6749943a660267a1aa94b7bd814da3271ab71175439`)
- **Date:** `2026-11-28` (`18:19:06Z`–`18:25:22Z`)
- **Execution Constraint:** Strictly CPU-only read-only audit (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` PyTorch/GPU/HF loads, `0` Claude invocations, `track-s190-cellular-es-actquant/` & `track-s191-luminabench-exact/` untouched, target directory unmodified)
- **Joint Adjudicated R1 Disposition:** **`NEEDS-FIX | HIGH=5, MED=9, LOW=6`** (`20` adjudicated findings after deduplicating and independently probing external outputs; `SNAP_DELETED=1`)
  - **Muse (`muse 1.4.25-R9361.1` / `muse-wonder-full-1.0`):** `FAIL | HIGH=8, MED=10, LOW=7`
  - **Vibe (`vibe 3.1.4` / `mistral-large-4-0`):** `NEEDS-FIX | HIGH=0, MED=3, LOW=6`

---

## 1. CLI Provenance & Snapshot Isolation Log (`SOP-11` / `SOP-17` / `SOP-20`)

Both non-Claude external audits received clean blind prompts (`BLIND_PROMPT_OK=1`: `0` model, vendor, tier, or CLI names inside prompts) with a full `wc -l`/`rg -n` section map over one read-only (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`) snapshot at `$HOME/.cache/aletheia-snaps/s192_audit/r1/` containing all `10` target files (`SNAPSHOT_MANIFEST_SHA256=e360c4b59b51472892d63deb7696121e511901121daecc0453048d4a17cabc45`). The entire `$HOME/.cache/aletheia-snaps/s192_audit/` workspace was removed post-audit (`chmod -R u+w` + `rm -rf`; `SNAP_DELETED=1`).

| CLI & Version | Model ID | Exact Invocation Flags | Snapshot Manifest SHA-256 (`10` files) | Usage / Exit | External Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`muse` (`1.4.25-R9361.1`)** (`muse exec`) | `muse-wonder-full-1.0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 muse exec --model muse-wonder-full-1.0 --prompt-file <BASE>/prompt_muse.txt --workspace <BASE>/r1 --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json` | `e360c4b59b51472892d63deb7696121e511901121daecc0453048d4a17cabc45` | `RC=0` (`3` model calls, `0` cancelled/failed, `13` `tool.read_file` calls, `0` delegation calls; `195,939` in / `124,380` cached / `11,845` out / `6,886` reasoning tok) | **`FAIL \| HIGH=8, MED=10, LOW=7`** |
| **`vibe` (`3.1.4`)** (`$HOME/.local/bin/vibe`) | `mistral-large-4-0` | `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 $HOME/.local/bin/vibe --model mistral-large-4-0 --workdir <BASE>/r1 --prompt-file <BASE>/prompt_vibe.txt --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text` | `e360c4b59b51472892d63deb7696121e511901121daecc0453048d4a17cabc45` | `RC=0` (`3,786 B` stdout, `180 B` stderr; parallel `read_file`-only batches) | **`NEEDS-FIX \| HIGH=0, MED=3, LOW=6`** |

---

## 2. Deterministic CPU Verification Observed Results (`CUDA_VISIBLE_DEVICES=""`, `0` PyTorch)

1. **`test_s192_exact.py -v` (`3x -I` Parity: `-I -B`, `-I -O -B`, `-I -B -W error`):**
   - **`3/3 PASS`** (`Ran 6 tests`, `OK`; normalized output SHA-256 `843b6a70f18b89ce7a33774a3a0a7da60aca04066beedd696474a8f00309dab0`; raw SHAs `595662e3...`, `3c10aa4f...`, `031d09b2...`).
2. **`s192_verify_all.py --json` (`3x -I` Parity):**
   - **`3/3` bit-identical `PASS`** (`rc=0`, `9,907 B`, stdout SHA-256 `db68265461c2badb2506abe26bf14d835f57dfff3feca2f8d74a921518d270c8`).
   - With `--live-lean --json`: `rc=0`, `10,123 B`, stdout SHA-256 `56fd30a962ec2acf268063f82e6183a1cac06bdd7cacca6e54bc7111c1081cbb`.
   - Independent recomputation of `STAGE1_VERDICT.json`'s `deterministic_payload_sha256` (excluding `artifact_sha256s` and `deterministic_payload_sha256`) matched **`True`** (`b5abeb59d606fe6e4a57b5001cc7bb73908ac7aa551849669f82927e728060f0`).
3. **Live `Lean 4.36.0` Compilation (`S192ExactCompanion.lean`):**
   - `lean S192ExactCompanion.lean` exited `0` with `0` warnings and `11` `#print axioms` output lines:
     - `1` zero-axiom (`[]`: `p231c_oam_rank_floor_and_w12_obs3_witnesses`),
     - `1` `[propext]` (`revBin_succ`),
     - `6` `[propext, Quot.sound]`,
     - `3` `[propext, Classical.choice, Quot.sound]` (`p231a_monna_involution_universal`, `p231a_monna_ball_contiguity_universal`, `p231a_tree_schur_elim_and_pivot_pos`).
   - Child peak RSS measured via `resource.getrusage`: `529,216 KiB` (`516.81 MiB`).
4. **Aletheia `audit-check` & Independent AST Scan:**
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s192-p231-exact-math --scripts cs09_small_index_detector.py lean_public_coverage_auditor.py s192_exact_oracles.py s192_safe_io.py s192_verify_all.py test_s192_exact.py --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors`: **`PASS`** (`files_scanned=10`, `py_files_scanned=6`, `json_files_scanned=2`, `r4_scripts_checked=6`, `r4_scripts_passed=6`, `lean_files_checked=1`, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` bare `assert`s, `0` safety/ancestor/symlink findings).
   - Independent AST walk across all `6` `.py` files: `AST_FLOATS=[]`, `AST_BARE_ASSERTS=[]`, `AST_DUP_DEF={'_main': ['cs09_small_index_detector.py:374', 'lean_public_coverage_auditor.py:487', 's192_exact_oracles.py:891', 's192_verify_all.py:261']}`.
5. **Independent Adversarial Math & Auditor Probes (Executed in Temp Sandbox from Read-Only Snapshot):**
   - Live `lean 4.36.0` compiled `def leak : String := s!"{(sorry : Nat)}"` (`RC=0`, `'leak' depends on axioms: [sorryAx]`) AND `def s1 : String := r#" " "#\ntheorem evil : False := sorry\ndef s2 : String := r#" " "#` (`RC=0`, `'evil' depends on axioms: [sorryAx]`), while `scan_lean4_text(..., require_zero_mathlib=True)` returned **`clean=True, findings=[]`** for both.
   - Live `lean 4.36.0` compiled (`RC=0`) a file with `@[simp] theorem attr_thm`, `theorem «quoted_thm»`, `theorem α_thm`, and `theorem top_thm`, while `extract_public_theorems()` returned only `['top_thm']` and `audit_lean_project_coverage()` returned **`passed=True`** leaving `3/4` public theorems unaudited.
   - Live `lean 4.36.0` confirmed `namespace Foo / section Foo / end Foo / theorem still_in_foo` places `Foo.still_in_foo` in `Foo`, whereas `extract_public_theorems()` returned `'still_in_foo'`.
   - `audit_lean_project_coverage()` returned **`passed=True`** when `comparator.json` set `"permitted_axioms": []` while `audit.txt` reported `'t1' depends on axioms: [propext]`.
   - `read_regular_utf8_nofollow()` succeeded through a symlinked parent directory.
   - Independent `K_4` unweighted `spfa_min_cost_flow_exact` gave `320/99` (`!= -4`), while `curvedGenKappaQ(p=2)` on `K_{1,3}` gave `-6` (`!= -4`).
   - Independent exhaustive check confirmed: all `2^16` vectors under the extended Hamming `[16,11,4]` matrix contain **`2,048` codewords** with **`d_min = 4`**; `k = 1..22` all satisfy `(k % 4 == 2) => mirage at n=19`; `S^3` orthogonal unit quaternions `(0,1,0,0), (1,0,0,0), (0,0,1,0)` satisfy pairwise dot products `0` and `dot(p, x+y) = 0`; and Kantorovich dual flow `y_star` satisfies exact flow conservation `{0: 2, 1: 5, 2: -7}`.

---

## 3. Adjudicated Findings (`HIGH=5, MED=9, LOW=6`)

### HIGH (`5`)

1. **`R1-H1` — Lean Lexer Desynchronization on String Interpolation (`s!"{...}"`) & Raw Strings (`r#"..."#`) (`lean_public_coverage_auditor.py:45-120`).** *(Both Muse H1 & Vibe M1; verified live)*
   - *Mechanism:* `strip_lean4_comments_and_strings()` blanks every character between unescaped `"` delimiters without parsing Lean 4 `s!"...{<expr>}..."` / `m!"..."` / `f!"..."` brace-depth interpolations or hash-delimited raw strings `r#"..."#`. Any quote inside `r#" " "#` flips `in_string` parity and blanks subsequent code.
   - *Verified Live Triggers (`lean 4.36.0` `RC=0`, `'...' depends on axioms: [sorryAx]`):* Both `def leak : String := s!"{(sorry : Nat)}"` and `def s1 : String := r#" " "#\ntheorem evil : False := sorry\ndef s2 : String := r#" " "#` pass `scan_lean4_text(..., require_zero_mathlib=True)` with **`clean=True, findings=[]`**.
   - *Fix:* Implement brace-depth interpolation parsing for `s!"..."`/`m!"..."`/`f!"..."` and hash-counted `r#*"..."#*` raw-string lexing, and add regression mutants to `run_tamper_rejection_suite()`.

2. **`R1-H2` — Public-Theorem Extraction Blind Spots & Namespace/Section Stack Corruption (`lean_public_coverage_auditor.py:147-177`).** *(Muse H2; verified live)*
   - *Mechanism:* `extract_public_theorems()` matches only line-initial `(?:public|protected|noncomputable|unsafe|partial)* theorem ([A-Za-z0-9_.']+)`. It misses attribute-prefixed declarations (`@[simp] theorem ...`), guillemet-quoted or Unicode theorem names (`theorem «quoted_thm»`, `theorem α_thm`), `lemma` declarations (Mathlib4 mode), and multi-line headers (`theorem\n foo`). Furthermore, `ns_stack` conflates `section` and `namespace` names (`section Foo / end Foo` inside `namespace Foo` pops `Foo`) and ignores bare `end`.
   - *Verified Live Triggers (`lean 4.36.0` `RC=0`):* A file containing `@[simp] theorem attr_thm`, `theorem «quoted_thm»`, `theorem α_thm`, and `theorem top_thm` produces `extract_public_theorems() == {'top_thm'}` and passes `audit_lean_project_coverage()` (`passed=True`) while `3/4` public theorems are unaudited; `namespace Foo / section Foo / end Foo / theorem still_in_foo` emits `'still_in_foo'` instead of `'Foo.still_in_foo'`.
   - *Fix:* Parse attributes/docstrings/multi-line headers, `theorem`/`lemma`, Unicode/guillemet identifiers, and separate `section`/`namespace` scopes.

3. **`R1-H3` — Comparator `permitted_axioms` Ignored & Name-Only Coverage Without Statement Parity or Fresh Lean Binding (`lean_public_coverage_auditor.py:180-306`).** *(Muse H4; `permitted_axioms` bypass verified live)*
   - *Mechanism:* `audit_lean_project_coverage()` validates only `set(perm_ax).issubset(allowed_axioms)` and `t in all_public` (`:261-269`), never checking `set(audited_map[t]).issubset(perm_ax)` for comparator targets. Nor does it bind `audit_log_path` to fresh `lean` compilation of the audited tree or compare `challenge_module` vs `solution_module` theorem types (allowing a weakened statement or `(h : 0 = 1)` vacuous binder under the same theorem name).
   - *Verified Live Trigger:* `comparator.json` with `"permitted_axioms": []` passes `audit_lean_project_coverage()` (`passed=True`) even when `audit.txt` reports `'t1' depends on axioms: [propext]`.
   - *Fix:* Enforce `set(audited_map[t]).issubset(perm_ax)` per target, reject duplicate/conflicting axiom-log records, and bind fresh `lean` `#print axioms` + `Spec`/`Solution` type parity when running live Lean verification.

4. **`R1-H4` — False `zero Classical.choice` Header & Axiom-Breakdown Discrepancy in `S192ExactCompanion.lean` (`S192ExactCompanion.lean:4`, `S192_REPORT.md:47`, `STAGE1_VERDICT.json:18`).** *(Both Muse H6 & Vibe M3; verified live)*
   - *Mechanism:* `S192ExactCompanion.lean:4` asserts `"Zero Mathlib, zero Classical.choice, zero sorry, zero native_decide."` Live `lean 4.36.0` proves **3 theorems depend on `Classical.choice`**: `p231a_monna_involution_universal`, `p231a_monna_ball_contiguity_universal`, and `p231a_tree_schur_elim_and_pivot_pos` (`[propext, Classical.choice, Quot.sound]`). Additionally, `S192_REPORT.md:47` lists `"1 zero-axiom [], 7 [propext, Quot.sound], 3 [propext, Classical.choice, Quot.sound]"` whereas live Lean outputs **`1` `[]`**, **`1` `[propext]`** (`revBin_succ`), **`6` `[propext, Quot.sound]`**, and **`3` `[propext, Classical.choice, Quot.sound]`**.
   - *Fix:* Either eliminate `Classical.choice` triggers (`omega` / classical `Decidable`) or correct `S192ExactCompanion.lean:4` and align `S192_REPORT.md:47` and `STAGE1_VERDICT.json` to the exact `[1, 1, 6, 3]` axiom breakdown.

5. **`R1-H5` — Hardcoded $S^3$ Quaternion Scalars & Near-Tautological Lean `CAT(0)`/`CAT(+1)` Wall Theorem (`s192_exact_oracles.py:709-718`, `S192ExactCompanion.lean:229-238`, `PREREG:126`, `S192_REPORT.md:52`).** *(Both Muse H7/H8 & Vibe M2)*
   - *Mechanism:* `s192_exact_oracles.py:709-718` assigns `cn_orth_lhs = Fraction(1)`, `cn_orth_rhs = Fraction(1, 2) + Fraction(1, 2) - Fraction(1, 4)`, and `cn_anti_violation = Fraction(4) - Fraction(0)` directly without constructing unit quaternions, computing dot products, or verifying spherical midpoints (`PREREG:126` specifies `"exact rational quaternion witnesses"`). In `S192ExactCompanion.lean:229-238`, `p231c_cat0_tripod_vs_cat1_s3_wall` proves only `(-3 * r * r < 0 ∧ -4 * r ^ 6 < 0) ∧ (1 * 4 > 3 * 1)` (`4 > 3`), containing no Gram matrix, quaternion coordinates, or CN inequality despite `S192_REPORT.md:52`.
   - *Fix:* Construct explicit unit-quaternion points on $S^3$, compute exact dot products/geodesic midpoints in `s192_exact_oracles.py`, and formalize the $3\times 3$ tripod Gram determinant / quadratic form and explicit $S^3$ CN excess expressions in `S192ExactCompanion.lean`.

### MED (`9`)

6. **`R1-M1` — Ancestor-Symlink TOCTOU & Non-Atomic Symlink-Following `write_lf_text` (`s192_safe_io.py:48-93, 157-161`, `s192_verify_all.py:91, 96, 127, 147, 284`).** *(Muse H5 & Vibe L4; verified live)*
   - `read_regular_utf8_nofollow()` sets `O_NOFOLLOW` on the leaf path only, allowing reads through symlinked ancestor directories (verified live), while `s192_verify_all.py` runs follow-symlink `.is_dir()`/`.is_file()` pre-checks. `write_lf_text()` claims `"Write UTF-8 LF-only file atomically"` yet uses `path.open("w", ...)` directly without temp-file+`os.replace` or symlink refusal.
   - *Fix:* Traverse directory components with `O_NOFOLLOW | O_DIRECTORY`, remove `.is_dir()`/`.is_file()` pre-checks, and write atomically via `tempfile` + `os.replace`.

7. **`R1-M2` — Static Trust Scanner Token Gaps & Portal File Coverage Scope (`lean_public_coverage_auditor.py:36-42, 129-138`, `s192_verify_all.py:97-123`).** *(Muse H3, M1, M10 & Vibe L5)*
   - `FORBIDDEN_LEAN_TOKEN_RE` omits `sorryAx`, `Lean.ofReduceBool`, `initialize`, `macro`/`macro_rules`/`elab`/`syntax`, `local instance`/`scoped instance`, and `set_option`; `import (Mathlib\b[^\s]*)` misses `import all Mathlib`; guillemet normalization covers only `«[A-Za-z0-9_]+»` without Unicode `Cf`/bidi screening; `VerifyAxioms.lean` `^#print` misses indented `#print axioms`. Meanwhile `s192_verify_all.py:97-123` uses non-recursive `UltrametricaProofs/*.lean`, omits `UltrametricaProofs.lean`/`SolutionBridge.lean` from theorem extraction, and never reads `CLAIMS.md` despite `PREREG:96`.
   - *Fix:* Harden `FORBIDDEN_LEAN_TOKEN_RE` + `Cf` checks, extract public theorems across the full module closure, and scan `CLAIMS.md` in `audit_portal_checkouts()`.

8. **`R1-M3` — `CS-09` Self-Conflict Provenance Bug (`n=19, conflict_with_n=19`) (`cs09_small_index_detector.py:124-134`, `STAGE1_VERDICT.json:125`).** *(Muse M2; verified live)*
   - Appending `(mod_exp, residue, n)` to `constraints` before scanning against `current_residue` causes `n=19` (`mod_exp=6 < max_mod_exp=9`) to trip on its own appended entry, recording `"n": 19, "conflict_with_n": 19` in `STAGE1_VERDICT.json:125` instead of the prior forcing constraint `n=3` (`alpha ≡ 259 mod 512`).
   - *Fix:* Track `max_mod_n` (`3`) and check the new constraint against existing constraints before appending.

9. **`R1-M4` — `CS-09` Short-Window Index-vs-Span Bug & Horizon Edge Cases (`cs09_small_index_detector.py:76, 158-193, 235-237`).** *(Muse M3 & Vibe L2; verified live)*
   - (a) `short_window_warning` checks `n_max < short_window_limit` instead of `span < short_window_limit` (verified live: `n_min=24, n_max=27` checks only `4` indices yet returns `short_window_warning=False` and `HORIZON_CONSISTENT_UNPROVED`); (b) `n_min == n_max` vacuously returns `consistent=True` (`checked_count=1`); (c) when both parities fail `OPPOSITE_PARITY_NOT_CONSTANT`, `detect_two_adic_congruence_mirage` returns `status="MIRAGE_REFUTED_AT_BOUNDARY"` with `failure=None`; (d) `empirical_global_crossover` (`last_failure + 1`) assumes global stability from a bounded trailing window, and `consistent_reports[0]` breaks ties silently.
   - *Fix:* Enforce `n_min < n_max`, base `short_window_warning` on `span`, populate `failure` when both parities fail, and qualify `empirical_global_crossover` as horizon-local.

10. **`R1-M5` — Synthetic `S161 q<25` Control in `cs09_small_index_detector.py` (`cs09_small_index_detector.py:352-356`).** *(Muse M4)*
    - `s161_adv = {q: (q < 25) for q in range(2, 30)}` passes a hardcoded literal threshold dict rather than recomputing any Track S161 predicate.
    - *Fix:* Compute the actual `S161` finite-$q$ predicate (or label explicitly as a synthetic threshold-detector fixture).

11. **`R1-M6` — Hardcoded / Circular Quantities in `s192_exact_oracles.py`: Sibling `Had.16.3`/`LP`, Euclidean/Tripod Ratios, & `K_4` Dead Line (`s192_exact_oracles.py:386-404, 591-605, 689-708`).** *(Muse M6, M7, M8; verified live)*
    - (a) `Had.16.3` hardcodes `Fraction(-3, 7)` rather than deriving it from a `Had.16.3` subset margin, and `half-integral-configuration-lp` runs only `(2 * 4) % 3 == 2`; (b) `euclidean_flat_triangles` defines `mean_w = perim / 2` before testing `perim / mean_w == 2`, and `cat0_tripod_witness` hardcodes `Fraction(6, 1) / Fraction(8, 3)` without deriving `6` or `8/3` from `g_tripod`; (c) `K4_CONSERVATION` computes a dead `k_uv` on L386 and immediately overwrites it on L389 with the algebraically telescoping normalized sum `-(w/Wu + w/Wv) - 2*ex` (`-4`), whereas `K_{1,3}` invokes `spfa_min_cost_flow_exact` (`0`; independent SPFA on `K_4` gives `320/99`, while L389 on `K_{1,3}` gives `-6`).
    - *Fix:* Remove dead L386, derive `Had.16.3`/LP/tripod quantities from definitions, and align `K_4` and `K_{1,3}` curvature checks.

12. **`R1-M7` — Incomplete Integer-Shift Domain in Mod-$2^{12}$ Exhaustion (`s192_exact_oracles.py:559-570`).** *(Muse M5 & Vibe L3)*
    - The exhaustive loop checks only `c_cand in range(d_vals[2] + 1)` (`c ∈ {0, 1, 2, 3}`), omitting `c < 0`. (Algebraically, odd `alpha` forces `c = d(2) = 3` and even `alpha` forces `c = d(3) = 11`, so `c >= 0` holds, but the exhaustive loop alone does not demonstrate it.)
    - *Fix:* Document or check the parity deduction forcing `c ∈ {3, 11}` alongside the `{0..3}` loop.

13. **`R1-M8` — Weak/Non-Constructive Lean Companion Theorems vs Report Descriptions (`S192ExactCompanion.lean:134-196`, `S192_REPORT.md:49-51`).** *(Muse M9)*
    - `p231a_tree_schur_elim_and_pivot_pos` assumes a two-node `(phiP, phiC)` solution already exists rather than proving general tree elimination; `p231b_gaogu_k2_2adic_impossibility` quantifies over `alpha : Int, c : Nat` (`c <= 3`) rather than $\mathbb{Z}_2$; `p231c_oam_rank_floor_and_w12_obs3_witnesses` proves `by decide` power inequalities without formalizing tensor rank.
    - *Fix:* Scope descriptions in `S192_REPORT.md` precisely to the proved finite/integer witness theorems.

14. **`R1-M9` — Standalone `Lean 4.36.0` Peak RSS (`516.52–516.81 MiB`) Exceeds `PREREG` `512 MiB` Ceiling (`PREREG_W22_S192_P231_MATH.json:17`, `S192_REPORT.md:4`).** *(Vibe L6; verified live at `529,216 KiB = 516.81 MiB`)*
    - `PREREG:17` pins `"max_ram_mib": 512`; while `s192_verify_all.py --live-lean` stayed at `510.24 MiB`, `S192_REPORT.md:4` reports standalone `lean S192ExactCompanion.lean` peaked at `516.52 MiB` (independently measured `529,216 KiB = 516.81 MiB`).
    - *Fix:* Clarify in `PREREG` whether `512 MiB` governs Python/orchestrator RSS or raise the standalone `lean` ceiling.

### LOW (`6`)

15. **`R1-L1` — Stale Docstrings & Brittle Hardcoding (`lean_public_coverage_auditor.py:10, 309`, `s192_verify_all.py:46-49, 67-77, 131`).** *(Both Muse L1/L4 & Vibe L1)*
    - `lean_public_coverage_auditor.py:10, 309` docstrings say `"8 mutants"` / `"8 adversarial tamper mutants"` when `10` (`M1..M10`) are run; `s192_verify_all.py` hardcodes `== 11`, does not unwrap wrapped `#print axioms` lines in `check_s192_companion_lean`, and checks exact `"Mathlib" in gaogu_scan["mathlib_imports"]`.
16. **`R1-L2` — `PREREG` vs Implementation $k$-Range & Manifest Gaps (`PREREG:112`, `cs09_small_index_detector.py:288, 358`, `s192_verify_all.py:272-288`, `S192_REPORT.md:60`).** *(Muse L2, L3, L5)*
    - `PREREG:112` cites `k in {2,6,10,14,18,22}` while `run_cs09_benchmark_suite()` surveys `k=1..12` (independent check confirms `k=1..22` all satisfy `(k % 4 == 2) => fail at n=19`); full `[1..512]` Karatsuba `[58..64]` plateau is checked but omitted from returned JSON; `artifact_sha256s` silently skips missing files (`if p.is_file()`) and omits `S192_REPORT.md` & `STAGE1_VERDICT.json` (`8` of `10` deliverables).
17. **`R1-L3` — Strided Monna Sampling & Literal `A_16` / Unchecked Kantorovich Dual Flow (`s192_exact_oracles.py:187, 216, 266, 720-756, 837-848`).** *(Muse L6 & Vibe L5)*
    - Outside exhaustive `p=2, n=7` (`128`-leaf) slabs, `monna_configs` strides `N > 64`, `ultrametric_triples` caps `pts` at `min(N, 16)`, and `vladimirov` caps `c < min(p^j, 4)` (`1` profile); `A_16` returns literal `2048` without computing `rank(H)` or enumerating the kernel (independent `2^16` enumeration confirmed `2,048` codewords, `d_min=4`); Kantorovich LP checks primal feasibility and `34 = 34` without asserting dual flow conservation in code (independent check confirmed `{0: 2, 1: 5, 2: -7}`).
18. **`R1-L4` — `test_s192_exact.py` Determinism Test Scope (`test_s192_exact.py:154-171`).** *(Muse L7)*
    - `test_laurent_valuation_and_companion_lean_and_determinism()` checks two in-process `run_verification(run_live_lean=False)` calls rather than verifying `STAGE1_VERDICT.json` (`--live-lean --portal-root`) or `3x -I` subprocesses.
19. **`R1-L5` — `AST_DUP_DEF` on Repeated Top-Level `_main` Across `4` Scripts (`cs09_small_index_detector.py:374`, `lean_public_coverage_auditor.py:487`, `s192_exact_oracles.py:891`, `s192_verify_all.py:261`).** *(Independent AST check)*
    - Four Python files define top-level `def _main() -> int` (flagged by cross-file AST duplicate checks unless CLI entrypoints `_main` are excluded).
20. **`R1-L6` — Minor Input-Validation Gaps (`cs09_small_index_detector.py:100, 118`).** *(Independent code check)*
    - `detect_two_adic_congruence_mirage()` does not reject `bool`/`float` entries in `d_values` or guard extreme `e_val` shift sizes (`1 << mod_exp`).

---

## 4. Checklist Verification Summary

1. **Lean Public-Theorem Coverage Auditor (`lean_public_coverage_auditor.py` & `s192_safe_io.py`):** Clean `O_NOFOLLOW`+`fstat` leaf reads and strict JSON parser, `10/10` synthetic tamper kills, and `2/2` positive controls pass deterministically. However, `R1-H1` (`s!"{...}"` / `r#"..."#` lexer desync), `R1-H2` (`@[simp]`/quoted/Unicode/section-shadowed theorem extraction), `R1-H3` (`permitted_axioms` ignored & name-only binding), `R1-M1` (ancestor symlinks & non-atomic `write_lf_text`), `R1-M2` (static token/portal closure/`CLAIMS.md` gaps), and `R1-L1` (`8` vs `10` mutants) must close before `PR` transfer to `Foundation-0/aletheia`.
2. **`CS-09` Small-Index Detector (`cs09_small_index_detector.py`):** Zero floats, pure `int`, and the underlying mathematics for `[2..18]->19`, `k = 2 mod 4` (`k=1..22` independently verified), and Karatsuba `[58..64]` / `[165..256]->280` are sound; `R1-M3` (`conflict_with_n=19` self-conflict), `R1-M4` (`short_window_warning` using `n_max` instead of `span`, `n_min==n_max`, `failure=None`), `R1-M5` (synthetic `S161 q<25`), `R1-L2`, and `R1-L6` require fixes.
3. **Pure-$\mathbb{Q}$ Exact Oracles (`s192_exact_oracles.py`):** Zero floats, zero NumPy/SciPy, zero bare `assert`s; core `ultrametrica` Monna `128`-leaf slabs, `12,288` triples, `18` picket-fence sectors, `24` Kozyrev-Haar wavelets, $\mathbb{Q}(i)$ Sherman-Morrison (`30290594521/18671790625`), `kenwu-lab` triple Dyck (`57,344`, `798,783`), `oaM` (`262,144`, `(81, 19684)` `W12-OBS-3`), `A_16` (`2,048`, `d_min=4` independently confirmed), and `SOP-16` checks are mathematically verified, while `R1-H5` (hardcoded $S^3$ scalars), `R1-M6` (hardcoded `Had.16.3`/`LP`, circular Euclidean/tripod ratios, `K_4` dead line/SPFA mismatch), `R1-M7` (`c < 0` domain note), and `R1-L3` identify circular/assumed steps to tighten.
4. **Lean 4 Companion (`S192ExactCompanion.lean`):** Compiles cleanly under `Lean 4.36.0` (`0` warnings, `0` Mathlib/`sorry`/`native_decide`), but `R1-H4` (false `"zero Classical.choice"` header & `[1, 7, 3]` vs `[1, 1, 6, 3]` axiom counts), `R1-H5` (`1*4 > 3*1` wall theorem), `R1-M8` (Schur/Gao–Gu/`oaM` scoping), and `R1-M9` (`516.52–516.81 MiB` > `512 MiB` ceiling) must be addressed.
5. **Cross-Doc Parity & Hygiene:** `aletheia audit-check` passes (`10` files, `6/6` R4, `0` leaks, `0` bare `assert`s, `SNAP_DELETED=1`), with cross-doc discrepancies captured in `R1-H4`, `R1-M2`, `R1-M3`, `R1-M9`, `R1-L1`, `R1-L2`, `R1-L4`, and `R1-L5`.
