# Worker Brief: `s192-r2-fix` — Close ALL R1 Audit Findings (`5H / 9M / 6L`) in Track S192 (`EXP-Q84c`: Portals 231–233)

## Mission & Strict Resource Constraints
- **CPU-ONLY PURE EXACT MATH & LEAN 4 AUDITOR HARDENING.**
- **NEVER touch GPU, CUDA, PyTorch, HF models, `epistemic_rag.sqlite`, `track-s190-cellular-es-actquant/`, or `track-s191-luminabench-exact/`.**
- **ZERO CLAUDE RULE:** Do NOT invoke `claude` anywhere.
- **Zero `unix_home_path` leaks:** Use `$HOME` or relative paths everywhere.

## Mandatory Source to Read First
- Read `$HOME/Projects/expedition/verification/reports/AUDIT-S192-P231-MATH-R1.md` (`sha256: 7921c1d041b19f9547f016dc8fa15ddc32cd8206bd1fe83a29d41d4f482429f5`) in bounded slices (`<= 120L`) and build an explicit **20-item closure checklist** covering **ALL `5` HIGH (`R1-H1..H5`), ALL `9` MED (`R1-M1..M9`), and ALL `6` LOW (`R1-L1..L6`)**!

## Required Fixes in `$HOME/Projects/expedition/track-s192-p231-exact-math/`
1. **Close ALL 5 HIGH Blockers (`R1-H1..H5`) + Live Regression Tests:**
   - **`R1-H1`:** Fix Lean 4 lexer in `lean_public_coverage_auditor.py` to scan inside interpolated strings (`s!"{...}"`, `m!"{...}"`, `f!"{...}"`, nested braces) AND handle raw strings (`r#"..."#`, `r##"..."##`) without prematurely closing or skipping tokens. Add live `Lean 4.36.0` must-fail tests for BOTH `s!"{(sorry : Nat)}"` and `r#" " "#`!
   - **`R1-H2`:** Fix theorem/lemma extraction to parse `@[...]` attribute stacks, French-quote identifiers `«...»`, Unicode identifiers (`α`, `λ`, subscripts), and `section`/`namespace`/`private`/`protected` scoping without dropping theorems (`4/4` audited, `0` dropped!). Add adversarial tests for all 4 forms.
   - **`R1-H3`:** Enforce comparator `permitted_axioms` strictly (fail-closed if any theorem uses an axiom outside `permitted_axioms`) and bind theorems by canonical `(qualified_name, normalized_type_signature)` rather than bare name alone!
   - **`R1-H4`:** Fix `S192ExactCompanion.lean` header & proofs so EVERY theorem's exact `#print axioms` footprint is 100% truthful — eliminate accidental `Classical.choice` dependencies via constructive pure-`Init` proofs where feasible AND dynamically derive the exact axiom breakdown from live `Lean 4.36.0` `#print axioms` output (zero hardcoded `[1,7,3]` vs `[1,1,6,3]` mismatch!).
   - **`R1-H5`:** Replace hardcoded $S^3$ scalars and vacuous `1*4 > 3*1` wall theorem with genuine computed pure-$\mathbb{Q}$ / exact algebraic derivations (and real non-trivial Lean 4 propositions!).
2. **Close ALL 9 MED Findings (`R1-M1..M9`):**
   - **`R1-M1`:** Ancestor-symlink defense (`O_DIRECTORY | O_NOFOLLOW` walk + `fstat` regular-file check) and atomic `write_lf_text` (`temp + fsync + os.replace`).
   - **`R1-M2`:** Close token / `CLAIMS.md` / portal audit closure gaps cleanly.
   - **`R1-M3`:** Fix `cs09_small_index_detector.py` `conflict_with_n=19` self-conflict bug.
   - **`R1-M4`:** Fix `short_window_warning` (`span = n_max - n_min + 1` vs `n_max`), handle `n_min == n_max` and `failure=None` cleanly.
   - **`R1-M5`:** Replace synthetic `S161 q<25` placeholder with honest exact data/oracle or explicitly tag synthetic vs real-corpus test cases.
   - **`R1-M6`:** Replace hardcoded `Had.16.3` / `LP` / tripod / `K_4` dead line with live computed exact checks (or remove dead code and run real exact SPFA / Hadamard / Gram checks).
   - **`R1-M7`:** Document/handle `c < 0` explicitly in mod-$2^{12}$ check.
   - **`R1-M8`:** Strengthen weak companion Lean specs so every theorem proves a substantive mathematical identity/inequality.
   - **`R1-M9`:** Document exact live `Lean 4.36.0` host RSS honestly (do NOT claim `< 512 MiB` when `lean` itself uses `~517 MiB` — report measured Python RSS `~26 MiB` and Lean compiler RSS `~517 MiB` separately and truthfully!).
3. **Close ALL 6 LOW Findings (`R1-L1..L6`):**
   - **`R1-L1`:** Derive mutant counts (`8` vs `10`) and theorem counts (`11`) dynamically (zero hardcoded literals!).
   - **`R1-L2`:** Align `PREREG` $k$-range (`k=1..22`), Karatsuba `[58..64]`, and manifest parity.
   - **`R1-L3`:** Compute strided Monna, full `2^16` `A_16` (`2,048`, `d_min=4`), and Kantorovich flow live (zero magic literals!).
   - **`R1-L4`:** Test determinism via true fresh subprocesses (not in-process cache).
   - **`R1-L5`:** Eliminate `AST_DUP_DEF` (`_main` / duplicate top-level defs across scripts).
   - **`R1-L6`:** Harden `CS-09` input validation guards (empty/negative/non-int/bool rejection).
4. **Full Re-Verification & Hygiene:**
   - Re-run `test_s192_exact.py` and `s192_verify_all.py --json --live-lean` across all **3 `-I` modes** (`-I -B`, `-I -O -B`, `-I -B -W error`) — confirm bit-identical deterministic JSON!
   - Compile `S192ExactCompanion.lean` live under `Lean 4.36.0` (`0` warnings, `0` `sorryAx`/`Lean.ofReduceBool`, live `#print axioms` parsed into `STAGE1_VERDICT.json`).
   - Regenerate `STAGE1_VERDICT.json` & `S192_REPORT.md` directly from fresh verified outputs (include explicit 20-row R1->R2 closure table).
   - Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s192-p231-exact-math" --scripts --lean-audit --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors` -> **`PASS (0 leaks, 0 bare asserts, 0 AST_DUP_DEF)`**.
   - Append R2 remediation receipt to `verification/AUDIT_LOG.md`.

## Mandatory Completion Handoff (`SOP-17`)
- Keep worker context `< 350K` tokens (`rg -n`, `<= 120L` slices).
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (confirming `20/20` R1 findings closed, `3x -I` + `Lean 4.36.0` + `audit-check` PASS, new `STAGE1_VERDICT.json` SHA-256) AND call `swarm_wait` in the **same final turn**!
