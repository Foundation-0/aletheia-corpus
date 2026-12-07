# Remediation Brief: `fix-q129-a1` — Remediate ALL `1 P1 + 5 P2` Findings in `Track S261 / EXP-Q129` Arm 1

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and follow Aletheia Method Laws 1–5 + SOP-11/17/20.
Keep total context `<250K` (`rg -n` and `<=120L` slices only; CPU-only, zero GPU/weights).

## Exact Audit Report to Remediate (100% Closure Required — `0 P0 / 0 P1 / 0 P2`)
Read `$HOME/Projects/expedition/verification/reports/AUDIT_S261_Q129_ARM1_R1.md` (`sha256:29340ad7d9c33781511a26cba7126c3556ba8cf92dd7d8447cc2bc632d480552`) in bounded slices (`<=120L`) and fix EVERY SINGLE `[P1-1]` and `[P2-1..P2-5]` defect in `$HOME/Projects/expedition/track-s261-transverse-interpretability/arm1_smooth_dag_theory/`:

1. **`[P1-1]` Lean Parser & Ban Enforcement (`arm1_verify.py`):**
   - Replace weak line-start regex with a robust token/lex-aware Lean declaration scanner that handles `partial`, `noncomputable`, `private`, `protected`, `@[...]` attributes, indented/tab-prefixed `theorem`/`lemma`/`def`/`axiom`/`import`, `; theorem`, and explicitly bans `Classical`, `native_decide`, `partial`, `noncomputable`, `opaque`, `unsafe`, `elab`, `syntax`, `run_cmd`, `addDecl`, `set_option`, `Grind.BVDecide`, `import Lean*`, `decide (config := ...)` (while allowing normal term usage cleanly).
   - Add domain-valid R5 `--test` tamper controls exercising EVERY newly closed loophole (e.g., indented/tab-prefixed `axiom`, `partial def`, `@[simp] theorem`, `native_decide`, unclosed string/comment).
2. **`[P2-1]` Nested/String/Char/Raw/Interpolated Lean Lexer (`strip_lean_comments`):**
   - Implement full state-machine Lean lexer handling nested `/- ... -/`, `-- ...`, `"..."` with escapes, `r"..."`/`r#"..."#`, `s!"{...}"`/`ident!"{...}"` `interp_stack`, char literals `'a'`/`'\''`, and explicit EOF `in_str == False` + `comment_depth == 0` guard!
3. **`[P2-2]` Ancestor `O_DIRECTORY|O_NOFOLLOW` Path Walk & Atomic Write (`fsync`):**
   - Replace final-component-only `O_NOFOLLOW` with full ancestor `O_DIRECTORY|O_NOFOLLOW` dirfd walk (starting from safe base/root, verifying `fstat` regular file & no symlinks along path) + `O_EXCL|O_NOFOLLOW` temp file + `fsync(fd)` + `os.replace` + directory `fsync`!
4. **`[P2-3..P2-5]` Prose Scope, Strengthened R5 Sub-Checks, & Precision Parity:**
   - Tightly match `STAGE1_REPORT.md` prose to exact Lean definitions (`FiniteDAG` / stipulated Jacobian scope — zero overclaiming!).
   - Strengthen every weak sub-check flagged in `P2-4` (no hardcoded `0` shortcuts, full multi-crossing / real `R5_1-F2` & `radial_norm_composition_blindness` checks).
   - Unify `KG_1_3` precision (`Decimal(96)` everywhere consistently, remove unused `REPORT_PREC`, sync prose verbatim to computed JSON!).
5. **Re-Verify Cleanly (`SOP-11` / `SOP-20`):**
   - If any `.lean` file is touched, rebuild cleanly in `/tmp/s261_arm1_r2_build` (`lake build && lake env lean VerifyAxioms.lean`) and copy ONLY `.lean`/`lakefile.toml`/`lean-toolchain` (ZERO `.lake` in `expedition/`!).
   - Run `3x` `python3 -I -B arm1_verify.py --check` (confirm bit-identical `STAGE1_VERDICT.json` & `STAGE1_REPORT.md` + live Lean 189/189 parity!) and `python3 -I -B arm1_verify.py --test` (all R5 controls PASS!).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <file> --safety-scan --include-host-hygiene --strict-ancestors --lean-audit` on all modified files (1 path per invocation, `0` findings, `LAKE=0/PYC=0/ELF=0/CRLF=0/SYMLINKS=0`). Delete `/tmp/s261_arm1_r2_build` when finished.

## Closing Protocol (`SOP-17` — MANDATORY)
Post a concise `<=8`-line / `<=1,500 B` `[done]` summary to the swarm board listing `P1-1` + `P2-1..P2-5` closures, new R5 `--test` count, `3x -I` parity, and updated SHAs (`arm1_verify.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`), and call `swarm_wait(since=<last_seq>)` in the **SAME final turn**. Never end with `tool_calls=[]`.
