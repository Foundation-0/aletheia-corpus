# Brief: `council-s224-r1` — Blinded 2-CLI Non-Claude R1 Audit of `Track S224` (`track-s224-silistack-600cell-lean/`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
Route strictly to **TWO independent non-Claude external CLIs**:
1. **Mistral Vibe (`$HOME/.local/bin/vibe 3.1.4`):** `--model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` (parallel `read_file`-only prompt; forbid bash to avoid `VIBE_RC=3`).
2. **Qwen Code (`qwen 0.29.0`):** `-m qwen4-max --approval-mode plan --chat-recording=false --safe-mode --allowed-tools read_file grep_search glob --max-session-turns 48 --max-wall-time 600` (`<=500L` parallel `read_file` slices, terse `1L/thm` rows).

## Snapshot & Clean-Prompt Discipline (SOP-11)
1. Stage ONE read-only snapshot at `$HOME/.cache/aletheia-snaps/s224_audit/r1/` containing ONLY `track-s224-silistack-600cell-lean/` files (`chmod -R a-w`, zero `__pycache__`, zero `.lake`).
2. Clean prompt to BOTH CLIs: **ZERO model/vendor/tier/CLI names**, **ZERO internal IDs**, ask for adversarial line-by-line verification of:
   - All `24/24` Lean `4.36.0` theorems (`V120` 120 vertices, `14,400` `2I` closure, `600` cells, `cos^2=(2+3phi)/8 < (2+phi)/4`, `V720` `13.28 deg` mid & `13.8923 deg` corner, `66B%64=2` vs `64B`, `60->2` LUT regs, `pL*q*pR==RoPE` vs `pR^-1` swap, Hopf `S^1` inv & `2*beta` doubling, `0-bpw k_bias`, `ANNA` Rank-1 antipodal vs `det(I+eta W^T W)=1+n*eta<(1+eta)^n`, Girih `(1/2)Z[phi]`, Al-Kashi, Al-Tusi; zero tautologies, zero axioms, `VerifyAxioms.lean` coverage, `lakefile.toml` + `lake-manifest.json`).
   - Python exact verifier, `test_s224.py` R4/R5 tests (`24/24` R5 must-fail), strict JSON `--check` parity (`type(a) is type(b)`, `allow_nan=False`, zero bare `assert`s, zero `float` smuggling, full `ast.walk`, workspace hygiene, live `#print axioms` verification).
   - Classify strictly as `HIGH` / `MED` / `LOW` with file/line + minimal counterexample + structural tightening.
3. Also verify `3x -I --check`, `audit-check $HOME/Projects/expedition/track-s224-silistack-600cell-lean --lean-audit --allow-project-import S224 --safety-scan` (check exact Lean lib name in `lakefile.toml`), and live `VerifyAxioms` if appropriate (clean `.lake` if track keeps zero `.lake` on disk).
4. Synthesize report to `$HOME/Projects/expedition/verification/reports/AUDIT-S224-600CELL-ANNA-R1.md` + append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`, verify `audit-check PASS` on the report, clean up `$HOME/.cache/aletheia-snaps/s224_audit/` (`chmod -R u+w`, delete + `rmdir`).
5. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with per-CLI `H/M/L`, top findings, verdict, report SHA-256) + `swarm_wait` in the SAME final turn.
