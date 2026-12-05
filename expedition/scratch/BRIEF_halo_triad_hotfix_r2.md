# Worker Brief: `halo-triad-hotfix-r2` — Close `P0-1` (PDF Airlock Bypass) & ALL `9/9` `P1`s on `wc-spec`, `wc-opti`, and HALO Launch Plan

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
Follow **The Aletheia Method** (`SOP-11b`, `SOP-20`, **`H4` STRICT ZERO CLAUDE**, `$0.00` CPU/Lean, `WEIGHTS=0`, **NEVER read/print `chabi/*` secrets or touch `wc-showcase#1`**!).

## 1. Read R1 Audit Report First
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_ORTHTRIAD_R1_DEC05.md` (`sha256:bbe66735`) and `scratch/BLIND_AUDIT_HALO_ORTHTRIAD_R1_CRITIQUES.md` (`0de34ad9`) via `<=120L` slices.

## 2. Close `P0-1` + ALL `9/9` `P1`s + Clean `P2`s
1. **Close `P0-1` (`orthtriad_qsi_gate.py:533,547` — Zone-B PDF Airlock Bypass):**
   - Decode PDF `#XX` hex-name escapes (iteratively/canonically) AND scan ANY offset (not just start-of-file — catch `\n%PDF-1.7.../JavaScript`, `/Open#41ction`, `/J#61vaScript`, `/AA`, `/Launch`, `/EmbeddedFile`, polyglot headers, NFKC/hidden-Unicode!). Add explicit `R5` exploit-regression tests proving ALL of those payloads are HARD-BLOCKED!
2. **Close `P1-1` (`hillSat` 2× + `T4` Parity vs `MultiChannelQSIContraction.lean:387,1158`):**
   - Align `orthtriad_qsi_gate.py` (`:171-183, 231-240`) bit-for-bit with exact `MultiChannelQSIContraction.lean` `hillSat` & `T4` definitions, adding an explicit Lean↔Python exact-integer parity test!
3. **Close `P1-2` (`DyadicTwoWayStoppingGate` Anti-Conservative `df/(df-2)` `t` Bound `:954,1119-1122`):**
   - Replace the anti-conservative variance-scaled normal proxy with an exact **conservative rational upper bound** (e.g., exact tabulated Student-`t` critical values for small `df` + exact Bernstein/empirical-Bernstein or Cantelli/Hoeffding anytime-valid rational upper bound — zero floats, zero `ast.Div`!) verified to NEVER under-cover across small `df` (`df=3..30`) + explicit `R5` small-`df` test!
4. **Close `P1-3` (`wc-spec` `oracle_lock_p435_p438.py:99-102` — `open .. in axiom` Bypass):**
   - Catch `axiom` / `unsafe` / `implemented_by` / `extern` / `import Lean` anywhere after `open ... in` or mid-line `;` or nested declarations (token/lexer-aware scan, never line-start regex only!), plus explicit `R5` test with `open Nat in axiom evil : False`!
5. **Close `P1-4..7` (`wc-opti`):**
   - `P1-4` (`stage_halo_dec13_dryrun.py:154,225`): Fail-closed if Lean dir or `VerifyAxioms` missing!
   - `P1-5` (`wc_opti/__init__.py:9-81`): Lazy-import `torch` so pure-CPU `orthtriad_qsi_gate` runs cleanly with zero `torch` dependency!
   - `P1-6` (`:87`): Fix `H4` regex/substring check so `claude_3_5_sonnet` / `claude-` / `anthropic` with underscores/digits are ALL hard-blocked (`R5` test)!
   - `P1-7` (`:702-708`): Reject empty dicts inside `inline_policies=({},)` (require non-empty validated policy objects or explicit `policy_ids`!).
6. **Close `P1-8..9` (`HALO_ORTHTRIAD_LAUNCH_PLAN.md:16-19,50-54,86-93` & Launch Scripts):**
   - Wire ACTUAL verified CLI flags and existing config/YAML paths (fix `--hard-cap-usd`, `probe-readonly`, `studies/` YAMLs, AND wire `OrthTriad` + `P441`/`P440` hooks directly into the Modal runner / live launcher wrapper so every single command in `HALO_ORTHTRIAD_LAUNCH_PLAN.md` executes cleanly in `--dry-run` mode!) and refresh all §1 SHAs!
7. **Close clean `P2`s (`16` listed in `AUDIT_HALO_ORTHTRIAD_R1_DEC05.md`).**

## 3. Re-Verify & Push (`SOP-11b`)
- `wc-spec`: `lake build` (`0` warn) + `leanchecker --fresh RC=0` (`38/38 []`) + `3x -I` + `>=18` `R5` + `pytest` + `aletheia audit-check --lean-audit`. Commit & push `feat/orthtriad-oracle-lock-38thm` via standalone `git -C ... push`.
- `wc-opti`: `3x -I` bit-exact + `>=32` `R5` (covering `P0-1` + `P1-1..9`) + `pytest` + `--dry-run` execution of EVERY launch command in `HALO_ORTHTRIAD_LAUNCH_PLAN.md` (`$0.00` live spend!) + `aletheia audit-check --safety-scan --include-host-hygiene`. Commit & push `feat/orthtriad-qsi-gate-p441` via standalone `git -C ... push`.
- Write receipt `$HOME/Projects/expedition/scratch/HALO_TRIAD_HOTFIX_R2_RECEIPT.md` + append to `verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, `wc-spec` & `wc-opti` SHAs, P0/P1/P2 closures, `3x -I`/`R5`/dry-run verdicts, receipt SHA) + `swarm_wait`.
