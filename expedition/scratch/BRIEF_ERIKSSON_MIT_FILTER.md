# Brief: `eriksson-mit-filter-exec` — `EXP-SGQ4-ERIKSSON-NONVACUOUS-FILTER-AND-R3` (`32/1`, `$0` CPU)

## Role & Non-Negotiables
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (`<=120L` slices, keep ctx `<350K`, `PYTHONDONTWRITEBYTECODE=1`, `PYCACHE=0`, `WEIGHTS=0`, `$0` CPU, `0` Modal).
- **STRICT LICENSE & QUARANTINE ENFORCEMENT (ZERO EXCEPTIONS):**
  - Include **ONLY explicitly `MIT` or `Apache-2.0` licensed** public repos from the `P534` Eriksson `494`-repo delta!
  - **HARD-REJECT** all `35` `license:null` / `NOASSERTION` repos, all `7` `AGPL-3.0` / `GPL` / `CC-BY-SA` repos, and `jbrukh/thomasse-path-conjecture` (`license:null` QUARANTINED — use ONLY the abstract mathematical idea of a non-vacuity / statement-nontriviality gate, ZERO code copied!).
  - **NEVER** touch `staged_phase2b*` (Meta `HOLD_PRIVATE_TOS`) or `studies/siligoedel-qwen4/artifacts/` (active `sgq4-v2-base-rlvr-exec` run!).
- **LOW LOCAL RAM & LEAN DISCIPLINE (`K-06`):**
  - Run any `lean` / `leanchecker` commands strictly via `host_resource_guard.py --exec --pool lean --min-mem-gib 3` with `workers=1` (`<400 MiB` RSS), **`start_new_session=True` + `os.killpg` on timeout**, and verify `ORPHAN_LEAN=0`!

## Mission (`EXP-SGQ4-ERIKSSON-NONVACUOUS-FILTER-AND-R3` — Score `32/1`)
1. Read `cartography/EXPERIMENTATION_QUEUE.md` & `cartography/frontier_portals.md` entries for `P534` (`Eriksson 45h Delta`, `370->494` pub, `+124 NEW`, Track 1A/1B MIT verified, Track 3 `TEP` vacuity `40.4% -> 55.5%`) and `P536` (`GraphStatement` non-vacuity insight) in `<=120L` slices.
2. Build a clean, zero-dep, reusable **Non-Vacuous Pure-`Init` Lean `4.36.0` Theorem Filter & License Gate** (`studies/eriksson-nonvacuous-filter/`):
   - **Stage 1 (Fail-Closed License Gate):** Verify SPDX license (`MIT`/`Apache-2.0` ONLY) from local `P534` portal manifest / GitHub API metadata; hard-block `null`/`AGPL`/`GPL`/`CC-BY-SA` with explicit audit log.
   - **Stage 2 (AST Non-Vacuity & Non-Triviality Classifier — `0` Vacuous `TEP` Leakage):** Detect & reject vacuous theorems (contradictory hypotheses `False`/`0 = 1`, trivial `rfl`/`True.intro` tautologies, `sorry`/`admit`/custom axioms, unreferenced existential shells, definitional-only wrappers, Mathlib-only imports that fail Pure-`Init`), with explicit exact-$\mathbb{Q}$ / deterministic AST rules and unit tests (positive non-vacuous controls + synthetic vacuous traps + real Eriksson `TEP` vacuous examples!).
   - **Stage 3 (Verified Pure-`Init` `leanchecker --fresh RC=0` Harvest + Zero-Leak Check):** Re-verify surviving clean MIT Pure-`Init` theorems under Lean `4.36.0` (`leanchecker --fresh RC=0`, `0` non-standard axioms, `workers=1`, `--pool lean`, `start_new_session=True` + `killpg`, `ORPHAN=0`), check `0/0` overlap with `studies/siligoedel-qwen4/data/test_pure_init*` & `val.jsonl`, and emit a clean SHA-256-sealed permissive manifest (`artifacts/eriksson_mit_nonvacuous_pure_init.jsonl` + `SHA256SUMS`) ready for `SiliGoedel-Qwen4` RL frontier expansion and/or `Foundation-0/aletheia` non-vacuity gate!
3. **Verification (`3x -I` Parity, `0` Bare `assert`s, Honest Law-4):**
   - Run `-I -B`, `-I -O -B`, `-I -B -W error` on filter + unit tests (precision/recall on vacuous vs non-vacuous benchmark, exact drop rates by rejection reason).
   - If the reusable non-vacuity filter belongs cleanly in `Foundation-0/aletheia` (or `Foundation-0/ground0` verification suite) under `SOP-11b`, push branch & open a clean `apros` PR (`0` secrets, `0` host-path literals, `0` quarantined code, `WEIGHTS=0`, passing CI/tests)!
4. Write `studies/eriksson-nonvacuous-filter/FINDINGS.md` (`<=30L`) + receipt `scratch/ERIKSSON_MIT_FILTER_RECEIPT.md` + SHA-256, update `EXPERIMENTATION_QUEUE.md` (`<=25` WIP cap!) & `verification/AUDIT_LOG.md`, and post compact `[done]` (`<=8L / <=1,500 B`) + `swarm_wait` in final turn!
