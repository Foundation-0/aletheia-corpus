# Build & Ship New Standalone Repo: `Foundation-0/counterfactual-harness` (LPI-320 + LPI-321)

You are building a **brand-new, standalone, zero-dependency, production-grade Python verification engine** (`Foundation-0/counterfactual-harness`, pure Python stdlib, MIT license) distilling the best verification architecture from `sysneurobench` (`offpolicyinc`) and our own Aletheia/claims-lock methodology.

## Primary Blueprints to Follow (Read First)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/NEUROBENCH_TO_ALETHEIA_BLUEPRINT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/UNBOUNDED_WORK_TOPOLOGY.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (MANDATORY for `README.md`, PR body, and all public prose!)

## Strict Scope & Hygiene Rules
- **100% Pure Systems & Verification Engineering (ZERO ML, ZERO PyTorch, ZERO model training/weights).**
- **ZERO edits to `~/.gemini/config/plugins/aletheia-research/`** (another worker is actively upgrading the plugin right now — do NOT touch plugin files!). Build strictly in a clean new repo workspace `/tmp/counterfactual-harness` (delete `/tmp/counterfactual-harness` after pushing & verifying fresh clone replay!).
- **SOP-14 Repo Creation Guard:** First run `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/repo_rate_limit_guard.py"` to confirm creating 1 new repo under `Foundation-0` is well within the daily limit, and check `gh repo view Foundation-0/counterfactual-harness` (create public repo `Foundation-0/counterfactual-harness` with `gh repo create Foundation-0/counterfactual-harness --public --description "Standalone counterfactual verification harness: opaque no-network sandbox, exact-Q hard-zeroing gates, smoothed slice-geomean, and ATIF telemetry."` if it doesn't exist yet; bootstrap `main` with a minimal initial commit / license, enable clean branch protection or open a clean feature PR `feat/counterfactual-harness-v1` targeting `main` per SOP-11b!). Check `code-scanning/default-setup` before adding any workflow.
- **Public Writing Discipline (`apros`):** Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/apros_check.py"` (or check the exact script path in `apros/SKILL.md`) on `README.md` and the PR body. **ZERO** em dashes (`—`), **ZERO** internal IDs (`LPI-*`, `SOP-*`, `Strike *`, `K-0*`, `AUDIT-*`, `EXP-*`), **ZERO** `/home/<user>` paths, **ZERO** model/CLI/vendor names, **ZERO** secrets.

## Package Architecture (`counterfactual_harness/`)
Implement clean, minimal, stdlib-only, fully typed Python (`>=3.10`) modules + CLI (`python3 -m counterfactual_harness`):
1. **`counterfactual_harness/sandbox.py` (Opaque No-Network Verifier Sandbox):**
   - `stage_opaque_workspace(src_files, root=None)`: copies read-only verifier inputs into a `0700` temp dir with opaque randomized stem names (`item_<16hex>`), rejects symlinks (`os.path.islink` / `O_NOFOLLOW`), locks verifier assets `0555`/`0444`, returns manifest mapping opaque stems back to logical IDs kept strictly outside the agent workspace.
   - `run_isolated_command(cmd, cwd, timeout_s, no_network=True, purge_globs=...)`: executes in a fresh subprocess using `unshare -rn` when user namespaces are permitted (graceful capability probe + explicit `network_isolated: bool` receipt field — never fakes isolation if kernel blocks `unshare`!), strips ambient proxy/credential env vars, and runs `purge_agent_scratch` cleanup before grading.
   - `safe_read_json(path, max_bytes=...)`: opens strictly with `os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK`, verifies regular file (`S_ISREG`) and size cap, parses cleanly (zero symlink/FIFO/pipe hangs).
2. **`counterfactual_harness/gates.py` (Exact-`Q` Hard-Zeroing Counterfactual Gates + Smoothed Slice-Geomean):**
   - All core arithmetic in exact `fractions.Fraction` (zero float rounding drift in gate verdicts!).
   - Hard-zeroing gate primitives:
     - `decoy_collapse_gate(real_score, decoy_score, max_decoy_ratio)` — if shuffled/decoy run fails to collapse, final score is **hard-zeroed to `0`**!
     - `equivariance_gate(base_score, perturbed_scores, max_drop)` — covers zero-label synthetic perturbations (`O(d)` rotation, `det=-1` mirror flip, multiplicative `1.3x–3.0x` gain shift, anisotropic stretch); any violation hard-zeros!
     - `positive_control_gate(control_score, min_control)` & `frame_parity_gate(expected_count, actual_count)`.
   - `smoothed_slice_geomean(slices, eps=Fraction(1, 20))`: maps each slice `[nop_floor, physical_ceiling] -> [0, 1]` clamped, multiplies `(s_i + eps)` geometric mean (with exact rational product + calibrated decimal receipt) so a single weak slice cannot hide behind an arithmetic average, and applies the hard-zeroing multiplier from all counterfactual gates!
3. **`counterfactual_harness/atif.py` (ATIF Token/Step Telemetry & Context-Cliff Detector):**
   - Pure-stdlib JSONL telemetry recorder & compact rollup (`<=4.5 KB` summary), tracking `input_tokens`, `cached_tokens`, `output_tokens`, `steps`, `wall_s`, `cache_hit_ratio`, and raising explicit `CTX_CLIFF_RISK` flags when peak context exceeds a configurable threshold (default `300_000` tokens).
4. **`counterfactual_harness/prereq_dag.py` (Deterministic Prerequisite-DAG Scorer):**
   - Exact rational DAG credit propagation where downstream milestone credit is strictly gated on verified upstream prerequisite nodes (eliminating reward hacking on ungrounded final claims).
5. **`counterfactual_harness/cli.py` & `__main__.py`:**
   - Clean subcommands: `grade` (runs exact gates + slice-geomean on a verdict JSON), `self-test` (runs full adversarial verification suite), `atif-rollup`.

## Adversarial Verification & Planted-Fault Suite (`tests/`)
Write a rigorous `unittest` suite (zero bare `assert`s, `self.assert*` / explicit `RuntimeError` guards!) covering:
- **Planted Faults (`>=12` distinct faults ALL rejected):**
  1. Symlink escape inside staged workspace (`O_NOFOLLOW` rejects).
  2. FIFO / non-regular file read attack (`S_ISREG` / `O_NONBLOCK` rejects).
  3. Decoy non-collapse (`decoy_score` stays high -> overall score hard-zeroed to `0`!).
  4. Mirror-flip (`det = -1`) equivariance failure -> hard-zeroed to `0`!
  5. Multiplicative `3x` gain-shift failure -> hard-zeroed to `0`!
  6. Positive control failure -> hard-zeroed to `0`!
  7. Frame-parity mismatch -> hard-zeroed to `0`!
  8. Prerequisite-DAG cheat (downstream passes while upstream prerequisite fails -> downstream credit zeroed!).
  9. ATIF context-cliff breach (`>=300k` tokens -> `CTX_CLIFF_RISK` flag raised!).
  10. Smoothed slice-geomean monotonicity & clamping boundary checks (`nop_floor`, `physical_ceiling`, `eps=1/20`).
  11. `purge_agent_scratch` leaves locked verifier files intact while erasing agent scratch artifacts.
  12. 3-mode R4 parity: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` ALL pass with bit-identical JSON receipts!
- Add GitHub Actions CI (`ci.yml`) running all 3 R4 Python modes on push/PR!
- Run a **fresh GitHub clone replay** from the pushed PR branch into `/tmp/replay_cfh`, verify all tests + 3-mode R4 PASS, then clean up `/tmp/counterfactual-harness` and `/tmp/replay_cfh`!

## Deliverable
Write a concise `<=35`-line receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_COUNTERFACTUAL_HARNESS_PR.md`
including: repo URL, PR URL, commit SHA, CI status, exact test & planted-fault counts, 3-mode R4 SHA-256 parity, and `apros` audit result.
