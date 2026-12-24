# Drop-In Blueprint: `sysneurobench` & OffPolicy Learnings -> Aletheia Systems (`LPI-320`)

**Coordination Guard (`LPI-318`):** Zero edits applied to `$HOME/.gemini/config/plugins/aletheia-research/` while `Opus 5.6` lands `LPI-318`. Apply in order after `LPI-318` finishes (backup first to `$HOME/.cache/aletheia-kaizen/backups/lpi320-neurobench/`). **Zero bytes added to `rules/AGENTS.md`** (`23,994/24,000 B` ceiling). All new modules: stdlib-only, `0` bare `assert`s, `3x -I` R4 parity.

---

## 1. Opaque-Stem `no-network` Verifier Sandbox (`aletheia/counterfactual_sandbox.py`)
Closes the OS-isolation gap declared in `aletheia/supervision_airlock.py:26-29` (`$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/aletheia/`), reusing `strict_io.py:18-30` (`AletheiaError`, `require_ok`, `load_strict_json_file`).
- **New file:** `publish/aletheia-s168-velocity-engine/aletheia/counterfactual_sandbox.py` + wire `verify-sandbox` subcommand in `aletheia/cli.py`.
- **Core functions (direct bare-form port of `sysneurobench` `grade.py:149-306`):**
  1. `lock_submission_ro(sub_dir: Path) -> None`: walk with `follow_symlinks=False`; fail closed (`SYMLINK_ESCAPE`) if any symlink resolves outside `sub_dir.resolve()`; `chmod` dirs `0o555` and files `0o444` (restore `0o755`/`0o644` only in `finally` if owner-cleanup requested).
  2. `stage_opaque_input(src: Path, workdir: Path, prefix: str = "case") -> tuple[Path, str]`: create `0o700` `mkdtemp`, copy single slice to `workdir / f"{prefix}_{secrets.token_hex(8)}{src.suffix}"` (`0o444`), hiding dataset/split/volume identity from candidate code.
  3. `run_no_network_eval(cmd: list[str], workdir: Path, timeout_s: int, scratch_globs: tuple[str, ...]) -> tuple[int, float]`: spawn via `unshare -rn --` (isolated network namespace with no external route; fail-closed if `unshare` unavailable unless `--allow-container-net-isolated` is passed inside a `no-network` Harbor/Docker container), scrubbed env (`HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES` pinned), `start_new_session=True`; in `finally`, `os.killpg(pgid, signal.SIGKILL)` + `purge_agent_scratch(workdir, scratch_globs)` wiping `/tmp/aletheia_eval_*` and `/dev/shm/aletheia_*`.
  4. `read_json_nofollow(path: Path, max_bytes: int = 16_777_216) -> Any`: `fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC)`, `require_ok(stat.S_ISREG(os.fstat(fd).st_mode), "NON_REGULAR_JSON", ...)`, bounded read (`max_bytes + 1`), pass to `strict_io.load_strict_json_bytes`.

---

## 2. Hard-Zeroing Counterfactual Gates & `[nop_floor, physical_ceiling]` Slice-Geomean (`aletheia/counterfactual_gates.py`)
- **New file:** `publish/aletheia-s168-velocity-engine/aletheia/counterfactual_gates.py` (composes with `aletheia/gates_v2.py` exact-`Fraction` gate contracts; unit tests in `tests/test_counterfactual_gates_r5.py` with `>= 6` planted cheats).
- **Schema `aletheia.counterfactual_verdict.v1`:**
```json
{
  "schema": "aletheia.counterfactual_verdict.v1",
  "eps": "1/20",
  "nop_floor": "0.204600",
  "physical_ceiling": "0.856800",
  "slices": [{"id": "s0", "raw": "0.812000"}],
  "raw_geomean": "0.784210",
  "normalized_score": "0.888700",
  "gates": {
    "decoy_shuffle": {"passed": true, "metric": "1/50", "bound": "<= 1/20"},
    "equivariance_transform": {"passed": true, "metric": "9/10", "bound": ">= 1/2"},
    "positive_control": {"passed": true, "metric": "1/20", "bound": ">= 1/50"},
    "frame_parity": {"passed": true}
  },
  "all_gates_passed": true,
  "final_reward": "0.888700"
}
```
- **Exact gate & scoring rules:**
  1. **Hard-Zeroing Gate Law (`evaluate_counterfactual_gates`):** Evaluate every required gate (`decoy_shuffle`: decoy acc `<= max_decoy` AND `orig_vs_decoy_corr < 7/10`; `equivariance_transform`: `O(d)` rotation / `det=-1` mirror / `3x` gain / temporal block derangement agreement `>= min_equiv` AND `scr_diff_frac >= 3/4`; `positive_control`: known-positive benchmark witness scored on same exclusion metric; `frame_parity`: prose-vs-script coordinate offset parity) in exact `Fraction`. If ANY gate fails -> `final_reward = 0.0` (zero partial credit).
  2. **Smoothed Slice-Geomean (`slice_geomean_reward`):** Compute `g = exp((1/K) * sum(log(max(s_k, 0.0) + 0.05))) - 0.05` across balanced difficulty slices; normalize `R = min(1.0, max(0.0, (g - nop_floor) / (physical_ceiling - nop_floor)))`; return `R` iff `all_gates_passed` else `0.0`.

---

## 3. Mandatory Zero-Label Synthetic Perturbation Self-Tests (`profiles/{probe,engineer,verifier}.md`)
Apply these minimal 3-line invariant additions AFTER `LPI-318` (zero edits to `rules/AGENTS.md`):
- **Diff in `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` (append under Invariant 2) & `profiles/engineer.md` (append under Invariant 1):**
  ```diff
  + - **Zero-Label Synthetic Perturbation Self-Test (Mandatory on Unlabeled/Inverse/Fast-Weight Solvers):** Before claiming PASS or submitting, apply synthetic `O(d)` rotations, `det=-1` reflections, `1.3x-3.0x` anisotropic scale/gain shifts, and decoy shuffles to an unlabeled sample input; assert `<= 1 pp` equivariance drop and decoy collapse, score a known positive control on any exclusion metric, and verify coordinate-frame parity between scripts and prose.
  ```
- **Diff in `$HOME/.gemini/config/plugins/aletheia-research/profiles/verifier.md` (append under Invariant 2):**
  ```diff
  + - **Hard-Zeroing Counterfactual & Positive-Control Audit:** Verify opaque-stem isolation + hard-zeroing decoy/equivariance checks (`aletheia verify-sandbox`) and reject any exclusion metric lacking a scored positive control or prose/script frame-parity check.
  ```
- **Optional companion (`aletheia/prereq_dag_scorer.py`):** Deterministic top-to-bottom Prerequisite-DAG verifier (from OffPolicy `theory-of-mind` Tagger/Scorer split) checking `LPI-306` Dual-Layer human docs against a declared baseline `K_1` and flagging undefined concept jumps.

---

## 4. `agy_sub_agent.py`-Style ATIF Cached-Token & Step Telemetry (`ext_worker_run.py` + `model_pareto_db.json`)
`select_pareto_model.py:24` enforces `MAX_DB_BYTES = 65_536` on `data/model_pareto_db.json` (`52` models, ~`40 KB`). Keep raw per-run traces in a sidecar JSONL ledger and roll up compact integer summaries only.
- **Sidecar Ledger:** `$HOME/.cache/aletheia-hygiene/atif_telemetry.jsonl` (append-only `O_WRONLY | O_CREAT | O_APPEND | O_CLOEXEC`, `0o600`, schema `aletheia.atif_run.v1`):
```json
{"schema":"aletheia.atif_run.v1","ts_utc":"2026-12-24T14:40:00Z","cli":"codex","model_req":"gpt-6.3-astra","model_served":"gpt-6.3-astra","rc":0,"elapsed_s":312.4,"steps":14,"input_tokens":84200,"cached_tokens":61400,"output_tokens":4120,"cache_hit_pct":73,"log_bytes":148200,"log_sha12":"a1b2c3d4e5f6"}
```
- **Minimal Diff in `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (right after `claude_models_row` at `lines 845-853`):**
  1. Add `extract_atif_telemetry(cli: str, log_path: Path, req_model: str, rc: int, elapsed: float) -> dict[str, Any]` (`~35L`): stream-scan JSON lines for `usage` / `token_usage` (`input_tokens`, `cache_read_input_tokens` / `cached_tokens`, `output_tokens`), count assistant/tool `steps`, preserve exact `model_served` (from `audit_claude_stream_models` for `claude`, or response `model` field for `codex`/`qwen`/`agy`), fallback cleanly to `None` tokens + step estimate on non-JSON logs.
  2. Append 1 line to `atif_telemetry.jsonl` (best-effort fail-open on telemetry I/O so worker exit code is never masked) and insert 1 bounded header line (`<= LINE_COLS`, preserving `MAX_LINES=18, MAX_BYTES=1800` at `lines 49-50`):
     `atif: steps=14 in=84.2k cached=61.4k(73%) out=4.1k`
  3. Flag warning tag `CTX_CLIFF_RISK` if `input_tokens >= 300_000` (OffPolicy `fast-weights` Fable 5.1 irreversible degradation at `~400k`, reinforcing our `< 150K` active compaction target).
- **Minimal Diff in `$HOME/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py` & `data/model_pareto_db.json`:**
  - Add `--rollup-atif <jsonl> [--window-days 30]` to `select_pareto_model.py`: atomically merges optional compact integer summary into each matching model entry in `model_pareto_db.json` (`"atif_30d": {"runs": 12, "pass_num": 11, "pass_den": 12, "med_wall_s": 240, "cache_pct": 71}`, `~85 B/model`, `< 4.5 KB` total across 52 models, staying strictly `< MAX_DB_BYTES=65_536` and 100% pure-`int` compatible with `aletheia.model_pareto_db.v1`).
  - Use `atif_30d` only as a tie-breaker / drift alert (`pass_num/pass_den < 1/2` over `>= 4` runs emits `DRIFT_WARN` in `select_pareto_model.py` output without breaking pinned `quality_band` floors).

---

## 5. Verification Gates Before Landing (Post-`LPI-318`)
1. `agy plugin validate --strict "$HOME/.gemini/config/plugins/aletheia-research"` (`RC=0`, `0` errors/warnings; `AGENTS.md <= 24,000 B`).
2. `3x -I` R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `tests/test_counterfactual_gates_r5.py` + `tests/test_counterfactual_sandbox_r5.py` (`>= 6` planted bypasses rejected: symlink escape, writable submission, decoy leak, mirror-flip fail, missing positive control, stale JSONL).
3. Dry-run + mock stream-json replay on `ext_worker_run.py` confirming `atif:` row, `<= 18L / 1800B` cap, and `select_pareto_model.py --selftest` (`28/28` + new ATIF rollup tests PASS).
