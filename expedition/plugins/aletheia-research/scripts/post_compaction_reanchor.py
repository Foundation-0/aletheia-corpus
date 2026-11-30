#!/usr/bin/env python3
"""PreInvocation hook: detect new compaction CHECKPOINT events in transcriptPath
and inject a one-shot Aletheia Method SOP re-anchor reminder.

Portable across machines, stdlib-only, zero bare asserts, fail-open to `{}` on
unexpected I/O issues so it can never wedge a conversation turn.
"""

from __future__ import annotations

import hashlib
import json
import os
import select
import sys
import tempfile
from pathlib import Path
from typing import Any


REMINDER_TEXT = (
    "[aletheia-research post-compaction re-anchor] A new context compaction checkpoint "
    "was detected. Before launching new tracks, writing reports, or opening PRs, "
    "immediately loop back to The Aletheia Method (Section 4 of `skills/aletheia-research/SKILL.md`): "
    "(1) keep orchestrator reads bounded (<=40 lines / <=4096 B per CS-29, using `read_board limit=1` [`limit=2` only on short pings], `<=8-line` `read_file` slices on wide tables like `EXPERIMENTATION_QUEUE.md`, `<=20-line` `read_file` slices or `sed`/`head -n <=25 | cut -c1-160` [leaving room for the 5-7-line tool wrapper so total <=40L] on wide-line `*_REPORT.md`/`AUDIT-*.md`/`BRIEF_*.md`/`PORTALS_*.md`/`*VERDICT*.json` >=3.6 KiB, and NEVER run inline `hf datasets/models ls`, `search_web`, or inline "
    "`python3 -c` transcript/goldmine-recovery scripts in `@coordinator` — offload searches, transcript extraction, "
    "re-reads of `skills/aletheia-research/SKILL.md`, `skills/aletheia-research/references/QUICK_REFERENCE.md`, "
    "`cartography/frontier_portals.md`, `verification/AUDIT_LOG.md`, `aletheia diagnose`, "
    "and `BRIEF_*.md` drafting (using `$HOME`/relative paths, zero `unix_home_path` leaks) to a fresh "
    "0-context ephemeral `thin-worker` (`hydrogen-xhigh`, returning <=8 lines / <=1500 B + disk paths + SHA-256s); "
    "when parsing truncated `steps/*/output.txt` overflow files, strip leading `Created At:`/`Completed At:` "
    "lines before `json.loads()`; pipe `grep`/`tail` over wide cartography/log lines "
    "(`frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, `AUDIT_LOG.md`) through `| cut -c1-160 | tail -n <=8` "
    "and inspect `members.json` via `jq 'select(.value.killed!=true)'` (never `4 KiB+` `swarm status` or "
    "`4,120 B` truncation wrappers); "
    "(2) verify `CS-01..CS-31` drift, Host CPU-RAM + GPU Single-Loader Serialization (`heavy_model_loader.lock`, "
    "`MemAvailable >= 12 GiB`, `nvidia-smi < 300 MiB`, max 1 multi-GB model worker at a time to prevent `systemd-oomd` kills), "
    "and live `isPrivate`/`state`/`headRefOid`; "
    "(3) actively document new findings/obstructions on disk and enforce SOP-17/SOP-20/SOP-21 context, cache, "
    "and rolling-window Kaizen discipline (kill [done] / >150K idle workers, run `kaizen_session_scanner.py` over lowercase `cartography/kaizen_watermark.json` + `--board-log` "
    "+ ephemeral `kaizen-optimizer` verified auto-fixes with fail-closed backup/rollback without stalling); "
    "(4) sync `Foundation-0/aletheia-corpus` immediately whenever a new finding is even suspected "
    "so traces are preserved against data loss (honoring strict secret scrubbing and privacy isolation); "
    "and (5) in `@coordinator` surface a concise 2-4 line visible Post-Compaction Re-Anchor & Active-Portal Retention receipt "
    "(verifying `PORTALS_*`/`frontier_portals.md`/`EXPERIMENTATION_QUEUE.md` SHA-256s + `CS-01..CS-31` status) "
    "in chat before parking on `swarm_wait` (never silent compaction recovery) — whereas swarm workers MUST NEVER "
    "end a turn with plain text (`tool_calls=[]`): always close via `post_message` (`<=8`-line / `<=1500 B` `[done]`, tables/URLs on disk) + `swarm_wait` "
    "in the same final turn."
)
_COORDINATOR_COMPACT_TOKENS_THRESHOLD = 180_000
_HIGH_CONTEXT_TOKENS_THRESHOLD = 240_000
_WORKER_FLUSH_TOKENS_THRESHOLD = 360_000
_COORDINATOR_COMPACT_TEXT = (
    "[aletheia-coordinator-compact] Coordinator context reached >=180K tokens without a recent compaction checkpoint. "
    "Per Rule 20 (`AGENTS.md`), run `/compact` at your next natural pause (`>=180K` budget; do NOT coast to >=240K..400K), "
    "keep `read_board limit=1`, and offload multi-file/multi-target work to profiled `0`-context workers."
)
_WORKER_FLUSH_TEXT = (
    "[aletheia-worker-flush-guard] Worker context reached >=360K tokens approaching the 450K overflow ceiling (SOP-17 / K-02). "
    "STOP issuing new bulk/unbounded reads or starting additional sub-problems/PRs; flush completed artifacts & a <=40L state card "
    "to `scratch/` (or assigned track) and close via `post_message` (`<=8L` `[done]`) + `swarm_wait` immediately for fresh 0-ctx respawn."
)
_CONTEXT_GUARD_TEXT = (
    "[aletheia-context-guard] Session context reached >=240K tokens without a recent compaction checkpoint. "
    "(1) If `@coordinator`: run `/compact` at your next natural pause (`>=180K` budget; do NOT coast to >=400K), keep `read_board limit=1`, "
    "`<=8L` wide-table / `<=20L` report / `<=25L` `sed|cut -c1-160` slices, and offload heavy searches/scripts to `thin-worker`/`scout`. "
    "(2) If a swarm worker: run CPU `torch`/`safetensors`/`numpy`/`scipy`/`pytest` via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (not bare `/usr/bin/python3`, which lacks `scipy`/`torch`; note `.venvs/aletheia-gpu` lacks `datasets`/`bs4`; pass `PYTHONPATH=.` whenever `-I` imports CWD modules!), "
    "run `aletheia` via `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia` (NEVER `-I` which strips `PYTHONPATH`, bare `aletheia`, or `.local/libexec/aletheia` dir for BOTH `audit-check` [pass `--allow-project-import <Lib>` for local Lean modules and `--safety-max-file-bytes 33554432` on `AUDIT_LOG.md` `>2.8 MiB`!] & `mutate`; use `python3 -I -B test_*.py` for `mutate --test-cmd` since `-I` drops CWD on `-m unittest test_*` and NEVER check `STAGE1_VERDICT.json` parity inside `--test-cmd` [`NULL_MUTANT_KILLED`]; always pass `-B` on all `python3` commands so `pycache_count=0`), "
    "NEVER use multi-line `python3 -c '...'` (ALWAYS write Python helpers via `write_file` to `scratch/` or `python3 -I -B - << 'PY'` heredoc with raw `r\"...\"` / `r\"\"\"...\"\"\"` strings — zero `\\\"` inside `-c '...'` or heredocs [`SyntaxError`] or unescaped `\\u`/`\\s`/`\\m` in non-raw strings [`SyntaxWarning`]; put builtin `time` FIRST in `time env VAR=val ...`, never `VAR=val time ...` [`RC=127`]), load role profiles strictly from `$HOME/.gemini/config/plugins/aletheia-research/profiles/<role>.md` (NEVER stale `publish/aletheia-corpus/` archives; instruct ALL code/PR/strike/fixer workers — e.g. `@l2s-striker-*`, `@pr-*` — to load `shipper.md`/`engineer.md`/`probe.md`, shard multi-target Lean/PR waves to `<=3-4 targets/worker`, and offload multi-PR SHAs to `scratch/PR_*_RECEIPT.md` keeping `post_message <=8L/<=1500 B`), keep `BypassSandbox: true` cmds (`git -C <dir> push ...`, `gh`) standalone single commands (NEVER `cd ... &&`/`;`/`||`/`$(...)` chains which break prefix auto-approval at `60s` `#5077`), keep stdout `< 40 KiB` (avoid `steps/*/output.txt` overflow pagination), force CUDA context init (`dev=torch.device('cuda:0'); torch.cuda.set_device(dev); _ = torch.empty((1,), device=dev); del _`) before `reset_peak_memory_stats(dev)` + iterate `--cpu-selftest` first (`<=2` `--torch-selftest`, clamp mock `ids % vocab` & match `w_emb.to(hidden.dtype)`), assert CPU `torch.device('meta')` model init (`cfg.text_config` if present) + real `.slqi`/`.slgb`/`.slqw` `memmap` header/1-tensor dequant + `w_emb`/`lm_head == (vocab, hidden)` + run a 1-batch `.slgb`/`.slqw` dry-smoke **AND 1-arm train + Phase-5 held-out eval wall scaling** (`<= 0.75 * timeout`, length-sorted eval + base-cache reuse, `--timeout-seconds 1200` if `>650s`) **BEFORE** multi-minute baselines/live GPU (if `host_resource_guard.py` exits `GPU_NEEDS_RESET` / `Xid 119` / `[GPU requires reset]`, stop GPU retries immediately & switch to CPU-only), "
    "enforce universal `NFKC` + Unicode `Cf`/`Mn`/`Mc`/`Me`/`U+034F`/`U+2800`/`_ALL_HIDDEN_UNICODE` + mixed-ASCII-Latin + follow-up retraction checks across `claim_text`/`excerpt_text`/`primary_docs`/manifests + strict-type JSON parity (`type(x) is int` pre-`int()`/`<=`, `type(a) is type(b)` + `canonical_json_bytes` + disk `payload_sha256`, `object_pairs_hook` dup-key reject, `allow_nan=False`, `_parse_float_finite` rejecting `1e999->inf` AND `1e-999->0.0` underflow, `math.copysign` on `-0.0`, `--check` preserving `PREREG` keys verbatim with explicit `gate_verification_scope`, `axiom_verification_mode`, mode-honest `--static-lean`, all-arm `quant_calls`/VRAM `>0.5 GiB`, `required_r5_controls`/`thresholds`/`budget_spec`/`PARTIAL_UNLOCK`/`mutation_gate`/`immutable_anchors`, `enforce_full_eval_count=True` R5 coverage, true `analytical_guarantee_scope` bounds & in-script verification, & mode-conditional `STAGE1_REPORT.md`) + domain-valid semantic R5 controls (zero `require_ok(False)`/`.throw()` self-throws or early range masks) + full `ast.walk` & recursive block `AST_DUP_DEF` (`AugAssign`/`Raise`/`TypeAlias` [guard Py3.12+ `type x=` w/ `sys.version_info >= (3, 12)` for Py3.11 CI]/`Lambda` defaults) + exact-Q `q_allowed_attr_calls` allowlist + `runpy`/`socket`/`shutil`/`multiprocessing`/`Path.{read_text,write_text,read_bytes,write_bytes,copy,copy_into,move,move_into,lchmod}` + chained `ast.Attribute` root resolution + `F.torch`/`_torch_modules()` alias ban + module nested-block builtin unshadowing + `ast.AugAssign`/`spawn*`+`exec*` `bad_global_attrs`/`[float][0]`/`_const_str`+`Subscript` folds + recursive `os.walk` ELF-magic/case-insensitive workspace hygiene + C11 `-fno-sanitize-recover=all`/`stderr==\"\"`/`-1` ISA sentinels + `NvmlEnergyMonitor` lock + zero tautologies + nested/string/char-aware Lean lexer (`cleaned_src` for all regexes, never `re.sub` `/-.*?-/`), `lakefile.toml` whitelist (no `moreLeanArgs`/`leanOptions`), exact theorem set, & escaped `'\\''` char literals, keep `read_file` to `<=120L` targeted slices (zero `EndLine=None` on `AUDIT-*.md`/`*_PLAN.md`/`*_MATCHES.json`/`steps/*/output.txt`/`tasks/*.log`), "
    "route external non-Claude audits onto `qwen -m qwen4-max --max-session-turns 36..48 --max-wall-time 600s` (`900s` on `2500..5000L`, `1200s` on `>5000L`/`>=8` files) with parallel `<=500L` (`450..500L`) slice batching + terse 1L/thm rows (qwen truncates `~605L`, preventing `RC=53/55`; never `--workflow-mode off` or `320s`/`360s`) + `vibe` (`muse`/`opencode-go` `429` fallback), "
    "persist verbose outputs to disk, and ALWAYS close with `post_message` (`<=8L` / `<=1500 B` `[done]`) + `swarm_wait` "
    "in the same final turn (NEVER end with plain text `tool_calls=[]`)."
)


def _state_dir() -> Path:
    plugin_data = os.environ.get("PLUGIN_DATA", "").strip()
    if plugin_data:
        return Path(plugin_data)
    xdg_cache = os.environ.get("XDG_CACHE_HOME", "").strip()
    if xdg_cache:
        return Path(xdg_cache) / "aletheia-research-hooks"
    return Path.home() / ".cache" / "aletheia-research-hooks"


def _state_file(conversation_id: str) -> Path:
    digest = hashlib.sha256(conversation_id.encode("utf-8")).hexdigest()[:24]
    return _state_dir() / f"compaction_state_{digest}.json"


def _load_state(path: Path) -> dict[str, int]:
    try:
        raw = path.read_text(encoding="utf-8")
        data = json.loads(raw)
        if not isinstance(data, dict):
            return {
                "offset": 0,
                "last_checkpoint_step": -1,
                "high_ctx_warned_cp": -2,
                "coord_warned_cp": -2,
                "worker_flush_warned_cp": -2,
            }
        offset = data.get("offset", 0)
        last_cp = data.get("last_checkpoint_step", -1)
        warned_cp = data.get("high_ctx_warned_cp", -2)
        coord_cp = data.get("coord_warned_cp", -2)
        flush_cp = data.get("worker_flush_warned_cp", -2)
        if type(offset) is not int or offset < 0:
            offset = 0
        if type(last_cp) is not int:
            last_cp = -1
        if type(warned_cp) is not int:
            warned_cp = -2
        if type(coord_cp) is not int:
            coord_cp = -2
        if type(flush_cp) is not int:
            flush_cp = -2
        return {
            "offset": offset,
            "last_checkpoint_step": last_cp,
            "high_ctx_warned_cp": warned_cp,
            "coord_warned_cp": coord_cp,
            "worker_flush_warned_cp": flush_cp,
        }
    except Exception:
        return {
            "offset": 0,
            "last_checkpoint_step": -1,
            "high_ctx_warned_cp": -2,
            "coord_warned_cp": -2,
            "worker_flush_warned_cp": -2,
        }


def _save_state(
    path: Path,
    offset: int,
    last_checkpoint_step: int,
    high_ctx_warned_cp: int = -2,
    coord_warned_cp: int = -2,
    worker_flush_warned_cp: int = -2,
) -> None:
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        payload = json.dumps(
            {
                "offset": offset,
                "last_checkpoint_step": last_checkpoint_step,
                "high_ctx_warned_cp": high_ctx_warned_cp,
                "coord_warned_cp": coord_warned_cp,
                "worker_flush_warned_cp": worker_flush_warned_cp,
            },
            separators=(",", ":"),
            sort_keys=True,
        )
        fd, tmp_name = tempfile.mkstemp(prefix=".cp_state_", dir=str(path.parent))
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as handle:
                handle.write(payload)
            os.replace(tmp_name, path)
        except Exception:
            try:
                os.unlink(tmp_name)
            except OSError:
                pass
    except Exception:
        pass


def _scan_new_checkpoints(transcript_path: Path, start_offset: int) -> tuple[int, int]:
    """Return (new_offset, highest_checkpoint_step_found_or_minus_one)."""
    try:
        size = transcript_path.stat().st_size
    except OSError:
        return start_offset, -1

    offset = 0 if size < start_offset else start_offset
    if size == offset:
        return offset, -1

    highest_cp = -1
    new_offset = offset
    try:
        with transcript_path.open("rb") as handle:
            handle.seek(offset)
            while True:
                line_start = handle.tell()
                raw_line = handle.readline()
                if not raw_line:
                    break
                if not raw_line.endswith(b"\n"):
                    # Partial line still being written; stop before it.
                    new_offset = line_start
                    break
                new_offset = handle.tell()
                if b"CHECKPOINT" not in raw_line:
                    continue
                try:
                    entry = json.loads(raw_line.decode("utf-8", errors="replace"))
                except Exception:
                    continue
                if isinstance(entry, dict) and entry.get("type") == "CHECKPOINT":
                    step_idx = entry.get("step_index", 0)
                    if type(step_idx) is int and step_idx > highest_cp:
                        highest_cp = step_idx
                    elif highest_cp < 0:
                        highest_cp = 0
    except OSError:
        return start_offset, -1
    return new_offset, highest_cp


def _latest_context_tokens(transcript_path: Path, *, tail_bytes: int = 32768) -> int:
    """Return latest positive `input_tokens + cache_read_tokens` from the tail of `transcript_path`."""
    try:
        size = transcript_path.stat().st_size
    except OSError:
        return 0
    if size <= 0:
        return 0
    offset = max(0, size - tail_bytes)
    try:
        with transcript_path.open("rb") as handle:
            if offset > 0:
                handle.seek(offset)
            raw = handle.read(tail_bytes)
    except OSError:
        return 0
    if not raw:
        return 0
    if offset > 0 and b"\n" in raw:
        raw = raw.split(b"\n", 1)[1]
    for raw_line in reversed(raw.splitlines()):
        if not raw_line.strip() or (b"input_tokens" not in raw_line and b"cache_read_tokens" not in raw_line):
            continue
        try:
            ev = json.loads(raw_line.decode("utf-8", errors="replace"))
        except Exception:
            continue
        if not isinstance(ev, dict):
            continue
        inp = ev.get("input_tokens")
        cache = ev.get("cache_read_tokens")
        total = (inp if type(inp) is int and inp >= 0 else 0) + (cache if type(cache) is int and cache >= 0 else 0)
        if total > 0:
            return total
    return 0


def process_event(payload: dict[str, Any]) -> dict[str, Any]:
    conv_id = payload.get("conversationId")
    transcript_raw = payload.get("transcriptPath")
    if not isinstance(conv_id, str) or not conv_id.strip():
        return {}
    if not isinstance(transcript_raw, str) or not transcript_raw.strip():
        return {}

    transcript_path = Path(transcript_raw)
    if not transcript_path.is_file():
        return {}

    state_path = _state_file(conv_id)
    state = _load_state(state_path)
    new_offset, found_cp = _scan_new_checkpoints(transcript_path, state["offset"])

    last_cp = state["last_checkpoint_step"]
    warned_cp = state["high_ctx_warned_cp"]
    coord_cp = state["coord_warned_cp"]
    flush_cp = state["worker_flush_warned_cp"]
    if found_cp > last_cp:
        _save_state(state_path, new_offset, found_cp, -2, -2, -2)
        return {
            "injectSteps": [
                {
                    "systemMessage": {
                        "systemMessage": REMINDER_TEXT,
                    }
                }
            ]
        }

    is_coordinator = (transcript_path.parent.parent / "swarm" / "board.jsonl").is_file()
    latest_tokens = _latest_context_tokens(transcript_path)
    if not is_coordinator and latest_tokens >= _WORKER_FLUSH_TOKENS_THRESHOLD and flush_cp != last_cp:
        _save_state(state_path, new_offset, last_cp, last_cp, coord_cp, last_cp)
        return {
            "injectSteps": [
                {
                    "systemMessage": {
                        "systemMessage": _WORKER_FLUSH_TEXT,
                    }
                }
            ]
        }
    if latest_tokens >= _HIGH_CONTEXT_TOKENS_THRESHOLD and warned_cp != last_cp:
        next_coord_cp = last_cp if is_coordinator else coord_cp
        _save_state(state_path, new_offset, last_cp, last_cp, next_coord_cp, flush_cp)
        return {
            "injectSteps": [
                {
                    "systemMessage": {
                        "systemMessage": _CONTEXT_GUARD_TEXT,
                    }
                }
            ]
        }
    if is_coordinator and latest_tokens >= _COORDINATOR_COMPACT_TOKENS_THRESHOLD and coord_cp != last_cp:
        _save_state(state_path, new_offset, last_cp, warned_cp, last_cp, flush_cp)
        return {
            "injectSteps": [
                {
                    "systemMessage": {
                        "systemMessage": _COORDINATOR_COMPACT_TEXT,
                    }
                }
            ]
        }

    if new_offset != state["offset"]:
        _save_state(state_path, new_offset, last_cp, warned_cp, coord_cp, flush_cp)
    return {}


def _read_stdin_nonblocking() -> str:
    if sys.stdin is None or sys.stdin.isatty():
        return ""
    if os.name == "posix":
        try:
            ready, _, _ = select.select([sys.stdin], [], [], 0.05)
            if not ready:
                return ""
        except Exception:
            pass
    return sys.stdin.read()


def _self_test() -> dict[str, Any]:
    if "skills/aletheia-research/references/QUICK_REFERENCE.md" not in REMINDER_TEXT:
        raise ValueError("REMINDER_TEXT missing references/QUICK_REFERENCE.md path")
    if "<=40 lines" not in REMINDER_TEXT or "Created At:" not in REMINDER_TEXT:
        raise ValueError("REMINDER_TEXT missing CS-29 bounded re-anchor guard")
    if "inline `python3 -c`" not in REMINDER_TEXT or "heavy_model_loader.lock" not in REMINDER_TEXT:
        raise ValueError("REMINDER_TEXT missing Cycle-8 inline-python or K-06 single-loader guard")
    if "unix_home_path" not in REMINDER_TEXT:
        raise ValueError("REMINDER_TEXT missing K-03 unix_home_path guard")
    if "| cut -c1-160" not in REMINDER_TEXT or "visible Post-Compaction Re-Anchor" not in REMINDER_TEXT:
        raise ValueError("REMINDER_TEXT missing Cycle-27 cut-160 or visible post-compaction receipt guard")
    if "<=20-line" not in REMINDER_TEXT or "BRIEF_*.md" not in REMINDER_TEXT or "read_board limit=1" not in REMINDER_TEXT:
        raise ValueError("REMINDER_TEXT missing Cycle-30/44 wide-line read_file or read_board limit=1 guard")
    if "tool_calls=[]" not in REMINDER_TEXT or "tool_calls=[]" not in _CONTEXT_GUARD_TEXT:
        raise ValueError("Missing Cycle-42 non-empty tool_calls worker flush guard")
    if "<=25" not in REMINDER_TEXT or "aletheia-gpu/bin/python3" not in _CONTEXT_GUARD_TEXT:
        raise ValueError("Missing Cycle-43 <=25-line sed/cut or venv python3 guard")
    if "<=1500 B" not in REMINDER_TEXT or ".local/libexec/aletheia" not in _CONTEXT_GUARD_TEXT or "torch.device('cuda:0')" not in _CONTEXT_GUARD_TEXT:
        raise ValueError("Missing Cycle-44 <=1500 B receipt, libexec, or cuda:0 guard")
    if (
        "_ = torch.empty((1,), device=dev); del _" not in _CONTEXT_GUARD_TEXT
        or "del torch.empty(" in _CONTEXT_GUARD_TEXT
        or "type(a) is type(b)" not in _CONTEXT_GUARD_TEXT
        or "STAGE1_REPORT.md" not in _CONTEXT_GUARD_TEXT
        or "tasks/*.log" not in _CONTEXT_GUARD_TEXT
        or "python3 -I -B test_*.py" not in _CONTEXT_GUARD_TEXT
        or "object_pairs_hook" not in _CONTEXT_GUARD_TEXT
        or "required_r5_controls" not in _CONTEXT_GUARD_TEXT
        or "--max-wall-time 600s" not in _CONTEXT_GUARD_TEXT
        or "--max-session-turns 36..48" not in _CONTEXT_GUARD_TEXT
        or "NEVER `-I` which strips `PYTHONPATH`" not in _CONTEXT_GUARD_TEXT
        or "GPU_NEEDS_RESET" not in _CONTEXT_GUARD_TEXT
        or "U+034F" not in _CONTEXT_GUARD_TEXT
        or "PYTHONPATH=." not in _CONTEXT_GUARD_TEXT
        or "SyntaxError" not in _CONTEXT_GUARD_TEXT
        or "_ALL_HIDDEN_UNICODE" not in _CONTEXT_GUARD_TEXT
        or "1-batch `.slgb`/`.slqw` dry-smoke" not in _CONTEXT_GUARD_TEXT
        or "<=500L" not in _CONTEXT_GUARD_TEXT
        or "NULL_MUTANT_KILLED" not in _CONTEXT_GUARD_TEXT
        or "--allow-project-import" not in _CONTEXT_GUARD_TEXT
        or "gate_verification_scope" not in _CONTEXT_GUARD_TEXT
        or "cleaned_src" not in _CONTEXT_GUARD_TEXT
        or "BypassSandbox: true" not in _CONTEXT_GUARD_TEXT
        or 'r"""..."""' not in _CONTEXT_GUARD_TEXT
        or "profiles/<role>.md" not in _CONTEXT_GUARD_TEXT
        or "require_ok(False)" not in _CONTEXT_GUARD_TEXT
        or "ast.walk" not in _CONTEXT_GUARD_TEXT
        or "-fno-sanitize-recover=all" not in _CONTEXT_GUARD_TEXT
        or "moreLeanArgs" not in _CONTEXT_GUARD_TEXT
        or "kaizen_watermark.json" not in REMINDER_TEXT
        or "AUDIT-*.md" not in REMINDER_TEXT
        or "--safety-max-file-bytes 33554432" not in _CONTEXT_GUARD_TEXT
        or "1e-999->0.0" not in _CONTEXT_GUARD_TEXT
        or "ast.AugAssign" not in _CONTEXT_GUARD_TEXT
        or "Phase-5 held-out eval" not in _CONTEXT_GUARD_TEXT
        or "q_allowed_attr_calls" not in _CONTEXT_GUARD_TEXT
        or "PR_*_RECEIPT.md" not in _CONTEXT_GUARD_TEXT
        or "multi-line `python3 -c '...'`" not in _CONTEXT_GUARD_TEXT
        or "<=3-4 targets/worker" not in _CONTEXT_GUARD_TEXT
        or "*_MATCHES.json" not in _CONTEXT_GUARD_TEXT
    ):
        raise ValueError("Missing Cycle-45..56 CUDA/GPU_NEEDS_RESET, strict-type/PREREG/NFKC/U+034F, PYTHONPATH/no-I, Qwen <=500L, NULL_MUTANT_KILLED, Lean lexer/lakefile, BypassSandbox/raw-string/profile-path, multi-line -c / sharding, or R5/AST/C11 guard")
    with tempfile.TemporaryDirectory(prefix="reanchor_selftest_") as tmp_str:
        tpath = Path(tmp_str) / "transcript.jsonl"
        tpath.write_text(
            json.dumps({"type": "CHECKPOINT", "step_index": 7}) + "\n",
            encoding="utf-8",
        )
        coord_root = Path(tmp_str) / "coord_brain" / ".system_generated"
        (coord_root / "logs").mkdir(parents=True)
        (coord_root / "swarm").mkdir(parents=True)
        (coord_root / "swarm" / "board.jsonl").write_text("{}\n", encoding="utf-8")
        coord_tpath = coord_root / "logs" / "transcript.jsonl"
        coord_tpath.write_text(
            json.dumps(
                {
                    "type": "PLANNER_RESPONSE",
                    "step_index": 5,
                    "input_tokens": 5000,
                    "cache_read_tokens": 180000,
                }
            )
            + "\n",
            encoding="utf-8",
        )
        old_pd = os.environ.get("PLUGIN_DATA")
        os.environ["PLUGIN_DATA"] = str(Path(tmp_str) / "state")
        try:
            r1 = process_event({"conversationId": "selftest-conv", "transcriptPath": str(tpath)})
            r2 = process_event({"conversationId": "selftest-conv", "transcriptPath": str(tpath)})
            with tpath.open("a", encoding="utf-8") as handle:
                handle.write(
                    json.dumps(
                        {
                            "type": "PLANNER_RESPONSE",
                            "step_index": 8,
                            "input_tokens": 5000,
                            "cache_read_tokens": 245000,
                        }
                    )
                    + "\n"
                )
            r3 = process_event({"conversationId": "selftest-conv", "transcriptPath": str(tpath)})
            r4 = process_event({"conversationId": "selftest-conv", "transcriptPath": str(tpath)})
            with tpath.open("a", encoding="utf-8") as handle:
                handle.write(
                    json.dumps(
                        {
                            "type": "PLANNER_RESPONSE",
                            "step_index": 9,
                            "input_tokens": 5000,
                            "cache_read_tokens": 365000,
                        }
                    )
                    + "\n"
                )
            r4_flush = process_event({"conversationId": "selftest-conv", "transcriptPath": str(tpath)})
            r4_flush_dup = process_event({"conversationId": "selftest-conv", "transcriptPath": str(tpath)})
            with tpath.open("a", encoding="utf-8") as handle:
                handle.write(json.dumps({"type": "CHECKPOINT", "step_index": 10}) + "\n")
            r5 = process_event({"conversationId": "selftest-conv", "transcriptPath": str(tpath)})
            rc1 = process_event({"conversationId": "selftest-coord", "transcriptPath": str(coord_tpath)})
            rc2 = process_event({"conversationId": "selftest-coord", "transcriptPath": str(coord_tpath)})
            with coord_tpath.open("a", encoding="utf-8") as handle:
                handle.write(
                    json.dumps(
                        {
                            "type": "PLANNER_RESPONSE",
                            "step_index": 6,
                            "input_tokens": 5000,
                            "cache_read_tokens": 245000,
                        }
                    )
                    + "\n"
                )
            rc3 = process_event({"conversationId": "selftest-coord", "transcriptPath": str(coord_tpath)})
        finally:
            if old_pd is None:
                os.environ.pop("PLUGIN_DATA", None)
            else:
                os.environ["PLUGIN_DATA"] = old_pd
        if "injectSteps" not in r1 or r2 != {}:
            raise ValueError("checkpoint re-anchor idempotency check failed")
        if "injectSteps" not in r3 or "[aletheia-context-guard]" not in r3["injectSteps"][0]["systemMessage"]["systemMessage"]:
            raise ValueError("240K context guard did not fire")
        if (
            r4 != {}
            or "injectSteps" not in r4_flush
            or "[aletheia-worker-flush-guard]" not in r4_flush["injectSteps"][0]["systemMessage"]["systemMessage"]
            or r4_flush_dup != {}
            or "injectSteps" not in r5
        ):
            raise ValueError("worker 240K/360K context guard idempotency or post-compaction reset failed")
        if (
            "injectSteps" not in rc1
            or "[aletheia-coordinator-compact]" not in rc1["injectSteps"][0]["systemMessage"]["systemMessage"]
            or rc2 != {}
            or "injectSteps" not in rc3
            or "[aletheia-context-guard]" not in rc3["injectSteps"][0]["systemMessage"]["systemMessage"]
        ):
            raise ValueError("coordinator 180K/240K compact guard failed")
    return {"schema": "aletheia.post_compaction_reanchor.self_test.v1", "passed": True}


def main() -> int:
    if len(sys.argv) == 2 and sys.argv[1] == "--self-test":
        try:
            sys.stdout.write(json.dumps(_self_test(), sort_keys=True) + "\n")
            return 0
        except Exception as exc:
            sys.stderr.write(f"ERROR[SELF_TEST_FAILED]: {exc}\n")
            return 2
    try:
        raw = _read_stdin_nonblocking()
        if not raw.strip():
            sys.stdout.write("{}\n")
            return 0
        payload = json.loads(raw)
        if not isinstance(payload, dict):
            sys.stdout.write("{}\n")
            return 0
        result = process_event(payload)
        sys.stdout.write(json.dumps(result, separators=(",", ":")) + "\n")
    except Exception:
        sys.stdout.write("{}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
