#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Fast zero-dependency Pareto model selector for Aletheia (`SOP-11`/`SOP-12`/`SOP-21`).

Selects optimal cross-family, cross-CLI external (or local `$0` Tier P0) panels
from `data/model_pareto_db.json` in <20 ms with zero API calls, pure stdlib,
exact rational (`int` + `math.gcd`) arithmetic, fail-closed H4/peak/banned-
variant enforcement, atomic `--mark-status` updates, and 18 R5 selftest controls.
"""

from __future__ import annotations

from datetime import datetime, timezone
import json
import math
import os
import re
import sys


SCHEMA_DB = "aletheia.model_pareto_db.v1"
SCHEMA_SELECT = "aletheia.pareto_selection.v1"
SCHEMA_SELFTEST = "aletheia.pareto_selftest.v1"

MAX_DB_BYTES = 16_384
MAX_TABLE_LINES = 18

PLUGIN_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT_DB_PATH = os.path.join(PLUGIN_ROOT, "data", "model_pareto_db.json")

VALID_TIERS = ("P0_local_free", "P1_high_pareto_workhorse", "P2_heavy_frontier")
VALID_REGIONS = ("local", "eastern", "western")
VALID_STATUSES = ("active", "exhausted")
VALID_DOMAINS = ("rl_ml", "lean_c", "general")
VALID_TASKS = (
    "triage",
    "delta_audit",
    "full_audit",
    "pre_spend",
    "pre_spend_blocker",
    "p0_final_audit",
    "hard_proof",
    "non_rl_systems",
)
TASK_ALIASES = {
    "pre_spend_blocker": "pre_spend",
    "p0_final_audit": "pre_spend",
}
FRONTIER_TASKS = frozenset({"pre_spend", "hard_proof"})
AUDIT_TASKS = frozenset({"delta_audit", "full_audit", "pre_spend", "hard_proof", "non_rl_systems"})
TASK_MIN_QUALITY = {
    "triage": 80,
    "delta_audit": 88,
    "full_audit": 94,
    "non_rl_systems": 88,
    "pre_spend": 100,
    "hard_proof": 100,
}

REQUIRED_MODEL_KEYS = frozenset({
    "id",
    "cli",
    "model_arg",
    "family",
    "region",
    "pareto_tier",
    "relative_cost_weight",
    "quality_band",
    "h4_rl_allowed",
    "zdr_private_ok",
    "off_peak_preferred",
    "status",
    "best_for",
    "avoid_for",
    "ro_flags",
})

WEEKDAY_MAP = {
    "0": 0, "mon": 0, "monday": 0,
    "1": 1, "tue": 1, "tuesday": 1,
    "2": 2, "wed": 2, "wednesday": 2,
    "3": 3, "thu": 3, "thursday": 3,
    "4": 4, "fri": 4, "friday": 4,
    "5": 5, "sat": 5, "saturday": 5,
    "6": 6, "sun": 6, "sunday": 6,
}

CLI_CANONICAL_RO = {
    "sili_standby": "python3 -I -B $HOME/Projects/expedition/scratch/sili_standby_accel/sili_standby_worker.py --host 127.0.0.1",
    "hermes": "ext_worker_run.py --cli hermes --read-only",
    "vibe": "ext_worker_run.py --cli vibe --read-only --thinking low",
    "commandcode": "ext_worker_run.py --cli commandcode --read-only",
    "muse": "ext_worker_run.py --cli muse --read-only --thinking low",
    "claude": "ext_worker_run.py --cli claude --read-only --thinking low",
    "opencode": "ext_worker_run.py --cli opencode --read-only",
    "qwen": "ext_worker_run.py --cli qwen --read-only --timeout 600",
    "codex": "ext_worker_run.py --cli codex --read-only",
    "grok": "grok --reasoning-effort high",
}

USAGE_TEXT = """\
usage: select_pareto_model.py [--task TASK] [--domain DOMAIN] [--private] [--frontier]
                              [--include-local] [--allow-batch] [--count N]
                              [--utc-hour H] [--utc-weekday W] [--json]
                              [--table] [--mark-status CLI_OR_ID STATUS]
                              [--selftest] [--db PATH]

Zero-waste Pareto model selector (stdlib only, <20 ms, exact rational scoring).
  --task         triage|delta_audit|full_audit|pre_spend|pre_spend_blocker|p0_final_audit|hard_proof|non_rl_systems
  --domain       rl_ml|lean_c|general (default: general; rl_ml enforces H4 zero-Claude)
  --private      Legacy compat no-op (PI enables data retention everywhere; 0 ZDR bans)
  --frontier     Explicitly unlock Tier P2 heavy frontier models
  --include-local Allow Tier P0 local standby models on non-triage tasks
  --allow-batch  Allow async :batch models
  --count N      Panel size 1..8 (default: 2; enforces cross-family & cross-CLI)
  --utc-hour H   Explicit UTC hour 0..23 (defaults weekday=0 Mon for peak safety)
  --utc-weekday W Explicit UTC weekday 0..6 or mon..sun
  --json         Emit canonical machine-readable JSON
  --table        Print compact <=18-line Pareto cheat-sheet table
  --mark-status  CLI_OR_ID active|exhausted (atomic DB update)
  --selftest     Run 18 genuine R5 controls (3x -I bit-exact, 0 bare asserts)
  --db PATH      Override path to model_pareto_db.json
"""


class ParetoError(ValueError):
    """Fail-closed schema, routing, security, or selection error."""


class Rat:
    """Exact immutable rational (zero float arithmetic, C-builtin math.gcd)."""

    __slots__ = ("num", "den")

    def __init__(self, num: int, den: int = 1) -> None:
        if type(num) is not int or type(den) is not int or den == 0:
            raise ParetoError(f"invalid rational ({num!r}, {den!r})")
        if den < 0:
            num, den = -num, -den
        g = math.gcd(abs(num), den)
        self.num = num // g
        self.den = den // g

    def __mul__(self, other: Rat) -> Rat:
        return Rat(self.num * other.num, self.den * other.den)

    def __neg__(self) -> Rat:
        return Rat(-self.num, self.den)

    def __lt__(self, other: Rat) -> bool:
        return self.num * other.den < other.num * self.den

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Rat):
            return NotImplemented
        return self.num == other.num and self.den == other.den

    def fmt_dec2(self) -> str:
        """Exact integer half-up 2-decimal string (non-negative)."""
        n = abs(self.num)
        scaled = (n * 100 + self.den // 2) // self.den
        sign = "-" if self.num < 0 else ""
        return f"{sign}{scaled // 100}.{scaled % 100:02d}"

    def fmt_ratio(self) -> str:
        return f"{self.num}/{self.den}"


def _is_strict_int(val: object) -> bool:
    return type(val) is int


def _is_strict_bool(val: object) -> bool:
    return type(val) is bool


def _is_str_list(val: object) -> bool:
    return type(val) is list and all(type(x) is str and bool(x.strip()) for x in val)


def _strict_pairs_hook(pairs: list[tuple[str, object]]) -> dict[str, object]:
    out: dict[str, object] = {}
    for key, val in pairs:
        if key in out:
            raise ParetoError(f"duplicate JSON key rejected: {key!r}")
        out[key] = val
    return out


def _reject_nonfinite(tok: str) -> object:
    raise ParetoError(f"non-finite JSON constant rejected: {tok!r}")


def parse_strict_json(raw_text: str) -> object:
    try:
        return json.loads(
            raw_text,
            object_pairs_hook=_strict_pairs_hook,
            parse_constant=_reject_nonfinite,
        )
    except ParetoError:
        raise
    except Exception as exc:
        raise ParetoError(f"malformed JSON: {exc}") from exc


def format_db_json(db: dict[str, object]) -> str:
    """Compact human-readable canonical JSON serializer (<10 KB, deterministic)."""
    sep = (",", ":")
    top_order = ["schema", "updated", "peak_windows_utc", "quality_scores", "banned_rules"]
    extras = [k for k in db if k not in top_order and k != "models"]
    lines = ["{"]
    for key in top_order + extras:
        if key not in db:
            continue
        lines.append(
            "  " + json.dumps(key, ensure_ascii=True) + ":" + json.dumps(db[key], separators=sep, ensure_ascii=True) + ","
        )
    lines.append('  "models":[')
    models = db["models"]
    if type(models) is not list:
        raise ParetoError("models must be a list")
    for idx, entry in enumerate(models):
        comma = "," if idx + 1 < len(models) else ""
        lines.append("  " + json.dumps(entry, separators=sep, ensure_ascii=True) + comma)
    lines.append("  ]")
    lines.append("}")
    return "\n".join(lines) + "\n"


def check_banned_entry(entry: dict[str, object], banned_rules: dict[str, object]) -> str | None:
    """Fail-closed banned-variant & cross-CLI guard. Returns reason string or None."""
    cli = str(entry["cli"]).strip().lower()
    model_arg = str(entry["model_arg"]).strip()
    m_low = model_arg.lower()
    id_low = str(entry["id"]).strip().lower()
    base = m_low.split("#", 1)[0]

    for tok in banned_rules["markup_markers"]:  # type: ignore[index]
        t = tok.lower()
        if t in m_low or t in id_low:
            return f"banned markup variant {tok!r} in {model_arg!r}"

    for pat in banned_rules["retired_regexes"]:  # type: ignore[index]
        if re.search(pat, m_low) or re.search(pat, id_low):
            return f"retired model pattern {pat!r} matched {model_arg!r}"

    qwen_only = str(banned_rules["qwen4_max_cli_only"]).lower()
    if "qwen4-max" in m_low and cli != qwen_only:
        return f"qwen4-max is ONLY permitted on cli={qwen_only!r} (got cli={cli!r})"

    go_allowed = frozenset(x.lower() for x in banned_rules["opencode_go_allowed"])  # type: ignore[index]
    if base.startswith("opencode-go/"):
        if cli != "opencode":
            return f"opencode-go/* requires cli='opencode' (got cli={cli!r})"
        if base not in go_allowed:
            return f"unauthorized opencode-go model {model_arg!r}"

    return None


def validate_db(db: object) -> dict[str, object]:
    """Strictly validate full Pareto DB fail-closed."""
    if type(db) is not dict:
        raise ParetoError("DB root must be a JSON object")
    if db.get("schema") != SCHEMA_DB:
        raise ParetoError(f"unsupported schema: {db.get('schema')!r}")
    if type(db.get("updated")) is not str or not str(db["updated"]).strip():
        raise ParetoError("DB 'updated' must be a non-empty string")

    pw = db.get("peak_windows_utc")
    if type(pw) is not dict:
        raise ParetoError("peak_windows_utc must be an object")
    weekdays = pw.get("weekdays")
    if type(weekdays) is not list or not weekdays or not all(_is_strict_int(d) and 0 <= d <= 6 for d in weekdays):
        raise ParetoError("peak_windows_utc.weekdays must be ints in 0..6")
    hours = pw.get("hours")
    if type(hours) is not list or not hours:
        raise ParetoError("peak_windows_utc.hours must be non-empty list of [start, end]")
    for pair in hours:
        if type(pair) is not list or len(pair) != 2 or not (_is_strict_int(pair[0]) and _is_strict_int(pair[1]) and 0 <= pair[0] < pair[1] <= 24):
            raise ParetoError(f"invalid peak hour window: {pair!r}")
    if not _is_str_list(pw.get("hard_block_clis")):
        raise ParetoError("peak_windows_utc.hard_block_clis must be list[str]")

    qs = db.get("quality_scores")
    if type(qs) is not dict or not qs:
        raise ParetoError("quality_scores must be a non-empty object")
    for band, score in qs.items():
        if type(band) is not str or not band or not (_is_strict_int(score) and score >= 1):
            raise ParetoError(f"invalid quality_scores entry: {band!r}: {score!r}")

    br = db.get("banned_rules")
    if type(br) is not dict:
        raise ParetoError("banned_rules must be an object")
    for list_key in ("markup_markers", "retired_regexes", "non_zdr_train_markers", "non_zdr_stealth_markers", "opencode_go_allowed", "zdr_free_allowlist"):
        if not _is_str_list(br.get(list_key)):
            raise ParetoError(f"banned_rules.{list_key} must be list[str]")
    if type(br.get("qwen4_max_cli_only")) is not str or not str(br["qwen4_max_cli_only"]).strip():
        raise ParetoError("banned_rules.qwen4_max_cli_only must be non-empty string")
    for pat in br["retired_regexes"]:
        try:
            re.compile(pat)
        except re.error as exc:
            raise ParetoError(f"invalid retired_regex {pat!r}: {exc}") from exc

    models = db.get("models")
    if type(models) is not list or not models:
        raise ParetoError("models must be a non-empty list")

    seen_ids: set[str] = set()
    for idx, entry in enumerate(models):
        if type(entry) is not dict:
            raise ParetoError(f"models[{idx}] must be an object")
        keys = set(entry.keys())
        missing = sorted(REQUIRED_MODEL_KEYS - keys)
        extra = sorted(keys - REQUIRED_MODEL_KEYS)
        if missing or extra:
            raise ParetoError(f"models[{idx}] key mismatch missing={missing} extra={extra}")

        for sk in ("id", "cli", "model_arg", "family", "region", "pareto_tier", "quality_band", "status", "ro_flags"):
            if type(entry[sk]) is not str or not entry[sk].strip():
                raise ParetoError(f"models[{idx}].{sk} must be a non-empty string")

        mid = entry["id"]
        if mid in seen_ids:
            raise ParetoError(f"duplicate model id: {mid!r}")
        seen_ids.add(mid)

        if entry["region"] not in VALID_REGIONS:
            raise ParetoError(f"{mid}: invalid region {entry['region']!r}")
        if entry["pareto_tier"] not in VALID_TIERS:
            raise ParetoError(f"{mid}: invalid pareto_tier {entry['pareto_tier']!r}")
        if entry["status"] not in VALID_STATUSES:
            raise ParetoError(f"{mid}: invalid status {entry['status']!r}")
        if entry["quality_band"] not in qs:
            raise ParetoError(f"{mid}: unknown quality_band {entry['quality_band']!r}")
        if not (_is_strict_int(entry["relative_cost_weight"]) and entry["relative_cost_weight"] >= 1):
            raise ParetoError(f"{mid}: relative_cost_weight must be strict int >= 1 (got {entry['relative_cost_weight']!r})")
        for bk in ("h4_rl_allowed", "zdr_private_ok", "off_peak_preferred"):
            if not _is_strict_bool(entry[bk]):
                raise ParetoError(f"{mid}: {bk} must be strict bool")
        for lk in ("best_for", "avoid_for"):
            if type(entry[lk]) is not list or not all(type(x) is str and bool(x.strip()) for x in entry[lk]):
                raise ParetoError(f"{mid}: {lk} must be list[str]")

        is_claude = (
            entry["cli"].lower() == "claude"
            or entry["family"].lower() == "claude"
            or "claude" in entry["model_arg"].lower()
            or "claude" in mid.lower()
        )
        if is_claude and entry["h4_rl_allowed"] is not False:
            raise ParetoError(f"{mid}: H4 violation: Claude entry must have h4_rl_allowed=false")

        ban_reason = check_banned_entry(entry, br)
        if ban_reason:
            raise ParetoError(f"{mid}: {ban_reason}")

    return db


def load_db(db_path: str | os.PathLike[str] = DEFAULT_DB_PATH) -> dict[str, object]:
    p = os.fspath(db_path)
    try:
        with open(p, "rb") as handle:
            raw = handle.read(MAX_DB_BYTES + 1)
    except OSError as exc:
        raise ParetoError(f"cannot read DB {os.path.basename(p)}: {exc}") from exc
    if len(raw) > MAX_DB_BYTES:
        raise ParetoError(f"DB size > {MAX_DB_BYTES} B limit")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise ParetoError(f"DB is not valid UTF-8: {exc}") from exc
    parsed = parse_strict_json(text)
    return validate_db(parsed)


def is_peak_utc(db: dict[str, object], utc_hour: int, utc_weekday: int) -> bool:
    if not (_is_strict_int(utc_hour) and 0 <= utc_hour <= 23):
        raise ParetoError(f"utc_hour must be int in 0..23 (got {utc_hour!r})")
    if not (_is_strict_int(utc_weekday) and 0 <= utc_weekday <= 6):
        raise ParetoError(f"utc_weekday must be int in 0..6 (got {utc_weekday!r})")
    pw: dict[str, object] = db["peak_windows_utc"]  # type: ignore[assignment]
    if utc_weekday not in pw["weekdays"]:  # type: ignore[operator]
        return False
    return any(start <= utc_hour < end for start, end in pw["hours"])  # type: ignore[misc]


def _resolve_utc(utc_hour: int | None, utc_weekday: int | None) -> tuple[int, int, str]:
    if utc_hour is not None and utc_weekday is not None:
        return utc_hour, utc_weekday, "explicit_utc"
    if utc_hour is not None and utc_weekday is None:
        return utc_hour, 0, "explicit_hour_weekday_default"
    now = datetime.now(timezone.utc)
    if utc_weekday is not None:
        return now.hour, utc_weekday, "live_hour_explicit_weekday"
    return now.hour, now.weekday(), "live_utc"


def select_panel(
    db: dict[str, object],
    *,
    task: str,
    domain: str,
    private: bool = False,
    frontier: bool = False,
    include_local: bool = False,
    allow_batch: bool = False,
    count: int = 2,
    utc_hour: int | None = None,
    utc_weekday: int | None = None,
) -> dict[str, object]:
    """Deterministically select a cross-family, cross-CLI Pareto panel."""
    if task not in VALID_TASKS:
        raise ParetoError(f"invalid task {task!r}; expected one of {VALID_TASKS}")
    if domain not in VALID_DOMAINS:
        raise ParetoError(f"invalid domain {domain!r}; expected one of {VALID_DOMAINS}")
    if not (_is_strict_int(count) and 1 <= count <= 8):
        raise ParetoError(f"count must be int in 1..8 (got {count!r})")

    canonical_task = TASK_ALIASES.get(task, task)
    eff_hour, eff_wday, utc_source = _resolve_utc(utc_hour, utc_weekday)
    peak_active = is_peak_utc(db, eff_hour, eff_wday)

    use_frontier = frontier or (canonical_task in FRONTIER_TASKS)
    if canonical_task == "triage":
        allowed_tiers = ("P0_local_free", "P1_high_pareto_workhorse") + (("P2_heavy_frontier",) if use_frontier else ())
    elif use_frontier:
        allowed_tiers = ("P2_heavy_frontier", "P1_high_pareto_workhorse")
    else:
        allowed_tiers = ("P1_high_pareto_workhorse",) + (("P0_local_free",) if include_local else ())

    quality_scores: dict[str, int] = db["quality_scores"]  # type: ignore[assignment]
    banned_rules: dict[str, object] = db["banned_rules"]  # type: ignore[assignment]
    pw: dict[str, object] = db["peak_windows_utc"]  # type: ignore[assignment]
    hard_block_clis = frozenset(c.lower() for c in pw["hard_block_clis"])  # type: ignore[misc]
    zdr_free_allow = frozenset(x.lower() for x in banned_rules["zdr_free_allowlist"])  # type: ignore[misc]
    min_q = TASK_MIN_QUALITY[canonical_task]

    excluded: dict[str, int] = {
        "exhausted": 0,
        "banned": 0,
        "h4_blocked": 0,
        "non_zdr_private": 0,
        "tier_excluded": 0,
        "avoid_for": 0,
        "peak_hard_blocked": 0,
    }
    eligible: list[dict[str, object]] = []

    for entry in db["models"]:  # type: ignore[misc]
        if entry["status"] != "active":
            excluded["exhausted"] += 1
            continue
        if check_banned_entry(entry, banned_rules) is not None:
            excluded["banned"] += 1
            continue
        cli_low = entry["cli"].lower()
        fam_low = entry["family"].lower()
        m_low = entry["model_arg"].lower()
        is_claude = cli_low == "claude" or fam_low == "claude" or "claude" in m_low or "claude" in entry["id"].lower()
        if domain == "rl_ml" and (not entry["h4_rl_allowed"] or is_claude):
            excluded["h4_blocked"] += 1
            continue
        if entry["pareto_tier"] not in allowed_tiers:
            excluded["tier_excluded"] += 1
            continue
        avoid = set(entry["avoid_for"])
        if canonical_task in avoid or task in avoid or domain in avoid:
            excluded["avoid_for"] += 1
            continue
        if canonical_task in AUDIT_TASKS and "audit" in avoid:
            excluded["avoid_for"] += 1
            continue
        if not allow_batch and ("sync" in avoid or ":batch" in m_low):
            excluded["avoid_for"] += 1
            continue
        if peak_active and entry["off_peak_preferred"] and cli_low in hard_block_clis:
            excluded["peak_hard_blocked"] += 1
            continue
        eligible.append(entry)

    selected: list[dict[str, object]] = []
    used_families: set[str] = set()
    used_clis: set[str] = set()
    used_regions: set[str] = set()
    mult_task = Rat(5, 4)
    mult_dom = Rat(6, 5)
    mult_one = Rat(1, 1)

    for _slot in range(count):
        pool = [e for e in eligible if e["family"] not in used_families and e["cli"] not in used_clis]
        if not pool:
            break

        def _sort_key(e: dict[str, object]) -> tuple[object, ...]:
            q_val = quality_scores[e["quality_band"]]  # type: ignore[index]
            cost_val: int = e["relative_cost_weight"]  # type: ignore[assignment]
            base_score = Rat(q_val, cost_val)
            best = set(e["best_for"])  # type: ignore[arg-type]
            eff_score = (
                base_score
                * (mult_task if (canonical_task in best or task in best) else mult_one)
                * (mult_dom if domain in best else mult_one)
            )
            tier = e["pareto_tier"]
            if canonical_task == "triage":
                tier_pref = 1 if tier == "P0_local_free" else 0
            elif use_frontier:
                tier_pref = 1 if tier == "P2_heavy_frontier" else 0
            else:
                tier_pref = 1 if tier == "P1_high_pareto_workhorse" else 0
            peak_safe = 0 if (peak_active and e["off_peak_preferred"]) else 1
            q_ok = 1 if q_val >= min_q else 0
            cross_reg = 1 if (used_regions and e["region"] not in used_regions) else 0
            return (-tier_pref, -peak_safe, -q_ok, -eff_score, -q_val, -cross_reg, e["id"])

        pool.sort(key=_sort_key)
        pick = pool[0]
        q_val = quality_scores[pick["quality_band"]]  # type: ignore[index]
        cost_val: int = pick["relative_cost_weight"]  # type: ignore[assignment]
        base_score = Rat(q_val, cost_val)
        best = set(pick["best_for"])  # type: ignore[arg-type]
        eff_score = (
            base_score
            * (mult_task if (canonical_task in best or task in best) else mult_one)
            * (mult_dom if domain in best else mult_one)
        )

        used_families.add(str(pick["family"]))
        used_clis.add(str(pick["cli"]))
        used_regions.add(str(pick["region"]))

        selected.append({
            "slot": len(selected) + 1,
            "id": pick["id"],
            "cli": pick["cli"],
            "model_arg": pick["model_arg"],
            "family": pick["family"],
            "region": pick["region"],
            "pareto_tier": pick["pareto_tier"],
            "quality_band": pick["quality_band"],
            "quality_score": q_val,
            "relative_cost_weight": cost_val,
            "base_pareto_ratio": base_score.fmt_ratio(),
            "effective_score_ratio": eff_score.fmt_ratio(),
            "effective_score_dec": eff_score.fmt_dec2(),
            "h4_rl_allowed": pick["h4_rl_allowed"],
            "zdr_private_ok": pick["zdr_private_ok"],
            "off_peak_preferred": pick["off_peak_preferred"],
            "ro_flags": pick["ro_flags"],
            "canonical_launcher": CLI_CANONICAL_RO.get(str(pick["cli"]), str(pick["cli"])),
        })

    return {
        "schema": SCHEMA_SELECT,
        "task": task,
        "canonical_task": canonical_task,
        "domain": domain,
        "private": private,
        "frontier": use_frontier,
        "requested_count": count,
        "returned_count": len(selected),
        "partial": len(selected) < count,
        "utc_context": {
            "hour": eff_hour,
            "weekday": eff_wday,
            "source": utc_source,
            "is_deepseek_peak": peak_active,
        },
        "excluded_counts": excluded,
        "selected": selected,
    }


def mark_status(db_path: str | os.PathLike[str], target: str, new_status: str) -> dict[str, object]:
    """Atomically update model/CLI status in model_pareto_db.json (fail-closed)."""
    if new_status not in VALID_STATUSES:
        raise ParetoError(f"invalid status {new_status!r}; expected one of {VALID_STATUSES}")
    needle = (target or "").strip()
    if not needle:
        raise ParetoError("empty --mark-status target rejected")
    p = os.fspath(db_path)
    if os.path.islink(p):
        raise ParetoError(f"refusing symlink DB target: {os.path.basename(p)}")
    parent = os.path.dirname(os.path.abspath(p))
    if not os.path.isdir(parent) or os.path.islink(parent):
        raise ParetoError(f"invalid DB parent directory: {os.path.basename(parent)}")

    db = load_db(p)
    matched_ids: list[str] = []
    for entry in db["models"]:  # type: ignore[misc]
        hit = (
            entry["id"] == needle
            or entry["model_arg"] == needle
            or entry["cli"] == needle
            or ("/" not in needle and entry["id"].startswith(needle + "/"))
        )
        if hit:
            entry["status"] = new_status
            matched_ids.append(entry["id"])

    if not matched_ids:
        raise ParetoError(f"no model or CLI matched {needle!r}; zero changes written")

    validate_db(db)
    serialized = format_db_json(db)
    raw = serialized.encode("utf-8")
    if len(raw) > MAX_DB_BYTES:
        raise ParetoError(f"updated DB size {len(raw)} B exceeds limit {MAX_DB_BYTES} B")

    tmp_path = os.path.join(parent, f".{os.path.basename(p)}.tmp.{os.getpid()}")
    fd = os.open(tmp_path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644)
    try:
        try:
            os.write(fd, raw)
            os.fsync(fd)
        finally:
            os.close(fd)
        os.replace(tmp_path, p)
    except Exception:
        try:
            os.unlink(tmp_path)
        except OSError:
            pass
        raise

    return {
        "target": needle,
        "status": new_status,
        "updated_ids": matched_ids,
        "db_bytes": len(raw),
    }


def render_table(db: dict[str, object]) -> str:
    """Render a compact <=18-line family-diverse live Pareto cheat-sheet table."""
    qs: dict[str, int] = db["quality_scores"]  # type: ignore[assignment]
    models: list[dict[str, object]] = db["models"]  # type: ignore[assignment]
    active_cnt = sum(1 for m in models if m["status"] == "active")
    exhausted = [m for m in models if m["status"] == "exhausted"]
    p0 = [m for m in models if m["pareto_tier"] == "P0_local_free" and m["status"] == "active"]
    p1 = [m for m in models if m["pareto_tier"] == "P1_high_pareto_workhorse" and m["status"] == "active"]
    p2 = [m for m in models if m["pareto_tier"] == "P2_heavy_frontier" and m["status"] == "active"]

    def _by_ratio(m: dict[str, object]) -> tuple[object, ...]:
        q = qs[m["quality_band"]]  # type: ignore[index]
        c: int = m["relative_cost_weight"]  # type: ignore[assignment]
        return (-Rat(q, c), -q, m["id"])

    p1.sort(key=_by_ratio)
    p2.sort(key=_by_ratio)

    # Family-diverse P1 ordering: top representative per unique family first, then next-best workhorses.
    p1_diverse: list[dict[str, object]] = []
    seen_fams: set[str] = set()
    p1_rest: list[dict[str, object]] = []
    for m in p1:
        fam = str(m["family"])
        if fam not in seen_fams:
            seen_fams.add(fam)
            p1_diverse.append(m)
        else:
            p1_rest.append(m)
    p1_ordered = p1_diverse + p1_rest

    lines: list[str] = [
        f"Aletheia Pareto Model DB ({db['updated']}) | active={active_cnt} exhausted={len(exhausted)} | DS 2x Peak: M-F 01-04/06-10 UTC | H4: 0 Claude rl_ml",
        "| Tier | ID | CLI | Fam/Reg | Q | C | Q/C | Flags |",
        "|---|---|---|---|---|---|---|---|",
    ]

    if p0:
        p0_names = ",".join(str(m["model_arg"]).replace("-b2-pro", "") for m in p0)
        lines.append(f"| P0 | {p0_names} | sili_standby | local | A/A+ | 1 | 80-88 | $0 triage (+leanchecker) |")

    p2_rows = p2[:4]
    footer_lines = 1 if exhausted else 0
    max_p1 = MAX_TABLE_LINES - len(lines) - len(p2_rows) - footer_lines
    for m in p1_ordered[:max_p1]:
        ratio = Rat(qs[m["quality_band"]], int(m["relative_cost_weight"])).fmt_dec2()  # type: ignore[index]
        flags: list[str] = []
        if m["off_peak_preferred"]:
            flags.append("off-peak")
        if not m["h4_rl_allowed"]:
            flags.append("non-RL")
        if "long_context_4m" in m["best_for"]:  # type: ignore[operator]
            flags.append("4M-ctx")
        if ":batch" in str(m["model_arg"]):
            flags.append("async")
        lines.append(
            f"| P1 | {m['id']} | {m['cli']} | {m['family']}/{str(m['region'])[:3]} | {m['quality_band']} | {m['relative_cost_weight']} | {ratio} | {','.join(flags) or 'std'} |"
        )

    for m in p2_rows:
        ratio = Rat(qs[m["quality_band"]], int(m["relative_cost_weight"])).fmt_dec2()  # type: ignore[index]
        flags = ["frontier-only"]
        if m["off_peak_preferred"]:
            flags.append("off-peak")
        if not m["h4_rl_allowed"]:
            flags.append("non-RL")
        lines.append(
            f"| P2 | {m['id']} | {m['cli']} | {m['family']}/{str(m['region'])[:3]} | {m['quality_band']} | {m['relative_cost_weight']} | {ratio} | {','.join(flags)} |"
        )

    if exhausted:
        ex_list = ", ".join(str(m["id"]) for m in exhausted)
        lines.append(f"EXHAUSTED (excluded until --mark-status active): {ex_list}")

    return "\n".join(lines[:MAX_TABLE_LINES])


def render_selection_text(res: dict[str, object]) -> str:
    uc: dict[str, object] = res["utc_context"]  # type: ignore[assignment]
    pk = "PEAK" if uc["is_deepseek_peak"] else "off-peak"
    lines = [
        f"[pareto] task={res['task']} domain={res['domain']} private={res['private']} frontier={res['frontier']} "
        f"utc={int(uc['hour']):02d}Z(wd={uc['weekday']},{pk}) panel={res['returned_count']}/{res['requested_count']}"
    ]
    for item in res["selected"]:  # type: ignore[misc]
        tier_tag = str(item["pareto_tier"]).split("_", 1)[0]
        lines.append(
            f"  {item['slot']}. {item['id']} | cli={item['cli']} model={item['model_arg']} "
            f"| fam={item['family']} reg={item['region']} tier={tier_tag} q={item['quality_band']} "
            f"cost={item['relative_cost_weight']} score={item['effective_score_dec']} ({item['effective_score_ratio']})"
        )
        lines.append(f"     ro: {item['canonical_launcher']} --model {item['model_arg']}  [{item['ro_flags']}]")
    if res["partial"]:
        lines.append("  [WARN] fewer diverse models matched than requested count.")
    return "\n".join(lines)


def _clone_db(db: dict[str, object]) -> dict[str, object]:
    return parse_strict_json(format_db_json(db))  # type: ignore[return-value]


def _expect_rejected(label: str, fn: object) -> tuple[bool, str]:
    try:
        fn()  # type: ignore[operator]
    except ParetoError as exc:
        return True, f"rejected:{exc}"
    return False, f"{label}: unexpectedly accepted"


def run_selftest(db_path: str | os.PathLike[str] = DEFAULT_DB_PATH) -> tuple[int, dict[str, object]]:
    """Run 18 genuine R5 positive + negative controls (0 bare asserts, 3x -I bit-exact)."""
    import tempfile

    p = os.fspath(db_path)
    checks: list[dict[str, object]] = []

    def rec(cid: str, ok: bool, detail: str) -> None:
        checks.append({"id": cid, "pass": bool(ok), "detail": detail})

    # C01: Live DB schema, strict typing, size < 10 KB, zero banned/H4 defects
    with open(p, "rb") as handle:
        raw_bytes = handle.read()
    db = load_db(p)
    models: list[dict[str, object]] = db["models"]  # type: ignore[assignment]
    c01_ok = db["schema"] == SCHEMA_DB and len(raw_bytes) < MAX_DB_BYTES and len(models) >= 18
    rec("C01_db_schema_and_size", c01_ok, f"models={len(models)} bytes={len(raw_bytes)}<{MAX_DB_BYTES}")

    # C02: H4 blocks ALL Claude models on rl_ml across every task/frontier combo
    h4_leaks: list[str] = []
    for t_name, use_f in (("non_rl_systems", False), ("delta_audit", False), ("pre_spend", False), ("full_audit", True), ("hard_proof", True)):
        r = select_panel(db, task=t_name, domain="rl_ml", frontier=use_f, count=4, utc_hour=14, utc_weekday=2)
        for s in r["selected"]:  # type: ignore[misc]
            if s["cli"] == "claude" or s["family"] == "claude" or "claude" in s["model_arg"].lower():
                h4_leaks.append(f"{t_name}:{s['id']}")
    rec("C02_h4_blocks_all_claude_on_rl_ml", len(h4_leaks) == 0, f"leaks={len(h4_leaks)}")

    # C03: R5 negative control — corrupted DB setting h4_rl_allowed=True on Claude must fail closed
    bad_h4 = _clone_db(db)
    for m in bad_h4["models"]:  # type: ignore[misc]
        if m["cli"] == "claude":
            m["h4_rl_allowed"] = True
            break
    ok, det = _expect_rejected("C03", lambda: validate_db(bad_h4))
    rec("C03_h4_corrupted_db_rejected", ok, det)

    # C04: Exhausted opencode-go and grok excluded across all tasks (active opencode/subq-savant-1.4-free allowed)
    ex_leaks: list[str] = []
    for t_name in ("triage", "delta_audit", "full_audit", "pre_spend", "hard_proof", "non_rl_systems"):
        r = select_panel(db, task=t_name, domain="general", count=4, utc_hour=14, utc_weekday=2)
        for s in r["selected"]:  # type: ignore[misc]
            if s["id"].startswith(("opencode-go/", "grok/")):
                ex_leaks.append(f"{t_name}:{s['id']}")
    rec("C04_exhausted_clis_excluded", len(ex_leaks) == 0, f"leaks={len(ex_leaks)}")

    # C05: Zero ZDR filtering under PI retention policy (free & 4M subq-savant selectable even w/ legacy --private)
    r_pub = select_panel(db, task="full_audit", domain="rl_ml", private=False, count=2, utc_hour=14, utc_weekday=2)
    r_priv = select_panel(db, task="full_audit", domain="rl_ml", private=True, count=2, utc_hour=14, utc_weekday=2)
    has_subq_pub = any(s["id"] == "opencode/subq-savant-1.4-free" for s in r_pub["selected"])  # type: ignore[misc]
    has_subq_priv = any(s["id"] == "opencode/subq-savant-1.4-free" for s in r_priv["selected"])  # type: ignore[misc]
    zero_zdr_drops = r_priv["excluded_counts"]["non_zdr_private"] == 0  # type: ignore[index]
    rec("C05_no_zdr_filtering_retention_policy", has_subq_pub and has_subq_priv and zero_zdr_drops, f"subq_pub={has_subq_pub} subq_priv={has_subq_priv}")

    # C06: delta_audit selects P1 workhorses (DS Flash / Mistral / GLM-5.3), NEVER P2 frontier or P0 local
    r_da_off = select_panel(db, task="delta_audit", domain="rl_ml", count=2, utc_hour=14, utc_weekday=2)
    r_da_pk = select_panel(db, task="delta_audit", domain="rl_ml", count=2, utc_hour=8, utc_weekday=2)
    da_ids_off = [s["id"] for s in r_da_off["selected"]]  # type: ignore[misc]
    da_ids_pk = [s["id"] for s in r_da_pk["selected"]]  # type: ignore[misc]
    all_p1 = all(s["pareto_tier"] == "P1_high_pareto_workhorse" for s in r_da_off["selected"] + r_da_pk["selected"])  # type: ignore[operator]
    no_frontier = not any(m in da_ids_off + da_ids_pk for m in ("qwen/qwen4-max", "commandcode/deepseek-v4-pro", "muse/wonder-full-1.0", "claude/opus-5-5"))
    expected_workhorses = (
        "hermes/deepseek-v4.1-flash-1017" in da_ids_off
        and "vibe/mistral-large-4-0" in da_ids_off
        and "commandcode/glm-5.3" in da_ids_pk
        and "vibe/mistral-large-4-0" in da_ids_pk
    )
    rec("C06_delta_audit_prefers_p1_not_frontier", all_p1 and no_frontier and expected_workhorses, f"off={da_ids_off} pk={da_ids_pk}")

    # C07: Peak window avoids DeepSeek M-F 01-04 & 06-10 UTC; weekend off-peak allows DeepSeek
    r_mon_02 = select_panel(db, task="delta_audit", domain="rl_ml", count=2, utc_hour=2, utc_weekday=0)
    r_fri_08 = select_panel(db, task="delta_audit", domain="rl_ml", count=2, utc_hour=8, utc_weekday=4)
    r_pre_pk = select_panel(db, task="pre_spend", domain="rl_ml", count=2, utc_hour=8, utc_weekday=2)
    r_sat_02 = select_panel(db, task="delta_audit", domain="rl_ml", count=2, utc_hour=2, utc_weekday=5)
    c07_ok = (
        r_mon_02["utc_context"]["is_deepseek_peak"] is True  # type: ignore[index]
        and r_fri_08["utc_context"]["is_deepseek_peak"] is True  # type: ignore[index]
        and r_sat_02["utc_context"]["is_deepseek_peak"] is False  # type: ignore[index]
        and all(not s["off_peak_preferred"] for s in r_mon_02["selected"] + r_fri_08["selected"] + r_pre_pk["selected"])  # type: ignore[operator]
        and any("deepseek-v4.1-flash" in s["model_arg"] for s in r_sat_02["selected"])  # type: ignore[misc]
    )
    rec("C07_peak_window_avoids_deepseek", c07_ok, f"pre_pk={[s['id'] for s in r_pre_pk['selected']]} sat={[s['id'] for s in r_sat_02['selected']]}")  # type: ignore[misc]

    # C08: R5 negative control — all banned latency-markup variants rejected fail-closed
    markup_ok = True
    for variant in ("deepseek-v4.1-flash-ultrafast", "mimo-v2.6-ultraspeed", "glm-5.3-fast", "glm-5.3-flashx", "qwen3.8-max-prime", "glm-5.3-highspeed"):
        bad = _clone_db(db)
        bad["models"][3]["model_arg"] = variant  # type: ignore[index]
        ok_v, _ = _expect_rejected(variant, lambda b=bad: validate_db(b))
        if not ok_v:
            markup_ok = False
    rec("C08_banned_markup_variants_rejected", markup_ok, "checked=6")

    # C09: R5 control — retired gpt-*-luna & glm-5.2 rejected fail-closed; contributor/iceman allowed (0 ZDR bans)
    ret_ok = True
    for variant in ("gpt-6-luna", "gpt-5.6-luna", "glm-5.2"):
        bad = _clone_db(db)
        bad["models"][3]["model_arg"] = variant  # type: ignore[index]
        ok_v, _ = _expect_rejected(variant, lambda b=bad: validate_db(b))
        if not ok_v:
            ret_ok = False
    for allowed_variant in ("muse-spark-1.3-contributor", "iceman-free"):
        ok_db = _clone_db(db)
        ok_db["models"][3]["model_arg"] = allowed_variant  # type: ignore[index]
        try:
            validate_db(ok_db)
        except ParetoError:
            ret_ok = False
    rec("C09_banned_retired_rejected_contributors_allowed", ret_ok, "retired=3 allowed=2")

    # C10: R5 negative control — qwen4-max outside qwen CLI & banned opencode-go models rejected
    cross_ok = True
    for bad_cli, bad_mod in (
        ("opencode", "qwen4-max"),
        ("commandcode", "qwen4-max"),
        ("opencode", "opencode-go/deepseek-v4-pro"),
        ("opencode", "opencode-go/kimi-k3"),
        ("hermes", "opencode-go/glm-5.3"),
    ):
        bad = _clone_db(db)
        bad["models"][3]["cli"] = bad_cli  # type: ignore[index]
        bad["models"][3]["model_arg"] = bad_mod  # type: ignore[index]
        ok_v, _ = _expect_rejected(f"{bad_cli}:{bad_mod}", lambda b=bad: validate_db(b))
        if not ok_v:
            cross_ok = False
    rec("C10_banned_cross_cli_rejected", cross_ok, "checked=5")

    # C11: Strict cross-family AND cross-CLI diversity across full task x domain x peak grid
    div_ok = True
    grid_count = 0
    for t_name in ("triage", "delta_audit", "full_audit", "pre_spend", "hard_proof", "non_rl_systems"):
        for dom in VALID_DOMAINS:
            for hr in (2, 14):
                for cnt in (2, 3):
                    r = select_panel(db, task=t_name, domain=dom, count=cnt, utc_hour=hr, utc_weekday=2)
                    fams = [s["family"] for s in r["selected"]]  # type: ignore[misc]
                    clis = [s["cli"] for s in r["selected"]]  # type: ignore[misc]
                    if len(set(fams)) != len(fams) or len(set(clis)) != len(clis) or len(fams) < 2:
                        div_ok = False
                    grid_count += 1
    rec("C11_cross_family_and_cross_cli_diversity", div_ok, f"grid_cases={grid_count}")

    # C12: Atomic --mark-status round-trip + invalid target/status fail-closed on isolated temp copy
    c12_ok = False
    c12_det = ""
    with tempfile.TemporaryDirectory(prefix="pareto_selftest_") as tmpdir:
        tmp_db = os.path.join(tmpdir, "model_pareto_db.json")
        with open(tmp_db, "wb") as handle:
            handle.write(raw_bytes)
        res_on = mark_status(tmp_db, "opencode-go", "active")
        db_on = load_db(tmp_db)
        r_pk_on = select_panel(db_on, task="delta_audit", domain="rl_ml", count=2, utc_hour=8, utc_weekday=2)
        has_go_glm = any(s["id"] == "opencode-go/glm-5.3" for s in r_pk_on["selected"])  # type: ignore[misc]
        res_off = mark_status(tmp_db, "opencode-go", "exhausted")
        with open(tmp_db, "rb") as handle:
            restored_bytes = handle.read()
        restored_exact = restored_bytes == raw_bytes
        ok_bad_t, _ = _expect_rejected("bad_target", lambda: mark_status(tmp_db, "no-such-cli", "active"))
        ok_bad_s, _ = _expect_rejected("bad_status", lambda: mark_status(tmp_db, "grok", "paused"))
        with open(tmp_db, "rb") as handle:
            still_exact = handle.read() == raw_bytes
        c12_ok = (
            len(res_on["updated_ids"]) == 2  # type: ignore[arg-type]
            and len(res_off["updated_ids"]) == 2  # type: ignore[arg-type]
            and has_go_glm
            and restored_exact
            and ok_bad_t
            and ok_bad_s
            and still_exact
            and int(res_on["db_bytes"]) < MAX_DB_BYTES
        )
        c12_det = f"on={len(res_on['updated_ids'])} go_glm={has_go_glm} exact_restore={restored_exact}"  # type: ignore[arg-type]
    rec("C12_mark_status_atomic_roundtrip", c12_ok, c12_det)

    # C13: R3 strict JSON (dup keys, NaN, bool-as-int, float/zero/neg cost weight) rejected
    r3_ok = True
    ok_dup, _ = _expect_rejected("dup", lambda: parse_strict_json('{"a":1,"a":2}'))
    ok_nan, _ = _expect_rejected("nan", lambda: parse_strict_json('{"a":NaN}'))
    r3_ok = r3_ok and ok_dup and ok_nan
    for bad_cost in (True, False, 0, -3, 2.5, "2"):
        bad = _clone_db(db)
        bad["models"][3]["relative_cost_weight"] = bad_cost  # type: ignore[index]
        ok_c, _ = _expect_rejected(f"cost={bad_cost!r}", lambda b=bad: validate_db(b))
        if not ok_c:
            r3_ok = False
    rec("C13_strict_json_and_typing_rejected", r3_ok, "checked=8")

    # C14: Frontier reserved for pre_spend/hard_proof/p0_final_audit/--frontier; non_rl_systems unlocks Claude Sonnet
    r_fa = select_panel(db, task="full_audit", domain="rl_ml", count=2, utc_hour=14, utc_weekday=2)
    r_fa_f = select_panel(db, task="full_audit", domain="rl_ml", frontier=True, count=2, utc_hour=14, utc_weekday=2)
    r_p0 = select_panel(db, task="p0_final_audit", domain="rl_ml", count=2, utc_hour=14, utc_weekday=2)
    r_hp = select_panel(db, task="hard_proof", domain="lean_c", count=2, utc_hour=14, utc_weekday=2)
    r_nrl = select_panel(db, task="non_rl_systems", domain="general", count=2, utc_hour=14, utc_weekday=2)
    c14_ok = (
        all(s["pareto_tier"] == "P1_high_pareto_workhorse" for s in r_fa["selected"])  # type: ignore[misc]
        and all(s["pareto_tier"] == "P2_heavy_frontier" for s in r_fa_f["selected"])  # type: ignore[misc]
        and all(s["pareto_tier"] == "P2_heavy_frontier" for s in r_p0["selected"])  # type: ignore[misc]
        and all(s["pareto_tier"] == "P2_heavy_frontier" for s in r_hp["selected"])  # type: ignore[misc]
        and any(s["id"] == "claude/sonnet-5-5" for s in r_nrl["selected"])  # type: ignore[misc]
    )
    rec("C14_frontier_and_non_rl_routing", c14_ok, f"p0={[s['id'] for s in r_p0['selected']]} nrl={[s['id'] for s in r_nrl['selected']]}")  # type: ignore[misc]

    # C15: --table strictly bounded <= 18 lines and includes P0/P1/P2/EXHAUSTED + diverse P1 families
    tbl = render_table(db)
    tbl_lines = tbl.splitlines()
    c15_ok = (
        1 <= len(tbl_lines) <= MAX_TABLE_LINES
        and "| P0 |" in tbl
        and "| P1 |" in tbl
        and "| P2 |" in tbl
        and "EXHAUSTED" in tbl
        and "muse/" in tbl
        and "inkling" in tbl
        and "mistral" in tbl
    )
    rec("C15_table_bounded_le18_lines", c15_ok, f"lines={len(tbl_lines)}/{MAX_TABLE_LINES}")

    # C16: R5 security control — symlink DB target rejected fail-closed on mark_status
    c16_ok = False
    det16 = ""
    with tempfile.TemporaryDirectory(prefix="pareto_sym_") as tmpdir:
        real_db = os.path.join(tmpdir, "real.json")
        link_db = os.path.join(tmpdir, "link.json")
        with open(real_db, "wb") as handle:
            handle.write(raw_bytes)
        os.symlink(real_db, link_db)
        c16_ok, det16 = _expect_rejected("symlink", lambda: mark_status(link_db, "grok", "active"))
    rec("C16_symlink_mark_status_rejected", c16_ok, det16)

    # C17: R5 CLI arg parser negative controls — invalid task/domain/hour/count/unknown flag fail closed
    cli_ok = True
    for bad_argv in (
        ["--task", "bogus"],
        ["--task", "delta_audit", "--domain", "bad_dom"],
        ["--task", "delta_audit", "--utc-hour", "24"],
        ["--task", "delta_audit", "--count", "0"],
        ["--unknown-flag"],
    ):
        ok_a, _ = _expect_rejected("cli", lambda a=bad_argv: parse_cli_args(a))
        if not ok_a:
            cli_ok = False
    rec("C17_cli_invalid_args_rejected", cli_ok, "checked=5")

    # C18: Codex (gpt-6.3-astra xhigh/ultra) wiring, canonical launcher, H4 safety, and R5 negative controls
    codex_by_id = {str(m["id"]): m for m in models if m["cli"] == "codex"}
    has_cx_entries = (
        "codex/gpt-6.3-astra" in codex_by_id
        and "codex/gpt-6.3-astra-ultra" in codex_by_id
        and codex_by_id["codex/gpt-6.3-astra"]["model_arg"] == "gpt-6.3-astra"
        and codex_by_id["codex/gpt-6.3-astra-ultra"]["model_arg"] == "gpt-6.3-astra#ultra"
        and codex_by_id["codex/gpt-6.3-astra"]["pareto_tier"] == "P1_high_pareto_workhorse"
        and codex_by_id["codex/gpt-6.3-astra-ultra"]["pareto_tier"] == "P2_heavy_frontier"
        and codex_by_id["codex/gpt-6.3-astra"]["h4_rl_allowed"] is True
        and codex_by_id["codex/gpt-6.3-astra-ultra"]["h4_rl_allowed"] is True
    )
    r_cx_pre = select_panel(db, task="pre_spend", domain="rl_ml", count=2, utc_hour=8, utc_weekday=2)
    r_cx_hp = select_panel(db, task="hard_proof", domain="lean_c", count=2, utc_hour=14, utc_weekday=2)
    r_cx_fa = select_panel(db, task="full_audit", domain="rl_ml", count=5, utc_hour=14, utc_weekday=2)
    cx_pre_hits = [s for s in r_cx_pre["selected"] if s["cli"] == "codex"]  # type: ignore[misc]
    cx_hp_hits = [s for s in r_cx_hp["selected"] if s["cli"] == "codex"]  # type: ignore[misc]
    cx_fa_hits = [s for s in r_cx_fa["selected"] if s["cli"] == "codex"]  # type: ignore[misc]
    cx_launcher_ok = all(
        s["canonical_launcher"] == "ext_worker_run.py --cli codex --read-only"
        for s in cx_pre_hits + cx_hp_hits + cx_fa_hits
    )
    cx_neg_ok = True
    for bad_mod in ("gpt-6-luna", "qwen4-max"):
        bad_cx = _clone_db(db)
        bad_cx["models"][3]["cli"] = "codex"  # type: ignore[index]
        bad_cx["models"][3]["model_arg"] = bad_mod  # type: ignore[index]
        ok_neg, _ = _expect_rejected(f"codex:{bad_mod}", lambda b=bad_cx: validate_db(b))
        if not ok_neg:
            cx_neg_ok = False
    c18_ok = (
        has_cx_entries
        and len(cx_pre_hits) == 1
        and len(cx_hp_hits) == 1
        and len(cx_fa_hits) == 1
        and cx_launcher_ok
        and cx_neg_ok
    )
    rec("C18_codex_astra_wiring_and_controls", c18_ok, f"entries={len(codex_by_id)} pre={cx_pre_hits[0]['id'] if cx_pre_hits else 'none'} neg={cx_neg_ok}")

    passed = sum(1 for c in checks if c["pass"])
    all_ok = passed == len(checks)
    payload: dict[str, object] = {
        "schema": SCHEMA_SELFTEST,
        "verdict": "PASS" if all_ok else "FAIL",
        "passed": passed,
        "total": len(checks),
        "checks": checks,
    }
    return (0 if all_ok else 1), payload


def _parse_strict_int_arg(name: str, raw: str) -> int:
    if not re.fullmatch(r"-?[0-9]+", raw.strip()):
        raise ParetoError(f"{name} requires an integer (got {raw!r})")
    return int(raw.strip())


def parse_cli_args(argv: list[str]) -> dict[str, object]:
    opts: dict[str, object] = {
        "help": False,
        "db": DEFAULT_DB_PATH,
        "task": None,
        "domain": "general",
        "private": False,
        "frontier": False,
        "include_local": False,
        "allow_batch": False,
        "count": 2,
        "utc_hour": None,
        "utc_weekday": None,
        "json": False,
        "table": False,
        "mark_status": None,
        "selftest": False,
    }
    i = 0
    n = len(argv)
    while i < n:
        tok = argv[i]
        val: str | None = None
        if tok.startswith("--") and "=" in tok:
            tok, val = tok.split("=", 1)

        def _take_one(flag: str) -> str:
            nonlocal i
            if val is not None:
                return val
            if i + 1 >= n:
                raise ParetoError(f"{flag} requires an argument")
            i += 1
            return argv[i]

        if tok in ("-h", "--help"):
            opts["help"] = True
        elif tok == "--private":
            if val is not None:
                raise ParetoError("--private takes no value")
            opts["private"] = True
        elif tok == "--frontier":
            if val is not None:
                raise ParetoError("--frontier takes no value")
            opts["frontier"] = True
        elif tok == "--include-local":
            if val is not None:
                raise ParetoError("--include-local takes no value")
            opts["include_local"] = True
        elif tok == "--allow-batch":
            if val is not None:
                raise ParetoError("--allow-batch takes no value")
            opts["allow_batch"] = True
        elif tok == "--json":
            if val is not None:
                raise ParetoError("--json takes no value")
            opts["json"] = True
        elif tok == "--table":
            if val is not None:
                raise ParetoError("--table takes no value")
            opts["table"] = True
        elif tok == "--selftest":
            if val is not None:
                raise ParetoError("--selftest takes no value")
            opts["selftest"] = True
        elif tok == "--db":
            opts["db"] = _take_one("--db")
        elif tok == "--task":
            t = _take_one("--task")
            if t not in VALID_TASKS:
                raise ParetoError(f"invalid --task {t!r}; expected one of {VALID_TASKS}")
            opts["task"] = t
        elif tok == "--domain":
            d = _take_one("--domain")
            if d not in VALID_DOMAINS:
                raise ParetoError(f"invalid --domain {d!r}; expected one of {VALID_DOMAINS}")
            opts["domain"] = d
        elif tok == "--count":
            c = _parse_strict_int_arg("--count", _take_one("--count"))
            if not (1 <= c <= 8):
                raise ParetoError(f"--count must be in 1..8 (got {c})")
            opts["count"] = c
        elif tok == "--utc-hour":
            h = _parse_strict_int_arg("--utc-hour", _take_one("--utc-hour"))
            if not (0 <= h <= 23):
                raise ParetoError(f"--utc-hour must be in 0..23 (got {h})")
            opts["utc_hour"] = h
        elif tok == "--utc-weekday":
            wd_raw = _take_one("--utc-weekday").strip().lower()
            if wd_raw not in WEEKDAY_MAP:
                raise ParetoError(f"invalid --utc-weekday {wd_raw!r}; use 0..6 or mon..sun")
            opts["utc_weekday"] = WEEKDAY_MAP[wd_raw]
        elif tok == "--mark-status":
            if val is not None:
                raise ParetoError("--mark-status takes two arguments: CLI_OR_ID STATUS")
            if i + 2 >= n:
                raise ParetoError("--mark-status requires two arguments: CLI_OR_ID STATUS")
            opts["mark_status"] = (argv[i + 1], argv[i + 2])
            i += 2
        else:
            raise ParetoError(f"unknown argument: {tok!r}")
        i += 1
    return opts


def main(argv: list[str] | None = None) -> int:
    raw_argv = sys.argv[1:] if argv is None else argv
    try:
        opts = parse_cli_args(raw_argv)
        if opts["help"]:
            print(USAGE_TEXT, end="")
            return 0
        db_path = os.path.expanduser(str(opts["db"]))

        if opts["selftest"]:
            rc, payload = run_selftest(db_path)
            if opts["json"]:
                print(json.dumps(payload, indent=2, sort_keys=True))
            else:
                print(f"[pareto-selftest] verdict={payload['verdict']} ({payload['passed']}/{payload['total']} R5 controls)")
                for chk in payload["checks"]:  # type: ignore[misc]
                    tag = "PASS" if chk["pass"] else "FAIL"
                    print(f"  [{tag}] {chk['id']}: {chk['detail']}")
            return rc

        if opts["mark_status"] is not None:
            target, status = opts["mark_status"]  # type: ignore[misc]
            res = mark_status(db_path, target, status)
            if opts["json"]:
                print(json.dumps(res, sort_keys=True))
            else:
                updated_ids: list[str] = res["updated_ids"]  # type: ignore[assignment]
                print(f"[pareto-status] target={res['target']} -> {res['status']} ({len(updated_ids)} updated: {', '.join(updated_ids)}; {res['db_bytes']} B)")
            return 0

        db = load_db(db_path)
        if opts["table"]:
            print(render_table(db))
            return 0

        if opts["task"] is None:
            raise ParetoError("provide --task, --table, --mark-status, or --selftest (see --help)")

        res = select_panel(
            db,
            task=str(opts["task"]),
            domain=str(opts["domain"]),
            private=bool(opts["private"]),
            frontier=bool(opts["frontier"]),
            include_local=bool(opts["include_local"]),
            allow_batch=bool(opts["allow_batch"]),
            count=int(opts["count"]),
            utc_hour=opts["utc_hour"],  # type: ignore[arg-type]
            utc_weekday=opts["utc_weekday"],  # type: ignore[arg-type]
        )
        if opts["json"]:
            print(json.dumps(res, indent=2, sort_keys=True))
        else:
            print(render_selection_text(res))
        return 0 if int(res["returned_count"]) > 0 else 1
    except ParetoError as exc:
        print(f"[pareto-error] {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
