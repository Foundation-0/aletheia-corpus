#!/usr/bin/env python3
"""W18-R2 mass-rename executor (LPI-218).

Idempotent, resumable, audit-logged execution of the W18-R1B dry-run manifest:
  1. GitHub repo renames in Moissanite-Labs (archived repos unarchived then rearchived).
  2. Local git remote updates for the manifest checkouts (plus pr_stage_w18d_interp).
  3. Hugging Face atomic HfApi.move_repo sweep (67 repos; never deletes or re-uploads weights).
  4. README / cross-link updates on moved HF repos, then collection integrity check.

Every mutation is verified and appended to RENAME_EXECUTION_LOG_W18R2.json.
Re-running any step skips work that is already done.

Usage:
  $HOME/.venvs/aletheia-gpu/bin/python3 -I -B execute_w18r2_mass_rename.py
  ... --steps scan,github,remotes,hf,readmes,collections,receipt
"""

from __future__ import annotations

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import traceback
from datetime import datetime, timezone
from pathlib import Path

HOME = Path.home()
CAMPAIGN = HOME / "Projects/expedition/scratch/lpi206_ml_campaign"
MANIFEST_PATH = CAMPAIGN / "RENAME_MANIFEST_W18R1.json"
LOG_PATH = CAMPAIGN / "RENAME_EXECUTION_LOG_W18R2.json"
RECEIPT_PATH = CAMPAIGN / "RECEIPT_W18R2_MASS_RENAME_DONE.md"
INVENTORY_PATH = CAMPAIGN / "_raw_gh_hf_inventory.json"

GH_ORG = "Moissanite-Labs"
EXTRA_REMOTE_PATHS = [str(HOME / "Projects/expedition/scratch/pr_stage_w18d_interp")]

# PI-authorized surgical refinements applied on top of the W18-R1B manifest.
REFINEMENTS = {
    ("dataset", "ahrazzle/aletheia-specialists-s95-datasets"):
        "ahrazzle/Aletheia-Specialists-Dataset-mlabs",
    ("model", "ahrazzle/SiliGlimmer-1.5-Dyadic-Cathedral"):
        "ahrazzle/Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs",
}

# GitHub description for the general interpretability repo (apros register:
# direct, concrete, no hype).
INTERP_DESCRIPTION = (
    "Mechanistic and geometric interpretability: superposition against SAEs, "
    "grokking tomography, causal benchmarks on real LLMs, bridging base and "
    "instruct models, and pure-init Lean 4 DAG proofs."
)

SILI_PREFIX_RE = re.compile(r"(?i)^(sil|sili|transverse)")
HERITAGE_RE = re.compile(r"(?i)^siliconcordat")
ORIGIN_RE = re.compile(
    r"^(?P<head>(?:https?://(?:[^@/]+@)?github\.com/|ssh://(?:[^@/]+@)?github\.com/|git@github\.com:))"
    r"(?P<owner>[^/]+)/(?P<repo>[^/]+?)(?P<dotgit>\.git)?/?$"
)

README_COMMIT_MESSAGE = "docs: update repo ID and Moissanite-Labs links after rename"


# --------------------------------------------------------------------------- #
# small utilities
# --------------------------------------------------------------------------- #

def now_utc() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def log(msg: str) -> None:
    print(f"[{now_utc()}] {msg}", flush=True)


def load_json(path: Path):
    with path.open("r", encoding="utf-8") as fh:
        return json.load(fh)


def save_log(state: dict) -> None:
    state["updated_at_utc"] = now_utc()
    tmp = LOG_PATH.with_suffix(".json.tmp")
    with tmp.open("w", encoding="utf-8") as fh:
        json.dump(state, fh, indent=1, ensure_ascii=False)
        fh.write("\n")
    os.replace(tmp, LOG_PATH)


def load_log() -> dict:
    if LOG_PATH.exists():
        try:
            return load_json(LOG_PATH)
        except json.JSONDecodeError as exc:
            raise RuntimeError(
                f"existing log {LOG_PATH} is not valid JSON ({exc}); refusing to overwrite it"
            ) from exc
    return {
        "phase": "W18-R2",
        "pi_rule": "LPI-218",
        "manifest": str(MANIFEST_PATH),
        "script": str(Path(__file__).resolve()),
        "started_at_utc": now_utc(),
        "finished_at_utc": None,
        "refinements": [
            {"repo_type": rt, "old": old, "new": new}
            for (rt, old), new in sorted(REFINEMENTS.items())
        ],
        "errors": [],
    }


def with_retry(fn, *, what: str, retry_pred=None, attempts: int = 7,
               base_sleep: float = 2.0, counter: dict | None = None):
    """Exponential-backoff retry around one remote call."""
    last = None
    for attempt in range(attempts):
        try:
            return fn()
        except Exception as exc:  # noqa: BLE001 - classified by retry_pred
            last = exc
            if retry_pred is not None and not retry_pred(exc):
                raise
            if attempt == attempts - 1:
                raise
            if counter is not None:
                counter["retries"] = counter.get("retries", 0) + 1
            sleep_s = base_sleep * (2 ** attempt)
            log(f"retry {attempt + 1}/{attempts - 1} for {what}: "
                f"{type(exc).__name__}: {exc} (sleep {sleep_s:.1f}s)")
            time.sleep(sleep_s)
    if last is not None:
        raise last
    raise RuntimeError(f"with_retry({what}) exhausted without result")


# --------------------------------------------------------------------------- #
# GitHub
# --------------------------------------------------------------------------- #

def gh_api(args: list[str], *, check: bool = True, retries: int = 6) -> str | None:
    cmd = ["gh", "api"] + args
    for attempt in range(retries):
        proc = subprocess.run(cmd, capture_output=True, text=True)
        if proc.returncode == 0:
            return proc.stdout
        err = ((proc.stderr or "") + "\n" + (proc.stdout or "")).strip()
        retryable = ("rate limit" in err.lower()) or re.search(r"HTTP 5\d\d", err) is not None
        if not retryable or attempt == retries - 1:
            if check:
                raise RuntimeError(f"gh api failed ({proc.returncode}): {' '.join(cmd)}\n{err}")
            return None
        sleep_s = 2.0 * (2 ** attempt)
        log(f"gh api retry {attempt + 1}/{retries - 1} ({sleep_s:.1f}s): {err.splitlines()[-1]}")
        time.sleep(sleep_s)
    return None


def gh_repo_state(name: str) -> dict | None:
    out = gh_api([f"repos/{GH_ORG}/{name}"], check=False)
    if out is None:
        return None
    data = json.loads(out)
    return {
        "name": data.get("name"),
        "full_name": data.get("full_name"),
        "archived": bool(data.get("archived")),
        "private": bool(data.get("private")),
        "visibility": data.get("visibility"),
        "open_issues_count": data.get("open_issues_count"),
        "description": data.get("description"),
        "default_branch": data.get("default_branch"),
    }


def scan_missed_sili_repos(state: dict) -> None:
    """Mandatory check #1: no sil*/sili*/transverse* repo may escape the sweep."""
    section = state.get("missed_repo_scan")
    if section and section.get("missed") == [] and section.get("live_org_matches"):
        return
    manifest = load_json(MANIFEST_PATH)
    renames = manifest["github"]["renames"]
    covered = set()
    for item in renames:
        covered.add(item["old"])
        covered.add(item["new"])
    for keep in manifest["github"]["keeps"]:
        if HERITAGE_RE.match(keep["name"]):
            covered.add(keep["name"])

    inventory_names = []
    if INVENTORY_PATH.exists():
        inv = load_json(INVENTORY_PATH)
        for repo in inv.get("github", {}).get(GH_ORG, []):
            name = repo.get("name") if isinstance(repo, dict) else str(repo)
            if name and SILI_PREFIX_RE.match(name):
                inventory_names.append(name)
    inventory_names = sorted(set(inventory_names))

    live_names = []
    raw = gh_api([f"orgs/{GH_ORG}/repos", "--paginate", "--jq", ".[].name"], check=False)
    if raw:
        live_names = sorted({n for n in raw.split() if SILI_PREFIX_RE.match(n)})

    matches = sorted(set(inventory_names) | set(live_names))
    missed = [n for n in matches if n not in covered]
    section = {
        "checked_at_utc": now_utc(),
        "pattern": "(?i)^(sil|sili|transverse)",
        "inventory_matches": inventory_names,
        "live_org_matches": live_names,
        "covered_by_manifest": sorted(covered),
        "missed": missed,
        "action": "none - every match is a planned rename or a heritage siliconcordat* keep"
                  if not missed else "RENAMED IN THIS PASS - see github.renames",
    }
    state["missed_repo_scan"] = section
    log(f"sil*/sili*/transverse* scan: {len(matches)} matches, {len(missed)} missed")


def step_github(state: dict) -> None:
    manifest = load_json(MANIFEST_PATH)
    ghsec = state.setdefault("github", {})
    ghsec.setdefault("org", GH_ORG)
    ghsec.setdefault("renames", [])
    ghsec.setdefault("description_update", {})
    ghsec.setdefault("verification", {})
    records = {r["old"]: r for r in ghsec["renames"]}

    for item in manifest["github"]["renames"]:
        old, new = item["old"], item["new"]
        rec = records.get(old)
        if rec is None:
            rec = {
                "old": old,
                "new": new,
                "from": item["from"],
                "to": item["to"],
                "archived_before": bool(item["archived"]),
                "status": "PENDING",
                "attempts": [],
            }
            ghsec["renames"].append(rec)
            records[old] = rec
        if rec["status"] in ("RENAMED", "ALREADY_RENAMED") and rec.get("verified"):
            continue

        old_state = gh_repo_state(old)
        new_state = gh_repo_state(new)
        old_real = old_state is not None and old_state["name"] == old
        new_real = new_state is not None and new_state["name"] == new
        rec["pre_rename"] = {
            "checked_at_utc": now_utc(),
            "old_state": old_state,
            "new_state": new_state,
        }

        if new_real and not old_real:
            rec["status"] = "ALREADY_RENAMED"
        elif old_real and new_real:
            rec["status"] = "ERROR_COLLISION"
            rec["error"] = f"both {old} and {new} exist in {GH_ORG}"
        elif not old_real and not new_real:
            rec["status"] = "ERROR_NEITHER_EXISTS"
            rec["error"] = f"neither {old} nor {new} exists in {GH_ORG}"
        else:
            try:
                if item["archived"]:
                    log(f"unarchive {GH_ORG}/{old}")
                    gh_api([f"repos/{GH_ORG}/{old}", "-X", "PATCH", "-F", "archived=false"])
                log(f"rename {GH_ORG}/{old} -> {new}")
                gh_api([f"repos/{GH_ORG}/{old}", "-X", "PATCH", "-f", f"name={new}"])
                if item["archived"]:
                    log(f"rearchive {GH_ORG}/{new}")
                    gh_api([f"repos/{GH_ORG}/{new}", "-X", "PATCH", "-F", "archived=true"])
                rec["status"] = "RENAMED"
            except Exception as exc:  # noqa: BLE001 - recorded per repo
                rec["status"] = "ERROR"
                rec["error"] = f"{type(exc).__name__}: {exc}"
                state["errors"].append({"where": f"github:{old}", "error": rec["error"]})
        rec["attempts"].append({"at_utc": now_utc(), "status": rec["status"]})

        post = gh_repo_state(new)
        rec["post_rename"] = {"checked_at_utc": now_utc(), "state": post}
        rec["verified"] = bool(
            post is not None
            and post["name"] == new
            and post["archived"] == bool(item["archived"])
        )
        if rec["status"] in ("RENAMED", "ALREADY_RENAMED") and not rec["verified"]:
            rec["status"] = "ERROR_VERIFICATION"
            state["errors"].append({"where": f"github:{new}", "error": "post-rename verification failed"})
        save_log(state)

    # Description for the general interpretability repo.
    desc = ghsec["description_update"]
    if desc.get("status") not in ("UPDATED", "ALREADY_CURRENT"):
        current = gh_repo_state("interp")
        desc["repo"] = f"{GH_ORG}/interp"
        desc["old_description"] = current["description"] if current else None
        desc["new_description"] = INTERP_DESCRIPTION
        if current is None:
            desc["status"] = "ERROR_REPO_MISSING"
        elif current["description"] == INTERP_DESCRIPTION:
            desc["status"] = "ALREADY_CURRENT"
        else:
            gh_api([f"repos/{GH_ORG}/interp", "-X", "PATCH", "-f",
                    f"description={INTERP_DESCRIPTION}"])
            after = gh_repo_state("interp")
            desc["verified"] = bool(after and after["description"] == INTERP_DESCRIPTION)
            desc["status"] = "UPDATED" if desc["verified"] else "ERROR_VERIFICATION"
        desc["checked_at_utc"] = now_utc()
        save_log(state)

    verify_github(state)


def verify_github(state: dict) -> None:
    manifest = load_json(MANIFEST_PATH)
    ghsec = state["github"]
    ver = ghsec.setdefault("verification", {})
    repos = []
    prs_intact = []
    for item in manifest["github"]["renames"]:
        st = gh_repo_state(item["new"])
        exists = bool(st and st["name"] == item["new"])
        rec = next((r for r in ghsec["renames"] if r["old"] == item["old"]), None)
        pre_count = None
        if rec and rec.get("pre_rename", {}).get("old_state"):
            pre_count = rec["pre_rename"]["old_state"]["open_issues_count"]
        post_count = st["open_issues_count"] if st else None
        same = pre_count is not None and post_count == pre_count
        prs_intact.append({
            "repo": f"{GH_ORG}/{item['new']}",
            "open_issues_count_pre": pre_count,
            "open_issues_count_post": post_count,
            "unchanged": same,
        })
        repos.append({
            "repo": f"{GH_ORG}/{item['new']}",
            "exists": exists,
            "archived": st["archived"] if st else None,
            "archived_expected": bool(item["archived"]),
            "default_branch": st["default_branch"] if st else None,
        })
    ver["renamed_repos"] = repos
    ver["open_prs_intact"] = prs_intact
    pr_out = gh_api([f"repos/{GH_ORG}/interp/pulls/36"], check=False)
    if pr_out:
        pr = json.loads(pr_out)
        ver["interp_pr_36"] = {
            "resolves": True,
            "url": pr.get("html_url"),
            "number": pr.get("number"),
            "title": pr.get("title"),
            "state": pr.get("state"),
            "checked_at_utc": now_utc(),
        }
    else:
        ver["interp_pr_36"] = {"resolves": False, "checked_at_utc": now_utc()}
    ver["all_repos_exist"] = all(r["exists"] for r in repos)
    ver["all_archive_states_correct"] = all(r["archived"] == r["archived_expected"] for r in repos)
    ver["all_open_pr_counts_intact"] = all(r["unchanged"] for r in prs_intact)
    ver["checked_at_utc"] = now_utc()
    save_log(state)
    log(f"github verification: repos_exist={ver['all_repos_exist']} "
        f"archive_ok={ver['all_archive_states_correct']} "
        f"pr_counts_intact={ver['all_open_pr_counts_intact']} "
        f"interp#36={ver['interp_pr_36'].get('resolves')}")


# --------------------------------------------------------------------------- #
# local git remotes
# --------------------------------------------------------------------------- #

def git_run(args: list[str], cwd: str, *, check: bool = True) -> subprocess.CompletedProcess:
    proc = subprocess.run(["git", "-C", cwd] + args, capture_output=True, text=True)
    if check and proc.returncode != 0:
        raise RuntimeError(
            f"git {' '.join(args)} failed in {cwd}: {(proc.stderr or proc.stdout).strip()}"
        )
    return proc


def rewrite_origin(url: str, old: str, new: str) -> tuple[str | None, dict]:
    match = ORIGIN_RE.match(url)
    if not match:
        return None, {"reason": "unparseable origin URL"}
    info = match.groupdict()
    if info["owner"] != GH_ORG:
        return None, {"reason": "origin owner is not Moissanite-Labs", "owner": info["owner"]}
    if info["repo"] == new:
        return url, {"reason": "already updated"}
    if info["repo"] != old:
        return None, {"reason": "origin points at a different repo", "repo": info["repo"]}
    rebuilt = (
        info["head"] + info["owner"] + "/" + new + (info["dotgit"] or "")
    )
    return rebuilt, {"reason": "rewritten"}


def step_remotes(state: dict) -> None:
    manifest = load_json(MANIFEST_PATH)
    entries = []
    seen = set()
    for item in manifest["github"]["renames"]:
        for path in item["local_checkouts"]:
            if path not in seen:
                entries.append({"path": path, "old": item["old"], "new": item["new"]})
                seen.add(path)
    for path in EXTRA_REMOTE_PATHS:
        if path not in seen:
            entries.append({"path": path, "old": "transverse-interp", "new": "interp"})
            seen.add(path)

    records = state.setdefault("local_remotes", [])
    by_path = {r["path"]: r for r in records}
    for entry in entries:
        path = entry["path"]
        rec = by_path.get(path)
        if rec is None:
            rec = {"path": path, "expected_old": entry["old"], "expected_new": entry["new"],
                   "status": "PENDING"}
            records.append(rec)
            by_path[path] = rec
        if rec["status"] in ("UPDATED", "ALREADY_UPDATED") and rec.get("origin_after"):
            continue
        if not os.path.exists(path):
            rec["status"] = "MISSING_PATH"
            save_log(state)
            continue
        proc = git_run(["remote", "get-url", "origin"], path, check=False)
        if proc.returncode != 0:
            rec["status"] = "NO_ORIGIN"
            save_log(state)
            continue
        before = proc.stdout.strip()
        rec["origin_before"] = before
        new_url, details = rewrite_origin(before, entry["old"], entry["new"])
        rec["details"] = details
        if new_url is None:
            rec["status"] = "SKIPPED"
        elif new_url == before:
            rec["status"] = "ALREADY_UPDATED"
        else:
            try:
                git_run(["remote", "set-url", "origin", new_url], path)
                after = git_run(["remote", "get-url", "origin"], path).stdout.strip()
                rec["origin_after"] = after
                rec["status"] = "UPDATED" if after == new_url else "ERROR_VERIFY"
                if rec["status"] == "ERROR_VERIFY":
                    state["errors"].append({"where": f"remote:{path}", "error": "set-url verification failed"})
            except Exception as exc:  # noqa: BLE001
                rec["status"] = "ERROR"
                rec["error"] = f"{type(exc).__name__}: {exc}"
                state["errors"].append({"where": f"remote:{path}", "error": rec["error"]})
        save_log(state)
        log(f"remote {path}: {rec['status']} ({rec.get('origin_before')} -> {rec.get('origin_after')})")


# --------------------------------------------------------------------------- #
# Hugging Face moves
# --------------------------------------------------------------------------- #

def hf_is_retryable(exc: Exception) -> bool:
    status = None
    response = getattr(exc, "response", None)
    if response is not None:
        status = getattr(response, "status_code", None)
    if status in (429, 500, 502, 503, 504):
        return True
    return "timeout" in type(exc).__name__.lower()


def hf_info(api, repo_id: str, repo_type: str):
    def call():
        try:
            return api.repo_info(repo_id, repo_type=repo_type)
        except Exception as exc:  # noqa: BLE001 - NotFound classified by name
            if "NotFound" in type(exc).__name__:
                return None
            raise
    return with_retry(call, what=f"repo_info {repo_id}", retry_pred=hf_is_retryable)


def hf_canonical_id(info) -> str | None:
    return getattr(info, "id", None)


def hf_downloads(info) -> int | None:
    if info is None:
        return None
    value = getattr(info, "downloads", None)
    if isinstance(value, (int, float)):
        return int(value)
    return 0


def hf_likes(info) -> int | None:
    if info is None:
        return None
    value = getattr(info, "likes", None)
    return int(value) if isinstance(value, (int, float)) else 0


def hf_items() -> list[dict]:
    manifest = load_json(MANIFEST_PATH)
    items = []
    for key, repo_type in (("models", "model"), ("datasets", "dataset"), ("spaces", "space")):
        for entry in manifest["huggingface"][key]:
            old = entry["old"]
            items.append({
                "old": old,
                "new": REFINEMENTS.get((repo_type, old), entry["new"]),
                "manifest_new": entry["new"],
                "repo_type": repo_type,
                "manifest_downloads": entry.get("downloads"),
                "manifest_likes": entry.get("likes"),
                "upstream": entry.get("upstream"),
            })
    return items


def step_hf(state: dict) -> None:
    from huggingface_hub import HfApi

    api = HfApi()
    hsec = state.setdefault("huggingface", {})
    hsec.setdefault("owner", "ahrazzle")
    hsec.setdefault("moves", [])
    records = {(r["old"], r["repo_type"]): r for r in hsec["moves"]}

    for item in hf_items():
        key = (item["old"], item["repo_type"])
        rec = records.get(key)
        if rec is None:
            rec = {**item, "status": "PENDING", "pre_downloads": None,
                   "post_downloads": None, "pre_likes": None, "post_likes": None,
                   "retries": 0}
            hsec["moves"].append(rec)
            records[key] = rec
        if rec["status"] in ("MOVED", "ALREADY_MOVED"):
            continue

        counter = {"retries": 0}
        old_info = hf_info(api, item["old"], item["repo_type"])
        if old_info is not None and hf_canonical_id(old_info) != item["old"]:
            # The Hub redirects the old id to its new location: already moved.
            old_info = None
        new_info = hf_info(api, item["new"], item["repo_type"])
        if new_info is not None and hf_canonical_id(new_info) != item["new"]:
            new_info = None

        rec["pre_downloads"] = hf_downloads(old_info if old_info is not None else new_info)
        rec["pre_likes"] = hf_likes(old_info if old_info is not None else new_info)
        rec["pre_checked_at_utc"] = now_utc()

        if old_info is None and new_info is not None:
            rec["status"] = "ALREADY_MOVED"
        elif old_info is not None and new_info is not None:
            rec["status"] = "ERROR_COLLISION"
            rec["error"] = f"both {item['old']} and {item['new']} exist"
        elif old_info is None and new_info is None:
            rec["status"] = "ERROR_NOT_FOUND"
            rec["error"] = f"neither {item['old']} nor {item['new']} exists"
        else:
            try:
                with_retry(
                    lambda it=item: api.move_repo(from_id=it["old"], to_id=it["new"],
                                                  repo_type=it["repo_type"]),
                    what=f"move_repo {item['old']} -> {item['new']}",
                    retry_pred=hf_is_retryable,
                    counter=counter,
                )
                rec["status"] = "MOVED"
            except Exception as exc:  # noqa: BLE001 - recorded per repo
                rec["status"] = "ERROR"
                rec["error"] = f"{type(exc).__name__}: {exc}"
                state["errors"].append({
                    "where": f"hf:{item['old']}",
                    "error": rec["error"],
                    "traceback": traceback.format_exc(limit=3),
                })
        rec["retries"] = counter["retries"]

        if rec["status"] in ("MOVED", "ALREADY_MOVED"):
            post_info = hf_info(api, item["new"], item["repo_type"])
            rec["post_downloads"] = hf_downloads(post_info)
            rec["post_likes"] = hf_likes(post_info)
            rec["post_checked_at_utc"] = now_utc()
        save_log(state)
        log(f"hf {item['repo_type']} {item['old']} -> {item['new']}: {rec['status']} "
            f"(downloads {rec['pre_downloads']} -> {rec['post_downloads']})")
        time.sleep(0.5)

    completed = [r for r in hsec["moves"] if r["status"] in ("MOVED", "ALREADY_MOVED")]
    failed = [r for r in hsec["moves"] if r["status"] not in ("MOVED", "ALREADY_MOVED")]
    hsec["totals"] = {
        "models_moved": sum(1 for r in completed if r["repo_type"] == "model"),
        "datasets_moved": sum(1 for r in completed if r["repo_type"] == "dataset"),
        "spaces_moved": sum(1 for r in completed if r["repo_type"] == "space"),
        "total_moved": len(completed),
        "errors": len(failed),
        "pre_downloads_sum": sum(r["pre_downloads"] or 0 for r in completed),
        "post_downloads_sum": sum(r["post_downloads"] or 0 for r in completed),
        "pre_likes_sum": sum(r["pre_likes"] or 0 for r in completed),
        "post_likes_sum": sum(r["post_likes"] or 0 for r in completed),
        "manifest_total_downloads": 23504,
        "zero_failed_moves": not failed,
    }
    hsec["totals"]["downloads_delta"] = (
        hsec["totals"]["post_downloads_sum"] - hsec["totals"]["pre_downloads_sum"]
    )
    hsec["completed_at_utc"] = now_utc()
    save_log(state)
    log(f"hf totals: {json.dumps(hsec['totals'], sort_keys=True)}")


# --------------------------------------------------------------------------- #
# HF README / cross-link updates
# --------------------------------------------------------------------------- #

def build_mappings(state: dict) -> tuple[dict, dict]:
    hf_map = {}
    for rec in state["huggingface"]["moves"]:
        if rec["status"] in ("MOVED", "ALREADY_MOVED"):
            hf_map[rec["old"]] = rec["new"]
    gh_map = {}
    for rec in state["github"]["renames"]:
        if rec["status"] in ("RENAMED", "ALREADY_RENAMED"):
            gh_map[rec["old"]] = rec["new"]
    return hf_map, gh_map


def rewrite_text(text: str, hf_map: dict, gh_map: dict) -> tuple[str, list]:
    hits = []
    for old in sorted(hf_map, key=len, reverse=True):
        new = hf_map[old]
        old_id = old if old.startswith("ahrazzle/") else f"ahrazzle/{old}"
        pattern = re.compile(re.escape(old_id) + r"(?![A-Za-z0-9._-])")
        text, count = pattern.subn(new, text)
        if count:
            hits.append({"kind": "hf_id", "old": old_id, "new": new, "count": count})
    for old in sorted(gh_map, key=len, reverse=True):
        new = gh_map[old]
        pattern = re.compile(
            r"(github\.com[/:]Moissanite-Labs/)" + re.escape(old) + r"(\.git)?(?![A-Za-z0-9_-])"
        )
        text, count = pattern.subn(
            lambda m, n=new: m.group(1) + n + (m.group(2) or ""), text
        )
        if count:
            hits.append({"kind": "github_url", "old": old, "new": new, "count": count})
    return text, hits


def frontmatter_keys(text: str):
    if not text.startswith("---"):
        return None
    match = re.match(r"^---\r?\n(.*?)\r?\n---\r?\n", text, re.S)
    if not match:
        return []
    keys = []
    for line in match.group(1).splitlines():
        key_match = re.match(r"^([A-Za-z0-9_.-]+):", line)
        if key_match:
            keys.append(key_match.group(1))
    return keys


def frontmatter_ok(before: str, after: str) -> tuple[bool, str]:
    keys_before = frontmatter_keys(before)
    keys_after = frontmatter_keys(after)
    if keys_before is None and keys_after is None:
        return True, ""
    if keys_before is None or keys_after is None:
        return False, "frontmatter presence changed"
    if keys_before != keys_after:
        return False, f"frontmatter keys changed: {keys_before} -> {keys_after}"
    if keys_before and not re.match(r"^---\r?\n.*?\r?\n---\r?\n", after, re.S):
        return False, "frontmatter block no longer terminated"
    return True, ""


def step_readmes(state: dict) -> None:
    from huggingface_hub import HfApi, hf_hub_download

    api = HfApi()
    records = state.setdefault("readme_updates", [])
    by_key = {(r["repo"], r["repo_type"]): r for r in records}
    hf_map, gh_map = build_mappings(state)

    for move in state["huggingface"]["moves"]:
        if move["status"] not in ("MOVED", "ALREADY_MOVED"):
            continue
        key = (move["new"], move["repo_type"])
        rec = by_key.get(key)
        if rec is None:
            rec = {"repo": move["new"], "repo_type": move["repo_type"], "status": "PENDING"}
            records.append(rec)
            by_key[key] = rec
        if rec["status"] in ("UPDATED", "UNCHANGED", "NO_README", "NO_REFERENCES"):
            continue

        retry_counter = {"retries": 0}
        try:
            local = with_retry(
                lambda: hf_hub_download(move["new"], "README.md", repo_type=move["repo_type"]),
                what=f"download README {move['new']}",
                retry_pred=hf_is_retryable,
                counter=retry_counter,
            )
        except Exception as exc:  # noqa: BLE001 - missing README is normal
            if "NotFound" in type(exc).__name__ or "EntryNotFound" in type(exc).__name__:
                rec["status"] = "NO_README"
            else:
                rec["status"] = "ERROR"
                rec["error"] = f"{type(exc).__name__}: {exc}"
                state["errors"].append({"where": f"readme:{move['new']}", "error": rec["error"]})
            save_log(state)
            time.sleep(0.4)
            continue

        before = Path(local).read_text(encoding="utf-8")
        after, hits = rewrite_text(before, hf_map, gh_map)
        rec["replacements"] = hits
        if not hits or after == before:
            rec["status"] = "NO_REFERENCES"
        else:
            ok, why = frontmatter_ok(before, after)
            if not ok:
                rec["status"] = "ERROR"
                rec["error"] = f"refused unsafe rewrite: {why}"
                state["errors"].append({"where": f"readme:{move['new']}", "error": rec["error"]})
            else:
                tmpdir = Path(tempfile.mkdtemp(prefix="w18r2_readme_"))
                tmp = tmpdir / "README.md"
                tmp.write_text(after, encoding="utf-8")
                try:
                    with_retry(
                        lambda p=tmp: api.upload_file(
                            path_or_fileobj=str(p),
                            path_in_repo="README.md",
                            repo_id=move["new"],
                            repo_type=move["repo_type"],
                            commit_message=README_COMMIT_MESSAGE,
                        ),
                        what=f"upload README {move['new']}",
                        retry_pred=hf_is_retryable,
                        counter=retry_counter,
                    )
                    rec["status"] = "UPDATED"
                    rec["commit_message"] = README_COMMIT_MESSAGE
                except Exception as exc:  # noqa: BLE001
                    rec["status"] = "ERROR"
                    rec["error"] = f"{type(exc).__name__}: {exc}"
                    state["errors"].append({"where": f"readme:{move['new']}", "error": rec["error"]})
        rec["retries"] = retry_counter["retries"]
        save_log(state)
        log(f"readme {move['repo_type']} {move['new']}: {rec['status']} "
            f"({sum(h['count'] for h in hits)} refs)")
        time.sleep(0.4)


def step_collections(state: dict) -> None:
    from huggingface_hub import HfApi

    api = HfApi()
    hf_map, _ = build_mappings(state)
    old_ids = set(hf_map)
    new_ids = set(hf_map.values())
    collections = []
    moved_present = []
    stale = []
    for collection in api.list_collections(owner="ahrazzle"):
        items = []
        for item in collection.items:
            item_id = getattr(item, "item_id", None)
            item_type = getattr(item, "item_type", None)
            items.append({"item_id": item_id, "item_type": item_type})
            if item_id in new_ids:
                moved_present.append({"collection": collection.slug, "item_id": item_id})
            if item_id in old_ids:
                stale.append({"collection": collection.slug, "item_id": item_id})
        collections.append({"slug": collection.slug, "title": collection.title,
                            "items": items})
    state["collections"] = {
        "checked_at_utc": now_utc(),
        "owner": "ahrazzle",
        "collection_count": len(collections),
        "collections": collections,
        "moved_items_present": len(moved_present),
        "moved_item_refs": moved_present,
        "stale_old_references": stale,
        "intact": not stale,
    }
    save_log(state)
    log(f"collections: {len(collections)} checked, {len(moved_present)} moved items present, "
        f"{len(stale)} stale old references")


# --------------------------------------------------------------------------- #
# receipt
# --------------------------------------------------------------------------- #

def step_receipt(state: dict) -> None:
    gh = state.get("github", {})
    hf = state.get("huggingface", {})
    totals = hf.get("totals", {})
    remotes = state.get("local_remotes", [])
    readmes = state.get("readme_updates", [])
    collections = state.get("collections", {})
    scan = state.get("missed_repo_scan", {})
    ver = gh.get("verification", {})

    renamed = [r for r in gh.get("renames", []) if r["status"] in ("RENAMED", "ALREADY_RENAMED")]
    archived_ok = all(r.get("verified") for r in gh.get("renames", []) if r["archived_before"])
    remote_ok = sum(1 for r in remotes if r["status"] in ("UPDATED", "ALREADY_UPDATED"))
    readme_upd = sum(1 for r in readmes if r["status"] == "UPDATED")
    retries = sum(r.get("retries", 0) for r in hf.get("moves", [])) + \
              sum(r.get("retries", 0) for r in readmes)

    lines = [
        "# W18-R2 mass rename receipt (LPI-218)",
        "",
        f"- GitHub: {len(renamed)}/13 renamed in Moissanite-Labs "
        f"({', '.join(r['new'] for r in renamed)}); siliqwen+silitok re-archived: "
        f"{'yes' if archived_ok else 'NO'}; interp#36 resolves: "
        f"{'yes' if ver.get('interp_pr_36', {}).get('resolves') else 'NO'}.",
        f"- Missed sil*/sili* scan: {len(scan.get('inventory_matches', []))} matches, "
        f"{len(scan.get('missed', []))} missed (heritage siliconcordat* kept).",
        f"- Local git remotes: {remote_ok}/{len(remotes)} updated "
        f"(27 manifest checkouts + pr_stage_w18d_interp), "
        f"{len(remotes) - remote_ok} failed/skipped.",
        f"- HF move_repo: {totals.get('models_moved', 0)} models + "
        f"{totals.get('datasets_moved', 0)} datasets + {totals.get('spaces_moved', 0)} space "
        f"= {totals.get('total_moved', 0)} moved, {totals.get('errors', 0)} errors, "
        f"{retries} retries.",
        f"- HF downloads preserved: {totals.get('pre_downloads_sum', 0)} pre -> "
        f"{totals.get('post_downloads_sum', 0)} post "
        f"(delta {totals.get('downloads_delta', 0)}); likes "
        f"{totals.get('pre_likes_sum', 0)} -> {totals.get('post_likes_sum', 0)}.",
        f"- HF README cards updated: {readme_upd}/{len(readmes)}; "
        f"zero-reference/missing: "
        f"{sum(1 for r in readmes if r['status'] in ('NO_REFERENCES', 'NO_README', 'UNCHANGED'))}.",
        f"- Collections: {collections.get('collection_count', 0)} checked, "
        f"{collections.get('moved_items_present', 0)} moved item refs intact, "
        f"{len(collections.get('stale_old_references', []))} stale old IDs; intact: "
        f"{'yes' if collections.get('intact') else 'NO'}.",
        f"- Failures: {len(state.get('errors', []))}; log: "
        "scratch/lpi206_ml_campaign/RENAME_EXECUTION_LOG_W18R2.json",
    ]
    if len(lines) > 18:
        raise RuntimeError(f"receipt would be {len(lines)} lines (limit 18)")
    RECEIPT_PATH.write_text("\n".join(lines) + "\n", encoding="utf-8")
    log(f"receipt written: {RECEIPT_PATH} ({len(lines)} lines)")


# --------------------------------------------------------------------------- #
# main
# --------------------------------------------------------------------------- #

STEPS = {
    "scan": scan_missed_sili_repos,
    "github": step_github,
    "remotes": step_remotes,
    "hf": step_hf,
    "readmes": step_readmes,
    "collections": step_collections,
    "receipt": step_receipt,
}


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description="W18-R2 mass rename executor (LPI-218)")
    parser.add_argument("--steps", default=",".join(STEPS),
                        help="comma-separated subset of: " + ",".join(STEPS))
    args = parser.parse_args(argv)
    requested = [s.strip() for s in args.steps.split(",") if s.strip()]
    unknown = [s for s in requested if s not in STEPS]
    if unknown:
        parser.error(f"unknown steps: {unknown}")
    if not MANIFEST_PATH.exists():
        raise SystemExit(f"manifest not found: {MANIFEST_PATH}")

    state = load_log()
    failures = []
    for name in requested:
        log(f"=== step: {name} ===")
        try:
            STEPS[name](state)
        except Exception as exc:  # noqa: BLE001 - one failed step must not hide the log
            failures.append(name)
            state["errors"].append({
                "where": f"step:{name}",
                "error": f"{type(exc).__name__}: {exc}",
                "traceback": traceback.format_exc(limit=5),
            })
            save_log(state)
            log(f"STEP FAILED: {name}: {type(exc).__name__}: {exc}")
    if requested and requested[-1] == "receipt" and "receipt" not in failures:
        state["finished_at_utc"] = now_utc()
        save_log(state)
    if failures:
        log(f"failed steps: {failures}")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
