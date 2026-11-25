#!/usr/bin/env python3
"""Aletheia Permanent Value-Capture and Stranded-Value Auditor (CS-25 Gate).

This module implements the fail-closed Value-Capture Auditor for the Aletheia
Expedition workspace. It enforces the CS-25 Stranded-Value / Silent-Drop Shadow
invariant, ensuring that high-value tracks, unpushed publish repositories,
trained or quantized model releases, standalone tools/kernels, and PI insights
are never lost across compactions.

Usage:
  python3 tools/aletheia_value_capture_audit.py [options]

Options:
  --expedition-dir PATH    Root directory of expedition (default: auto-detected)
  --hf-releases-dir PATH   Directory for Hugging Face releases (default: auto-detected)
  --hf-datasets-dir PATH   Directory for Hugging Face datasets (default: auto-detected)
  --ledger PATH            Path to VALUE_CAPTURE_LEDGER.json (default: <expedition-dir>/cartography/VALUE_CAPTURE_LEDGER.json)
  --bootstrap-draft        Generate draft inventory for newly discovered items
  --check-live-gh          Perform live git check on publish repos (default: True)
  --json                   Output structured JSON report
  --quiet                  Suppress informational banners
"""

import argparse
from dataclasses import dataclass, field
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import Dict, List, Optional, Set, Any, Tuple


# CS-25 Allowed Terminal States
ALLOWED_TERMINAL_STATES = {
    "SHIPPED_MERGED",
    "SHIPPED_OPEN_PR",
    "SHIPPED_STANDALONE_REPO",
    "SHIPPED_HF",
    "QUEUED_ACTIVE",
    "SUPERSEDED_OR_CLEANUP",
    "FALSIFIED_CLOSED",
}

# Standalone / Native Tool Candidates (SOP-14 criteria)
SOP14_EXTENSIONS = {".cu", ".c", ".rs", ".service"}
SOP14_FILE_PATTERNS = [
    re.compile(r"^.*_cli\.py$"),
    re.compile(r"^.*_router\.py$"),
    re.compile(r"^.*_exporter\.py$"),
]


@dataclass
class TrackInfo:
    name: str
    path: Path
    is_sop14_candidate: bool
    sop14_files: List[str] = field(default_factory=list)


@dataclass
class RepoInfo:
    name: str
    path: Path
    is_unpushed: bool
    is_dirty: bool
    ahead_count: int
    branch: str


@dataclass
class HfArtifactInfo:
    name: str
    path: Path
    artifact_types: List[str]
    sample_files: List[str]


@dataclass
class QueueItemInfo:
    queue_id: str
    insight: str
    assigned_workers: str
    status: str
    is_stalled: bool


def find_default_expedition_dir() -> Path:
    """Auto-detect expedition root without hardcoding absolute paths."""
    if "EXPEDITION_DIR" in os.environ:
        return Path(os.environ["EXPEDITION_DIR"]).resolve()

    script_path = Path(__file__).resolve()
    # tools/ -> parent is expedition root
    candidate = script_path.parent.parent
    if (candidate / "cartography").is_dir() or (candidate / "publish").is_dir():
        return candidate

    cwd = Path.cwd().resolve()
    if (cwd / "cartography").is_dir() or (cwd / "publish").is_dir():
        return cwd

    return candidate


def find_default_hf_dir(expedition_dir: Path, subname: str) -> Optional[Path]:
    """Auto-detect HF directory without hardcoding absolute paths."""
    env_var = "HF_RELEASES_DIR" if "release" in subname else "HF_DATASETS_DIR"
    if env_var in os.environ:
        p = Path(os.environ[env_var]).resolve()
        if p.is_dir():
            return p

    # Search common relative locations
    candidates = [
        expedition_dir.parent.parent / subname,
        expedition_dir.parent / subname,
        expedition_dir / subname,
        Path.home() / subname,
    ]
    for c in candidates:
        if c.is_dir():
            return c.resolve()
    return None


def discover_tracks(expedition_dir: Path) -> List[TrackInfo]:
    """Enumerate all track-* directories and detect SOP-14 candidate files."""
    tracks: List[TrackInfo] = []
    if not expedition_dir.is_dir():
        return tracks

    for entry in sorted(expedition_dir.iterdir()):
        if entry.is_dir() and entry.name.startswith("track-"):
            sop14_found: List[str] = []
            try:
                for root, _, files in os.walk(entry):
                    rel_root = Path(root).relative_to(entry)
                    for f in files:
                        p = Path(f)
                        rel_path = str(rel_root / f) if str(rel_root) != "." else f
                        if p.suffix in SOP14_EXTENSIONS:
                            sop14_found.append(rel_path)
                        else:
                            for pat in SOP14_FILE_PATTERNS:
                                if pat.match(f):
                                    sop14_found.append(rel_path)
                                    break
            except OSError:
                pass

            tracks.append(
                TrackInfo(
                    name=entry.name,
                    path=entry,
                    is_sop14_candidate=len(sop14_found) > 0,
                    sop14_files=sop14_found,
                )
            )
    return tracks


def check_git_repo_state(repo_path: Path) -> Tuple[bool, bool, int, str]:
    """Check git repo status: (is_unpushed, is_dirty, ahead_count, branch)."""
    is_dirty = False
    is_unpushed = False
    ahead_count = 0
    branch = "unknown"

    try:
        # Branch name
        res_branch = subprocess.run(
            ["git", "-C", str(repo_path), "rev-parse", "--abbrev-ref", "HEAD"],
            capture_output=True,
            text=True,
            check=False,
        )
        if res_branch.returncode == 0:
            branch = res_branch.stdout.strip()

        # Dirty files check
        res_status = subprocess.run(
            ["git", "-C", str(repo_path), "status", "--porcelain"],
            capture_output=True,
            text=True,
            check=False,
        )
        if res_status.returncode == 0 and res_status.stdout.strip():
            is_dirty = True

        # Upstream comparison
        res_upstream = subprocess.run(
            ["git", "-C", str(repo_path), "rev-parse", "--abbrev-ref", "@{u}"],
            capture_output=True,
            text=True,
            check=False,
        )
        if res_upstream.returncode == 0:
            upstream = res_upstream.stdout.strip()
            res_ahead = subprocess.run(
                ["git", "-C", str(repo_path), "rev-list", "--count", f"{upstream}..HEAD"],
                capture_output=True,
                text=True,
                check=False,
            )
            if res_ahead.returncode == 0:
                try:
                    ahead_count = int(res_ahead.stdout.strip())
                    if ahead_count > 0:
                        is_unpushed = True
                except ValueError:
                    is_unpushed = True
        else:
            # Branch has no upstream tracking remote
            # Check if there are local commits
            res_rev = subprocess.run(
                ["git", "-C", str(repo_path), "rev-list", "--count", "HEAD"],
                capture_output=True,
                text=True,
                check=False,
            )
            if res_rev.returncode == 0:
                try:
                    ahead_count = int(res_rev.stdout.strip())
                    if ahead_count > 0:
                        is_unpushed = True
                except ValueError:
                    is_unpushed = True
    except Exception:
        # Fail-closed on inspection error
        is_unpushed = True

    return is_unpushed, is_dirty, ahead_count, branch


def discover_publish_repos(expedition_dir: Path, check_live_git: bool = True) -> List[RepoInfo]:
    """Enumerate all git repositories under publish/."""
    repos: List[RepoInfo] = []
    publish_dir = expedition_dir / "publish"
    if not publish_dir.is_dir():
        return repos

    for entry in sorted(publish_dir.iterdir()):
        if entry.is_dir() and (entry / ".git").exists():
            if check_live_git:
                unpushed, dirty, ahead, branch = check_git_repo_state(entry)
            else:
                unpushed, dirty, ahead, branch = False, False, 0, "unknown"

            repos.append(
                RepoInfo(
                    name=entry.name,
                    path=entry,
                    is_unpushed=unpushed,
                    is_dirty=dirty,
                    ahead_count=ahead,
                    branch=branch,
                )
            )
    return repos


def discover_hf_artifacts(hf_dirs: List[Path]) -> List[HfArtifactInfo]:
    """Enumerate model and dataset directories containing weights or jsonl."""
    artifacts: List[HfArtifactInfo] = []
    seen_names: Set[str] = set()

    target_exts = {".safetensors", ".gguf", ".jsonl"}

    for base_dir in hf_dirs:
        if not base_dir.is_dir():
            continue
        try:
            for entry in sorted(base_dir.iterdir()):
                if entry.is_dir() and not entry.name.startswith("."):
                    found_exts: Set[str] = set()
                    sample_files: List[str] = []
                    for root, _, files in os.walk(entry):
                        for f in files:
                            ext = Path(f).suffix.lower()
                            if ext in target_exts:
                                found_exts.add(ext)
                                if len(sample_files) < 3:
                                    sample_files.append(f)
                    if found_exts:
                        if entry.name not in seen_names:
                            seen_names.add(entry.name)
                            artifacts.append(
                                HfArtifactInfo(
                                    name=entry.name,
                                    path=entry,
                                    artifact_types=sorted(list(found_exts)),
                                    sample_files=sample_files,
                                )
                            )
        except OSError:
            pass

    return artifacts


def discover_queue_items(expedition_dir: Path) -> List[QueueItemInfo]:
    """Parse cartography/EXPERIMENTATION_QUEUE.md rows and check for stalled items."""
    queue_file = expedition_dir / "cartography" / "EXPERIMENTATION_QUEUE.md"
    items: List[QueueItemInfo] = []
    if not queue_file.is_file():
        return items

    row_pattern = re.compile(
        r"^\|\s*\*\*`?(EXP-Q[0-9a-z_.]+)\b`?\*\*\s*\|\s*`?([^|]*)`?\s*\|\s*([^|]*)\|\s*([^|]*)\|\s*([^|]*)\|\s*([^|]*)\|$"
    )

    try:
        with open(queue_file, "r", encoding="utf-8") as f:
            for line in f:
                line_str = line.strip()
                m = row_pattern.match(line_str)
                if m:
                    qid = m.group(1).strip()
                    insight = m.group(3).strip()
                    assigned = m.group(5).strip()
                    status_raw = m.group(6).strip()

                    # Clean status markdown
                    status = re.sub(r"[*`]", "", status_raw).strip()

                    # Stalled criteria:
                    # Item is QUEUED / RUNNING but has no assigned worker or status is empty
                    is_stalled = False
                    if not assigned or assigned in ("-", "None", "TBD", "Unassigned"):
                        is_stalled = True
                    if not status or status.upper() in ("STALLED", "UNASSIGNED", "ORPHANED"):
                        is_stalled = True

                    items.append(
                        QueueItemInfo(
                            queue_id=qid,
                            insight=insight[:80],
                            assigned_workers=assigned,
                            status=status,
                            is_stalled=is_stalled,
                        )
                    )
    except OSError:
        pass

    return items


def run_value_capture_audit(
    expedition_dir: Path,
    hf_dirs: List[Path],
    ledger_path: Path,
    check_live_git: bool = True,
    bootstrap_draft: bool = False,
) -> Tuple[int, Dict[str, Any]]:
    """Execute complete fail-closed CS-25 Stranded-Value Audit."""
    report: Dict[str, Any] = {
        "status": "PASS",
        "stranded_tracks": [],
        "unpushed_publish_repos": [],
        "unpublished_hf_artifacts": [],
        "unpromoted_sop14_candidates": [],
        "stalled_queue_items": [],
        "ledger_validation_errors": [],
        "summary": {},
    }

    # Discover ground-truth filesystem items
    discovered_tracks = discover_tracks(expedition_dir)
    discovered_repos = discover_publish_repos(expedition_dir, check_live_git=check_live_git)
    discovered_hf = discover_hf_artifacts(hf_dirs)
    discovered_queue = discover_queue_items(expedition_dir)

    # If bootstrap draft requested, write draft template and exit
    if bootstrap_draft:
        draft_ledger: Dict[str, Any] = {
            "version": "1.0.0",
            "schema": "ALETHEIA_VALUE_CAPTURE_LEDGER_V1",
            "description": "Auto-generated draft inventory for newly discovered items. Dispositions must be explicitly verified.",
            "allowed_terminal_states": sorted(list(ALLOWED_TERMINAL_STATES)),
            "tracks": {},
            "publish_repos": {},
            "hf_artifacts": {},
            "queue_items": {},
        }

        # Load existing if available
        if ledger_path.is_file():
            try:
                with open(ledger_path, "r", encoding="utf-8") as lf:
                    existing = json.load(lf)
                    if isinstance(existing, dict):
                        draft_ledger["tracks"] = existing.get("tracks", {})
                        draft_ledger["publish_repos"] = existing.get("publish_repos", {})
                        draft_ledger["hf_artifacts"] = existing.get("hf_artifacts", {})
                        draft_ledger["queue_items"] = existing.get("queue_items", {})
            except Exception:
                pass

        # Populate tracks
        for t in discovered_tracks:
            if t.name not in draft_ledger["tracks"]:
                entry: Dict[str, Any] = {
                    "status": "QUEUED_ACTIVE",
                    "url_or_ref": "PENDING_VERIFIED_DISPOSITION",
                    "notes": f"Auto-discovered on disk ({len(t.sop14_files)} native/tool files)",
                }
                if t.is_sop14_candidate:
                    entry["sop14_candidate"] = True
                    entry["sop14_files"] = t.sop14_files
                    entry["sop14_rationale"] = "PENDING_SOP14_EVALUATION"
                draft_ledger["tracks"][t.name] = entry

        # Populate repos
        for r in discovered_repos:
            if r.name not in draft_ledger["publish_repos"]:
                draft_ledger["publish_repos"][r.name] = {
                    "status": "QUEUED_ACTIVE" if r.is_unpushed else "SHIPPED_OPEN_PR",
                    "url_or_ref": "PENDING_REPO_DISPOSITION",
                    "branch": r.branch,
                    "ahead_count": r.ahead_count,
                    "is_dirty": r.is_dirty,
                }

        # Populate HF artifacts
        for h in discovered_hf:
            if h.name not in draft_ledger["hf_artifacts"]:
                draft_ledger["hf_artifacts"][h.name] = {
                    "status": "QUEUED_ACTIVE",
                    "url_or_ref": "PENDING_HF_DISPOSITION",
                    "artifact_types": h.artifact_types,
                }

        # Populate Queue items
        for q in discovered_queue:
            if q.queue_id not in draft_ledger["queue_items"]:
                draft_ledger["queue_items"][q.queue_id] = {
                    "status": q.status,
                    "url_or_ref": f"cartography/EXPERIMENTATION_QUEUE.md#{q.queue_id}",
                    "assigned_workers": q.assigned_workers,
                }

        draft_path = ledger_path.parent / "VALUE_CAPTURE_DRAFT.json"
        with open(draft_path, "w", encoding="utf-8") as df:
            json.dump(draft_ledger, df, indent=2, sort_keys=True)
            df.write("\n")

        report["status"] = "DRAFT_BOOTSTRAPPED"
        report["draft_path"] = str(draft_path)
        report["discovered_tracks_count"] = len(discovered_tracks)
        report["discovered_repos_count"] = len(discovered_repos)
        report["discovered_hf_count"] = len(discovered_hf)
        report["discovered_queue_count"] = len(discovered_queue)
        return 0, report

    # Mandatory Ledger Reading & Validation
    if not ledger_path.is_file():
        report["status"] = "LEDGER_MALFORMED"
        report["ledger_validation_errors"].append(f"Ledger file missing at {ledger_path}")
        return 2, report

    try:
        with open(ledger_path, "r", encoding="utf-8") as lf:
            ledger_data = json.load(lf)
    except Exception as e:
        report["status"] = "LEDGER_MALFORMED"
        report["ledger_validation_errors"].append(f"JSON syntax error in ledger: {str(e)}")
        return 2, report

    if not isinstance(ledger_data, dict):
        report["status"] = "LEDGER_MALFORMED"
        report["ledger_validation_errors"].append("Ledger root must be a JSON object")
        return 2, report

    # Allowed terminal states validation
    ledger_states = set(ledger_data.get("allowed_terminal_states", []))
    if not ALLOWED_TERMINAL_STATES.issubset(ledger_states):
        report["status"] = "LEDGER_MALFORMED"
        missing_states = sorted(list(ALLOWED_TERMINAL_STATES - ledger_states))
        report["ledger_validation_errors"].append(
            f"Ledger missing required allowed_terminal_states: {missing_states}"
        )
        return 2, report

    tracks_ledger: Dict[str, Any] = ledger_data.get("tracks", {})
    repos_ledger: Dict[str, Any] = ledger_data.get("publish_repos", {})
    hf_ledger: Dict[str, Any] = ledger_data.get("hf_artifacts", {})
    queue_ledger: Dict[str, Any] = ledger_data.get("queue_items", {})

    # 1. Audit Discovered Tracks
    for t in discovered_tracks:
        if t.name not in tracks_ledger:
            report["stranded_tracks"].append(
                {"track": t.name, "reason": "Not registered in VALUE_CAPTURE_LEDGER.json"}
            )
            continue

        entry = tracks_ledger[t.name]
        status = entry.get("status")
        url_or_ref = entry.get("url_or_ref")

        if status not in ALLOWED_TERMINAL_STATES:
            report["stranded_tracks"].append(
                {
                    "track": t.name,
                    "reason": f"Invalid status '{status}' (must be in {sorted(list(ALLOWED_TERMINAL_STATES))})",
                }
            )
        elif not url_or_ref or not str(url_or_ref).strip():
            report["stranded_tracks"].append(
                {"track": t.name, "reason": "Missing required non-empty 'url_or_ref'"}
            )

        # SOP-14 promotion check for tracks with native / tool files
        if t.is_sop14_candidate:
            sop14_url = entry.get("sop14_standalone_url")
            sop14_rat = entry.get("sop14_rationale")
            if not sop14_url and not sop14_rat:
                report["unpromoted_sop14_candidates"].append(
                    {
                        "track": t.name,
                        "sop14_files": t.sop14_files,
                        "reason": "Track contains standalone native/tool code but lacks 'sop14_standalone_url' or 'sop14_rationale'",
                    }
                )

    # 2. Audit Discovered Publish Repos
    for r in discovered_repos:
        if r.is_unpushed or r.is_dirty:
            if r.name not in repos_ledger:
                report["unpushed_publish_repos"].append(
                    {
                        "repo": r.name,
                        "branch": r.branch,
                        "ahead_count": r.ahead_count,
                        "is_dirty": r.is_dirty,
                        "reason": "Unpushed/dirty publish repo not registered in VALUE_CAPTURE_LEDGER.json",
                    }
                )
            else:
                rentry = repos_ledger[r.name]
                rstatus = rentry.get("status")
                rref = rentry.get("url_or_ref")
                if rstatus not in ALLOWED_TERMINAL_STATES:
                    report["unpushed_publish_repos"].append(
                        {
                            "repo": r.name,
                            "reason": f"Invalid repo status '{rstatus}'",
                        }
                    )
                elif not rref or not str(rref).strip():
                    report["unpushed_publish_repos"].append(
                        {
                            "repo": r.name,
                            "reason": "Missing required non-empty 'url_or_ref'",
                        }
                    )

    # 3. Audit Discovered HF Artifacts
    for h in discovered_hf:
        if h.name not in hf_ledger:
            report["unpublished_hf_artifacts"].append(
                {
                    "artifact": h.name,
                    "types": h.artifact_types,
                    "samples": h.sample_files,
                    "reason": "Weights/dataset present on disk but unregistered in VALUE_CAPTURE_LEDGER.json",
                }
            )
        else:
            hentry = hf_ledger[h.name]
            hstatus = hentry.get("status")
            href = hentry.get("url_or_ref")
            if hstatus not in ALLOWED_TERMINAL_STATES:
                report["unpublished_hf_artifacts"].append(
                    {
                        "artifact": h.name,
                        "reason": f"Invalid artifact status '{hstatus}'",
                    }
                )
            elif not href or not str(href).strip():
                report["unpublished_hf_artifacts"].append(
                    {
                        "artifact": h.name,
                        "reason": "Missing required non-empty 'url_or_ref'",
                    }
                )

    # 4. Audit Queue Items
    for q in discovered_queue:
        if q.is_stalled:
            report["stalled_queue_items"].append(
                {
                    "queue_id": q.queue_id,
                    "status": q.status,
                    "assigned": q.assigned_workers,
                    "reason": "Queue item missing assigned worker or status is stalled",
                }
            )

    # Summary
    total_violations = (
        len(report["stranded_tracks"])
        + len(report["unpushed_publish_repos"])
        + len(report["unpublished_hf_artifacts"])
        + len(report["unpromoted_sop14_candidates"])
        + len(report["stalled_queue_items"])
        + len(report["ledger_validation_errors"])
    )

    report["summary"] = {
        "total_tracks_discovered": len(discovered_tracks),
        "total_publish_repos_discovered": len(discovered_repos),
        "total_hf_artifacts_discovered": len(discovered_hf),
        "total_queue_items_discovered": len(discovered_queue),
        "total_violations": total_violations,
    }

    if total_violations > 0:
        report["status"] = "CS25_STRANDED_VALUE_ALERT"
        return 2, report

    return 0, report


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Aletheia Permanent Value-Capture and Stranded-Value Auditor (CS-25 Gate)"
    )
    parser.add_argument(
        "--expedition-dir",
        type=Path,
        default=None,
        help="Path to expedition workspace root directory",
    )
    parser.add_argument(
        "--hf-releases-dir",
        type=Path,
        default=None,
        help="Path to hf-releases directory",
    )
    parser.add_argument(
        "--hf-datasets-dir",
        type=Path,
        default=None,
        help="Path to hf-datasets directory",
    )
    parser.add_argument(
        "--ledger",
        type=Path,
        default=None,
        help="Path to VALUE_CAPTURE_LEDGER.json",
    )
    parser.add_argument(
        "--bootstrap-draft",
        action="store_true",
        help="Generate draft inventory for newly discovered items",
    )
    parser.add_argument(
        "--check-live-gh",
        action="store_true",
        default=True,
        help="Check git status for unpushed commits in publish repos",
    )
    parser.add_argument(
        "--no-check-live-gh",
        dest="check_live_gh",
        action="store_false",
        help="Disable live git check for publish repos",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Output JSON format",
    )
    parser.add_argument(
        "--quiet",
        action="store_true",
        help="Suppress human-readable progress banners",
    )

    args = parser.parse_args()

    # Resolve expedition directory
    exp_dir = args.expedition_dir or find_default_expedition_dir()
    exp_dir = exp_dir.resolve()

    # Resolve HF directories
    hf_dirs: List[Path] = []
    if args.hf_releases_dir is not None:
        val = str(args.hf_releases_dir).strip()
        if val.lower() not in ("", "none", "null"):
            p = args.hf_releases_dir.resolve()
            if p.is_dir():
                hf_dirs.append(p)
    else:
        hf_rel = find_default_hf_dir(exp_dir, "hf-releases")
        if hf_rel and hf_rel.is_dir():
            hf_dirs.append(hf_rel)

    if args.hf_datasets_dir is not None:
        val = str(args.hf_datasets_dir).strip()
        if val.lower() not in ("", "none", "null"):
            p = args.hf_datasets_dir.resolve()
            if p.is_dir():
                hf_dirs.append(p)
    else:
        hf_data = find_default_hf_dir(exp_dir, "hf-datasets")
        if hf_data and hf_data.is_dir():
            hf_dirs.append(hf_data)

    # Resolve ledger
    ledger_path = args.ledger or (exp_dir / "cartography" / "VALUE_CAPTURE_LEDGER.json")
    ledger_path = ledger_path.resolve()

    rc, report = run_value_capture_audit(
        expedition_dir=exp_dir,
        hf_dirs=hf_dirs,
        ledger_path=ledger_path,
        check_live_git=args.check_live_gh,
        bootstrap_draft=args.bootstrap_draft,
    )

    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        if not args.quiet:
            print("=" * 70)
            print("ALETHEIA VALUE-CAPTURE & STRANDED-VALUE AUDIT (CS-25)")
            print("=" * 70)
            print(f"Expedition Root : {exp_dir}")
            print(f"Ledger File     : {ledger_path}")
            print(f"Audit Status    : {report['status']} (Exit Code {rc})")
            print("-" * 70)

        if rc == 0:
            if not args.quiet:
                summary = report.get("summary", {})
                print(f"[PASS] All {summary.get('total_tracks_discovered', 0)} tracks accounted for.")
                print(f"[PASS] All {summary.get('total_publish_repos_discovered', 0)} publish repos clean/registered.")
                print(f"[PASS] All {summary.get('total_hf_artifacts_discovered', 0)} HF artifacts registered.")
                print(f"[PASS] All queue items active with assigned workers.")
                print("ZERO STRANDED VALUE DETECTED.")
        else:
            print("[FAIL] CS-25 STRANDED VALUE / SILENT DROP DETECTED:")
            if report.get("ledger_validation_errors"):
                print("  Ledger Errors:")
                for err in report["ledger_validation_errors"]:
                    print(f"    - {err}")
            if report.get("stranded_tracks"):
                print(f"  Stranded Tracks ({len(report['stranded_tracks'])}):")
                for st in report["stranded_tracks"][:15]:
                    print(f"    - {st['track']}: {st['reason']}")
                if len(report["stranded_tracks"]) > 15:
                    print(f"    ... and {len(report['stranded_tracks']) - 15} more")
            if report.get("unpushed_publish_repos"):
                print(f"  Unpushed / Dirty Publish Repos ({len(report['unpushed_publish_repos'])}):")
                for up in report["unpushed_publish_repos"]:
                    print(f"    - {up['repo']}: {up['reason']}")
            if report.get("unpublished_hf_artifacts"):
                print(f"  Unpublished HF Weights/Datasets ({len(report['unpublished_hf_artifacts'])}):")
                for uh in report["unpublished_hf_artifacts"]:
                    print(f"    - {uh['artifact']}: {uh['reason']}")
            if report.get("unpromoted_sop14_candidates"):
                print(f"  Unpromoted SOP-14 Standalone Candidates ({len(report['unpromoted_sop14_candidates'])}):")
                for uc in report["unpromoted_sop14_candidates"]:
                    print(f"    - {uc['track']}: {uc['reason']}")
            if report.get("stalled_queue_items"):
                print(f"  Stalled Queue Items ({len(report['stalled_queue_items'])}):")
                for sq in report["stalled_queue_items"]:
                    print(f"    - {sq['queue_id']}: {sq['reason']}")

    return rc


if __name__ == "__main__":
    sys.exit(main())
