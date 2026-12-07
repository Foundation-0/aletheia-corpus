#!/usr/bin/env python3
"""Fail-closed cross-model, cross-account GitHub PR reviewer & merger.

Enforces:
  1. Reviewer model family != author model family.
  2. Reviewer GitHub login != PR author GitHub login (using process-local GH_TOKEN).
  3. HARD NO-CLAUDE-ON-RL-OR-INFERENCE guard (blocks claude on ML/inference repos).
  4. HARD NO-GROK guard (grok disabled).
  5. Live headRefOid & 100%-CI-green verification before posting review or merging.
  6. Public review-body hygiene scan (zero host paths, zero internal IDs, zero secrets).
  7. Never uses --admin or --force on merges.
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.dont_write_bytecode = True

ML_FORBIDDEN_ORGS = {"moissanite-labs", "siliconcordat"}
ML_FORBIDDEN_KEYWORDS = (
    "siliquant", "silqing", "siligemma", "siliqwen", "holosphere",
    "silikernels", "silisense", "quant", "lora", "inference", "llm", "cuda", "rl",
)
SPEC_OWNER_REPOS = {"foundation-0/aletheia"}
INTERNAL_ID_RE = re.compile(
    r"(?:\bTrack\s+S\d+\b|\bS2\d{2}\b|\bS1\d{2}\b|\bEXP-Q\d+\b|\bKG-[A-Z0-9-]+\b|"
    r"\bSOP-\d+\b|\bCS-\d{2}\b|\bAUDIT-[A-Z0-9-]+\b|/home/[a-zA-Z0-9._-]+|gh[pousr]_[A-Za-z0-9_]{20,})"
)
SPEC_OWNER_INTERNAL_ID_RE = re.compile(
    r"(?:\bTrack\s+S\d+\b|\bS2\d{2}\b|\bS1\d{2}\b|\bEXP-Q\d+\b|\bKG-[A-Z0-9-]+\b|"
    r"\bAUDIT-[A-Z0-9-]+\b|/home/[a-zA-Z0-9._-]+|gh[pousr]_[A-Za-z0-9_]{20,})"
)

CLI_FAMILY = {
    "vibe": "mistral",
    "vibe-glm": "glm",
    "vibe-ds": "deepseek",
    "qwen": "qwen",
    "muse": "muse",
    "opencode-ds": "deepseek",
    "opencode-kimi": "kimi",
    "claude": "claude",
}


def run_cmd(cmd, *, env=None, input_text=None, timeout=600, cwd=None):
    return subprocess.run(
        cmd,
        input=input_text,
        capture_output=True,
        text=True,
        env=env,
        timeout=timeout,
        cwd=cwd,
    )


def get_user_env(login: str) -> dict:
    p = run_cmd(["gh", "auth", "token", "--user", login], timeout=30)
    if p.returncode != 0 or not p.stdout.strip():
        raise RuntimeError(f"Failed to retrieve gh auth token for user {login!r}")
    env = os.environ.copy()
    env["GH_TOKEN"] = p.stdout.strip()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    return env


def check_policy(repo: str, author_login: str, reviewer_login: str,
                 author_family: str, reviewer_cli: str) -> str:
    if "grok" in reviewer_cli.lower():
        raise ValueError("GROK_DISABLED: grok is removed from team")
    if reviewer_cli not in CLI_FAMILY:
        raise ValueError(f"Unknown reviewer_cli: {reviewer_cli}")
    rev_family = CLI_FAMILY[reviewer_cli]
    if rev_family == author_family.lower():
        raise ValueError(f"SAME_MODEL_REVIEW_FORBIDDEN: author={author_family} reviewer={rev_family}")
    if reviewer_login.lower() == author_login.lower():
        raise ValueError(f"SAME_ACCOUNT_REVIEW_FORBIDDEN: {reviewer_login}")
    org = repo.split("/")[0].lower()
    repo_low = repo.lower()
    if rev_family == "claude":
        if org in ML_FORBIDDEN_ORGS or any(k in repo_low for k in ML_FORBIDDEN_KEYWORDS):
            raise ValueError(f"HARD_NO_CLAUDE_ON_ML_OR_INFERENCE: {repo}")
    return rev_family


def fetch_pr_state(repo: str, number: int, env: dict) -> dict:
    p = run_cmd(
        ["gh", "pr", "view", str(number), "-R", repo, "--json",
         "number,title,body,author,state,isDraft,mergeable,mergeStateStatus,"
         "reviewDecision,headRefOid,baseRefName,headRefName,files,statusCheckRollup"],
        env=env,
        timeout=60,
    )
    if p.returncode != 0:
        raise RuntimeError(f"gh pr view failed for {repo}#{number}: {p.stderr[:300]}")
    return json.loads(p.stdout)


def check_repo_public_and_merge_method(repo: str, env: dict) -> tuple[bool, str]:
    p = run_cmd(
        ["gh", "api", f"repos/{repo}", "--jq",
         "{priv:.private,sq:.allow_squash_merge,mg:.allow_merge_commit,rb:.allow_rebase_merge}"],
        env=env,
        timeout=30,
    )
    if p.returncode != 0:
        raise RuntimeError(f"repo metadata check failed for {repo}")
    d = json.loads(p.stdout)
    method = "--squash" if d.get("sq") else ("--merge" if d.get("mg") else "--rebase")
    return (not bool(d.get("priv"))), method


def ci_all_green(pr: dict) -> tuple[bool, int, int, list[str]]:
    checks = pr.get("statusCheckRollup") or []
    failed = []
    ok = 0
    for c in checks:
        concl = (c.get("conclusion") or "").upper()
        state = (c.get("state") or c.get("status") or "").upper()
        name = c.get("name") or c.get("context") or "check"
        if concl in ("SUCCESS", "SKIPPED", "NEUTRAL") or state == "SUCCESS":
            ok += 1
        else:
            failed.append(f"{name}({concl or state})")
    return (len(failed) == 0 and len(checks) > 0), ok, len(checks), failed


def build_peer_prompt(repo: str, number: int, bundle_dir: Path, rev_family: str) -> str:
    if repo.lower() in SPEC_OWNER_REPOS:
        hygiene_line = (
            f"2. Security & hygiene: NO leaked secrets, tokens, private keys, local [REDACTED_SECRET:unix_home_path] paths, "
            f"or private workspace tracking IDs (Track S..., S2xx, S1xx, EXP-Q..., KG-..., AUDIT-...). "
            f"Note: {repo} is the public specification repository that defines its own CS-nn and SOP-nn "
            f"codes (already used across AGENTS.md, CHANGELOG.md, spec/, and aletheia/ on main), so "
            f"naming those specification codes inside {repo} itself is expected (outbound payloads sent "
            f"to third-party repos must still block them).\n"
        )
    else:
        hygiene_line = (
            f"2. Security & hygiene: NO leaked secrets, tokens, private keys, local [REDACTED_SECRET:unix_home_path] paths, "
            f"or internal tracking IDs (Track S..., SOP-..., CS-..., KG-..., AUDIT-...).\n"
        )
    return (
        f"You are an independent adversarial PR reviewer (model family: {rev_family}). "
        f"Work strictly as ONE agent; NEVER invoke workflow/subagent tools and NEVER run shell/bash commands.\n\n"
        f"Review pull request {repo}#{number} by reading ONLY the files in:\n"
        f"  {bundle_dir}/pr_meta.json\n"
        f"  {bundle_dir}/pr_diff.patch\n\n"
        f"Check carefully:\n"
        f"1. Correctness, edge cases, fail-closed validation, sound proofs/math/code logic (no stubs, no sorry/admit/unsafe bypasses).\n"
        f"{hygiene_line}"
        f"3. For ML/benchmark repos: NO laptop power/energy (W, J/tok, Wh) claims in README/PR docs.\n"
        f"4. Consistency between PR title/description, diff changes, and CI check status.\n\n"
        f"Return ONLY a single raw JSON object (no markdown fence, no extra prose) with exact keys:\n"
        f'{{\n'
        f'  "verdict": "APPROVE" or "REQUEST_CHANGES",\n'
        f'  "critical": 0,\n'
        f'  "high": 0,\n'
        f'  "medium": 0,\n'
        f'  "low": 0,\n'
        f'  "findings": ["short description of any finding, empty list if clean"],\n'
        f'  "review_markdown": "Concise, substantive 3-6 line public GitHub PR review summary citing concrete files/checks verified. MUST NOT contain any /home/ paths, tokens, or internal IDs."\n'
        f'}}\n'
    )


def extract_json_object(raw: str) -> dict:
    text = raw.strip()
    # Try direct JSON first, then strip fences, then scan balanced braces from the end
    try:
        obj = json.loads(text)
        if isinstance(obj, dict) and "verdict" in obj:
            return obj
    except Exception:
        pass
    # Handle JSON-lines (e.g. muse --json or claude stream)
    for line in reversed(text.splitlines()):
        line = line.strip()
        if not line:
            continue
        try:
            obj = json.loads(line)
            if isinstance(obj, dict) and "verdict" in obj:
                return obj
            if isinstance(obj, dict) and isinstance(obj.get("result"), str):
                inner = extract_json_object(obj["result"])
                if inner:
                    return inner
        except Exception:
            pass
    # Fallback: find last JSON object containing "verdict"
    starts = [m.start() for m in re.finditer(r"\{", text)]
    for s in reversed(starts):
        depth = 0
        in_str = False
        esc = False
        for i in range(s, len(text)):
            ch = text[i]
            if in_str:
                if esc:
                    esc = False
                elif ch == "\\":
                    esc = True
                elif ch == '"':
                    in_str = False
            else:
                if ch == '"':
                    in_str = True
                elif ch == "{":
                    depth += 1
                elif ch == "}":
                    depth -= 1
                    if depth == 0:
                        cand = text[s : i + 1]
                        if '"verdict"' in cand:
                            try:
                                obj = json.loads(cand)
                                if isinstance(obj, dict) and "verdict" in obj:
                                    return obj
                            except Exception:
                                pass
                        break
    raise ValueError(f"Could not parse JSON verdict from peer output (tail={text[-300:]!r})")


def run_peer_cli(reviewer_cli: str, prompt_path: Path, bundle_dir: Path) -> str:
    env = os.environ.copy()
    env.pop("GH_TOKEN", None)
    env.pop("GITHUB_TOKEN", None)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    prompt_text = prompt_path.read_text(encoding="utf-8")

    if reviewer_cli == "vibe":
        cmd = [
            os.path.expanduser("~/.local/bin/vibe"),
            "--model", "mistral-large-4-0",
            "--thinking", "low",
            "--enabled-tools", "read_file",
            "--max-turns", "12",
            "--time-limit", "300",
            "--output", "text",
            "--prompt-file", str(prompt_path),
        ]
        p = run_cmd(cmd, env=env, timeout=330, cwd=str(bundle_dir))
    elif reviewer_cli == "vibe-glm":
        cmd = [
            os.path.expanduser("~/.local/bin/vibe"),
            "--model", "zai-glm-5-3",
            "--thinking", "low",
            "--enabled-tools", "read_file",
            "--max-turns", "12",
            "--time-limit", "300",
            "--output", "text",
            "--prompt-file", str(prompt_path),
        ]
        p = run_cmd(cmd, env=env, timeout=330, cwd=str(bundle_dir))
    elif reviewer_cli == "qwen":
        cmd = [
            "qwen", "-m", "qwen4-max",
            "--approval-mode", "plan",
            "--chat-recording=false",
            "--safe-mode",
            "--allowed-tools", "read_file", "grep_search", "glob",
            "--max-session-turns", "16",
            "--max-wall-time", "360",
            "-p", "Follow the review instructions provided on stdin exactly.",
        ]
        p = run_cmd(cmd, env=env, input_text=prompt_text, timeout=400, cwd=str(bundle_dir))
    elif reviewer_cli == "muse":
        cmd = [
            "muse", "exec",
            "--model", "muse-wonder-full-1.0",
            "--prompt-file", str(prompt_path),
            "--workspace", str(bundle_dir),
            "--reasoning-effort", "low",
            "--max-model-steps", "16",
            "--parallel-tool-calls",
            "--disable-write", "--disable-shell", "--disable-web-tools",
            "--disable-reminders", "--disable-request-user-input",
            "--no-foreign-personal-context", "--no-session-log",
            "--approval-mode", "never", "--disable-approval",
        ]
        p = run_cmd(cmd, env=env, timeout=360, cwd=str(bundle_dir))
    elif reviewer_cli == "claude":
        cmd = [
            "claude", "-p",
            "--effort", "low",
            "--tools", "Read,Grep,Glob",
            "--no-session-persistence",
            "--max-turns", "16",
        ]
        p = run_cmd(cmd, env=env, input_text=prompt_text, timeout=360, cwd=str(bundle_dir))
    elif reviewer_cli in ("opencode-ds", "opencode-kimi"):
        model = "opencode-go/deepseek-v4-pro" if reviewer_cli == "opencode-ds" else "opencode-go/kimi-k3.1-pro"
        cmd = ["opencode", "run", "-m", model, prompt_text]
        p = run_cmd(cmd, env=env, timeout=360, cwd=str(bundle_dir))
    else:
        raise ValueError(f"Unsupported reviewer_cli: {reviewer_cli}")

    if p.returncode != 0 and not p.stdout.strip():
        raise RuntimeError(f"{reviewer_cli} failed rc={p.returncode}: {p.stderr[:300]}")
    return p.stdout


def review_one(repo: str, number: int, author_family: str, reviewer_cli: str,
               reviewer_login: str, post_review: bool, auto_merge: bool,
               receipt_dir: Path) -> dict:
    # Use ahrazzle or reviewer_login for read-only view
    read_env = get_user_env(reviewer_login)
    is_public, merge_flag = check_repo_public_and_merge_method(repo, read_env)
    pr = fetch_pr_state(repo, number, read_env)
    author_login = pr["author"]["login"]
    if pr["state"] != "OPEN":
        return {"repo": repo, "number": number, "status": f"SKIP_{pr['state']}"}
    if pr.get("isDraft"):
        return {"repo": repo, "number": number, "status": "SKIP_DRAFT"}

    rev_family = check_policy(repo, author_login, reviewer_login, author_family, reviewer_cli)
    ci_ok, ok_n, tot_n, failed = ci_all_green(pr)
    head_sha = pr["headRefOid"]

    # Fetch diff (fallback to git diff if GitHub returns HTTP 406 >300 files)
    p_diff = run_cmd(["gh", "pr", "diff", str(number), "-R", repo], env=read_env, timeout=120)
    if p_diff.returncode == 0:
        diff_text = p_diff.stdout
    elif "406" in (p_diff.stderr or "") or "maximum number of files" in (p_diff.stderr or ""):
        tmp_repo = Path(tempfile.mkdtemp(prefix="pr_git_", dir=os.path.expanduser("~/.cache")))
        try:
            url = f"https://github.com/{repo}.git"
            run_cmd(["git", "clone", "--no-checkout", "--filter=blob:none", url, str(tmp_repo)], env=read_env, timeout=120)
            run_cmd(["git", "-C", str(tmp_repo), "fetch", "origin", pr["baseRefName"], head_sha], env=read_env, timeout=120)
            p_stat = run_cmd(["git", "-C", str(tmp_repo), "diff", "--shortstat", f"origin/{pr['baseRefName']}...{head_sha}"], timeout=60)
            p_dirstat = run_cmd(["git", "-C", str(tmp_repo), "diff", "--dirstat=files,0", f"origin/{pr['baseRefName']}...{head_sha}"], timeout=60)
            p_code = run_cmd(
                ["git", "-C", str(tmp_repo), "diff", f"origin/{pr['baseRefName']}...{head_sha}", "--",
                 "*.lean", "*.py", "*.sh", "*.yml", "*.yaml", "README.md", "lakefile*", "Makefile",
                 ":(exclude)problems/*", ":(exclude)docs/data/*"],
                timeout=120,
            )
            diff_text = (
                "=== SHORTSTAT & DIRSTAT ===\n" + p_stat.stdout + p_dirstat.stdout
                + "\n=== FULL CODE / WORKFLOW / LEAN / DOC DIFF ===\n" + p_code.stdout
            )
        finally:
            shutil.rmtree(tmp_repo, ignore_errors=True)
    else:
        raise RuntimeError(f"gh pr diff failed for {repo}#{number}: {p_diff.stderr[:200]}")
    # Bound giant diffs cleanly by keeping full file headers + up to 220 KB
    truncated = False
    if len(diff_text.encode("utf-8")) > 220_000:
        diff_text = diff_text[:220_000] + "\n... [DIFF TRUNCATED AT 220KB FOR REVIEWER CONTEXT] ...\n"
        truncated = True

    bundle_dir = Path(tempfile.mkdtemp(prefix="pr_rev_", dir=os.path.expanduser("~/.cache")))
    try:
        meta = {
            "repo": repo,
            "number": number,
            "title": pr["title"],
            "author": author_login,
            "base": pr["baseRefName"],
            "head": pr["headRefName"],
            "head_sha": head_sha,
            "is_public": is_public,
            "mergeable": pr["mergeable"],
            "ci_green": ci_ok,
            "ci_passed": ok_n,
            "ci_total": tot_n,
            "ci_failed": failed,
            "diff_truncated": truncated,
            "files": [f.get("path") for f in (pr.get("files") or [])],
            "body": (pr.get("body") or "")[:6000],
        }
        (bundle_dir / "pr_meta.json").write_text(json.dumps(meta, indent=2), encoding="utf-8")
        (bundle_dir / "pr_diff.patch").write_text(diff_text, encoding="utf-8")
        prompt_path = bundle_dir / "REVIEW_PROMPT.txt"
        prompt_path.write_text(build_peer_prompt(repo, number, bundle_dir, rev_family), encoding="utf-8")

        raw_out = run_peer_cli(reviewer_cli, prompt_path, bundle_dir)
        verdict_obj = extract_json_object(raw_out)
    finally:
        shutil.rmtree(bundle_dir, ignore_errors=True)

    verdict = str(verdict_obj.get("verdict", "")).upper().strip()
    c_cnt = int(verdict_obj.get("critical", 0))
    h_cnt = int(verdict_obj.get("high", 0))
    m_cnt = int(verdict_obj.get("medium", 0))
    l_cnt = int(verdict_obj.get("low", 0))
    review_md = str(verdict_obj.get("review_markdown", "")).strip()

    if verdict not in ("APPROVE", "REQUEST_CHANGES"):
        raise ValueError(f"Invalid verdict from {reviewer_cli}: {verdict!r}")
    if (c_cnt > 0 or h_cnt > 0 or m_cnt > 0) and verdict == "APPROVE":
        verdict = "REQUEST_CHANGES"
    if not review_md:
        raise ValueError("Empty review_markdown from peer reviewer")
    hygiene_re = SPEC_OWNER_INTERNAL_ID_RE if repo.lower() in SPEC_OWNER_REPOS else INTERNAL_ID_RE
    if hygiene_re.search(review_md):
        # Scrub fail-closed: do not post if reviewer leaked internal IDs or host path
        raise ValueError(f"HYGIENE_BLOCKED: review_markdown matched forbidden pattern: {hygiene_re.search(review_md).group(0)!r}")

    full_body = (
        f"{review_md}\n\n"
        f"_Independent cross-model review (`{rev_family}`) at commit `{head_sha[:12]}`; "
        f"CI checks: `{ok_n}/{tot_n}`._\n"
    )

    result = {
        "repo": repo,
        "number": number,
        "head_sha": head_sha,
        "author_login": author_login,
        "reviewer_login": reviewer_login,
        "author_family": author_family,
        "reviewer_cli": reviewer_cli,
        "reviewer_family": rev_family,
        "ci_ok": ci_ok,
        "ci_summary": f"{ok_n}/{tot_n}",
        "verdict": verdict,
        "counts": {"C": c_cnt, "H": h_cnt, "M": m_cnt, "L": l_cnt},
        "findings": verdict_obj.get("findings", []),
        "review_posted": False,
        "merged": False,
    }

    # Re-verify head SHA hasn't moved before posting review
    pr_now = fetch_pr_state(repo, number, read_env)
    if pr_now["headRefOid"] != head_sha:
        result["status"] = "SHA_CHANGED_ABORT"
        return result

    if post_review:
        flag = "--approve" if (verdict == "APPROVE" and ci_ok) else "--request-changes"
        if verdict == "APPROVE" and not ci_ok:
            flag = "--comment"
        with tempfile.NamedTemporaryFile("w", suffix=".md", delete=False, encoding="utf-8") as tf:
            tf.write(full_body)
            body_path = tf.name
        try:
            p_rev = run_cmd(
                ["gh", "pr", "review", str(number), "-R", repo, flag, "--body-file", body_path],
                env=read_env,
                timeout=60,
            )
            if p_rev.returncode != 0:
                raise RuntimeError(f"gh pr review failed: {p_rev.stderr[:300]}")
            result["review_posted"] = True
            result["review_action"] = flag
        finally:
            try:
                os.unlink(body_path)
            except OSError:
                pass

    if auto_merge and verdict == "APPROVE" and ci_ok and result["review_posted"]:
        # Re-check mergeable status after approval (retry briefly if GitHub recomputes UNKNOWN)
        pr_post = fetch_pr_state(repo, number, read_env)
        for _ in range(4):
            if pr_post["mergeable"] != "UNKNOWN":
                break
            time.sleep(3)
            pr_post = fetch_pr_state(repo, number, read_env)
        if pr_post["headRefOid"] == head_sha and pr_post["mergeable"] == "MERGEABLE":
            p_m = run_cmd(
                ["gh", "pr", "merge", str(number), "-R", repo, merge_flag, "--delete-branch"],
                env=read_env,
                timeout=90,
            )
            if p_m.returncode == 0:
                result["merged"] = True
                result["merge_method"] = merge_flag
            else:
                # Retry without --delete-branch if fork/protected branch refuses deletion
                p_m2 = run_cmd(
                    ["gh", "pr", "merge", str(number), "-R", repo, merge_flag],
                    env=read_env,
                    timeout=90,
                )
                if p_m2.returncode == 0:
                    result["merged"] = True
                    result["merge_method"] = merge_flag
                else:
                    result["merge_error"] = (p_m2.stderr or p_m.stderr)[:250]
        else:
            result["merge_error"] = f"mergeable={pr_post['mergeable']} state={pr_post['mergeStateStatus']}"

    receipt_dir.mkdir(parents=True, exist_ok=True)
    slug = repo.replace("/", "_") + f"_pr{number}.json"
    (receipt_dir / slug).write_text(json.dumps(result, indent=2), encoding="utf-8")
    result["status"] = "OK"
    return result


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--spec", required=True, help="JSON list of {repo,number,author_family,reviewer_cli,reviewer_login,auto_merge}")
    ap.add_argument("--post-review", action="store_true")
    ap.add_argument("--receipt-dir", default=os.path.expanduser("~/Projects/expedition/scratch/reviews"))
    args = ap.parse_args()

    items = json.loads(Path(args.spec).read_text(encoding="utf-8"))
    receipt_dir = Path(args.receipt_dir)
    summary = []
    for it in items:
        repo = it["repo"]
        num = int(it["number"])
        try:
            r = review_one(
                repo=repo,
                number=num,
                author_family=it["author_family"],
                reviewer_cli=it["reviewer_cli"],
                reviewer_login=it["reviewer_login"],
                post_review=args.post_review,
                auto_merge=bool(it.get("auto_merge", False)),
                receipt_dir=receipt_dir,
            )
            print(
                f"RESULT {repo}#{num}: verdict={r.get('verdict')} "
                f"counts={r.get('counts')} posted={r.get('review_posted')} "
                f"merged={r.get('merged')} err={r.get('merge_error', '')}",
                flush=True,
            )
            summary.append(r)
        except Exception as e:
            print(f"ERROR {repo}#{num}: {e}", flush=True)
            summary.append({"repo": repo, "number": num, "status": "ERROR", "error": str(e)})
    out_path = Path(args.spec).with_suffix(".results.json")
    out_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
