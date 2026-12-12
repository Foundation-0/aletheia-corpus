import json
import re
import subprocess
import tempfile
from pathlib import Path

ISSUES_PATH = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave28_issues.json")
FORBIDDEN_RE = re.compile(
    r"(wave\s*[0-9]+|track\s*s|w11|w12|lpi-|sop-|cs-|exp-q|#75|/home/|/tmp/|shahid|chabi|\.slqi|sk-[A-Za-z0-9]{10,}|ghp_[A-Za-z0-9]{10,}|hf_[A-Za-z0-9]{10,}|claude|codex|openai|anthropic|gemini|qwen|deepseek|devin|mistral|llama|glm)",
    re.IGNORECASE,
)


def main() -> int:
    items = json.loads(ISSUES_PATH.read_text(encoding="utf-8"))
    if len(items) != 11:
        raise SystemExit(f"expected 11 items, got {len(items)}")

    for item in items:
        repo = item["repo"]
        body = item["body"]
        m = FORBIDDEN_RE.search(body)
        if m:
            raise SystemExit(f"HYGIENE FAIL in {repo}: matched {m.group(0)!r}")
        if item["sha"] not in body:
            raise SystemExit(f"SHA missing in {repo}")

    results = []
    for item in items:
        repo = item["repo"]
        existing = subprocess.run(
            ["gh", "issue", "list", "-R", repo, "--state", "all", "--limit", "5", "--json", "number,url"],
            check=True,
            capture_output=True,
            text=True,
        )
        existing_list = json.loads(existing.stdout)
        if existing_list:
            raise SystemExit(f"ISSUE ALREADY EXISTS in {repo}: {existing_list}")

        with tempfile.NamedTemporaryFile("w", encoding="utf-8", suffix=".md", delete=True) as tf:
            tf.write(item["body"])
            tf.flush()
            created = subprocess.run(
                [
                    "gh",
                    "issue",
                    "create",
                    "-R",
                    repo,
                    "--title",
                    "Breakthrough tracker",
                    "--body-file",
                    tf.name,
                ],
                check=True,
                capture_output=True,
                text=True,
            )
        url = created.stdout.strip().splitlines()[-1]
        results.append({"repo": repo, "sha": item["sha"], "url": url})
        print(f"OPENED {repo} -> {url}")

    print(json.dumps(results, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
