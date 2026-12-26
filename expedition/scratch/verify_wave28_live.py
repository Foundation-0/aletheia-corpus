import json
import re
import subprocess
from pathlib import Path

FORBIDDEN_RE = re.compile(
    r"(wave\s*[0-9]+|track\s*s|w11|w12|lpi-|sop-|cs-|exp-q|#75|/home/|/tmp/|shahid|chabi|\.slqi|sk-[A-Za-z0-9]{10,}|ghp_[A-Za-z0-9]{10,}|hf_[A-Za-z0-9]{10,}|claude|codex|openai|anthropic|gemini|qwen|deepseek|devin|mistral|llama|glm)",
    re.IGNORECASE,
)

REPOS = [
    ("Foundation-0/primality-lucas-lehmer-pocklington-certs", "14e973106a79bdb3fe615f8302d921ce4cc93fad"),
    ("Moissanite-Labs/multi-token-prediction-mtp-draft-certs", "2de754f0d2222528a38b5db0c3fd023bd25138fc"),
    ("Foundation-0/braid-group-artin-garside-certs", "9638d528d4d6096503848718132dc2741cb198cc"),
    ("Moissanite-Labs/smoothquant-activation-migration-certs", "b034470ee76c0ed2a4ec5bfb0dd6ddf49c9272b6"),
    ("aska-physical/quantum-statistics-fermi-bose-debye-certs", "bd8d6496852adcc48689e5d00a593a8bd49d973f"),
    ("Foundation-0/orthogonal-polynomials-legendre-laguerre-certs", "067c3ca4bd1c5d5a3f3331eb1c49f98e67707555"),
    ("Foundation-0/symmetric-polynomials-newton-girard-certs", "98cea05d93c9613cd4335a4adc763f5daac9d42a"),
    ("Moissanite-Labs/awq-salient-channel-scaling-certs", "3f9399cd33febdf454a9b3b98836ed0627778953"),
    ("aska-physical/blackbody-planck-wien-stefan-certs", "2089a8e07cd2dc0f67600c189e0bf629ef2a9ed9"),
    ("Moissanite-Labs/gptq-hessian-cholesky-quant-certs", "78b696ab4a67504247ce041c36bb9047170db1f5"),
    ("aska-physical/classical-mechanics-euler-rigid-body-certs", "855cd58744cc362760cef9d8f342c32186a88ea4"),
]


def check_clean(label: str, text: str) -> None:
    m = FORBIDDEN_RE.search(text)
    if m:
        raise SystemExit(f"LIVE HYGIENE FAIL in {label}: {m.group(0)!r}")


def main() -> int:
    pr_raw = subprocess.run(
        [
            "gh",
            "pr",
            "view",
            "38",
            "-R",
            "Foundation-0/ground0",
            "--json",
            "number,url,state,mergeable,headRefOid,baseRefName,title,body",
        ],
        check=True,
        capture_output=True,
        text=True,
    )
    pr = json.loads(pr_raw.stdout)
    check_clean("ground0 PR #38", pr["title"] + "\n" + pr["body"])
    pr_summary = {
        "number": pr["number"],
        "url": pr["url"],
        "state": pr["state"],
        "mergeable": pr["mergeable"],
        "headRefOid": pr["headRefOid"],
        "baseRefName": pr["baseRefName"],
        "body_bytes": len(pr["body"].encode("utf-8")),
    }

    issues_summary = []
    for repo, sha in REPOS:
        iss_raw = subprocess.run(
            [
                "gh",
                "issue",
                "view",
                "1",
                "-R",
                repo,
                "--json",
                "number,url,state,title,body",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        iss = json.loads(iss_raw.stdout)
        check_clean(f"{repo}#1", iss["title"] + "\n" + iss["body"])
        if sha not in iss["body"]:
            raise SystemExit(f"SHA {sha} missing in live readback of {repo}#1")
        issues_summary.append(
            {
                "repo": repo,
                "number": iss["number"],
                "url": iss["url"],
                "state": iss["state"],
                "sha": sha,
                "body_bytes": len(iss["body"].encode("utf-8")),
            }
        )

    out = {"pr38": pr_summary, "issues": issues_summary, "hygiene": "PASS"}
    print(json.dumps(out, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
