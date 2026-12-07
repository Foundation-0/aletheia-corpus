#!/usr/bin/env python3
"""Wave-36 GitHub excavation: SOP-9 branches/PRs, licenses, key files. Uses gh api (authenticated)."""
import json
import subprocess
from pathlib import Path

OUT = Path(__file__).resolve().parent
ORG = "Desert-Ant-Labs"
REPOS = ["desert-ant-core", "desert-ant-cli", "demo-clipper", "demo-redactor", "demo-flow",
         "desert-ant-swift", "COnnxRuntime", "homebrew-tap", "desert-ant-meander",
         "desert-ant-web-examples", ".github"]
LEGACY = ["emo", "emo-js", "emo-kotlin", "emo-swift", "gist", "redact", "shapes", "title", "schemer"]


def gh(path):
    p = subprocess.run(["gh", "api", path], capture_output=True, text=True, timeout=60)
    if p.returncode != 0:
        return {"error": p.stderr.strip()[:300], "rc": p.returncode}
    try:
        return json.loads(p.stdout)
    except json.JSONDecodeError:
        return {"raw": p.stdout[:2000]}


result = {"org": ORG, "repos": {}, "legacy_probe": {}}
for r in REPOS:
    entry = {}
    meta = gh(f"repos/{ORG}/{r}")
    entry["meta"] = {k: meta.get(k) for k in ("full_name", "private", "fork", "default_branch",
                                             "stargazers_count", "license", "created_at", "pushed_at",
                                             "size", "open_issues_count", "description", "homepage")} if "error" not in meta else meta
    branches = gh(f"repos/{ORG}/{r}/branches?per_page=100")
    entry["branches"] = [b["name"] for b in branches] if isinstance(branches, list) else branches
    entry["non_main_branches"] = [b for b in entry["branches"] if isinstance(entry["branches"], list) and b != "main"] if isinstance(entry["branches"], list) else []
    pulls = gh(f"repos/{ORG}/{r}/pulls?state=all&per_page=100")
    if isinstance(pulls, list):
        entry["prs_all"] = [{"number": p["number"], "title": p["title"], "state": p["state"],
                             "base": p["base"]["ref"], "head": p["head"]["ref"],
                             "merged_at": p.get("merged_at"), "user": p["user"]["login"]} for p in pulls]
        entry["prs_open_vs_main"] = [p for p in entry["prs_all"] if p["state"] == "open" and p["base"] == "main"]
    else:
        entry["prs_all"] = pulls
    lic = gh(f"repos/{ORG}/{r}/license")
    if "error" not in lic:
        entry["license_file"] = {"name": lic.get("name"), "path": lic.get("path"),
                                 "sha": lic.get("sha"), "size": lic.get("size"),
                                 "spdx": (lic.get("license") or {}).get("spdx_id")}
        import base64
        if lic.get("content"):
            entry["license_text"] = base64.b64decode(lic["content"]).decode("utf-8", errors="replace")
    else:
        entry["license_file"] = lic
    result["repos"][r] = entry
    nb = len(entry.get("non_main_branches", []))
    np_ = len(entry.get("prs_all", [])) if isinstance(entry.get("prs_all"), list) else "?"
    print(f"{r}: branches={entry.get('branches')} non_main={nb} prs={np_} license={entry.get('license_file', {}).get('spdx')}", flush=True)

for r in LEGACY:
    meta = gh(f"repos/{ORG}/{r}")
    if "error" in meta:
        result["legacy_probe"][r] = {"status": "gone", "error": meta["error"][:120]}
    else:
        result["legacy_probe"][r] = {"status": "exists", "full_name": meta.get("full_name"),
                                     "private": meta.get("private"), "fork": meta.get("fork"),
                                     "default_branch": meta.get("default_branch")}
    print(f"legacy {r}: {result['legacy_probe'][r]['status']}", flush=True)

profile = gh(f"repos/{ORG}/.github/contents/profile/README.md")
if "error" not in profile and profile.get("content"):
    import base64
    result["org_profile_readme"] = base64.b64decode(profile["content"]).decode("utf-8", errors="replace")

(OUT / "github_summary.json").write_text(json.dumps(result, indent=2, sort_keys=True), encoding="utf-8")
print("DONE")
