import json
import urllib.request
from pathlib import Path

TOKEN = "93d90bf315e221d084319c69f66edc66e5d46cbb771d4f38af29b0dde61839aa"
OUT_DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch")

subm = json.loads((OUT_DIR / "palomar_audit_93d90bf3.json").read_text())
req = urllib.request.Request(
    "https://submit.palomar-registry.org/api/review",
    headers={"User-Agent": "Mozilla/5.0", "Authorization": f"Bearer {TOKEN}"},
)
try:
    with urllib.request.urlopen(req, timeout=20) as resp:
        rev = json.loads(resp.read().decode("utf-8", errors="replace"))
except Exception as exc:
    rev = {"error": str(exc)}

(OUT_DIR / "palomar_audit_93d90bf3_review.json").write_text(json.dumps(rev, indent=2))

lines = [
    f"# Palomar Audit Report (`93d90bf3`)",
    f"- repository: `{subm.get('repository')}`",
    f"- ref/branch: `{subm.get('ref') or subm.get('branch')}`",
    f"- commit: `{subm.get('commit')}`",
    f"- status: `{subm.get('status')}`",
    f"- title: `{subm.get('title')}`",
    f"- failure: `{subm.get('failure')}`",
    "",
    "## Submission Keys",
    ", ".join(sorted(subm.keys())),
    "",
    "## Review Keys",
    ", ".join(sorted(rev.keys())) if isinstance(rev, dict) else str(type(rev)),
]

# Dump nested review findings cleanly
def dump_obj(obj, prefix="", depth=0):
    out = []
    if depth > 4:
        return [f"{prefix}{str(obj)[:300]}"]
    if isinstance(obj, dict):
        for k, v in obj.items():
            if k in ("raw_output", "logs", "stdout") and isinstance(v, str) and len(v) > 600:
                out.append(f"{prefix}**{k}**: {v[:600]}... ({len(v)} chars)")
            elif isinstance(v, (dict, list)):
                out.append(f"{prefix}**{k}**:")
                out.extend(dump_obj(v, prefix + "  ", depth + 1))
            else:
                out.append(f"{prefix}**{k}**: {v}")
    elif isinstance(obj, list):
        for i, item in enumerate(obj[:30]):
            out.append(f"{prefix}- [{i}]")
            out.extend(dump_obj(item, prefix + "  ", depth + 1))
    else:
        out.append(f"{prefix}{obj}")
    return out

lines.append("\n## Review Payload\n")
lines.extend(dump_obj(rev))
lines.append("\n## Submission Review/Failure Fields\n")
for k in ("review", "reviews", "audit", "audits", "failure", "failure_digest", "events", "preflight_run"):
    if k in subm and subm[k]:
        lines.append(f"### {k}")
        lines.extend(dump_obj(subm[k]))

md = "\n".join(lines)
(OUT_DIR / "palomar_audit_93d90bf3_review.md").write_text(md)
print(f"WRITTEN palomar_audit_93d90bf3_review.md ({len(md)} B, {len(lines)} lines)")
for ln in lines[:35]:
    print(ln[:145])
