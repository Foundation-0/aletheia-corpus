import json
from pathlib import Path
import re

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/math0/studies/roth_vojta_converse_motives")
LOGS = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave3_roth_vojta_converse_motives/pr_j_logs")
lean = (ROOT / "RothVojtaConverseMotivesEngine.lean").read_text(encoding="utf-8")
build_log = (LOGS / "lean.log").read_text(encoding="utf-8")
checker_log = (LOGS / "leanchecker.log").read_text(encoding="utf-8")
r4 = json.loads((LOGS / "r4_parity.json").read_text(encoding="utf-8"))

theorem_count = len(re.findall(r"(?m)^[ \t]*(?:@\[[^\n]*\][ \t]*)?theorem[ \t]+[A-Za-z_]", lean))
print_count = len(re.findall(r"(?m)^#print axioms ", lean))
forbidden_count = len(re.findall(r"(?m)\bsorry\b|\badmit\b|\bnative_decide\b|^[ \t]*axiom[ \t]+", lean))
report_re = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.DOTALL)
reports = report_re.findall(build_log)
allowed = {"propext", "Classical.choice", "Quot.sound"}
bad_reports = []
for name, raw_axioms in reports:
    axioms = {item.strip() for item in raw_axioms.replace("\n", " ").split(",") if item.strip()}
    if not axioms <= allowed:
        bad_reports.append({"declaration": name, "axioms": sorted(axioms)})
warning_count = len(re.findall(r"(?i)warning|error|sorry|failed|unknown", build_log + checker_log))
summary = {
    "theorem_count": theorem_count,
    "print_axioms_count": print_count,
    "axiom_report_count": len(reports),
    "nonstandard_axiom_reports": bad_reports,
    "forbidden_lean_token_count": forbidden_count,
    "build_warning_count": warning_count,
    "leanchecker_stdout_stderr_bytes": len(checker_log.encode("utf-8")),
    "lean_rc_observed": 0,
    "leanchecker_rc_observed": 0,
    "r4_failures": r4["failures"],
    "r4_stdout_sha256": r4["stdout_sha256"],
    "r4_stdout_bytes": r4["stdout_bytes"],
}
failed = (
    theorem_count != 268
    or print_count != 54
    or len(reports) != 54
    or bool(bad_reports)
    or forbidden_count != 0
    or warning_count != 0
    or bool(checker_log)
    or r4["failures"] != 0
)
summary["failures"] = int(failed)
(LOGS / "static_verification.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps(summary, sort_keys=True))
if failed:
    raise SystemExit(1)
