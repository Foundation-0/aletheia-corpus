import ast
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/math0/studies/roth_vojta_converse_motives")
LOGS = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave3_roth_vojta_converse_motives/pr_j_logs")
SCRIPTS = ("verify_roth_vojta_converse.py", "independent_oracle_roth_vojta.py")
MODES = (
    ("isolated", ("-I", "-B")),
    ("optimised", ("-I", "-O", "-B")),
    ("warnings_error", ("-I", "-B", "-W", "error")),
)

results = []
outputs = []
failed = False
for script in SCRIPTS:
    tree = ast.parse((ROOT / script).read_text(encoding="utf-8"), filename=script)
    assert_count = sum(isinstance(node, ast.Assert) for node in ast.walk(tree))
    for label, flags in MODES:
        command = ("python3", *flags, script)
        proc = subprocess.run(command, cwd=ROOT, capture_output=True, check=False)
        stem = f"{script}.{label}"
        (LOGS / f"{stem}.stdout").write_bytes(proc.stdout)
        (LOGS / f"{stem}.stderr").write_bytes(proc.stderr)
        digest = hashlib.sha256(proc.stdout).hexdigest()
        outputs.append(proc.stdout)
        row = {
            "script": script,
            "mode": label,
            "command": command,
            "rc": proc.returncode,
            "stdout_bytes": len(proc.stdout),
            "stdout_sha256": digest,
            "stderr_bytes": len(proc.stderr),
            "ast_assert_count": assert_count,
        }
        results.append(row)
        print(json.dumps(row, sort_keys=True))
        if proc.returncode != 0 or proc.stderr or assert_count != 0:
            failed = True

parity = all(output == outputs[0] for output in outputs[1:])
summary = {
    "all_six_stdout_byte_identical": parity,
    "stdout_sha256": hashlib.sha256(outputs[0]).hexdigest(),
    "stdout_bytes": len(outputs[0]),
    "failures": int(failed or not parity),
    "results": results,
}
(LOGS / "r4_parity.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({key: value for key, value in summary.items() if key != "results"}, sort_keys=True))
if failed or not parity:
    raise SystemExit(1)
