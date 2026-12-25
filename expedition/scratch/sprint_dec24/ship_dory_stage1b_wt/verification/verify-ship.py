import ast
import hashlib
import json
from pathlib import Path
import re
import subprocess


def git(*args):
    return subprocess.check_output(["git", "-C", "quant", *args])


prefix = "dory2_4b_stage1b/"
revision_range = "origin/main...HEAD"
paths = git("diff", "--diff-filter=A", "--name-only", "-z", revision_range).decode().split("\0")[:-1]
all_paths = git("diff", "--name-only", "-z", revision_range).decode().split("\0")[:-1]
if paths != all_paths or len(paths) != 19:
    raise RuntimeError("Unexpected paths or change types")

allowed = {"README.md", "FINDINGS.md", "DORY2_STAGE1B_REPORT.md", "SHA256SUMS", "STAGE1B_E2E_BENCH.json"}
forbidden = re.compile(
    r"/(?:home|Users|mnt|media)/[^/\s]+|\$(?:\{HOME\}|HOME)\b|~/|"
    r"(?i:\btrack[ _-]+s\d+|\b(?:lpi|sop|cs|exp|audit|kg)-[\w-]+|"
    r"\bKG\d+[A-Z]*\b|\btask-\d+\b|#(?:45|83)\d{2}\b|"
    r"\b(?:Claude|Codex|Neon|Astra|Kaizen|Gemini|ChatGPT|Qwen(?:\d+)?)\b)|"
    r"—|&mdash;|\\textemdash|/Documents/|/Projects/|/opt/kg/"
)

sources = {}
total_bytes = 0
for path in paths:
    name = path.removeprefix(prefix)
    if (not path.startswith(prefix) or "/" in name or
        not (name in allowed or re.fullmatch(r"[a-z0-9_]+\.py", name))):
        raise RuntimeError(f"Unexpected shipped path: {path}")
    record = git("ls-tree", "HEAD", "--", path).decode()
    if not record.startswith("100644 blob "):
        raise RuntimeError(f"Unexpected git object type or mode: {path}")
    blob = git("show", f"HEAD:{path}")
    if b"\x00" in blob or len(blob) >= 64_000:
        raise RuntimeError(f"Binary or large object: {path}")
    total_bytes += len(blob)
    sources[name] = blob
    if name.endswith(".py"):
        compile(blob, path, "exec", dont_inherit=True)
        if any(isinstance(node, ast.Assert) for node in ast.walk(ast.parse(blob))):
            raise RuntimeError(f"Bare assertion: {path}")

staged = dict(line.split("  ", 1)[::-1]
              for line in sources["SHA256SUMS"].decode().splitlines())
expected = {name: hashlib.sha256(blob).hexdigest()
            for name, blob in sources.items() if name != "SHA256SUMS"}
if staged != expected:
    raise RuntimeError("Manifest coverage or digest mismatch")

raw = json.loads(Path("../dory2_stage1b_run/STAGE1B_E2E_BENCH.json").read_bytes())
clean = json.loads(sources["STAGE1B_E2E_BENCH.json"])
if raw["status"] == "LOCAL_E2E_NVML_COMPLETE":
    raw["status"] = raw.pop("previous_status")
    raw.pop("fresh_local_e2e")
    historical = raw["local_rtx3080_e2e_crystalspec_v7_mtp4"]
    historical["nvml_telemetry_status"] = historical.pop("previous_nvml_telemetry_status")
raw.pop("checkpoint_local_release")
raw["cloud_spend"]["nebius_token_factory"].pop("model")
old_e2e = raw["local_rtx3080_e2e_crystalspec_v7_mtp4"]
new_e2e = clean["local_rtx3080_e2e_crystalspec_v7_mtp4"]
old_e2e["measurement_source"] = new_e2e["measurement_source"]
old_tie = old_e2e["sparse_atomicadd_zero_tie_finding"]
new_tie = new_e2e["sparse_atomicadd_zero_tie_finding"]
old_tie["description"] = new_tie["description"]
old_tie["m1_run1_vs_run2_mismatches"] = old_tie.pop("m1_run1_vs_run2_mismatches_task219")
old_e2e["nvml_telemetry_status"]["reason"] = new_e2e["nvml_telemetry_status"]["reason"]
old_reset = raw["gpu_driver_fault_block"]
old_reset["deferred_until_gpu_reset"] = old_reset.pop("deferred_until_pi_gpu_reset")
if raw != clean:
    raise RuntimeError("Unexpected benchmark receipt value changed")

texts = {name: blob.decode() for name, blob in sources.items()}
for path in ["pr-title.txt", "pr-body.md", "committed-message.txt"]:
    texts[path] = (Path("verification") / path).read_text()
if texts["committed-message.txt"].rstrip() != git("show", "-s", "--format=%B", "HEAD").decode().rstrip():
    raise RuntimeError("Verified message differs from actual commit")
if not texts["pr-body.md"].rstrip().endswith("> Automated posting by agentic team with human oversight."):
    raise RuntimeError("Disclosure missing")
hits = [(name, line_no) for name, content in texts.items()
        for line_no, line in enumerate(content.splitlines(), 1) if forbidden.search(line)]
if hits:
    raise RuntimeError(f"Leak scan flagged {hits}")
print(f"Leak scan = 0. {len(paths)} text files, {total_bytes} bytes, {len(expected)}/{len(expected)} manifest entries.")
print("Benchmark JSON values match after the metadata cleanup.")
