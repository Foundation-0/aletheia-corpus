import hashlib, json, os, re, subprocess
from pathlib import Path

R = Path.cwd()
HOME = os.path.expanduser("~")

def norm(s):
    s = s.replace(HOME, "$HOME")
    return re.sub(r"/home/[A-Za-z0-9_.\-]+", "$HOME", s)

raw = (R / "scratch/M4_BLIND_AUDIT_vibe.log").read_text()
data, _ = json.JSONDecoder().raw_decode(raw[raw.find("["):])

texts = []
def walk(n):
    if isinstance(n, dict):
        if n.get("role") == "assistant":
            c = n.get("content")
            if isinstance(c, str):
                texts.append(c)
            elif isinstance(c, list):
                texts.append("\n".join(b.get("text", "") for b in c if isinstance(b, dict) and b.get("type") == "text"))
        for v in n.values():
            walk(v)
    elif isinstance(n, list):
        for v in n:
            walk(v)
walk(data)
final = next((t for t in reversed(texts) if t.strip()), "")
out = R / "verification/reports/M4_BLIND_AUDIT_SUMMARY.md"
out.write_text(norm(final).rstrip() + "\n")
print("M4_SUMMARY_WRITTEN chars=", len(final))
print("M4_SUMMARY_SHA256", hashlib.sha256(out.read_bytes()).hexdigest())

for rel in [
    "verification/reports/M2_V2_BLIND_AUDIT_SUMMARY.md",
    "verification/reports/M3_BLIND_AUDIT_SUMMARY.md",
    "verification/reports/M4_BLIND_AUDIT_SUMMARY.md",
    "track-s254-aletheia-micromodels/m2_vacuity_radar/STAGE_M2_VERDICT.json",
    "track-s254-aletheia-micromodels/m3_operator_fingerprint/STAGE_M3_VERDICT.json",
    "track-s254-aletheia-micromodels/m4_steelman_lens/STAGE_M4_VERDICT.json",
]:
    p = R / rel
    print("=" * 16, rel)
    print(norm(p.read_text()) if p.exists() else "MISSING")

tests = {
    "M2": "track-s254-aletheia-micromodels/m2_vacuity_radar/test_vacuity_radar.py",
    "M3": "track-s254-aletheia-micromodels/m3_operator_fingerprint/test_operator_fingerprint.py",
    "M4": "track-s254-aletheia-micromodels/m4_steelman_lens/test_steelman_lens.py",
}
py = os.path.join(HOME, ".venvs/aletheia-gpu/bin/python3")
procs = {}
for k, rel in tests.items():
    p = R / rel
    if not p.exists():
        print(f"TEST {k}: ABSENT {rel}")
        continue
    procs[k] = (rel, subprocess.Popen(["timeout", "30", py, "-I", "-B", str(p)],
               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, cwd=R))
for k, (rel, pr) in procs.items():
    o, _ = pr.communicate()
    lines = o.splitlines()
    npass = len(re.findall(r"\bPASS\b", o))
    nfail = len(re.findall(r"\bFAIL\b", o))
    print(f"TEST {k} rc={pr.returncode} PASS_tokens={npass} FAIL_tokens={nfail} file={rel}")
    print("\n".join(lines[-14:]))
