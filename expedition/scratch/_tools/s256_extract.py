import json, hashlib, os, sys
home = os.path.expanduser("~")
root = os.path.join(home, "Projects/expedition")
log = os.path.join(root, "scratch/S256_ARM_A_BLIND_AUDIT_vibe.log")
raw = open(log, "rb").read()
sha = hashlib.sha256(raw).hexdigest()
s = raw.decode()
msgs = json.loads(s[s.index("\n[") + 1:])
asst = [m for m in msgs if m.get("role") == "assistant" and isinstance(m.get("content"), list)]
final = asst[-1]
text = "".join(p["text"] for p in final["content"] if p.get("type") == "text").replace(home, "$HOME")
out = os.path.join(root, "verification/reports/S256_ARM_A_BLIND_AUDIT_SUMMARY.md")
with open(out, "w") as f:
    f.write("# S256 ARM A BLIND AUDIT SUMMARY\n\nSource log: `scratch/S256_ARM_A_BLIND_AUDIT_vibe.log`\nSource log SHA-256: `%s`\n\n## Verbatim blinded audit report\n\n%s\n" % (sha, text))
print(hashlib.sha256(open(out, "rb").read()).hexdigest())
print(sha)
print(text)
