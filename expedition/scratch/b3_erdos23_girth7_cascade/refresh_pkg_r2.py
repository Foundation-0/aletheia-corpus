import hashlib, json, os, pathlib, shutil, subprocess, sys

ROOT = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade")
PKG = ROOT / "alphaxiv_package"
SNAP = pathlib.Path.home() / ".cache/aletheia-snaps/b3_erdos23_v2_signoff_r3"

def sha(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

def find_tex_bin() -> str:
    for base in [pathlib.Path.home() / ".local/share/mise/installs/tinytex", pathlib.Path.home() / ".TinyTeX"]:
        if base.exists():
            for p in base.rglob("pdflatex"):
                if os.access(p, os.X_OK):
                    return str(p.parent)
    return ""

env = os.environ.copy()
tbin = find_tex_bin()
if tbin:
    env["PATH"] = tbin + ":" + env.get("PATH", "")

for cmd in [["pdflatex", "-interaction=nonstopmode", "paper.tex"], ["bibtex", "paper"], ["pdflatex", "-interaction=nonstopmode", "paper.tex"], ["pdflatex", "-interaction=nonstopmode", "paper.tex"]]:
    r = subprocess.run(cmd, cwd=PKG, env=env, capture_output=True, text=True)
    if r.returncode != 0:
        print("TEX FAIL:", cmd, r.stdout[-400:], r.stderr[-400:])
        sys.exit(1)

meta_p = PKG / "METADATA.json"
meta = json.loads(meta_p.read_text())
for k in ("paper.pdf", "paper.tex", "paper.md", "references.bib"):
    if isinstance(meta.get("sha256"), dict) and k in meta["sha256"]:
        meta["sha256"][k] = sha(PKG / k)
    if isinstance(meta.get("files"), dict) and k in meta["files"]:
        if isinstance(meta["files"][k], dict) and "sha256" in meta["files"][k]:
            meta["files"][k]["sha256"] = sha(PKG / k)
        elif isinstance(meta["files"][k], str):
            meta["files"][k] = sha(PKG / k)
meta_p.write_text(json.dumps(meta, indent=2) + "\n")

audit_s = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/pdf_layout_audit.py")
if not audit_s.exists():
    audit_s = pathlib.Path.home() / ".gemini/config/plugins/aletheia-research/scripts/pdf_layout_audit.py"
outs = []
for _ in range(3):
    r = subprocess.run([sys.executable, "-I", "-B", str(audit_s), str(PKG / "paper.pdf")], capture_output=True, text=True)
    if r.returncode != 0:
        print("LAYOUT FAIL:", r.stdout[-300:], r.stderr[-300:])
        sys.exit(1)
    outs.append(r.stdout.strip())
assert outs[0] == outs[1] == outs[2], "Non-identical layout audit"

r = subprocess.run([sys.executable, "-I", "-B", "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py", "--dupes", str(PKG / "paper.md")], capture_output=True, text=True)
if r.returncode != 0:
    print("APROS FAIL:", r.stdout)
    sys.exit(1)

subprocess.run(["pdftoppm", "-png", "-r", "150", str(PKG / "paper.pdf"), str(PKG / "preview_pngs/page")], check=True)

if SNAP.exists():
    subprocess.run(["chmod", "-R", "u+w", str(SNAP)], check=True)
    shutil.rmtree(SNAP)
SNAP.mkdir(parents=True)
for src in [PKG / "paper.tex", PKG / "paper.md", PKG / "references.bib", PKG / "METADATA.json", ROOT / "ERDOS23_NEIGHBORS_CERT.json", ROOT / "probe_erdos23_neighbors.py"]:
    shutil.copy2(src, SNAP / src.name)
subprocess.run(["chmod", "-R", "a-w", str(SNAP)], check=True)

print(f"OK pdf={sha(PKG/'paper.pdf')} tex={sha(PKG/'paper.tex')[:12]} md={sha(PKG/'paper.md')[:12]} meta={sha(meta_p)[:12]}")
log_txt = (PKG / "paper.log").read_text(encoding="utf-8", errors="replace")
print(f"OVERFULL={log_txt.count('Overfull')} UNDEF={log_txt.count('undefined')}")
print("LAYOUT:", outs[0].splitlines()[-1][:140])
print("APROS:", r.stdout.strip().splitlines()[-1])
