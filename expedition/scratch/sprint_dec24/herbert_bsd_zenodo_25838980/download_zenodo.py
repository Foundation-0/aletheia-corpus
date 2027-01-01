import hashlib, os, urllib.request, zipfile

HERB = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/herbert_bsd_zenodo_25838980"
ZDIR = f"{HERB}/zenodo_files"
RDIR = f"{ZDIR}/repro"
os.makedirs(RDIR, exist_ok=True)

items = [
    ("Continuity_and_the_BSD_Problem.pdf", "https://zenodo.org/api/records/25838980/files/Continuity_and_the_BSD_Problem%20(2).pdf/content", "ed3bb5cb662e2cb9e80a8e6bb3bdd2c3"),
    ("Continuity_BSD_Reproducibility.zip", "https://zenodo.org/api/records/25838980/files/Continuity_BSD_Reproducibility.zip/content", "b6d0fa732c111808a4cfb6ce375f8168"),
]

for fname, url, exp_md5 in items:
    out = f"{ZDIR}/{fname}"
    req = urllib.request.Request(url, headers={"User-Agent": "AletheiaResearchBot/1.0"})
    with urllib.request.urlopen(req, timeout=30) as r:
        data = r.read()
    with open(out, "wb") as f:
        f.write(data)
    md5 = hashlib.md5(data).hexdigest()
    sha = hashlib.sha256(data).hexdigest()
    print(f"{fname}: bytes={len(data)} md5_ok={md5==exp_md5} sha256={sha[:16]}")

with zipfile.ZipFile(f"{ZDIR}/Continuity_BSD_Reproducibility.zip", "r") as zf:
    zf.extractall(RDIR)
    names = sorted(zf.namelist())
    print(f"ZIP_ENTRIES ({len(names)}):")
    for n in names[:25]:
        print("  -", n)
    if len(names) > 25:
        print(f"  ... (+{len(names)-25} more)")
