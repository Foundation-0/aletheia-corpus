import json
import urllib.request
from pathlib import Path

URL = "https://api.alphaxiv.org/papers/v3/submissions/pdf-uploads"
PAPERS = [
    ("paper_a", Path.home() / "Projects/expedition/scratch/alphaxiv_allr_fcq_weierstrass/paper.pdf"),
    ("paper_b", Path.home() / "Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper/paper.pdf"),
]
for label, p in PAPERS:
    data = p.read_bytes()
    req = urllib.request.Request(
        URL,
        data=data,
        headers={"Content-Type": "application/pdf", "User-Agent": "Aletheia-AlphaXiv-Upload/1.0"},
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=60) as resp:
        body = resp.read().decode("utf-8", errors="replace")
        print(f"{label} HTTP={resp.status} bytes={len(data)} resp={body}")
