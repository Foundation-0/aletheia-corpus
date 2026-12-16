import hashlib
import json
import subprocess
from datetime import datetime, timezone
from pathlib import Path

BASE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/palomar_pulse3_texts")
INTERPOSE_TOOL = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py"
OUT_INTERPOSE = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/interpose_palomar_inbound3_dec16.json")

PORTALS = [
    {
        "portal": 684,
        "cert_id": "PALOMAR-2026-12-15-000065",
        "slug": "jjtripodo-lgtm__symmetric-platypus-capacity",
        "title": "Symmetric qutrit-to-qutrit-times-qubit Stinespring isometry channel capacity log2(phi) and finite-block additivity of coherent information",
        "files": ["README.md", "Challenge.lean"],
    },
    {
        "portal": 685,
        "cert_id": "PALOMAR-2026-12-15-000046",
        "slug": "cenozoic-works__rhone-theory",
        "title": "Complete linear functional basis on two-time binomial sampling spectrum, signed martingale deviation under multiplicative weight shift, flip-invariant 4th-degree polynomial kernel, and inbreeding shift",
        "files": ["README.md", "Palomar__TwoTimeWFSelectionCompleteness__Challenge.lean"],
    },
    {
        "portal": 686,
        "cert_id": "PALOMAR-2026-12-15-000049",
        "slug": "lflowers01__oeis-a278847",
        "title": "Composite-modulus divisibility of half-order even-power additive permanents via elementary symmetric polynomial expansion and Frobenius polynomial factorization mod p",
        "files": ["README.md", "Challenge.lean"],
    },
    {
        "portal": 687,
        "cert_id": "PALOMAR-2026-12-15-000054",
        "slug": "kpcpark__big-descents-real-rooted",
        "title": "Simple negative real-rootedness, strict consecutive root interlacing, Bernstein positivity witness, and pure-integer interval box certificates for pattern-avoiding permutation descent polynomials",
        "files": ["README.md", "Challenge.lean"],
    },
    {
        "portal": 688,
        "cert_id": "PALOMAR-2026-12-15-000068",
        "slug": "Civitasmass__ring-loading-19999-16000",
        "title": "Prefix-suffix signed discrepancy minimax cut-balance bound 19999/16000 via 1/16000 discrete mesh, odd-cycle descent conservation, and midpoint straddle contradiction",
        "files": ["README.md", "Challenge.lean"],
    },
]

results = []
for p in PORTALS:
    rdir = BASE / p["slug"]
    ed = json.loads((rdir / "entry.json").read_text(encoding="utf-8"))
    parts = [ed.get("abstract") or ""]
    for fname in p["files"]:
        fp = rdir / fname
        if fp.exists():
            parts.append(fp.read_text(encoding="utf-8", errors="replace"))
    full_text = "\n\n".join(parts)[:24000]
    cmd = [
        "python3", "-I", "-B", INTERPOSE_TOOL,
        "--title", p["title"],
        "--text", full_text,
        "--json",
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=True)
    inter = json.loads(proc.stdout)
    results.append({
        "portal": p["portal"],
        "cert_id": p["cert_id"],
        "title": p["title"],
        "interpose": inter,
    })
    hit_pillars = [f"{x['pillar']}({x['score']})" for x in inter.get("pillar_matrix", []) if x.get("hit")]
    rag_top3 = [m.get("title", "")[:70] for m in inter.get("rag_matches", [])[:3]]
    print(f"Portal {p['portal']} ({p['cert_id']}): pillars_hit={inter.get('pillars_hit')}/7 {hit_pillars} | rag={rag_top3}")

OUT_INTERPOSE.write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
sha = hashlib.sha256(OUT_INTERPOSE.read_bytes()).hexdigest()
print(f"Saved {OUT_INTERPOSE} sha256={sha}")
