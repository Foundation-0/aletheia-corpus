#!/usr/bin/env python3
"""Fetch public Crossref/ChemRxiv metadata (and public PDF if ungated) for DOI 10.26434/chemrxiv.15012886/v1."""
from __future__ import annotations

import json
import re
import subprocess
import urllib.error
import urllib.request
from pathlib import Path

EXP = Path.home() / "Projects" / "expedition"
SCRATCH = EXP / "scratch"
CACHE = Path.home() / ".cache" / "chemrxiv-15012886"
CACHE.mkdir(parents=True, exist_ok=True)
HEADERS = {"User-Agent": "AletheiaResearchBot/1.0 (academic public metadata)"}


def fetch_json(url: str) -> dict:
    req = urllib.request.Request(url, headers=HEADERS)
    with urllib.request.urlopen(req, timeout=25) as resp:
        return json.loads(resp.read().decode("utf-8", errors="replace"))


def main() -> None:
    meta = {}
    for doi in ("10.26434/chemrxiv.15012886/v1", "10.26434/chemrxiv.15012886"):
        try:
            d = fetch_json(f"https://api.crossref.org/works/{doi}")["message"]
            meta = {
                "doi": doi,
                "title": (d.get("title") or ["?"])[0],
                "authors": [
                    f"{a.get('given', '')} {a.get('family', '')}".strip()
                    for a in d.get("author", [])
                ],
                "date": d.get("published", d.get("created", {})).get("date-parts", [["?"]])[0],
                "url": d.get("URL", ""),
                "abstract": re.sub(r"<[^>]+>", "", str(d.get("abstract", ""))).strip(),
                "links": [lk.get("URL", "") for lk in d.get("link", [])],
            }
            break
        except Exception as e:
            meta[f"err_{doi}"] = str(e)

    # Also check OpenAlex public API if abstract missing
    if not meta.get("title") or not meta.get("abstract"):
        try:
            oa = fetch_json("https://api.openalex.org/works/https://doi.org/10.26434/chemrxiv.15012886/v1")
            if not meta.get("title"):
                meta["title"] = oa.get("title", "?")
            if not meta.get("authors"):
                meta["authors"] = [a.get("author", {}).get("display_name", "") for a in oa.get("authorships", [])]
            meta["openalex_url"] = oa.get("id", "")
            meta["pdf_oa"] = (oa.get("best_oa_location") or {}).get("pdf_url", "")
        except Exception as e:
            meta["openalex_err"] = str(e)

    # Try direct PDF download ONLY if public & ungated (no CAPTCHA bypass)
    pdf_status = "not_tried"
    pdf_path = CACHE / "chemrxiv_15012886_v1.pdf"
    pdf_url = "https://chemrxiv.org/doi/pdf/10.26434/chemrxiv.15012886/v1?download=true&redirectToLatest=false"
    try:
        req = urllib.request.Request(pdf_url, headers=HEADERS)
        with urllib.request.urlopen(req, timeout=30) as resp:
            ctype = resp.headers.get("Content-Type", "")
            data = resp.read()
            if data[:4] == b"%PDF":
                pdf_path.write_bytes(data)
                pdf_status = f"OK_PDF ({len(data)} B)"
                # Extract text with pdftotext if available
                txt_path = SCRATCH / "PORTAL_CHEMRXIV_15012886.txt"
                p = subprocess.run(["pdftotext", str(pdf_path), str(txt_path)], capture_output=True, text=True)
                if p.returncode == 0 and txt_path.exists():
                    pdf_status += f" | pdftotext OK ({txt_path.stat().st_size} B)"
            else:
                pdf_status = f"NON_PDF ({ctype}, {len(data)} B)"
    except urllib.error.HTTPError as e:
        pdf_status = f"HTTP_{e.code} ({e.reason})"
    except Exception as e:
        pdf_status = f"ERR ({e})"

    meta["pdf_status"] = pdf_status
    (SCRATCH / "PORTAL_CHEMRXIV_15012886_META.json").write_text(json.dumps(meta, indent=2), encoding="utf-8")
    print(f"TITLE: {meta.get('title')}")
    print(f"AUTHORS: {', '.join(meta.get('authors', [])[:8])}")
    print(f"DATE: {meta.get('date')} | PDF: {pdf_status}")
    print(f"ABSTRACT: {str(meta.get('abstract', ''))[:500]}")


if __name__ == "__main__":
    main()
