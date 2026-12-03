#!/usr/bin/env python3
"""Bounded inspector for [REDACTED_SECRET:unix_home_path]/Documents/aletheia/02-12/ and arxiv_2611_33353v1.html."""
from __future__ import annotations

import html
import json
import os
import re
import zipfile
from collections import Counter
from pathlib import Path

DATA_DIR = Path("[REDACTED_SECRET:unix_home_path]/Documents/aletheia/02-12")
OUT_DIR = Path(os.environ["HOME"]) / "Projects/expedition/scratch/02_12_extracted"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def inspect_zip() -> None:
    zpath = DATA_DIR / "neurostimenv-casestudy-data.zip"
    with zipfile.ZipFile(zpath, "r") as zf:
        infos = zf.infolist()
        total_uncomp = sum(i.file_size for i in infos)
        total_comp = sum(i.compress_size for i in infos)
        ext_counts = Counter(Path(i.filename).suffix.lower() or "<dir/none>" for i in infos if not i.is_dir())
        top_dirs = Counter(i.filename.split("/")[0] for i in infos)
        second_dirs = Counter("/".join(i.filename.split("/")[:2]) for i in infos)
        small_text = []
        for i in infos:
            if not i.is_dir() and i.file_size <= 200_000:
                ext = Path(i.filename).suffix.lower()
                if ext in {".md", ".txt", ".json", ".yaml", ".yml", ".py", ".csv", ".toml", ".cfg", ".ini", ".rst", ""}:
                    small_text.append((i.filename, i.file_size))
        summary = {
            "filename": str(zpath),
            "zip_size_bytes": zpath.stat().st_size,
            "entry_count": len(infos),
            "file_count": sum(1 for i in infos if not i.is_dir()),
            "dir_count": sum(1 for i in infos if i.is_dir()),
            "total_uncompressed_bytes": total_uncomp,
            "total_compressed_bytes": total_comp,
            "extensions": dict(ext_counts.most_common(30)),
            "top_level_entries": dict(top_dirs.most_common(30)),
            "second_level_entries": dict(second_dirs.most_common(50)),
            "largest_15_files": [
                {"name": i.filename, "uncompressed": i.file_size, "compressed": i.compress_size}
                for i in sorted((x for x in infos if not x.is_dir()), key=lambda x: -x.file_size)[:15]
            ],
            "small_text_files_sample": small_text[:40],
        }
        # Save full listing to scratch
        with (OUT_DIR / "neurostimenv_zip_listing.txt").open("w", encoding="utf-8") as f:
            for i in infos:
                f.write(f"{i.file_size:12d}  {i.compress_size:12d}  {i.filename}\n")
        # Read up to 10 small text files (README/json/metadata)
        previews = {}
        for name, sz in small_text[:15]:
            if any(k in name.lower() for k in ("readme", "meta", "manifest", "config", "info", "desc", "license", ".json", ".md", ".txt", ".py", ".yaml")):
                try:
                    raw = zf.read(name).decode("utf-8", errors="replace")
                    previews[name] = raw[:4000]
                except Exception as exc:
                    previews[name] = f"<error: {exc}>"
        summary["small_text_previews"] = previews
        (OUT_DIR / "neurostimenv_zip_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
        print("ZIP_SUMMARY_OK", len(infos), "entries,", total_uncomp, "uncompressed bytes")


def inspect_pdf() -> None:
    pdf_path = DATA_DIR / "Mritunjay_princeton_0181D_15427.pdf"
    try:
        import pypdf
        reader = pypdf.PdfReader(str(pdf_path))
        meta = {k: str(v) for k, v in (reader.metadata or {}).items()}
        num_pages = len(reader.pages)
        outline = []
        def walk_outline(items, depth=0):
            for it in items:
                if isinstance(it, list):
                    walk_outline(it, depth + 1)
                else:
                    title = getattr(it, "title", str(it))
                    try:
                        pnum = reader.get_destination_page_number(it) + 1
                    except Exception:
                        pnum = None
                    outline.append({"depth": depth, "title": str(title), "page": pnum})
        try:
            if reader.outline:
                walk_outline(reader.outline)
        except Exception as exc:
            outline.append({"error": str(exc)})
        first_pages = []
        for idx in range(min(25, num_pages)):
            txt = reader.pages[idx].extract_text() or ""
            first_pages.append(f"=== PAGE {idx+1} ===\n{txt}")
        (OUT_DIR / "mritunjay_first25.txt").write_text("\n\n".join(first_pages), encoding="utf-8")
        pdf_summary = {
            "backend": "pypdf",
            "filename": str(pdf_path),
            "size_bytes": pdf_path.stat().st_size,
            "num_pages": num_pages,
            "metadata": meta,
            "outline_count": len(outline),
            "outline": outline[:200],
        }
        (OUT_DIR / "mritunjay_summary.json").write_text(json.dumps(pdf_summary, indent=2), encoding="utf-8")
        print("PDF_SUMMARY_OK pypdf pages=", num_pages, "outline=", len(outline))
        return
    except Exception as exc:
        print("pypdf failed:", exc)
    # Fallback to fitz / pdfinfo / pdftotext
    try:
        import fitz
        doc = fitz.open(str(pdf_path))
        meta = doc.metadata
        toc = doc.get_toc()
        num_pages = len(doc)
        first_pages = []
        for idx in range(min(25, num_pages)):
            first_pages.append(f"=== PAGE {idx+1} ===\n{doc[idx].get_text()}")
        (OUT_DIR / "mritunjay_first25.txt").write_text("\n\n".join(first_pages), encoding="utf-8")
        pdf_summary = {
            "backend": "pymupdf",
            "filename": str(pdf_path),
            "size_bytes": pdf_path.stat().st_size,
            "num_pages": num_pages,
            "metadata": meta,
            "toc_count": len(toc),
            "toc": toc[:200],
        }
        (OUT_DIR / "mritunjay_summary.json").write_text(json.dumps(pdf_summary, indent=2), encoding="utf-8")
        print("PDF_SUMMARY_OK fitz pages=", num_pages, "toc=", len(toc))
    except Exception as exc2:
        print("fitz failed:", exc2)


def inspect_arxiv_html() -> None:
    hpath = OUT_DIR / "arxiv_2611_33353v1.html"
    raw = hpath.read_text(encoding="utf-8", errors="replace")
    # Extract outbound links
    hrefs = sorted(set(re.findall(r'href=["\']([^"\']+)["\']', raw)))
    ext_links = [
        h for h in hrefs
        if h.startswith("http") and not any(
            d in h for d in ("arxiv.org/static", "static.arxiv.org", "w3.org", "latexml", "mathjax", "creativecommons.org")
        )
    ]
    # Extract headings
    headings = []
    for m in re.finditer(r"<(h[1-4])[^>]*>(.*?)</\1>", raw, re.S | re.I):
        tag = m.group(1).lower()
        txt = html.unescape(re.sub(r"<[^>]+>", " ", m.group(2)))
        txt = re.sub(r"\s+", " ", txt).strip()
        if txt:
            headings.append({"tag": tag, "text": txt})
    # Strip scripts/styles and convert to plain text
    body = re.sub(r"<(script|style)[^>]*>.*?</\1>", " ", raw, flags=re.S | re.I)
    # Remove MathML annotations/duplicate tags gently: keep alttext on <math> if present
    def replace_math(match):
        m_str = match.group(0)
        alt = re.search(r'alttext="([^"]*)"', m_str)
        if alt:
            return " $" + html.unescape(alt.group(1)) + "$ "
        return " " + re.sub(r"<[^>]+>", " ", m_str) + " "
    body = re.sub(r"<math\b[^>]*>.*?</math>", replace_math, body, flags=re.S | re.I)
    body = re.sub(r"</(p|div|h[1-6]|li|tr|section|article|blockquote)>", "\n", body, flags=re.I)
    body = re.sub(r"<[^>]+>", " ", body)
    body = html.unescape(body)
    lines = [re.sub(r"[ \t]+", " ", ln).strip() for ln in body.splitlines()]
    clean = "\n".join(ln for ln in lines if ln)
    (OUT_DIR / "arxiv_2611_33353v1_clean.txt").write_text(clean, encoding="utf-8")
    summary = {
        "html_bytes": len(raw),
        "clean_text_bytes": len(clean),
        "clean_lines": len(clean.splitlines()),
        "headings": headings,
        "external_links": ext_links,
    }
    (OUT_DIR / "arxiv_2611_33353v1_summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print("ARXIV_SUMMARY_OK headings=", len(headings), "ext_links=", len(ext_links), "clean_lines=", summary["clean_lines"])


if __name__ == "__main__":
    inspect_zip()
    inspect_pdf()
    inspect_arxiv_html()
