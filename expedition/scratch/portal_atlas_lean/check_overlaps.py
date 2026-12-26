#!/usr/bin/env python3
"""Anti-duplicate & overlap sweep over portal_atlas_lean dataset.

Scans every open PR, the closed/merged PR sample, all branches, and the
deep_dive files for:
  - Erdős problem numbers (erdos/erdős + #N or N), flagging a target set
  - keyword hits: Bell/OEIS 54767, Hankel, Stirling, p-adic supercongruence,
    Bernoulli, Faulhaber, Fuss-Catalan, lattice Gaussian, 600-cell, H4,
    4-design, Jacobson, gauge, Lie, Weierstrass, ECDLP, Kerr, Cerny,
    trifference, ISP, Fejer-Riesz
Writes structured results to overlaps_and_alerts.json.
"""
from __future__ import annotations

import json
import re
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TARGET_ERDOS = {1082, 628, 151, 243, 273, 361, 686, 1056, 311, 642}
MAX_ITEMS_PER_KEYWORD = 100

ERDOS_RE = re.compile(r"erd[őo]s", re.IGNORECASE)
ERDOS_NUM_RE = re.compile(r"#?(\d{1,5})")

KEYWORDS: dict[str, re.Pattern] = {
    "bell": re.compile(r"\bbell\b", re.IGNORECASE),
    "oeis_54767": re.compile(r"54767|A0?00?110\b", re.IGNORECASE),
    "hankel": re.compile(r"\bhankel\b", re.IGNORECASE),
    "stirling": re.compile(r"\bstirling\b", re.IGNORECASE),
    "p_adic_supercongruence": re.compile(r"supercongruence|p-adic", re.IGNORECASE),
    "bernoulli": re.compile(r"\bbernoulli\b", re.IGNORECASE),
    "faulhaber": re.compile(r"\bfaulhaber\b", re.IGNORECASE),
    "fuss_catalan": re.compile(r"fuss[\s-]?catalan", re.IGNORECASE),
    "lattice_gaussian": re.compile(r"gaussian", re.IGNORECASE),
    "600_cell": re.compile(r"600[\s-]?cell", re.IGNORECASE),
    "H4": re.compile(r"\bH4\b"),
    "4_design": re.compile(r"\b4[\s-]?designs?\b", re.IGNORECASE),
    "jacobson": re.compile(r"\bjacobson\b", re.IGNORECASE),
    "gauge": re.compile(r"\bgauge\b", re.IGNORECASE),
    "lie": re.compile(r"\bLie\b|\bli[eé]\s+(algebra|group|bracket|module|theory|curve|surface|manifold|ring)\b", re.IGNORECASE),
    "weierstrass": re.compile(r"\bweierstrass\b", re.IGNORECASE),
    "ecdlp": re.compile(r"\becdlp\b|elliptic\s+curve\s+discrete\s+log", re.IGNORECASE),
    "kerr": re.compile(r"\bkerr\b", re.IGNORECASE),
    "cerny": re.compile(r"cern[yý]", re.IGNORECASE),
    "trifference": re.compile(r"trifference", re.IGNORECASE),
    "isp": re.compile(r"\bISP\b"),
    "fejer_riesz": re.compile(r"fej[eé]r[\s-]?riesz", re.IGNORECASE),
}


def iter_texts():
    """Yield (source, ref_id, title, text) for every PR / branch / deep_dive file."""
    for fname, source in (("open_prs.json", "open_pr"), ("merged_prs.json", "closed_sample_pr")):
        for pr in json.loads((ROOT / fname).read_text()):
            head = pr.get("head") or {}
            labels = " ".join(l.get("name", "") if isinstance(l, dict) else str(l) for l in (pr.get("labels") or []))
            text = "\n".join(str(x) for x in (pr.get("title"), pr.get("body"), head.get("ref") if isinstance(head, dict) else head, labels) if x)
            yield source, f"PR#{pr.get('number')}", pr.get("title") or "", text
    for br in json.loads((ROOT / "branches.json").read_text()):
        yield "branch", br.get("name", ""), br.get("name", ""), br.get("name", "")
    for f in sorted((ROOT / "deep_dive").glob("pr_*.json")):
        d = json.loads(f.read_text())
        parts = [d.get("title"), d.get("body")]
        for fl in d.get("files") or []:
            parts.append(fl.get("filename"))
            parts.append(fl.get("patch"))
        yield "deep_dive", f"PR#{d.get('number')}", d.get("title") or "", "\n".join(str(p) for p in parts if p)


def snippet(text: str, pos: int, radius: int = 90) -> str:
    s = max(0, pos - radius)
    e = min(len(text), pos + radius)
    return re.sub(r"\s+", " ", text[s:e]).strip()


def main() -> dict:
    erdos_numbers: Counter = Counter()
    erdos_flagged: list[dict] = []
    erdos_mentions = 0
    kw_counts: Counter = Counter()
    kw_items: dict[str, list[dict]] = defaultdict(list)
    sources: Counter = Counter()

    for source, ref, title, text in iter_texts():
        sources[source] += 1
        low = text.lower()

        for m in ERDOS_RE.finditer(text):
            erdos_mentions += 1
            window = text[m.end():m.end() + 60]
            nm = ERDOS_NUM_RE.search(window)
            if nm:
                num = int(nm.group(1))
                erdos_numbers[num] += 1
                if num in TARGET_ERDOS and len(erdos_flagged) < 200:
                    erdos_flagged.append({
                        "source": source, "ref": ref, "title": title,
                        "erdos_number": num, "snippet": snippet(text, m.start()),
                    })

        for kw, rx in KEYWORDS.items():
            for m in rx.finditer(text):
                if kw == "lattice_gaussian" and "lattice" not in low[max(0, m.start() - 120):m.end() + 120]:
                    continue  # require lattice context for the Gaussian hit
                kw_counts[kw] += 1
                if len(kw_items[kw]) < MAX_ITEMS_PER_KEYWORD:
                    kw_items[kw].append({
                        "source": source, "ref": ref, "title": title,
                        "snippet": snippet(text, m.start()),
                    })

    result = {
        "sources_scanned": dict(sources),
        "erdos": {
            "target_set": sorted(TARGET_ERDOS),
            "total_erdos_mentions": erdos_mentions,
            "distinct_numbers_found": len(erdos_numbers),
            "all_numbers_found": dict(sorted(erdos_numbers.items())),
            "target_set_hits": erdos_flagged,
            "target_set_hit_count": sum(erdos_numbers[n] for n in TARGET_ERDOS),
        },
        "keyword_hits": {
            kw: {"count": kw_counts.get(kw, 0), "items": kw_items.get(kw, [])}
            for kw in KEYWORDS
        },
    }
    out = ROOT / "overlaps_and_alerts.json"
    out.write_text(json.dumps(result, indent=1, ensure_ascii=False))
    return result


if __name__ == "__main__":
    res = main()
    e = res["erdos"]
    print("sources:", res["sources_scanned"])
    print("erdos mentions:", e["total_erdos_mentions"], "| distinct numbers:", e["distinct_numbers_found"])
    print("numbers found:", e["all_numbers_found"])
    print("target hits:", e["target_set_hit_count"], "flagged items:", len(e["target_set_hits"]))
    for kw, v in res["keyword_hits"].items():
        if v["count"]:
            print(f"  {kw}: {v['count']}")
