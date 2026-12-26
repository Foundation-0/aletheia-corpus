#!/usr/bin/env python3
"""
Scan formal-conjectures ErdosProblems/ for ABC-closable open problems.
Wave 4A-1 2B Partition Criterion.
Read-only scan. Outputs JSON to stdout.
"""
import os
import re
import json
import sys

BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/_sources/formal-conjectures/FormalConjectures"
ERDOS_DIR = os.path.join(BASE, "ErdosProblems")
WIKI_DIR = os.path.join(BASE, "Wikipedia")
OTHER_DIR = os.path.join(BASE, "Other")

# Already proved / in-flight (Wave 4A-2)
ALREADY_DONE = {936, 977}
IN_FLIGHT = {367, 935, 373, 393, 208}

# Keywords that suggest ABC-closability under the 2B criterion
ABC_KEYWORDS = [
    "Powerful", "powerful", "Squarefull", "squarefull",
    "primeFactors", "radical", "Radical",
    "factorial", "Factorial",
    "Finite", "finite", "Set.Finite",
    "Infinite", "Set.Infinite",
    "Tendsto", "tendsto", "atTop",
    "pow", "Pow",
    "gcd", "Coprime", "coprime",
    "Nat.Prime", "Prime",
    "consecutive", "Consecutive",
    "Brocard", "Pillai", "Catalan", "Fermat",
    "Hall", "Szpiro", "Beal",
    "k-full", "kfull", "full",
    "smooth", "Smooth",
    "maxPrimeFac", "max_prime",
    "sq", "square", "Square",
    "cube", "Cube",
]

# Conclusion-type patterns (criterion a)
FINITENESS_PATTERNS = [
    r"Set\.Finite",
    r"\.Finite\b",
    r"\bFinite\b",
    r"∃\s*N",
    r"∀\s*n\s*≥\s*N",
    r"Filter\.Tendsto",
    r"Tendsto",
    r"atTop\.Eventually",
    r"EventuallyNot",
    r"eventually",
    r"for all sufficiently large",
    r"finitely many",
]

INFINITUDE_PATTERNS = [
    r"Set\.Infinite",
    r"\.Infinite\b",
    r"\bInfinite\b",
    r"infinitely many",
]


def extract_theorems(content):
    """Extract theorem names and their signatures."""
    theorems = []
    # Match theorem declarations
    pattern = r"theorem\s+([\w\.]+)\s*[:\(]"
    for m in re.finditer(pattern, content):
        name = m.group(1)
        # Get a bit of context after the theorem name
        start = m.end()
        snippet = content[start:start + 200]
        theorems.append({"name": name, "snippet": snippet[:150]})
    return theorems


def has_sorry(content):
    return "sorry" in content


def is_open(content):
    return "category research open" in content


def get_problem_number(filename):
    m = re.match(r"(\d+)\.lean$", filename)
    if m:
        return int(m.group(1))
    return None


def scan_file(filepath, category="ErdosProblems"):
    try:
        with open(filepath, "r", encoding="utf-8") as f:
            content = f.read()
    except Exception as e:
        return None

    fname = os.path.basename(filepath)
    prob_num = get_problem_number(fname)

    keywords_found = [kw for kw in ABC_KEYWORDS if kw in content]
    theorems = extract_theorems(content)

    has_finiteness = any(re.search(p, content) for p in FINITENESS_PATTERNS)
    has_infinitude = any(re.search(p, content) for p in INFINITUDE_PATTERNS)

    # Count sorries
    sorry_count = content.count("sorry")

    return {
        "file": fname,
        "path": filepath,
        "category": category,
        "problem_number": prob_num,
        "is_open": is_open(content),
        "has_sorry": has_sorry(content),
        "sorry_count": sorry_count,
        "theorems": [t["name"] for t in theorems],
        "keywords": keywords_found,
        "has_finiteness_conclusion": has_finiteness,
        "has_infinitude_conclusion": has_infinitude,
        "content_length": len(content),
    }


def main():
    results = {"ErdosProblems": [], "Wikipedia": [], "Other": []}

    # Scan ErdosProblems
    if os.path.isdir(ERDOS_DIR):
        for fname in sorted(os.listdir(ERDOS_DIR)):
            if fname.endswith(".lean"):
                fp = os.path.join(ERDOS_DIR, fname)
                r = scan_file(fp, "ErdosProblems")
                if r:
                    results["ErdosProblems"].append(r)

    # Scan Wikipedia (ABC-adjacent)
    if os.path.isdir(WIKI_DIR):
        for fname in sorted(os.listdir(WIKI_DIR)):
            if fname.endswith(".lean"):
                fp = os.path.join(WIKI_DIR, fname)
                r = scan_file(fp, "Wikipedia")
                if r:
                    # Only keep Wikipedia files with ABC-relevant keywords
                    if r["keywords"]:
                        results["Wikipedia"].append(r)

    # Scan Other
    if os.path.isdir(OTHER_DIR):
        for fname in sorted(os.listdir(OTHER_DIR)):
            if fname.endswith(".lean"):
                fp = os.path.join(OTHER_DIR, fname)
                r = scan_file(fp, "Other")
                if r:
                    if r["keywords"]:
                        results["Other"].append(r)

    # Categorize
    open_problems = [r for r in results["ErdosProblems"] if r["is_open"] and r["has_sorry"]]
    already_done = [r for r in open_problems if r["problem_number"] in ALREADY_DONE]
    in_flight = [r for r in open_problems if r["problem_number"] in IN_FLIGHT]
    new_open = [r for r in open_problems if r["problem_number"] not in ALREADY_DONE and r["problem_number"] not in IN_FLIGHT]

    # Filter new_open for ABC-relevant keywords
    abc_relevant = [r for r in new_open if r["keywords"]]

    # Strong candidates: have finiteness conclusion + ABC keywords
    strong_candidates = [r for r in abc_relevant if r["has_finiteness_conclusion"]]

    output = {
        "summary": {
            "total_erdos_files": len(results["ErdosProblems"]),
            "total_open_with_sorry": len(open_problems),
            "already_done": len(already_done),
            "in_flight": len(in_flight),
            "new_open": len(new_open),
            "abc_relevant_new": len(abc_relevant),
            "strong_candidates": len(strong_candidates),
            "wikipedia_abc_adjacent": len(results["Wikipedia"]),
            "other_abc_adjacent": len(results["Other"]),
        },
        "already_done": [
            {"problem": r["problem_number"], "file": r["file"], "theorems": r["theorems"]}
            for r in already_done
        ],
        "in_flight": [
            {"problem": r["problem_number"], "file": r["file"], "theorems": r["theorems"]}
            for r in in_flight
        ],
        "strong_candidates": [
            {
                "problem": r["problem_number"],
                "file": r["file"],
                "theorems": r["theorems"],
                "keywords": r["keywords"],
                "has_finiteness": r["has_finiteness_conclusion"],
                "has_infinitude": r["has_infinitude_conclusion"],
            }
            for r in sorted(strong_candidates, key=lambda x: (x["problem_number"] or 0))
        ],
        "abc_relevant_all": [
            {
                "problem": r["problem_number"],
                "file": r["file"],
                "keywords": r["keywords"],
                "has_finiteness": r["has_finiteness_conclusion"],
                "has_infinitude": r["has_infinitude_conclusion"],
            }
            for r in sorted(abc_relevant, key=lambda x: (x["problem_number"] or 0))
        ],
        "wikipedia": [
            {"file": r["file"], "keywords": r["keywords"], "theorems": r["theorems"]}
            for r in results["Wikipedia"]
        ],
        "other": [
            {"file": r["file"], "keywords": r["keywords"], "theorems": r["theorems"]}
            for r in results["Other"]
        ],
    }

    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
