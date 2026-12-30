"""Build the line concordance from a frozen list of local reports."""

import csv
import gzip
import hashlib
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parent
private = root / "private"
pattern = {
    "obstruction": r"obstruction",
    "falsified": r"falsified",
    "ceiling": r"sharp|tight|ceiling|wall|barrier|optimal|saturat|(?:lower|upper)[- ]bound|minimum|maximum|equality|\bcap\b|floor",
    "limit": r"impossib|no[- ]go|exclud|refut|preclud|nonexist|contradict|cannot|counterexample|unattain|fail|missing|unresolved|scope|weaker|\bkill\b|no (?:strict|new|improve)",
    "change": r"improv|strict|relax|escap|replace|remov|discharg|repair|attain|beat|save|reduce|stronger|gain|instead|permit|drop|sharpen|N1\b",
}
patterns = {k: re.compile(s, re.I) for k, s in pattern.items()}
notes = []
for file in (
    "origins.md",
    "bridges.md",
    "early.md",
    "middle.md",
    "late.md",
    "additions.md",
    "concurrent.md",
):
    for i, line in enumerate((root / file).read_text().splitlines(), 1):
        if line.startswith("## "):
            notes.append((line[3:], file, i))
changes = [s.split("|") for s in (root / "changes.txt").read_text().splitlines()]
with (private / "sources.tsv").open() as f:
    sources = list(csv.DictReader(f, delimiter="\t"))
indexed = [s for s in sources if s["status"] == "indexed"]
if not len(notes) == len(changes) == len(indexed):
    raise SystemExit("unpaired reports")
totals = dict.fromkeys(patterns, 0)
lines = 0
with (
    gzip.open(private / "snapshots.gz", "rb") as archive,
    (root / "catalogue.csv").open("w") as a,
    (root / "locations.csv").open("w") as b,
    (private / "extracts.jsonl").open("w") as c,
):
    cat, loc = csv.writer(a), csv.writer(b)
    cat.writerow(
        [
            "study",
            "appendix",
            "notes_start",
            "source_sha256",
            "lines",
            "classes",
            "intervention_or_test",
            *patterns,
        ]
    )
    loc.writerow(
        [
            "study",
            "section_start",
            "source_line",
            "tags",
            "appendix",
            "notes_start",
            "classes",
        ]
    )
    for (title, file, start), s, (classes, change) in zip(
        notes, indexed, changes, strict=True
    ):
        raw = archive.read(int(s["bytes"]))
        if hashlib.sha256(raw).hexdigest() != s["sha256"]:
            raise SystemExit("snapshot changed " + title)
        source = raw.decode().splitlines()
        section = 1
        count = dict.fromkeys(patterns, 0)
        for i, line in enumerate(source, 1):
            if re.match(r"^#{1,6} ", line):
                section = i
            tags = [k for k, v in patterns.items() if v.search(line)]
            for tag in tags:
                count[tag] += 1
                totals[tag] += 1
            if tags:
                loc.writerow([title, section, i, " ".join(tags), file, start, classes])
                c.write(
                    json.dumps([title, section, i, tags, line], ensure_ascii=False)
                    + "\n"
                )
        cat.writerow(
            [
                title,
                file,
                start,
                s["sha256"],
                len(source),
                classes,
                change,
                *count.values(),
            ]
        )
        lines += len(source)
print(
    "Study count",
    len(indexed),
    "physical lines",
    lines,
    "candidate lines",
    len((root / "locations.csv").read_bytes().splitlines()) - 1,
)
print(totals)

with (root / "locations.csv").open() as f:
    proof_lines = {
        (row["study"], int(row["source_line"])): row
        for row in csv.DictReader(f)
        if {"obstruction", "falsified"}.intersection(row["tags"].split())
    }
counts = {}
with (private / "extracts.jsonl").open() as f:
    for line in f:
        study, _, index, tags, text = json.loads(line)
        counts[study, index] = sum(
            text.lower().count(k) for k in ("obstruction", "falsified")
        )
with (root / "crosswalk.csv").open("w") as out:
    writer = csv.writer(out)
    writer.writerow(
        [
            "study",
            "source_line",
            "label",
            "occurrences",
            "class",
            "status",
            "finding",
            "intervention_or_decision",
            "appendix",
            "start",
        ]
    )
    for line in (private / "annotations.txt").read_text().splitlines():
        spec, finding, change = line.split("|")
        ref, indices, kind, status = spec.split()
        title, file, start = notes[int(ref) - 1]
        for index in indices.split(","):
            row = proof_lines.pop((title, int(index)))
            writer.writerow(
                [
                    title,
                    index,
                    row["tags"].split()[0],
                    counts[title, int(index)],
                    kind,
                    status,
                    finding,
                    change,
                    file,
                    start,
                ]
            )
    if proof_lines:
        raise SystemExit("unclassified labels")
