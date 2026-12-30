#!/usr/bin/env python3
"""Pin public FMM tables and build the small-format comparison. Standard library only."""

import argparse
import concurrent.futures
import csv
import gzip
import hashlib
import io
import itertools
import json
import math
import os
import re
import subprocess
import time
import urllib.request
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""
HERE = Path(__file__).resolve().parent
FIELDS = ("Z", "Q", "F2", "C")
FORMATS = list(itertools.combinations_with_replacement(range(2, 17), 3))
FILES = {
    "dronperminov/FastMatrixMultiplication": {
        "perminov": "docs/ranks.md",
        "status": "schemes/status.json",
    },
    "heht24-cyber/fmm-oblique-records": {"he": "results_summary.json"},
    "sedoglavic/fmm_digest": {"digest": "fmm_sota.json"},
    "solven-eu/matmulcatalog": {
        "mmc_" + f: f"docs/comparison/us-vs-fmm-vs-perminov-{f}.json" for f in FIELDS
    },
    "compxed/fmm-4x4x6": {"compxed": "matmulcatalog-index.json"},
    "avivorly/matmul-explicit-schemes": {"orly": "matmulcatalog-index.json"},
    "ybkim95/world1-math-records-2026": {"kim": "matmulcatalog-index.json"},
    "gsidebottom/mat_mul": {"sidebottom": "README.md"},
    "arhancanli/quantavane-fmm-records": {"canli": "records.json"},
    "MerlijnW70/fmm-schemes": {"witteveen": "README.md"},
    "khoruzhii/lita": {"lita": "README.md"},
    "waydelyle/fmm-ternary-records": {"waydelyle": "SHA256SUMS"},
}
WEB = {
    "lille": "https://fmm.univ-lille.fr/",
    "lille_target": "https://fmm.univ-lille.fr/9x13x16.html",
}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def get(url):
    for trial in range(3):
        try:
            with urllib.request.urlopen(url, timeout=45) as req:
                return req.read(), req.headers.get("Last-Modified")
        except OSError:
            if trial == 2:
                raise
            time.sleep(2**trial)


def resolve(repo):
    git = f"https://github.com/{repo}.git"
    head = subprocess.check_output(["git", "ls-remote", git, "HEAD"], text=True).split()[0]
    check(re.fullmatch("[0-9a-f]{40}", head), repo)
    return repo, head


def fetch(directory, fresh):
    """GitHub sources are immutable raw URLs. Archive Lille because its URLs are mutable."""
    pin = directory / "pins.json"
    with concurrent.futures.ThreadPoolExecutor(5) as pool:
        if fresh:
            refs = dict(pool.map(resolve, FILES))
            metadata = {
                "fetched_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
                "commits": refs,
                "sources": {},
            }
        else:
            metadata = json.loads(pin.read_bytes())
            refs = metadata["commits"]
        urls = dict(WEB)
        for repo, files in FILES.items():
            for name, path in files.items():
                urls[name] = f"https://raw.githubusercontent.com/{repo}/{refs[repo]}/{path}"
        data = {}
        tasks = {key: pool.submit(get, url) for key, url in urls.items() if fresh or key not in WEB}
        for key, url in urls.items():
            if key in tasks:
                blob, modified = tasks[key].result()
            else:
                blob = gzip.decompress((directory / (key + ".html.gz")).read_bytes())
            if fresh:
                record = {"url": url, "bytes": len(blob), "sha256": sha(blob)}
                if key in WEB:
                    record["last_modified"] = modified
                    (directory / (key + ".html.gz")).write_bytes(gzip.compress(blob, mtime=0))
                if key == "lille":
                    record["page_version"] = re.search(rb"version:([a-f0-9]{40})", blob)[1].decode()
                metadata["sources"][key] = record
            item = metadata["sources"][key]
            check(sha(blob) == item["sha256"] and item["url"] == url, "pin mismatch " + url)
            data[key] = blob.decode("utf-8")
    if fresh:
        pin.write_text(json.dumps(metadata, sort_keys=True, indent=2) + "\n")
    return data


def shape(d):
    if isinstance(d, str):
        d = re.split("[x×]", d)
    result = tuple(sorted(map(int, d)))
    check(len(result) == 3 and result[0] >= 1, f"invalid format {d}")
    return result


def extract(text):
    def records(key):
        # Ignore exponents and timings. Keep decimal strings exact.
        return json.loads(text[key], parse_float=str)

    rows = set()

    def add(d, source, field, rank, ref=""):
        dims = shape(d)
        if dims[0] >= 2 and dims[2] <= 16:
            check(field in FIELDS + ("ZT", "untagged"), "field " + field)
            check(0 < int(rank) <= math.prod(dims) * 2, f"invalid rank {source} {d} {rank}")
            rows.add((*dims, source, field, int(rank), ref))

    status = records("status")
    docs = {}
    for line in text["perminov"].splitlines():
        cells = [s.strip(" *`") for s in line.split("|")]
        if len(cells) > 5 and re.fullmatch(r"\d+x\d+x\d+", cells[1]):
            fmt = cells[1]
            ranks = dict(zip(("ZT", "Z", "Q"), map(int, cells[2:5])))
            check(fmt not in docs and ranks == status[fmt]["ranks"], "inconsistent table " + fmt)
            docs[fmt] = ranks
            for f, r in ranks.items():
                add(fmt, "perminov", f, r)
    check(set(docs) == set(status) and set(map(shape, docs)) == set(FORMATS), "format coverage")
    for fmt, entry in status.items():
        minima = {"ZT": 10**9, "Z": 10**9, "Q": 10**9}
        for domain, schemes in entry["schemes"].items():
            for row in schemes:
                rank = row["rank"]
                for f in {"ZT": ("ZT", "Z", "Q"), "Z": ("Z", "Q"), "Q": ("Q",)}[domain]:
                    minima[f] = min(minima[f], rank)
                if domain == "Q":
                    check(row["values"], fmt)
                    denominator = math.lcm(*(Fraction(c).denominator for c in row["values"]))
                    if denominator % 2 == 1:
                        add(fmt, "odd", "F2", rank, row["source"] + " D=" + str(denominator))
        check(minima == docs[fmt], "rank minimum " + fmt)

    # The public index omits the 2 by 2 by k nonsquare rows. Keep these cells empty.
    index = re.findall(
        r'<tr id="(\d+x\d+x\d+)" .*?fast_tensor_rank"><a [^>]*>(\d+)</a>', text["lille"]
    )
    digest = {shape(row["format"]): row["rank"] for row in records("digest")["entries"]}
    check(len(index) >= 5000 and len(digest) >= 5000, "Lille parsing incomplete")
    for d, r in index:
        add(d, "lille", "untagged", r)
    for d, r in digest.items():
        add(d, "digest", "untagged", r)
    target = int(re.search(r"9&times;13&times;16:(\d+)&rang;", text["lille_target"])[1])
    check(("9x13x16", str(target)) in index, "Lille detail page disagrees with index")
    he = records("he")
    check(len(he["records"]) == he["total_undominated_records"], "He parsing incomplete")
    for r in he["records"]:
        add(r["format"], "he", "Q", r["rank"], r["file"] + " " + r["ring"])
    for f in FIELDS:
        payload = records("mmc_" + f)
        check(payload["_field"] == f, "MMC field " + f)
        for row in payload["rows"]:
            for k in ("us_imported", "us_derived"):
                if row.get(k):
                    add(row["format"], "mmc", f, row[k], k)
    for key in ("orly", "compxed", "kim"):
        for r in records(key)["schemes"]:
            add(r["format"], key, r["class"], r["rank"], r["path"])
    for r in records("canli"):
        add(r["format"], "canli", "Q", r["rank"], r["file"])
    for fmt, rank in re.findall(r"(\d+x\d+x\d+)_m(\d+)_ZT.json", text["waydelyle"]):
        add(fmt, "waydelyle", "ZT", rank)
    for fmt, rank in re.findall(r"^\| (\d+×\d+×\d+) \| \**(\d+)\** \|", text["witteveen"], re.M):
        add(fmt, "witteveen", "ZT", rank)
    for dim, rank in re.findall(r"^\| (\d+) \| (\d+) \|", text["lita"], re.M):
        add((dim,) * 3, "lita", "Q", rank)
    for fmt, rank in re.findall(r"schemes/(11x11x11)_r(\d+).npz", text["lita"]):
        add(fmt, "lita", "ZT", rank)
    side = r"\(((?:schemes|oblique|constructions|products|large)/(\d+x\d+x\d+)_(\d+)_(\w+))\)"
    for path, fmt, rank, label in re.findall(side, text["sidebottom"]):
        if max(shape(fmt)) <= 16:
            domain = {
                "integer": "Z",
                "ternary": "ZT",
                "dyadic": "Q",
                "rational": "Q",
                "mod_2_166": "F2",
                "mod_2_167": "F2",
                "55": "Z",
                "ks51": "Z",
                "201": "Q",
            }
            add(fmt, "sidebottom", domain[label], rank, path)
    check(
        {r[3] for r in rows}
        == {
            "lille",
            "digest",
            "perminov",
            "he",
            "mmc",
            "orly",
            "odd",
            "compxed",
            "kim",
            "canli",
            "lita",
            "witteveen",
            "waydelyle",
            "sidebottom",
        },
        "source gap",
    )
    return sorted(rows)


def csv_bytes(header, rows):
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator="\n")
    writer.writerow(header)
    writer.writerows(rows)
    return buf.getvalue().encode()


def combine(directory, evidence, literature):
    by_shape = {d: {} for d in FORMATS}

    def offer(d, column, rank):
        record = by_shape[d]
        record[column] = min(record.get(column, rank), rank)

    if literature:
        with literature.open(encoding="utf-8", newline="") as stream:
            for row in csv.DictReader(stream):
                d = shape([row[k] for k in "mnp"])
                if d in by_shape:
                    for f in FIELDS:
                        if row[f]:
                            evidence.append((*d, "lit", f, int(row[f]), ""))
    # Extra verified witnesses, plus one lower-confidence PR count included
    # conservatively in the public benchmark (see extra/README.md).
    with (HERE / "extra" / "ranks.csv").open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream):
            d = shape([row[k] for k in "mnp"])
            for f in FIELDS:
                if row[f]:
                    evidence.append((*d, "supplement", f, int(row[f]), ""))
    for m, n, p, src, field, rank, _ in evidence:
        d = m, n, p
        if field == "untagged":
            offer(d, src, rank)
            continue
        offer(d, src + "_" + field, rank)
        for f in {"ZT": FIELDS, "Z": FIELDS, "Q": ("Q", "C"), "C": ("C",), "F2": ("F2",)}[field]:
            offer(d, f, rank)
    main = [
        *FIELDS,
        "perminov_ZT",
        "perminov_Z",
        "perminov_Q",
        "lille",
        "digest",
        "he_Q",
        *("mmc_" + f for f in FIELDS),
    ]
    other = sorted(set().union(*(set(v) for v in by_shape.values())) - set(main))
    columns = [*main, *other]
    canonical = []
    all_six = []
    for d, cell in by_shape.items():
        # Require a tagged source at least as good as each untagged Lille bound.
        for src in ("lille", "digest"):
            check(src not in cell or cell["Q"] <= cell[src], f"unresolved untagged rank {src} {d}")
        values = [cell.get(k) for k in columns]
        canonical.append((*d, *values))
        for order in itertools.permutations(range(3)):
            perm = "".join("mnp"[i] for i in order)
            all_six.append((*(d[i] for i in order), *d, perm, *values))
    (directory / "ranks.csv").write_bytes(csv_bytes(["m", "n", "p", *columns], canonical))
    raw = csv_bytes(["m", "n", "p", "lo", "mid", "hi", "order", *columns], all_six)
    (directory / "permutations.csv.gz").write_bytes(gzip.compress(raw, mtime=0))
    print("formats", len(canonical), "ordered tests", len(all_six))
    for f in FIELDS:
        key = "perminov_" + ("Z" if f in ("Z", "F2") else "Q")
        better = [d for d, cell in by_shape.items() if cell[f] < cell[key]]
        print(f, "9x13x16", by_shape[9, 13, 16][f], "strictly below", key, len(better))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--live",
        type=Path,
        metavar="NEW_DIRECTORY",
        help="Resolve HEADs and fetch fresh tables into a new directory",
    )
    mode.add_argument(
        "--refetch",
        action="store_true",
        help="Reproduce source extraction from pinned commits and archived Lille",
    )
    parser.add_argument("--literature", type=Path, default=HERE.parent / "literature" / "ranks.csv")
    args = parser.parse_args()
    directory = args.live or HERE
    if args.live:
        directory.mkdir(parents=True, exist_ok=False)
    primary = directory / "extracted.csv.gz"
    if args.live or args.refetch:
        evidence = extract(fetch(directory, args.live is not None))
        raw = csv_bytes(["m", "n", "p", "source", "field", "rank", "ref"], evidence)
        if args.live:
            primary.write_bytes(gzip.compress(raw, mtime=0))
        else:
            check(raw == gzip.decompress(primary.read_bytes()), "pin extraction mismatch")
    else:
        with gzip.open(primary, "rt", newline="", encoding="utf-8") as stream:
            evidence = [
                (
                    int(r["m"]),
                    int(r["n"]),
                    int(r["p"]),
                    r["source"],
                    r["field"],
                    int(r["rank"]),
                    r["ref"],
                )
                for r in csv.DictReader(stream)
            ]
    check(args.literature.is_file(), f"Missing supplementary source {args.literature}")
    combine(directory, evidence, args.literature)


if __name__ == "__main__":
    main()
