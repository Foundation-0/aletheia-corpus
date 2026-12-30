"""Read public rank metadata only. No upstream program or serialized Python object is run."""
import argparse
import ast
import csv
from hashlib import sha256
from itertools import product
import json
import os
from pathlib import Path
import pickletools
import re
import struct
import subprocess
import tarfile
import zipfile

os.environ["CUDA_VISIBLE_DEVICES"] = ""
BASE = Path(__file__).resolve().parent
RAW = "https://raw.githubusercontent.com/"
AT = RAW + "google-deepmind/alphatensor/1949163da3bef7e3eb268a3ac015fd1c2dbfc767/"
MF = RAW + "tungsten-lang/metaflip-gf2/4c7404ca79fab43ea9176ea944e75ccab6023093/"
CP = RAW + "compxed/fmm-4x4x6/bb89c263f8e9908cbdce665dfc9e29af4e238a76/"
URLS = {
    **{f: RAW + "Yamato-Arai/adap/fe7b20408a329815c0431115b5d1861f2b564a65/data/" + f
       for f in ("455_73.m", "555_94.m")},
    "putumbaka.csv": RAW + "sriputumbaka/fmm-verified-table/30949b89f4a3ceae27c549c12119aa211441b551/table.csv",
    "factorizations_r.npz": AT + "algorithms/factorizations_r.npz",
    "factorizations_f2.npz": AT + "algorithms/factorizations_f2.npz",
    "sota.py": AT + "recombination/sota.py",
    "alphaevolve.ipynb": RAW + "google-deepmind/alphaevolve_results/4226acbf237ff9ad10ba7673a2af127a2d8a5971/mathematical_results.ipynb",
    "mkauers.tgz": "https://codeload.github.com/mkauers/matrix-multiplication/tar.gz/12c26b29a5458e173813911fb4f2c2865fba841e",
    "metaflip.json": MF + "matmulcatalog-index.json",
    "metaflip.tsv": MF + "index.tsv",
    "compxed-index.json": CP + "matmulcatalog-index.json",
    "grouped_reference.csv": CP + "catalogue/grouped_reference.csv",
    "grouped_plan.json": CP + "construction/grouped_plan.json",
    "GROUPED.md": CP + "GROUPED.md",
    **{i + ".pdf": "https://arxiv.org/pdf/" + i for i in (
        "2312.16960v2", "2506.13131v1", "2511.20317v2", "2606.02480v2", "2609.17533v2"
    )},
}
FIELDS = {"Z": ["Z", "Q", "F2", "C"], "Q": ["Q", "C"], "F2": ["F2"], "C": ["C"]}
OBS = {}


def add(source, dims, field, rank):
    shape = tuple(sorted(int(i) for i in dims))
    rank = int(rank)
    if len(shape) != 3 or shape[0] < 2 or rank < 1:
        raise ValueError((source, shape, rank))
    if max(shape) > 16:
        return
    key = (source, *shape, field)
    OBS[key] = min(OBS.get(key, rank), rank)


def fetch(where):
    manifest = {}
    expected = BASE / "pins.json"
    old = json.loads(expected.read_text()) if expected.exists() else {}
    where.mkdir(parents=True, exist_ok=True)
    for name, url in URLS.items():
        path = where / name
        if not path.exists():
            data = subprocess.check_output(["curl", "-fsSL", "--retry", "3", url])
            path.write_bytes(data)
        else:
            data = path.read_bytes()
        manifest[name] = {"url": url, "bytes": len(data), "sha256": sha256(data).hexdigest()}
        if name in old and manifest[name] != old[name]:
            raise ValueError(f"pin mismatch for {name}")
    expected.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")


def alphatensor(path, binary):
    # For the object arrays, inspect pickle opcodes without reconstructing objects.
    with zipfile.ZipFile(path) as archive:
        if len(archive.namelist()) != (20 if binary else 93):
            raise ValueError("AlphaTensor inventory")
        for filename in archive.namelist():
            a, b, c = map(int, filename[:-4].split(","))
            words = a*b + b*c + c*a
            buf = archive.read(filename)
            if buf[:8] != b"\x93NUMPY\x01\x00":
                raise ValueError("unexpected NPY version")
            hdr = 10 + int.from_bytes(buf[8:10], "little")
            kind = ast.literal_eval(buf[10:hdr].decode())["descr"].lstrip("<")
            if kind == "|O":
                ops = list(pickletools.genops(buf[hdr:]))
                kinds = {arg for op, arg, _ in ops if op.name == "BINUNICODE" and arg in ("i4", "i8", "f8")}
                if len(kinds) != 1:
                    raise ValueError(filename)
                kind = kinds.pop()
                parts = [arg for op, arg, _ in ops if op.name in ("BINBYTES", "SHORT_BINBYTES") and len(arg) > 1]
                if len(parts) != 3:
                    raise ValueError(filename)
            else:
                parts = [buf[hdr:]]
            if kind not in ("i4", "i8", "f8"):
                raise ValueError(kind)
            rank, extra = divmod(sum(map(len, parts)), words*int(kind[1]))
            if extra or (len(parts) == 3 and sorted(map(len, parts)) != sorted(rank*int(kind[1])*x for x in (a*b, b*c, c*a))):
                raise ValueError(filename)
            field = "F2" if binary else "Z"
            if kind == "f8":
                # IEEE-754 magnitudes decoded as integer bit patterns, never approximated.
                magnitudes = {v & ((1 << 63)-1) for d in parts for (v,) in struct.iter_unpack("<Q", d)}
                integer = {0, 0x3ff0000000000000, 0x4000000000000000, 0x4008000000000000}
                fractional = {0x3fe0000000000000, 0x3fc0000000000000}
                if binary or not magnitudes <= integer | fractional:
                    raise ValueError(filename)
                field = "Q" if magnitudes & fractional else "Z"
            add("AlphaTensor-f2" if binary else "AlphaTensor-r", (a, b, c), field, rank)


def known_files(d):
    for row in csv.DictReader((d/"putumbaka.csv").read_text().splitlines()):
        for field in ("Z", "Q"):
            add("Putumbaka", row["format"].split("x"), field, row[field])
    for row in csv.DictReader((d/"metaflip.tsv").read_text().splitlines(), delimiter="\t"):
        add("MetaFlip", row["shape"].split("x"), "F2", row["rank"])
    for row in json.loads((d/"metaflip.json").read_bytes())["schemes"]:
        add("MetaFlip", row["format"], row["class"].replace("ZT", "Z"), row["rank"])
    for binary in (True, False):
        alphatensor(d/("factorizations_f2.npz" if binary else "factorizations_r.npz"), binary)
    notebook = json.loads((d/"alphaevolve.ipynb").read_bytes())
    types = {}
    for cell in notebook["cells"]:
        text = "".join(cell["source"])
        data = re.search(r"decomposition_(\d{3})\s*=", text)
        if data:
            types[data[1]] = "C" if ".j" in text else ("Q" if "0.5" in text else "Z")
        verify = re.search(r"n = (\d+)\nm = (\d+)\np = (\d+)\nrank = (\d+)", text)
        if verify:
            dims = verify.groups()[:3]
            add("AlphaEvolve-notebook", dims, types["".join(dims)], verify[4])
    with tarfile.open(d/"mkauers.tgz", "r:gz") as archive:
        for entry in archive:
            if not entry.name.endswith(".exp"):
                continue
            _, folder, name = entry.name.split("/")
            shape = folder if folder != "structured" else (name.split("-")[1] if "-" in name else name[:3])
            data = archive.extractfile(entry).read().decode()
            lines = data.splitlines()
            if any(not all(letter in ln for letter in "abc") for ln in lines):
                raise ValueError(name)
            kind = "F2" if ".mod2." in name else ("Q" if "/" in data else "Z")
            add("Kauers", shape, kind, len(lines))
            # All denominators in these odd-denominator formulas are units mod 2.
            divisors = re.findall(r"/\s*(\d+)", data)
            if kind == "Q" and len(divisors) == data.count("/") and all(int(q)%2 for q in divisors):
                add("Kauers", shape, "F2", len(lines))


def pdf_text(path):
    return subprocess.check_output(["pdftotext", "-q", "-layout", str(path), "-"]).decode()


def papers(d):
    page = pdf_text(d/"2506.13131v1.pdf").split("Full table of results.")[1].split("Table 3 |")[0]
    rows = re.findall(r"⟨(\d+), (\d+), (\d+)⟩\s+\d+\s+\[[\d, ]+\]\s+(\d+)", page)
    if len(rows) != 54:
        raise ValueError("AlphaEvolve Table 3")
    for *dims, rank in rows:
        add("AlphaEvolve-T3", dims, "C", rank)
    page = pdf_text(d/"2511.20317v2.pdf").split("Table 3: New discoveries")[1].split("Table 4:")[0]
    rows = re.findall(r"\((\d+), (\d+), (\d+)\)\s+(?:\d+|\?)\s+(\d+)", page)
    if len(rows) != 30:
        raise ValueError("Perminov Table 3")
    for *dims, rank in rows:
        add("Perminov-2511-T3", dims, "F2", rank)
    page = pdf_text(d/"2606.02480v2.pdf").split("Table 2: Improved ranks")[1].split("Table 3:")[0]
    if not re.search(r"9 × 13 × 16\s+1183\s+1167\s+ZT", page):
        raise ValueError("Perminov Table 2")
    add("Perminov-2606-T2-target", (9, 13, 16), "Z", 1167)
    if "using 245 multiplications" not in pdf_text(d/"2609.17533v2.pdf"):
        raise ValueError("Medley et al.")
    add("Medley", (7, 7, 7), "F2", 245)
    page = pdf_text(d/"2312.16960v2.pdf").split("Table 1: Comparison")[1]
    rows = re.findall(r"^  \((\d), (\d), (\d)\) +\[\d+\] +\d+ +\d+ +\d+ +[–\d]+ +(\d+)", page, re.M)
    if len(rows) != 20:
        raise ValueError("Arai Table 1")
    for *dims, rank in rows:
        add("Arai", dims, "F2", rank)
    for name in ("455_73.m", "555_94.m"):
        a,b,c = map(int, name[:3])
        rows = json.loads((d/name).read_text().replace("{", "[").replace("}", "]"))
        residual = {(i,j,j,k,k,i) for i,j,k in product(range(a), range(b), range(c))}
        for term in rows:
            factors = []
            for matrix, (h,w) in zip(term, ((a,b),(b,c),(c,a)), strict=True):
                if len(matrix) != h or any(len(row) != w or set(row)-{0,1} for row in matrix):
                    raise ValueError(name)
                factors.append([(i,j) for i,row in enumerate(matrix) for j,x in enumerate(row) if x])
            for x,y,z in product(*factors):
                residual.symmetric_difference_update((x + y + z,))
        if residual or OBS[("Arai",a,b,c,"F2")] != len(rows):
            raise ValueError(name)


def write_tables():
    minima = {}
    with (BASE/"observations.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(("source", "m", "n", "p", "domain", "rank"))
        for key, rank in sorted(OBS.items()):
            w.writerow((*key, rank))
            source, a, b, c, domain = key
            row = minima.setdefault((a,b,c), {})
            for field in FIELDS[domain]:
                row[field] = min(rank, row.get(field, rank))
    if len(minima) != 680:
        raise ValueError("coverage")
    with (BASE/"ranks.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(("m", "n", "p", *FIELDS))
        for dims, row in sorted(minima.items()):
            w.writerow((*dims, *(row.get(field, "") for field in FIELDS)))
    print(f"{len(OBS)} source/format/domain minima, {len(minima)} formats")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, help="Re-fetch pinned URLs into this directory and extract tables")
    args = parser.parse_args()
    if args.cache:
        fetch(args.cache)
        known_files(args.cache)
        papers(args.cache)
    else:
        with (BASE/"observations.csv").open() as f:
            for row in csv.DictReader(f):
                add(row["source"], (row["m"], row["n"], row["p"]), row["domain"], row["rank"])
    write_tables()
