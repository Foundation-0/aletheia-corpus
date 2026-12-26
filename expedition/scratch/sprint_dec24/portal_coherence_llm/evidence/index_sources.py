"""Inventory complete main blobs and unique source/documentation blobs at all branch tips."""

import ast
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parent / "repo"
TEXT_EXTS = {".py", ".rs", ".cpp", ".sh", ".md", ".yaml", ".yml", ".toml", ".patch", ".txt", ".cff", ".lean"}
NUMERIC = re.compile(r"(?<![A-Za-z_])(?:\d+\.\d*|\.\d+|\d+)(?:[eE][+-]?\d+)?|[×√≈≤≥]|\\(?:frac|lambda|sum|sqrt)")
GUARD = re.compile(
    r"\b(?:assert|raise|clamp\w*|clip\w*|eps\w*|threshold|tol\w*|isfinite|nan_to_num|"
    r"softmax|logsumexp|linalg|saturat\w*|guards?|floor|ceil)\b", re.I
)
CONTROL = re.compile(
    r"\b(?:pre[- ]?reg\w*|placebo|decoys?|controls?|falsif\w*|permutation|"
    r"mcnemar|binomial|null|paired|bootstrap|random|hold[- ]?out|baseline|p_value|"
    r"p[- ]?value|seeds?|error bars?)\b", re.I
)
URL = re.compile(r"https?://[^\s)\]>}`'\"|]+")
ARXIV = re.compile(r"arXiv:\s*(\d{4}\.\d{4,5}(?:v\d+)?)", re.I)


def write_json(stream, obj):
    stream.write(json.dumps(obj, ensure_ascii=False, separators=(",", ":")) + "\n")


def module_symbols(data, path):
    if Path(path).suffix == ".py":
        try:
            root = ast.parse(data, filename=path)
        except (SyntaxError, ValueError) as error:
            return [{"parse_error": str(error)}]
        kinds = (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)
        return sorted([(n.lineno, n.end_lineno, type(n).__name__, n.name)
                       for n in ast.walk(root) if isinstance(n, kinds)])
    return []


def receipt_summary(data):
    value = json.loads(data)
    counts = Counter()
    stack = [value]
    while stack:
        x = stack.pop()
        counts[type(x).__name__] += 1
        if isinstance(x, dict):
            stack.extend(x.values())
        elif isinstance(x, list):
            stack.extend(x)
        elif isinstance(x, float) and (x != x or x in (float("inf"), -float("inf"))):
            counts["nonfinite"] += 1
    return dict(counts)


def main():
    branches = {b["name"]: b["commit"]["sha"]
                for page in json.loads((HERE / "branches.json").read_text()) for b in page}
    objects = defaultdict(list)
    for branch, commit in branches.items():
        tree = json.loads((HERE / "trees" / f"{commit}.json").read_text())
        if tree["truncated"]:
            raise ValueError(f"truncated tree: {branch}")
        for r in tree["tree"]:
            path = r["path"]
            if r["type"] == "blob" and (branch == "main" or
                                        Path(path).suffix in TEXT_EXTS or
                                        Path(path).name in ("LICENSE",)):
                objects[r["sha"]].append((branch, path, r["size"]))
    reader = subprocess.Popen(["git", "cat-file", "--batch"], cwd=REPO,
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    summary = Counter()
    links = defaultdict(set)
    with (HERE / "source-inventory.jsonl").open("w") as inventory, (
        HERE / "line-audit-index.jsonl"
    ).open("w") as ledger, (HERE / "branch-documents.tsv").open("w") as docs:
        for sha, members in sorted(objects.items()):
            reader.stdin.write((sha + "\n").encode())
            reader.stdin.flush()
            header = reader.stdout.readline().decode().strip().split()
            if header[:2] != [sha, "blob"] or len(header) != 3:
                raise ValueError(f"bad blob header: {header}")
            size = int(header[2])
            data = reader.stdout.read(size)
            if any(size != row[2] for row in members) or len(data) != size or reader.stdout.read(1) != b"\n":
                raise ValueError(f"blob length failed: {sha}")
            if hashlib.sha1(f"blob {size}\0".encode() + data).hexdigest() != sha:
                raise ValueError(f"blob object digest failed: {sha}")
            default = [(b, p) for b, p, _ in members if b == "main"]
            branch, path = (default or [(b, p) for b, p, _ in members])[0]
            record = {
                "git_blob": sha, "sha256": hashlib.sha256(data).hexdigest(), "bytes": size,
                "memberships": [(b, p) for b, p, _ in members],
            }
            summary["main_paths"] += len(default)
            summary["unique_blobs"] += 1
            summary["bytes_read"] += size
            try:
                decoded = data.decode("utf-8")
                if "\0" in decoded:
                    raise UnicodeError("nul in file")
            except UnicodeError:
                record["type"] = "binary"
                summary["binary"] += 1
                write_json(inventory, record)
                continue
            lines = decoded.splitlines()
            summary["lines"] += len(lines)
            summary["main_text_lines"] += len(default) * len(lines)
            summary["text_blobs"] += 1
            record["lines"] = len(lines)
            record["symbols"] = module_symbols(data, path)
            if Path(path).suffix == ".json":
                try:
                    record["json_counts"] = receipt_summary(data)
                except ValueError as error:
                    record["json_parse_error"] = str(error)
            write_json(inventory, record)
            for i, line in enumerate(lines, 1):
                kinds = [name for name, pat in (("numeric", NUMERIC), ("guard", GUARD), ("control", CONTROL))
                         if pat.search(line)]
                if kinds:
                    write_json(ledger, [sha, i, kinds])
                    summary.update(kinds)
                for u in URL.findall(line):
                    links[u.rstrip(".,;:!")].add(f"{branch}:{path}:{i}")
                for arxiv in ARXIV.findall(line):
                    links[f"https://arxiv.org/abs/{arxiv}"].add(f"{branch}:{path}:{i}")
                if path.endswith(".md") and branch != "main" and line.startswith("# "):
                    print(sha, branch, path, i, line[2:], sep="\t", file=docs)
    reader.stdin.close()
    if reader.wait():
        raise RuntimeError("git cat-file failed")
    with (HERE / "outbound.jsonl").open("w") as out:
        for url, sources in sorted(links.items()):
            write_json(out, {"url": url, "sources": sorted(sources)})
    summary["outbound_urls"] = len(links)
    (HERE / "source-summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
