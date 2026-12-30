"""Rebuild and check the offline, source-indexed partition witness."""
import argparse
import base64
import gzip
import importlib.util
from itertools import zip_longest
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common_e import BASE, CFG, HERE, canonical, digest, offline, read_json, require, verify_file


def grams(raw):
    return {raw[i:i + 64] for i in range(len(raw) - 63)}


def historical_pool():
    import json

    history = CFG["data"]
    root = HERE.parent
    for name, sha in history["historical"].items():
        verify_file(root / name, sha)
    for name, sha in history["historical_sources"].items():
        verify_file(name, sha)
    script = root / "blueprint_d/lock_partitions_d.py"
    spec = importlib.util.spec_from_file_location("lock_partitions_d", script)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    manifests = {name: read_json(root / name) for name in module.MANIFESTS}
    prior, used = module.prior_partitions(manifests)
    previous = read_json(root / "blueprint_d/stage1_d.json")["data"]
    witness = json.loads(gzip.decompress((root / "blueprint_d/partitions_d.json.gz").read_bytes()))
    require(set(prior) == set(previous["prior"]), "Blueprint D prior names drift")
    for name, rows in prior.items():
        require(digest(b"".join(rows)) == previous["prior"][name]["raw_sha256"],
                f"verified prior lock drift: {name}")
    for name, lock in previous["selected"].items():
        raw = [base64.b64decode(row, validate=True) for row in witness["selected"][name]["raw"]]
        require(len(raw) == lock["rows"] and digest(b"".join(raw)) == lock["raw_sha256"], f"D/{name} bytes")
        by_source = {source["sha256"]: source["path"] for source in lock["sources"]}
        for row, pick in zip(raw, lock["picks"], strict=True):
            require(digest(row) == pick["raw_sha256"], f"D/{name} pick drift")
            used[by_source[pick["source"]]].add(pick["raw_index"])
        prior[f"D_{name}"] = raw
    summary = {name: {"rows": len(rows), "raw_sha256": digest(b"".join(rows))}
               for name, rows in prior.items()}
    sealed = set().union(*(grams(raw) for rows in prior.values() for raw in rows))
    return sealed, used, summary


def iter_source(source):
    import json
    import pyarrow.parquet as parquet

    path = source["path"]
    if path.endswith(".json.gz"):
        with gzip.open(path, "rt", encoding="utf8") as stream:
            for line in stream:
                yield json.loads(line)
    else:
        file = parquet.ParquetFile(path)
        for batch in file.iter_batches(use_threads=False):
            yield from batch.to_pylist()


def arc_fields(record):
    items = zip(record["choices"]["label"], record["choices"]["text"], strict=True)
    choices = [(str(label), value) for label, value in items]
    labels = "ABCDE"[:len(choices)]
    require(1 < len(choices) <= 5, "unsupported ARC choice geometry")
    keys = [label for label, _ in choices]
    require(len(set(keys)) == len(keys) and record["answerKey"] in keys, "invalid ARC answer key")
    return choices, labels, keys


def material(record, kind, tokenizer):
    if kind == "math":
        return (record["question"] + "\n" + record["answer"]).encode()
    if kind == "sci":
        choices, _, _ = arc_fields(record)
        return "\n".join([record["question"], *(f"{label}. {text}" for label, text in choices),
                           record["answerKey"]]).encode()
    if kind == "code":
        return "\n".join([record["text"], record["code"], record["test_setup_code"],
                           *record["test_list"], *record["challenge_test_list"]]).encode()
    encoded = tokenizer.encode(record["text"], add_special_tokens=False)
    width = CFG["data"]["gen_tokens"]
    if len(encoded.ids) < width:
        return None
    return record["text"][:max(end for _, end in encoded.offsets[:width])].encode()


def build():
    from tokenizers import Tokenizer

    offline(cpu=True)
    cfg = CFG["data"]
    tokenizer_path = BASE / "tokenizer.json"
    verify_file(tokenizer_path, CFG["base"]["sha256"]["tokenizer.json"])
    tokenizer = Tokenizer.from_file(str(tokenizer_path))
    sealed, used, prior = historical_pool()
    parts, counts, source_sha = {}, {}, {}
    sources = cfg["sources"]
    for name, source in sources.items():
        source_sha[name] = verify_file(source["path"], source["sha256"])
    for name in cfg["partition_order"]:
        picks, added, local, scans = [], set(), set(), []
        for *members, wanted in cfg["plan"][name]:
            group_picks, stat = [], dict(sources=members, wanted=wanted, scanned=0, short=0,
                                         previously_used=0, overlap=0, duplicate=0)
            pools = [enumerate(iter_source(sources[key])) for key in members]
            for group in zip_longest(*pools):
                for key, item in zip(members, group, strict=True):
                    if item is None or len(group_picks) == wanted:
                        continue
                    index, record = item
                    stat["scanned"] += 1
                    path = sources[key]["path"]
                    if index in used[path]:
                        stat["previously_used"] += 1
                        continue
                    raw = material(record, sources[key]["kind"], tokenizer)
                    if raw is None:
                        stat["short"] += 1
                        continue
                    raw_grams = grams(raw)
                    if not sealed.isdisjoint(raw_grams):
                        stat["overlap"] += 1
                        continue
                    sha = digest(raw)
                    if sha in local:
                        stat["duplicate"] += 1
                        continue
                    local.add(sha)
                    added.update(raw_grams)
                    used[path].add(index)
                    group_picks.append(dict(source=key, index=index, raw_sha256=sha))
                if len(group_picks) == wanted:
                    break
            picks.extend(group_picks)
            scans.append(dict(stat, selected=len(group_picks)))
        require(sealed.isdisjoint(added), f"{name}: partition leaks a 64-byte raw substring")
        require(all(stat["selected"] == stat["wanted"] for stat in scans), f"{name}: short clean pool {scans}")
        sealed.update(added)
        parts[name] = picks
        counts[name] = scans
    return dict(complete=True, prior=prior, screening=counts, partitions=parts,
                source_sha256=source_sha, overlap_64bytes=0)


def records(witness, partition):
    """Read only the partition the worker was asked to use."""
    sources = CFG["data"]["sources"]
    picks = witness["partitions"][partition]
    wanted = {}
    for pick in picks:
        wanted.setdefault(pick["source"], set()).add(pick["index"])
    chosen = {}
    for key, indices in wanted.items():
        for index, row in enumerate(iter_source(sources[key])):
            if index in indices:
                chosen[key, index] = row
                if index == max(indices):
                    break
    return [chosen[pick["source"], pick["index"]] for pick in picks]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write deterministic witness")
    args = parser.parse_args()
    receipt = build()
    data = gzip.compress(canonical(receipt), compresslevel=6, mtime=0)
    path = HERE / "partitions_e.json.gz"
    if args.write:
        temp = path.with_suffix(".tmp")
        temp.write_bytes(data)
        temp.replace(path)
    else:
        require(data == path.read_bytes(), "offline rebuild differs from locked witness")
    print(canonical(dict(complete=receipt["complete"], overlap_64bytes=receipt["overlap_64bytes"],
                         historical_locks=len(receipt["prior"]),
                         counts={key: len(value) for key, value in receipt["partitions"].items()},
                         sha256=digest(data))).decode(), end="")


if __name__ == "__main__":
    main()
