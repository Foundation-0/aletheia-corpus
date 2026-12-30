"""Rebuild the CPU partition witness from the pinned offline source artifacts."""
import base64
import gzip
import hashlib
import json
import os
from collections import defaultdict
from pathlib import Path

import pyarrow.parquet as parquet
from tokenizers import Tokenizer

HERE = Path(__file__).resolve().parent
COMMON = HERE.parent
HUB = Path("[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub")
MANIFESTS = (
    "stage1.json", "stage1_v1_1.json", "blueprint_a/stage1_a.json",
    "blueprint_c/stage1_c.json", "blueprint_c/stage1_c_v1_1.json",
    "blueprint_a2/stage1_a2.json", "blueprint_a2/stage1_a2_v1_1.json",
    "alternatives.json", "checks/normal.json", "studies/gsm.json", "studies/arc.json",
    "studies/web.json",
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def canonical(data):
    return json.dumps(data, sort_keys=True, allow_nan=False, separators=(",", ":")) + "\n"


def require(ok, why):
    if not ok:
        raise ValueError(why)


def grams(raw):
    return {raw[i:i + 64] for i in range(len(raw) - 63)}


def cache_rows(path, columns, reverse=False):
    if str(path).endswith(".gz"):
        require(not reverse, "reverse gzip scan is unsupported")
        with gzip.open(path, "rt", encoding="utf8") as stream:
            for i, line in enumerate(stream):
                yield i, json.loads(line)
    else:
        rows = parquet.read_table(path, columns=columns, use_threads=False).to_pylist()
        order = range(len(rows) - 1, -1, -1) if reverse else range(len(rows))
        for i in order:
            yield i, rows[i]


def prior_pool(plan, limit):
    require(file_hash(plan["path"]) == plan["sha256"], f"source pin drift: {plan['path']}")
    rows = {}
    for i, record in cache_rows(plan["path"], [plan["field"]], plan["order"] == "reverse"):
        raw = record[plan["field"]].encode("utf8")
        gap = len(raw) - plan["width"]
        if gap >= 0:
            start = {"prefix": 0, "center": gap // 2, "suffix": gap}[plan["cut"]]
            rows.setdefault(raw[start:start + plan["width"]], i)
            if len(rows) == limit:
                break
    return list(rows.items())


def prior_partitions(manifest):
    b = manifest["stage1.json"]
    a = manifest["blueprint_a/stage1_a.json"]
    c = manifest["blueprint_c/stage1_c.json"]
    c11 = manifest["blueprint_c/stage1_c_v1_1.json"]
    a2 = manifest["blueprint_a2/stage1_a2.json"]
    a211 = manifest["blueprint_a2/stage1_a2_v1_1.json"]
    alt, b_receipt = manifest["alternatives.json"], manifest["checks/normal.json"]
    require(b["train"] == manifest["stage1_v1_1.json"]["train"] == a["train"] == c["train"]
            == c11["train"] == a2["train"] == a211["train"], "prior WikiText plan mismatch")
    require(a["studies"] == alt["arms"]["A"] and c["studies"] == c11["studies"] == alt["arms"]["C"]
            and a2["studies"] == a211["studies"], "prior versions disagree on locked study rows")
    require(b["studies"] == manifest["stage1_v1_1.json"]["studies"], "B versions disagree")
    prior, used = {}, defaultdict(set)

    def record(name, selections, expected):
        windows = [raw for raw, *_ in selections]
        require(digest(b"".join(windows)) == expected, f"{name}: prior bytes differ from lock")
        prior[name] = windows
        for _, path, row in selections:
            used[path].add(row)

    wt = b["train"]
    wiki = prior_pool(wt, wt["count"])
    require(len(wiki) == wt["count"], "prior WikiText row count")
    record("prior_WT_train_union", [(raw, wt["path"], i) for raw, i in wiki],
           b_receipt["inputs"]["train"]["selected"])
    for name in ("gsm", "arc", "web"):
        plan = manifest[f"studies/{name}.json"]
        path = plan["path"]
        require(file_hash(COMMON / f"studies/{name}.json") == b["studies"][name], "B study plan drift")
        lock = a2["studies"][name]
        picks = lock["picks"]
        cap = max([p["index"] for p in picks if p["artifact"] == plan["sha256"]]
                  + a["studies"][name]["indices"] + c["studies"][name]["indices"]) + 1
        pool = [(raw, path, i) for raw, i in prior_pool(plan, cap)]
        record(f"B_{name}", pool[:plan["count"]], b_receipt["inputs"][name]["selected"])
        for version, config in (("A1", a), ("C", c)):
            entry = config["studies"][name]
            require(entry["artifact"] == plan["sha256"] and entry["input_plan"] == b["studies"][name],
                    f"{version}/{name}: source drift")
            record(f"{version}_{name}", [pool[i] for i in entry["indices"]], entry["selected"])
        sources = {plan["sha256"]: pool}
        if "supplement" in lock:
            extra = lock["supplement"]
            sources[extra["sha256"]] = [(raw, extra["path"], i) for raw, i in prior_pool(extra, None)]
        rows = [sources[p["artifact"]][p["index"]] for p in picks]
        require(all(digest(raw) == pick["sha256"] for (raw, *_), pick in zip(rows, picks, strict=True)),
                f"A2/{name}: individual row hash mismatch")
        record(f"A2_{name}", rows, lock["selected"])
    return prior, used


def source(root, revision, artifact, formatter):
    cache = HUB / ("datasets--" + root.replace("/", "--")) / "snapshots" / revision / artifact
    return dict(root=root, revision=revision, path=str(cache), formatter=formatter,
                sha256=file_hash(cache))


def formatted(record, formatter):
    if formatter == "text":
        return record["text"]
    if formatter == "gsm":
        return record["question"] + "\n" + record["answer"]
    choices = record["choices"]
    options = [f"{label}. {content}" for label, content in zip(choices["label"], choices["text"], strict=True)]
    return "\n".join([record["question"], *options, record["answerKey"]])


def choose(sources, count, tokenizer, sealed, used, *, full_scan):
    picks, raw_rows, token_rows, counts, local = [], [], [], [], set()
    for src in sources:
        path, formatter = src["path"], src["formatter"]
        columns = {"text": ["text"], "gsm": ["question", "answer"],
                   "arc": ["question", "choices", "answerKey"]}[formatter]
        stat = dict(artifact=src["sha256"], scanned=0, previously_used=0, short=0, overlap=0,
                    eligible=0, selected=0, exhaustive=True)
        for index, row in cache_rows(path, columns):
            stat["scanned"] += 1
            if index in used[path]:
                stat["previously_used"] += 1
                continue
            text = formatted(row, formatter)
            # Cheap screen before tokenizing. This also covers text outside the selected prefix.
            if not grams(text.encode()).isdisjoint(sealed):
                stat["overlap"] += 1
                continue
            encoded = tokenizer.encode(text, add_special_tokens=False)
            if len(encoded.ids) < 128:
                stat["short"] += 1
                continue
            stat["eligible"] += 1
            # Offsets are character spans. Include entire source characters crossed by token 128.
            raw = text[:max(end for _, end in encoded.offsets[:128])].encode()
            raw_grams = grams(raw)
            if len(picks) < count and raw_grams.isdisjoint(local):
                local.update(raw_grams)
                raw_rows.append(raw)
                token_rows.append(encoded.ids[:128])
                picks.append(dict(source=src["sha256"], raw_index=index, raw_sha256=digest(raw)))
                stat["selected"] += 1
            if len(picks) == count and not full_scan:
                stat["exhaustive"] = False
                break
        counts.append(stat)
        if len(picks) == count:
            break
    return picks, raw_rows, token_rows, counts


def main():
    require(os.environ.get("CUDA_VISIBLE_DEVICES") == "", "hide CUDA before locking")
    manifest = {path: json.loads((COMMON / path).read_bytes()) for path in MANIFESTS}
    prior, used = prior_partitions(manifest)
    prior_cfg = {name: dict(rows=len(rows), raw_sha256=digest(b"".join(rows))) for name, rows in prior.items()}
    old = set()
    for name, rows in prior.items():
        current = set().union(*(grams(raw) for raw in rows))
        require(current.isdisjoint(old), f"prior overlap: {name}")
        old.update(current)
    a = manifest["blueprint_a/stage1_a.json"]
    tokenizer_path = Path(a["base"]["snapshot"]) / "tokenizer.json"
    require(file_hash(tokenizer_path) == a["base"]["sha256"]["tokenizer.json"], "tokenizer pin drift")
    tokenizer = Tokenizer.from_file(str(tokenizer_path))
    wiki = "b08601e04326c79dfdd32d625aee71d232d685c3"
    arc = "210d026faf9955653af8916fad021475a3f00453"
    gsm = "740312add88f781978c0658806c59bc2815b9866"
    c4 = "1588ec454efa1a09f29cd18ddd04fe05fc8653a2"
    candidates = {
        "cal": [source("Salesforce/wikitext", wiki, "wikitext-2-raw-v1/validation-00000-of-00001.parquet", "text")],
        "gsm": [source("openai/gsm8k", gsm, "main/test-00000-of-00001.parquet", "gsm"),
                source("openai/gsm8k", gsm, "main/train-00000-of-00001.parquet", "gsm")],
        "arc": [source("allenai/ai2_arc", arc, f"ARC-Challenge/{split}-00000-of-00001.parquet", "arc")
                for split in ("test", "validation")],
        "wiki": [source("Salesforce/wikitext", wiki, "wikitext-2-raw-v1/test-00000-of-00001.parquet", "text")],
        "web": [source("allenai/c4", c4, "en/c4-validation.00000-of-00008.json.gz", "text")],
    }
    locks, payload, scan = {}, {}, {}
    for name, sources in candidates.items():
        if name == "wiki" and "arc" in locks:
            continue
        count = 32 if name == "cal" else 96
        picks, rows, tokens, scan[name] = choose(
            sources, count, tokenizer, old, used, full_scan=name in ("arc", "gsm"))
        if name == "arc" and len(picks) < count:
            continue
        require(len(picks) == count, f"{name}: only {len(picks)} clean rows")
        old.update(set().union(*(grams(raw) for raw in rows)))
        token_bytes = b"".join(i.to_bytes(4, "little") for row in tokens for i in row)
        lock = dict(rows=count, raw_sha256=digest(b"".join(rows)), tokens_sha256=digest(token_bytes),
                    picks=picks, sources=[s for s in sources if s["sha256"] in {p["source"] for p in picks}],
                    bootstrap_seed={"cal": 420, "gsm": 42001, "arc": 42002, "wiki": 42002, "web": 42003}[name])
        lock["lock_sha256"] = digest(canonical(lock).encode())
        locks[name] = lock
        payload[name] = dict(raw=[base64.b64encode(raw).decode() for raw in rows], tokens=tokens)
    witness = dict(prior={name: base64.b64encode(b"".join(rows)).decode() for name, rows in prior.items()},
                   selected=payload)
    witness_bytes = gzip.compress(canonical(witness).encode(), compresslevel=6, mtime=0)
    (HERE / "partitions_d.json.gz").write_bytes(witness_bytes)
    source_pins = {item["path"]: item["sha256"] for sources in candidates.values() for item in sources}
    for plan in [manifest["stage1.json"]["train"], *[manifest[f"studies/{n}.json"] for n in ("arc", "gsm", "web")]]:
        source_pins[plan["path"]] = plan["sha256"]
    result = dict(artifact="partitions_d.json.gz", artifact_sha256=digest(witness_bytes), prior=prior_cfg,
                  manifest_sha256={path: file_hash(COMMON / path) for path in MANIFESTS},
                  sources=source_pins, selected=locks, screening=scan, overlap_64bytes=0,
                  heldout=[name for name in locks if name != "cal"])
    print(canonical(result), end="")


if __name__ == "__main__":
    main()
