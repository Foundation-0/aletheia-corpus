"""Freeze local public corpus windows with offline tokenizer access only."""
import hashlib
import json
from pathlib import Path
import re
import struct

ROOT = Path(__file__).resolve().parent
HUB = Path.home() / ".cache/huggingface/hub"
REVISION = "989aa7980e4cf806f80c7fef2b1adb7bc71aa306"
SNAPSHOT = HUB / "models--Qwen--Qwen2.5-1.5B-Instruct/snapshots" / REVISION
WIKI_REVISION = "b08601e04326c79dfdd32d625aee71d232d685c3"
WIKI = (HUB / "datasets--Salesforce--wikitext/snapshots" / WIKI_REVISION
        / "wikitext-2-raw-v1/train-00000-of-00001.parquet")
STDLIB = Path("[REDACTED_SECRET:unix_home_path]/.local/share/uv/python/cpython-3.12.16-linux-x86_64-gnu/lib/python3.12")
MODEL_BYTES = 3087467144
EXPECTED = dict(model_type="qwen2", num_hidden_layers=28, hidden_size=1536,
                num_attention_heads=12, num_key_value_heads=2,
                tie_word_embeddings=True, vocab_size=151936, torch_dtype="bfloat16")
WINDOW = 256


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    return (json.dumps(value, allow_nan=False, sort_keys=True, separators=(",", ":")) + "\n").encode()


def token_hash(ids):
    return sha(struct.pack(f"<{len(ids)}I", *ids))


def snapshot_metadata():
    config_bytes = (SNAPSHOT / "config.json").read_bytes()
    cfg = json.loads(config_bytes)
    require(all(cfg.get(k) == v for k, v in EXPECTED.items()), "Frozen model configuration mismatch")
    size = (SNAPSHOT / "model.safetensors").stat().st_size
    require(size == MODEL_BYTES, "Frozen weight file byte size mismatch")
    return dict(path=str(SNAPSHOT), revision=REVISION, config=cfg,
                config_sha256=sha(config_bytes), model_safetensors_bytes=size)


def articles():
    import pyarrow.parquet as pq

    rows = pq.read_table(WIKI, columns=["text"])["text"].to_pylist()
    heading = re.compile(r"^\s*= (?![=])[^\n]+?(?<![=]) =\s*$")
    starts = [i for i, row in enumerate(rows) if heading.fullmatch(row)]
    require(starts and starts[0] == 1, "Unexpected WikiText article boundaries")
    for start, end in zip(starts, starts[1:] + [len(rows)]):
        yield {"dataset": "Salesforce/wikitext", "revision": WIKI_REVISION,
               "path": str(WIKI), "rows_half_open": [start, end],
               "title": rows[start].strip()[2:-2]}, "".join(rows[start:end]).encode("utf-8")


def python_files():
    for path in sorted(STDLIB.rglob("*.py")):
        rel = path.relative_to(STDLIB)
        if (not path.is_symlink() and
                not any(part in {"site-packages", "test", "tests", "idle_test"}
                        for part in rel.parts) and
                not path.name.startswith("_sysconfigdata")):
            yield {"corpus": "CPython 3.12.16 standard library", "path": str(path)}, path.read_bytes()


def main():
    from transformers import AutoTokenizer

    metadata = snapshot_metadata()
    tokenizer = AutoTokenizer.from_pretrained(str(SNAPSHOT), local_files_only=True,
                                              revision=REVISION, use_fast=True)
    require(tokenizer.is_fast and tokenizer.pad_token_id is not None, "Unexpected tokenizer")
    docs, seen_docs, seen_windows = [], set(), set()
    for kind, source in (("prose", articles()), ("code", python_files())):
        chosen = []
        for provenance, content in source:
            digest = sha(content)
            if digest in seen_docs:
                continue
            ids = tokenizer.encode(content.decode("utf-8"), add_special_tokens=False)
            ids = [token for token in ids if token != tokenizer.pad_token_id]
            prefix = ids[:WINDOW + 1]
            if len(prefix) != WINDOW + 1 or token_hash(prefix[:-1]) in seen_windows:
                continue
            seen_docs.add(digest)
            seen_windows.add(token_hash(prefix[:-1]))
            chosen.append(dict(kind=kind, source=provenance, document_sha256=digest,
                               nonpadding_tokens=len(ids), token_ids=prefix,
                               token_ids_sha256=token_hash(prefix)))
            if len(chosen) == 64:
                break
        require(len(chosen) == 64, f"Insufficient eligible {kind} documents")
        for i, doc in enumerate(sorted(chosen, key=lambda doc: doc["document_sha256"])):
            docs.append(dict(doc, split="calibration" if i < 16 else "test"))

    vocab = tokenizer.get_vocab()
    payload = dict(schema=1, model=metadata, tokenizer=dict(
        revision=REVISION, implementation=type(tokenizer).__name__, vocab_entries=len(vocab),
        vocab_sha256=sha(canonical(vocab)), pad_token_id=tokenizer.pad_token_id,
        tokenizer_json_sha256=sha((SNAPSHOT / "tokenizer.json").read_bytes())),
        window_positions=WINDOW, add_special_tokens=False, cross_document_windows=0,
        train_test_overlap=0, documents=docs)
    data = canonical(payload)
    (ROOT / "manifest_128_docs.json").write_bytes(data)
    print(sha(data))


if __name__ == "__main__":
    main()
