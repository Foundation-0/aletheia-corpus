"""CPU reconstruction of the data fingerprints and LFM3 tokens. No ML framework."""

import hashlib, random
import numpy as np
import pyarrow.parquet as pq
from tokenizers import Tokenizer
from protocol import HOME, LF, A16, need, read, digest, SEEDS, T
from fixtures import prompt


def wiki(plan):
    records = read(A16 / "windows.json")
    corpora = {}
    for name in plan["sources"]:
        if not name.endswith(".parquet"):
            continue
        kind = "wiki" if "wikitext" in name else "python"
        split = name.rsplit("/", 1)[1].split("-")[0]
        col = "text" if kind == "wiki" else "code"
        data = pq.read_table(HOME / name, columns=[col], use_threads=False)[
            col
        ].to_pylist()
        if kind == "wiki":
            corpora[split] = b"\n".join(s.encode() for s in data if s.strip())
        for tag, rows in records.items():
            if tag.startswith(kind + "_" + split):
                for i, k, h in rows:
                    need(data[i].encode()[k : k + len(h) // 2].hex() == h, tag)
    pins = {}
    for t in T:
        for seed in SEEDS:
            gen = random.Random(1000 * seed + t)
            code = hashlib.sha256()
            for split, n in [("train", 262144 // t), ("validation", 32), ("test", 64)]:
                data = corpora[split]
                offsets = [gen.randrange(len(data) - t) for _ in range(n)]
                windows = b"".join(data[i : i + t + 1] for i in offsets)
                code.update(
                    np.frombuffer(windows, dtype=np.uint8).astype("<i8").tobytes()
                )
            pins[t, seed] = code.hexdigest()
    return pins


def oscillator(seed):
    # CPU generator uses the MT19937 stream, integer modulo and a forward shuffle.
    src = read(A16 / "windows.json")
    data = {
        name: np.array([list(bytes.fromhex(h)) for _, _, h in rows], dtype="<i8")
        for name, rows in src.items()
        if name.startswith("wiki")
    }
    gen = np.random.RandomState(seed + 10000)

    def draw(n):
        return gen.randint(0, 2**32, size=n, dtype=np.uint32).astype("<i8")

    def permutation(n):
        ids = list(range(n))
        for j, r in enumerate(draw(n - 1)):
            k = j + int(r) % (n - j)
            ids[j], ids[k] = ids[k], ids[j]
        return ids

    data["train"] = data["wiki_train"][sum([permutation(2048) for _ in range(4)], [])]
    for n, t, x, y in [(8192, 64, "ox", "oy")] + [
        (512, t, f"x{t}", f"y{t}") for t in T[:3]
    ]:
        phase = draw(n) % 32
        speed = 2 * (draw(n) % 8) + 1
        v = (phase[:, None] + np.outer(speed, np.arange(t + 1))) % 32
        data[x], data[y] = v[:, :-1] + 256, v[:, 1:]
    return hashlib.sha256(
        b"".join(data[tag].astype("<i8").tobytes() for tag in sorted(data))
    ).hexdigest()


def template(task, raw):
    text = "<|startoftext|>"
    for turn in prompt(task, raw):
        role = turn["role"]
        text += "<|im_start|>" + role + "\n"
        if role == "assistant":
            text += "<think></think>"
        text += turn["content"] + "<|im_end|>\n"
    return text + "<|im_start|>assistant\n<think></think>"


def token_check(e3):
    tok = Tokenizer.from_file(str(LF / "tokenizer.json"))
    tok.no_padding()
    tok.no_truncation()
    for row in e3["rows"]:
        b = row["base"]
        ids = tok.encode(
            template(row["task"], row["raw"].encode()), add_special_tokens=False
        ).ids
        need(
            len(ids) == b["length"] and digest(ids) == b["prompt_sha"],
            "2-shot token pin",
        )
        tokens = b["tokens"]
        need(
            1 <= len(tokens) <= 12
            and all(type(i) == int and 0 <= i < 128000 for i in tokens)
            and 124900 not in tokens[:-1],
            "greedy ids",
        )
        eos = tokens[-1] == 124900
        text = tok.decode(tokens[:-1] if eos else tokens, skip_special_tokens=False)
        stop = "eos" if eos else "newline" if "\n" in text else "limit"
        need(
            stop == b["stop"]
            and (stop != "limit" or len(tokens) == 12)
            and text.partition("\n")[0] == b["text"],
            "generated answer",
        )
    src = read(A16 / "windows.json")

    def ids(raw):
        return tok.encode(raw.decode("utf8", errors="replace")).ids

    for tag, batches in e3["text"].items():
        need(tag in ("wiki", "python") and len(batches) == 8, "test corpus")
        for j, row in enumerate(batches):
            hexes = [h for _, _, h in src[tag + "_test"][4 * j : 4 * j + 4]]
            seq = [ids(bytes.fromhex(h)) for h in hexes]
            width = max(map(len, seq))
            need(
                row["source"] == digest(hexes)
                and [v + [124893] * (width - len(v)) for v in seq] == row["ids"]
                and row["shape"] == [4, width, 128000],
                "text pin",
            )
    for row in e3["fuzz"]:
        if not row["typed"]:
            need(
                row["logits"]["shape"]
                == [1, len(ids(bytes.fromhex(row["raw"]))), 128000],
                "fallback length",
            )
