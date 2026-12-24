import bisect
import hashlib
import io
import json
import random
import sysconfig
import tarfile
import time
import urllib.request
from collections import Counter
from pathlib import Path

import numpy as np
import pyarrow.parquet as pq

from codec import (
    BASE,
    CLOSED,
    FIRST,
    NEW,
    byte_models,
    chunks,
    decode,
    encode,
    learn,
    merge,
    require,
    units,
)

WIKI = "b08601e04326c79dfdd32d625aee71d232d685c3"
ARCH = (
    "https://archive.archlinux.org/packages/p/python/python-3.14.8-1-x86_64.pkg.tar.zst"
)
HASHES = {
    "wiki": [
        "fc1dd2874bf42e945db9bd38e856ae18010f5c088e7446c706c5ba2f39310ee3",
        "bbf94c53a05abe9ee670d3b6343608095822c85e26de37c70b24fc571964574a",
    ],
    "cpython": [
        "65194da6fe0d436db10a3ac53852ca122117b0bfcad00d4cdf0ae298e9e4461c",
        "28d550f5d1b43f06a518d2db1b7f48ac623705ebf4877004c809bed28a7fea2d",
    ],
}
T = 256
W = 160


def sha(x):
    return hashlib.sha256(x).hexdigest()


def emit(kind, **kwargs):
    print(
        "S2 "
        + json.dumps(dict(kind=kind, **kwargs), separators=(",", ":"), allow_nan=False),
        flush=True,
    )


def fetch(url, digest):
    for i in range(4):
        try:
            with urllib.request.urlopen(
                url + ("" if not i else "?download=true&retry=" + str(i)), timeout=45
            ) as f:
                buf = f.read()
            require(sha(buf) == digest, "download hash")
            return buf
        except Exception as e:
            print("retry", type(e).__name__, flush=True)
            if i == 3:
                raise
            time.sleep(2)


def corpora(name, local=False):
    if name == "wiki":
        splits = []
        for split, h in zip(
            ("train", "test"),
            (
                "e83889baabc497075506f91975be5fac0d45c5290b6b20582c8cd1e853d0c9f7",
                "5f1bea067869d04849c0f975a2b29c4ff47d867f484f5010ea5e861eab246d91",
            ),
        ):
            file = f"{WIKI}/wikitext-2-raw-v1/{split}-00000-of-00001.parquet"
            src = "https://huggingface.co/datasets/Salesforce/wikitext/resolve/"
            data = (
                (
                    Path.home()
                    / ".cache/huggingface/hub/datasets--Salesforce--wikitext/snapshots"
                    / file
                ).read_bytes()
                if local
                else fetch(src + file, h)
            )
            rows = pq.read_table(io.BytesIO(data), columns=["text"])["text"].to_pylist()
            docs = []
            for i, line in enumerate(rows):
                if (
                    line.startswith(" = ")
                    and not line.startswith(" = = ")
                    and line.endswith(" = \n")
                    and 0 < i < len(rows) - 1
                    and rows[i - 1] == rows[i + 1] == ""
                ):
                    docs.append(bytearray())
                if line:
                    docs[-1].extend(line.encode())
            splits.append(list(map(bytes, docs)))
        source = src + WIKI
    else:
        source = ARCH
        try:
            if local:
                raise FileNotFoundError()
            import zstandard

            raw = fetch(
                ARCH, "5195a93a744ca27725e6f6c4128d460899a8c3d5b887baaed9e42d582130a4f0"
            )
            with tarfile.open(
                fileobj=zstandard.ZstdDecompressor().stream_reader(raw), mode="r|"
            ) as tf:
                files = {
                    m.name: tf.extractfile(m).read()
                    for m in tf
                    if m.isfile()
                    and m.name.endswith(".py")
                    and m.name.startswith("usr/lib/python3.14/")
                }
            splits = [
                [
                    files[f]
                    for f in sorted(files)
                    if str(Path(f).parent) == "usr/lib/python3.14" + sub
                ]
                for sub in ("", "/email")
            ]
            require([sha(b"".join(ds)) for ds in splits] == HASHES[name], "arch drift")
        except Exception as e:
            base = Path(
                "/usr/lib/python3.14" if local else sysconfig.get_path("stdlib")
            )
            source = str(base)
            print("stdlib source", source, type(e).__name__, flush=True)
            splits = [
                [
                    f.read_bytes()
                    for f in sorted(folder.glob("*.py"))
                    if f.stat().st_size
                ]
                for folder in (base, base / "email")
            ]
    for i, docs in enumerate(splits):
        h = sha(b"".join(docs))
        require(
            all(docs)
            and len(docs) > 1
            and (h == HASHES[name][i] or (name == "cpython" and source != ARCH)),
            "corpus",
        )
        emit(
            "corpus",
            case=name,
            split=("train", "test")[i],
            source=source,
            documents=len(docs),
            bytes=sum(map(len, docs)),
            sha256=h,
            match=h == HASHES[name][i],
            framed_sha256=sha(b"".join(len(d).to_bytes(8, "little") + d for d in docs)),
        )
    return splits


def barriers(closed):
    return set(range(BASE + CLOSED, NEW)) | {
        i + BASE for i, u in enumerate(closed) if set(u) & set(b"()[]{}:,.=\r\n")
    }


def safe_check(rules, closed):
    allowed = set(range(BASE, BASE + CLOSED)) - barriers(closed)
    for i, pair in enumerate(rules):
        require(
            len(pair) == 2 and all(ord(c) in allowed for c in pair), "forbidden merge"
        )
        allowed.add(i + FIRST)


def table(seqs):
    lens = np.array(list(map(len, seqs)), dtype=np.int32)
    require(lens.min() > 0 and lens.max() <= T, "stream length")
    out = np.full((len(lens), T), -100, dtype=np.int32)
    out[np.arange(T) < lens[:, None]] = np.frombuffer(
        "".join(seqs).encode("utf-16le"), dtype="<u2"
    )
    return out


def describe(case, split, arm, a):
    vals = a[a >= 0].astype("<u2")
    emit(
        "stream",
        case=case,
        split=split,
        arm=arm,
        sha256=sha(vals.tobytes()),
        blocks=len(a),
        tokens=len(vals),
        max_tokens=int((a >= 0).sum(1).max()),
    )


def controls(docs, static, direct, spell, classic, closed, book):
    # Rebuild one cache at every target block boundary. Never carry altered state onward.
    rng = random.Random(1729)
    prefix = [[] for d in docs]
    for j, d in enumerate(docs):
        state = ([], set())
        for b in chunks(d, W):
            prefix[j].append(tuple(state[0]))
            encode(b, direct, spell, state)
    rows = []
    swaps = []
    matched = []
    limited = []
    totals = Counter()
    k = 0
    for j, d in enumerate(docs):
        ends = [0]
        last = {}
        n = 0
        for i, b in enumerate(chunks(d, W)):
            pos = i * W
            hist = prefix[j][i]
            start = ends[max(0, n - T)]
            eligible = len(d) > 2048 and n >= T
            # Retain every entry overlapping the previous 256 static tokens.
            keep = [u for u in hist if last[u][1] > start]
            donors = [q for q in range(len(docs)) if q != j and len(docs[q]) > pos]
            donor = rng.choice(donors) if donors else -1
            same = [q for q in donors if len(prefix[q][i]) >= len(hist)]
            alt = rng.choice(same) if same else -1

            def replay(cache, b=b):
                e = merge(
                    encode(b, direct, spell, (list(cache), set(cache)))[0], classic
                )
                require(
                    decode(e, classic, closed, book, (list(cache), set(cache))) == b,
                    "swap replay",
                )
                return e

            limited.append(replay(keep))
            swaps.append(replay(prefix[donor][i] if donor >= 0 else ()))
            matched.append(replay(prefix[alt][i][: len(hist)] if alt >= 0 else ()))
            for tok in static[k]:
                if tok < 0:
                    break
                ends.append(ends[-1] + len(book[tok]))
            require(ends[-1] == pos + len(b), "span accounting")
            cursor = pos
            flags = Counter()
            for u in units(b):
                if u not in direct:
                    if u in last:
                        a, z = last[u]
                        # Exact 256 preceding complete static tokens at the start of the unit.
                        cut = ends[max(0, bisect.bisect_right(ends, cursor) - 1 - T)]
                        flags["beyond" if z <= cut else "within"] += 1
                        flags["gt1093" if cursor - a > 1093 else "le1093"] += 1
                        if z <= start:
                            flags["prior_beyond"] += 1
                    else:
                        flags["miss"] += 1
                    last[u] = (cursor, cursor + len(u))
                cursor += len(u)
            if eligible:
                totals.update(flags)
            rows.append(
                [
                    j,
                    pos,
                    len(b),
                    n,
                    pos - start,
                    int(eligible),
                    donor,
                    alt,
                    len(hist),
                    len(keep),
                    flags["within"],
                    flags["beyond"],
                    flags["prior_beyond"],
                    flags["gt1093"],
                    flags["miss"],
                ]
            )
            n = len(ends) - 1
            k += 1
    return (
        dict(
            empty=None,
            unrelated=table(swaps),
            equal_slots=table(matched),
            window=table(limited),
        ),
        np.array(rows, dtype=np.int64),
        dict(totals),
    )


def prepare(name, train, test):
    counts = Counter(u for d in train for u in units(d))
    closed = sorted(counts, key=lambda u: (-counts[u], u))[:CLOSED]
    direct = {u: i + BASE for i, u in enumerate(closed)}
    _, tok, book, spell = byte_models(train)
    emit(
        "lexicon",
        case=name,
        book_sha256=sha(json.dumps([x.hex() for x in book]).encode()),
    )
    streams = [encode(d, direct, spell)[0] for d in train]
    classic = learn(streams)
    safe = learn(streams, barriers(closed))
    safe_check(safe, closed)
    emit(
        "rules",
        case=name,
        safe=len(safe),
        original=len(classic),
        barriers=sorted(barriers(closed)),
        sha256=sha(
            json.dumps([closed and [x.hex() for x in closed], classic, safe]).encode()
        ),
    )
    del streams
    data = {}
    for s, docs in (("train", train), ("test", test)):
        seqs = {
            k: []
            for k in (
                "static",
                "reset_no",
                "reset_l2",
                "reset_safe",
                "doc_no",
                "doc_l2",
                "doc_safe",
            )
        }
        for d in docs:
            state = ([], set())
            dec = [([], set()) for _ in range(3)]
            for b in chunks(d, W):
                ids = tok.encode(b.decode("latin1")).ids
                require(b"".join(book[i] for i in ids) == b, "static")
                seqs["static"].append("".join(map(chr, ids)))
                for scope in ("doc", "reset"):
                    e = encode(b, direct, spell, state if scope == "doc" else None)[0]
                    for index, (key, rules) in enumerate(
                        (("no", []), ("l2", classic), ("safe", safe))
                    ):
                        packed = merge(e, rules)
                        if s == "test":
                            require(
                                decode(
                                    packed,
                                    rules,
                                    closed,
                                    book,
                                    dec[index] if scope == "doc" else None,
                                )
                                == b,
                                "replay",
                            )
                        seqs[scope + "_" + key].append(packed)
        data[s] = {k: table(v) for k, v in seqs.items()}
        for k, v in data[s].items():
            describe(name, s, k, v)
        del seqs
    ctrl, rows, hits = controls(
        test, data["test"]["static"], direct, spell, classic, closed, book
    )
    ctrl["empty"] = data["test"]["reset_l2"]
    emit("hits", case=name, **hits)
    return data, ctrl, rows, direct
