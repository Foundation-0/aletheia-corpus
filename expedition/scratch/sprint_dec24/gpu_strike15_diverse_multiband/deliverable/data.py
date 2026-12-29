import hashlib
import json
import os
from pathlib import Path


hub = Path(os.environ["HF_HUB_CACHE"])


def save(path, obj):
    Path(path).write_text(
        json.dumps(obj, separators=(",", ":"), allow_nan=False) + "\n"
    )


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def wiki(split):
    import pyarrow.parquet as pq

    (p,) = hub.glob(
        "datasets--*--wikitext/snapshots/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1/"
        + split
        + "-*.parquet"
    )
    data = "\n\n".join(pq.read_table(p, columns=["text"])["text"].to_pylist())
    return data, digest(p.read_bytes())
