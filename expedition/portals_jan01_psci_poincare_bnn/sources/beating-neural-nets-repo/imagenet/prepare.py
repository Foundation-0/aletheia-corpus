"""Pack a local ImageNet train/wnid/filename.JPEG tree into the measured row order.

Example: python prepare.py 6.3 train work/data

This packaging adapter follows the existing stage.py writer and both models'
original readers. The released manifests contain no image payloads. This
utility does not download, decode, run the model or overwrite existing data.
"""

import argparse
import hashlib
import json
import os
import re
import shutil
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def records(meta, development):
    manifest = meta / "train-files.npz"
    pin = json.loads((meta / "origin.json").read_bytes())
    if (
        sha(manifest) != pin["filename_and_digest_export_sha256"]
        or sha(meta / "final.npz") != pin["full_index_sha256"]
    ):
        raise ValueError("training manifest or index failed its SHA-256 check")
    with (
        np.load(manifest, allow_pickle=False) as rows,
        np.load(meta / "final.npz", allow_pickle=False) as index,
    ):
        names, digests, ends = rows["filename"], rows["sha256"], index["end"]
        if not len(names) == len(digests) == len(ends) or len(names) == 0:
            raise ValueError("inconsistent row counts")
        if not development:
            return names, digests, ends, None
        # Stop inside the boundary shard so feature extraction cannot see the extra images.
        extra = index["extra"]
        stop = int(extra[0])
        if not np.array_equal(extra, np.arange(stop, len(names))):
            raise ValueError("expected extra rows at the end of the archive")
        visible = {
            "y": index["y"][:stop],
            "end": ends[:stop],
            "dev": index["dev"],
            "fit": index["fit"],
        }
        return names[:stop], digests[:stop], ends[:stop], visible


class Reader:
    def __init__(self, root, by_hash):
        self.root = root.resolve(strict=True)
        self.paths = None
        if by_hash:
            print("Indexing local files by content", flush=True)
            self.paths = {}
            for folder, _, names in os.walk(self.root, followlinks=False):
                for name in names:
                    p = Path(folder, name)
                    if p.is_file() and not p.is_symlink():
                        self.paths[bytes.fromhex(sha(p))] = p

    def read(self, name, digest):
        if self.paths is not None:
            if digest not in self.paths:
                raise FileNotFoundError(
                    f"no local byte match for {name}, SHA-256 {digest.hex()}"
                )
            path = self.paths[digest]
        else:
            if not re.fullmatch(r"n\d{8}_\d+\.JPEG", name):
                raise ValueError(f"invalid filename {name}")
            path = self.root / name[:9] / name
        if not path.resolve(strict=True).is_relative_to(self.root):
            raise ValueError(f"source outside training root: {path}")
        data = path.read_bytes()
        if hashlib.sha256(data).digest() != digest:
            raise ValueError(
                f"image bytes differ from measured input: {name}, expected {digest.hex()}"
            )
        return data


def pack(meta, source, target, by_hash=False, development=False):
    os.umask(0o077)
    if target.exists() or target.is_symlink():
        raise FileExistsError(f"use a new output directory, {target} already exists")
    if target.resolve().is_relative_to(source.resolve(strict=True)):
        raise ValueError("place output outside the input dataset")
    names, digests, ends, visible = records(meta, development)
    reader = Reader(source, by_hash)
    target.mkdir(parents=True)
    for first in range(0, len(names), 1000):
        with (target / f"{first // 1000:04d}.bin").open("xb") as out:
            for i in range(first, min(first + 1000, len(names))):
                out.write(reader.read(names[i].decode("ascii"), bytes(digests[i])))
                if out.tell() != int(ends[i]):
                    raise ValueError(f"wrong byte offset at row {i}")
        if first % 50000 == 0:
            print(f"{min(first + 1000, len(names)):,} / {len(names):,}", flush=True)
    # Write the index only after checking every requested row.
    if visible is not None:
        np.savez(target / "index.npz", **visible)
        return
    with (
        (target / "index.npz").open("xb") as dst,
        (meta / "final.npz").open("rb") as src,
    ):
        shutil.copyfileobj(src, dst)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("model", choices=["6.3", "6.2"])
    cli.add_argument("source", type=Path, help="local training photos")
    cli.add_argument("target", type=Path, help="new data/ directory in a training copy")
    cli.add_argument(
        "--by-hash", action="store_true", help="match renamed files by SHA-256"
    )
    cli.add_argument(
        "--development",
        action="store_true",
        help="pack only fit and dev for a new search",
    )
    args = cli.parse_args()
    pack(
        ROOT / args.model / "preparation",
        args.source,
        args.target,
        args.by_hash,
        args.development,
    )
