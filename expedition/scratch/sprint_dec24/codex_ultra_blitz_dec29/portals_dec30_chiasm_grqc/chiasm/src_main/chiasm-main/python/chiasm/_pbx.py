"""Zero-dependency reference reader for PBX v1 (.pbx) cell files.

Implements the exact PBX1 v1 binary specification using only Python's standard
library (`zlib`, `struct`, `json`, `base64`, `urllib.request`) plus `numpy`
(with optional `scipy.sparse`, `anndata`/`pandas`, and `zstandard`/`compression.zstd`
or `panbiota_atlas` when available).

Key guarantees:
- Works identically on local paths (`str | os.PathLike`) and HTTP(S) Range URLs.
- Verifies header, directory, and block CRC-32 checksums on every read.
- Streams cell chunks natively via Zstandard (`compression.zstd` on Python 3.14+
  or `zstandard`) when installed, and transparently falls back to deflate-raw
  gene shards (pure stdlib `zlib`, zero extra dependencies) for bit-identical counts.
- Safe to vendor directly into any package as `_pbx.py` (no new mandatory deps,
  zero external portal coupling).
"""
from __future__ import annotations

import base64
import json
import math
import os
import struct
import urllib.request
import zlib
from pathlib import Path
from typing import Any, Iterator

import numpy as np

MAGIC = b"PBX1\x00\x00\x00\x00"
VERSION = 1
HEADER = struct.Struct("<8sHHIQIIIIIIQII")
HEADER_LENGTH = 64
CODEC_NONE, CODEC_ZSTD, CODEC_DEFLATE = 0, 1, 2
ESCAPE = 255
FRONT_READ = 256 * 1024

DTYPES = {
    "f32": "<f4", "f64": "<f8", "u8": "|u1", "i8": "|i1",
    "u16": "<u2", "u32": "<u4", "i32": "<i4",
}
_HELD_BACK_PREFIXES = ("rheon_", "X_rheon_")
HELD_BACK_BLOCKS = frozenset({
    "pseudotime", "cell/pseudotime",
    "flow", "cell/flow",
    "branch", "cell/branch",
    "fates", "cell/fates",
    "fate_entropy", "cell/fate_entropy",
    "cyclic_phase", "cell/cyclic_phase",
    "growth_rate", "cell/growth_rate",
})


class PbxError(ValueError):
    """Raised when a .pbx file is invalid, truncated, or fails CRC-32 verification."""


def is_pbx_source(obj: Any) -> bool:
    """Return True when `obj` is a `.pbx` file path, `.pbx` HTTP(S) URL, or has PBX1 magic."""
    if isinstance(obj, PbxReader):
        return True
    if isinstance(obj, (str, os.PathLike)):
        s = os.fspath(obj)
        low = s.split("?", 1)[0].lower()
        if low.endswith(".pbx"):
            return True
        if not low.startswith(("http://", "https://")) and os.path.isfile(s):
            try:
                with open(s, "rb") as fh:
                    return fh.read(8) == MAGIC
            except OSError:
                return False
    return False


def _has_zstd() -> bool:
    try:
        from compression import zstd as _  # noqa: F401
        return True
    except Exception:
        pass
    try:
        import zstandard as _  # noqa: F401
        return True
    except Exception:
        return False


_MAX_DIR_RAW = 64 * 1024 * 1024  # 64 MiB hard cap on PBX JSON directory
_MAX_DEFLATE_RATIO = 1032        # RFC 1951 theoretical maximum deflate expansion ratio


def _check_raw_bound(raw_size: int, comp_len: int, *, label: str = "block", max_bytes: int | None = None) -> None:
    if raw_size < 0 or comp_len < 0:
        raise PbxError(f"Invalid negative PBX {label} size: raw={raw_size}, compressed={comp_len}")
    limit = max(65536, _MAX_DEFLATE_RATIO * max(1, comp_len))
    if max_bytes is not None:
        limit = min(limit, max_bytes)
    if raw_size > limit:
        raise PbxError(
            f"Refusing oversized PBX {label}: declared raw_size={raw_size} exceeds safety bound {limit} "
            f"(compressed={comp_len})"
        )


def _decompress(data: bytes, codec: int, raw_size: int, *, max_bytes: int | None = None, label: str = "block") -> bytes:
    _check_raw_bound(raw_size, len(data), label=label, max_bytes=max_bytes)
    if codec == CODEC_NONE:
        if len(data) != raw_size:
            raise PbxError(f"Uncompressed PBX {label} length {len(data)} != declared size {raw_size}")
        out = bytes(data)
    elif codec == CODEC_DEFLATE:
        dec = zlib.decompressobj(-15)
        try:
            out = dec.decompress(data, raw_size + 1)
            if len(out) > raw_size:
                raise PbxError(f"PBX {label} deflate stream exceeds declared raw_size={raw_size}")
            tail = dec.flush(raw_size - len(out) + 1)
            if tail:
                out += tail
        except zlib.error as exc:
            raise PbxError(f"Corrupt deflate stream in PBX {label}: {exc}") from exc
        if len(out) != raw_size or not dec.eof or dec.unconsumed_tail:
            raise PbxError(
                f"PBX {label} deflate stream mismatch (got {len(out)} bytes, expected {raw_size}, eof={dec.eof})"
            )
    elif codec == CODEC_ZSTD:
        out = None
        try:
            from compression import zstd as _py_zstd
            out = _py_zstd.decompress(data)
        except Exception:
            pass
        if out is None:
            try:
                import zstandard
            except ImportError as exc:
                raise PbxError(
                    "Reading Zstandard-compressed .pbx cell chunks directly requires `zstandard` "
                    "(or Python 3.14 `compression.zstd`); install `zstandard` or use `read_counts()` "
                    "which falls back automatically to deflate-raw gene shards."
                ) from exc
            out = zstandard.ZstdDecompressor().decompress(data, max_output_size=raw_size)
    else:
        raise PbxError(f"Unsupported .pbx codec {codec}")
    if len(out) != raw_size:
        raise PbxError(f"Unpacked block length {len(out)} != directory size {raw_size}")
    return out


def _unshuffle(buf: np.ndarray, dtype: np.dtype) -> np.ndarray:
    w = dtype.itemsize
    if w == 1:
        return buf.view(dtype)
    n = buf.size // w
    if w == 2:
        return buf[:n].astype(np.uint16).__ior__(buf[n:].astype(np.uint16) << np.uint16(8)).view(dtype)
    return np.ascontiguousarray(buf.reshape(w, n).T).reshape(-1).view(dtype)


def _decode_array(raw: bytes, spec: dict[str, Any]) -> Any:
    at, size = int(spec["at"]), int(spec["bytes"])
    if at < 0 or size < 0 or at + size > len(raw):
        raise PbxError(f"{spec.get('name', '?')}: slice [{at}, {at + size}) out of bounds for {len(raw)} bytes")
    shape = [int(d) for d in spec["shape"]]
    if any(d < 0 for d in shape):
        raise PbxError(f"{spec.get('name', '?')}: negative dimension in shape {shape}")
    if spec["dtype"] == "utf8":
        n = shape[0] if shape else 0
        out = raw[at : at + size].decode("utf-8").split("\n") if n else []
        if len(out) != n:
            raise PbxError(f"{spec['name']}: decoded {len(out)} strings, expected {n}")
        return out
    if spec["dtype"] not in DTYPES:
        raise PbxError(f"{spec.get('name', '?')}: unsupported dtype {spec['dtype']!r}")
    dt = np.dtype(DTYPES[spec["dtype"]])
    expected = math.prod(shape) * dt.itemsize
    if expected != size:
        raise PbxError(f"{spec.get('name', '?')}: shape {shape} requires {expected} bytes, got {size}")
    buf = np.frombuffer(raw, np.uint8, size, at)
    arr = _unshuffle(buf, dt) if spec.get("filter") == "shuffle" else buf.view(dt)
    return arr.reshape(shape).copy()


def _decode_shard(
    raw: bytes, rows: int, nnz: int, width: int, lut: np.ndarray
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    if rows < 0 or nnz < 0 or width not in (2, 4):
        raise PbxError(f"Invalid shard header: rows={rows}, nnz={nnz}, width={width}")
    b = np.frombuffer(raw, np.uint8)
    p = 4 * rows
    q = p + width * nnz
    if q + nnz > b.size:
        raise PbxError(f"Truncated shard: need at least {q + nnz} bytes, got {b.size}")
    sizes = _unshuffle(b[:p], np.dtype("<u4"))
    if int(np.sum(sizes, dtype=np.int64)) != nnz:
        raise PbxError(f"Shard row-size sum {int(np.sum(sizes, dtype=np.int64))} != nnz {nnz}")
    dt = np.dtype("<u2") if width == 2 else np.dtype("<u4")
    gaps = _unshuffle(b[p:q], dt)
    index = np.cumsum(gaps, dtype=dt)
    codes = b[q : q + nnz]
    values = lut[codes].copy()
    n_esc = int(np.count_nonzero(codes == ESCAPE))
    esc_bytes = b.size - (q + nnz)
    if esc_bytes != 4 * n_esc:
        raise PbxError(f"Shard escape payload {esc_bytes} bytes != 4 * {n_esc}")
    if n_esc:
        values[codes == ESCAPE] = _unshuffle(b[q + nnz :], np.dtype("<f4"))
    return sizes, index, values


class _FileSource:
    def __init__(self, path: str | os.PathLike[str]):
        self.path = os.fspath(path)
        self._fh = open(self.path, "rb")

    def read(self, offset: int, length: int) -> bytes:
        self._fh.seek(offset)
        return self._fh.read(length)

    def close(self) -> None:
        if not self._fh.closed:
            self._fh.close()


class _HttpRangeSource:
    def __init__(self, url: str, timeout: float = 60.0):
        self.url = url
        self.timeout = timeout

    def read(self, offset: int, length: int) -> bytes:
        if length <= 0:
            return b""
        req = urllib.request.Request(
            self.url,
            headers={"Range": f"bytes={offset}-{offset + length - 1}"},
        )
        with urllib.request.urlopen(req, timeout=self.timeout) as resp:
            return resp.read()

    def close(self) -> None:
        pass


class PbxReader:
    """Lightweight reader for PBX v1 (.pbx) files and HTTP(S) Range URLs."""

    def __init__(self, source: str | os.PathLike[str]):
        s = os.fspath(source)
        self.path = s
        self._source = _HttpRangeSource(s) if s.lower().startswith(("http://", "https://")) else _FileSource(s)
        try:
            self._front = self._source.read(0, FRONT_READ)
            if len(self._front) < HEADER_LENGTH or self._front[:8] != MAGIC:
                raise PbxError(f"Not a PBX v1 file: {s}")
            h = HEADER.unpack(self._front[:HEADER_LENGTH])
            if (zlib.crc32(self._front[: HEADER_LENGTH - 4]) & 0xFFFFFFFF) != h[13]:
                raise PbxError("PBX header CRC-32 mismatch")
            self.version, self.flags, self.n_cells, self.n_genes = int(h[1]), int(h[3]), int(h[4]), int(h[5])
            if self.version != VERSION:
                raise PbxError(f"Unsupported PBX version {self.version} (expected {VERSION})")
            if self.n_cells > (1 << 31) or self.n_genes > (1 << 31):
                raise PbxError(f"Unreasonable PBX dimensions: n_cells={self.n_cells}, n_genes={self.n_genes}")
            dir_offset, dir_length, dir_raw, dir_crc = int(h[6]), int(h[7]), int(h[8]), int(h[9])
            _check_raw_bound(dir_raw, dir_length, label="directory", max_bytes=_MAX_DIR_RAW)
            self.data_offset, self.file_length, self.front_length = int(h[10]), int(h[11]), int(h[12])
            packed = self._fetch(dir_offset, dir_length)
            if (zlib.crc32(packed) & 0xFFFFFFFF) != dir_crc:
                raise PbxError("PBX directory CRC-32 mismatch")
            self.directory: dict[str, Any] = json.loads(
                _decompress(packed, CODEC_DEFLATE, dir_raw, max_bytes=_MAX_DIR_RAW, label="directory")
            )
            self.meta: dict[str, Any] = dict(self.directory.get("meta", {}))
            if isinstance(self.meta.get("flow"), dict):
                self.meta.pop("flow", None)
            if isinstance(self.meta.get("tools"), dict):
                self.meta["tools"].pop("rheon", None)
            self.blocks: dict[str, dict[str, Any]] = {
                b["name"]: b
                for b in self.directory.get("blocks", [])
                if b["name"] not in HELD_BACK_BLOCKS and not str(b.get("source", "")).startswith(_HELD_BACK_PREFIXES)
            }
            self._lut = np.zeros(256, np.float32)
            c = self.directory.get("counts")
            if c:
                d = np.frombuffer(base64.b64decode(c["dictionary"]), "<f4")
                self._lut[: d.size] = d
        except Exception:
            self.close()
            raise

    def close(self) -> None:
        self._source.close()

    def __enter__(self) -> "PbxReader":
        return self

    def __exit__(self, *_: Any) -> None:
        self.close()

    def _fetch(self, offset: int, size: int) -> bytes:
        if offset + size <= len(self._front):
            return self._front[offset : offset + size]
        out = self._source.read(offset, size)
        if len(out) != size:
            raise PbxError(f"Truncated PBX read at {offset}: wanted {size} bytes, got {len(out)}")
        return out

    def _read_block(self, name: str) -> dict[str, Any]:
        b = self.blocks[name]
        packed = self._fetch(self.data_offset + int(b["offset"]), int(b["size"]))
        if (zlib.crc32(packed) & 0xFFFFFFFF) != int(b["crc"]):
            raise PbxError(f"CRC-32 mismatch on block {name!r}")
        raw = _decompress(packed, int(b["codec"]), int(b["raw"]))
        return {a["name"]: _decode_array(raw, a) for a in b["arrays"]}

    @property
    def cell_columns(self) -> list[str]:
        return [n[5:] for n in self.blocks if n.startswith("cell/")]

    def gene_names(self) -> list[str]:
        if "gene/name" in self.blocks:
            return list(next(iter(self._read_block("gene/name").values())))
        return [f"gene_{i}" for i in range(self.n_genes)]

    def gene_ids(self) -> list[str]:
        if "gene/id" in self.blocks:
            return list(next(iter(self._read_block("gene/id").values())))
        return self.gene_names()

    def barcodes(self) -> list[str]:
        if "cell/barcode" in self.blocks:
            return list(next(iter(self._read_block("cell/barcode").values())))
        return [str(i) for i in range(self.n_cells)]

    def xy(self) -> np.ndarray | None:
        return next(iter(self._read_block("cell/xy").values())) if "cell/xy" in self.blocks else None

    def spatial(self) -> np.ndarray | None:
        return next(iter(self._read_block("cell/spatial").values())) if "cell/spatial" in self.blocks else None

    def latent(self) -> np.ndarray | None:
        return next(iter(self._read_block("latent").values())) if "latent" in self.blocks else None

    def cell_column(self, name: str) -> Any:
        b = self.blocks[f"cell/{name}"]
        arr = next(iter(self._read_block(b["name"]).values()))
        if "categories" in b:
            cats = np.asarray(b["categories"], dtype=object)
            return cats[arr]
        return arr

    def iter_cell_chunks(self) -> Iterator[tuple[int, int, np.ndarray, np.ndarray, np.ndarray]]:
        """Yield `(row_start, row_end, indptr, indices, data)` CSR chunks over cells."""
        c = self.directory.get("counts")
        if not c or "cells" not in c:
            return
        t = c["cells"]
        starts = t["start"]
        width = int(t["index_width"])
        codec = int(t["codec"])
        for i in range(len(starts) - 1):
            a, b = int(starts[i]), int(starts[i + 1])
            packed = self._fetch(self.data_offset + int(t["offset"][i]), int(t["size"][i]))
            if (zlib.crc32(packed) & 0xFFFFFFFF) != int(t["crc"][i]):
                raise PbxError(f"CRC-32 mismatch on cell chunk {i}")
            rows_i, nnz_i, raw_i = b - a, int(t["values"][i]), int(t["raw"][i])
            if rows_i < 0 or nnz_i < 0 or width not in (2, 4) or 4 * rows_i + nnz_i * (width + 1) > raw_i:
                raise PbxError(f"Invalid cell chunk {i} bounds: rows={rows_i}, nnz={nnz_i}, width={width}, raw={raw_i}")
            raw = _decompress(packed, codec, raw_i, label=f"cell_chunk[{i}]")
            sizes, idx, vals = _decode_shard(raw, rows_i, nnz_i, width, self._lut)
            indptr = np.empty(b - a + 1, dtype=np.int64)
            indptr[0] = 0
            np.cumsum(sizes, dtype=np.int64, out=indptr[1:])
            yield a, b, indptr, idx.astype(np.int32, copy=False), vals

    def read_counts_csr(self, *, force_gene_fallback: bool = False):
        """Return full `(n_cells, n_genes)` float32 `scipy.sparse.csr_matrix`."""
        from scipy import sparse

        c = self.directory.get("counts")
        if not c:
            return sparse.csr_matrix((self.n_cells, self.n_genes), dtype=np.float32)

        t_cells = c.get("cells")
        can_use_cells = (
            not force_gene_fallback
            and t_cells is not None
            and (int(t_cells["codec"]) != CODEC_ZSTD or _has_zstd())
        )
        if can_use_cells:
            starts = t_cells["start"]
            total_nnz = int(sum(int(v) for v in t_cells["values"]))
            indptr = np.empty(self.n_cells + 1, dtype=np.int64)
            indptr[0] = 0
            indices = np.empty(total_nnz, dtype=np.int32)
            data = np.empty(total_nnz, dtype=np.float32)
            pos = 0
            for a, b, sub_ptr, sub_idx, sub_val in self.iter_cell_chunks():
                nnz = sub_val.size
                indptr[a + 1 : b + 1] = pos + sub_ptr[1:]
                indices[pos : pos + nnz] = sub_idx
                data[pos : pos + nnz] = sub_val
                pos += nnz
            return sparse.csr_matrix((data, indices, indptr), shape=(self.n_cells, self.n_genes))

        # Pure-stdlib fallback via deflate-raw gene shards (zero external dependencies)
        t_genes = c["genes"]
        starts = t_genes["start"]
        width = int(t_genes["index_width"])
        codec = int(t_genes["codec"])
        total_nnz = int(sum(int(v) for v in t_genes["values"]))
        g_indptr = np.empty(self.n_genes + 1, dtype=np.int64)
        g_indptr[0] = 0
        g_indices = np.empty(total_nnz, dtype=np.int32)
        g_data = np.empty(total_nnz, dtype=np.float32)
        pos = 0
        for i in range(len(starts) - 1):
            a, b = int(starts[i]), int(starts[i + 1])
            packed = self._fetch(self.data_offset + int(t_genes["offset"][i]), int(t_genes["size"][i]))
            if (zlib.crc32(packed) & 0xFFFFFFFF) != int(t_genes["crc"][i]):
                raise PbxError(f"CRC-32 mismatch on gene shard {i}")
            rows_i, nnz_i, raw_i = b - a, int(t_genes["values"][i]), int(t_genes["raw"][i])
            if rows_i < 0 or nnz_i < 0 or width not in (2, 4) or 4 * rows_i + nnz_i * (width + 1) > raw_i:
                raise PbxError(f"Invalid gene shard {i} bounds: rows={rows_i}, nnz={nnz_i}, width={width}, raw={raw_i}")
            raw = _decompress(packed, codec, raw_i, label=f"gene_shard[{i}]")
            sizes, idx, vals = _decode_shard(raw, rows_i, nnz_i, width, self._lut)
            nnz = vals.size
            np.cumsum(sizes, dtype=np.int64, out=g_indptr[a + 1 : b + 1])
            g_indptr[a + 1 : b + 1] += pos
            g_indices[pos : pos + nnz] = idx.astype(np.int32, copy=False)
            g_data[pos : pos + nnz] = vals
            pos += nnz
        return sparse.csc_matrix((g_data, g_indices, g_indptr), shape=(self.n_cells, self.n_genes)).tocsr()

    def to_dict(self, *, load_counts: bool = True) -> dict[str, Any]:
        """Return a plain dict `{X, obs, var, obsm, uns}` usable without `anndata` or `pandas`."""
        obs: dict[str, Any] = {}
        obsm: dict[str, np.ndarray] = {}
        for col in self.cell_columns:
            if col == "barcode":
                continue
            b = self.blocks[f"cell/{col}"]
            arr = next(iter(self._read_block(b["name"]).values()))
            if "categories" in b:
                obs[col] = np.asarray(b["categories"], dtype=object)[arr]
            elif isinstance(arr, np.ndarray) and arr.ndim > 1:
                obsm["spatial" if col == "spatial" else f"X_{col}"] = arr
            else:
                obs[col] = arr
        lat = self.latent()
        if lat is not None:
            obsm["X_latent"] = lat
        var: dict[str, Any] = {"gene_name": self.gene_names(), "gene_id": self.gene_ids()}
        if "gene/svg" in self.blocks:
            b_svg = self.blocks["gene/svg"]
            svg = self._read_block("gene/svg")
            var["svg_qval"] = svg["qval"]
            cats = b_svg.get("categories")
            var["svg_category"] = np.asarray(cats, dtype=object)[svg["category"]] if cats else svg["category"]
        return {
            "X": self.read_counts_csr() if load_counts else None,
            "barcodes": self.barcodes(),
            "obs": obs,
            "var": var,
            "obsm": obsm,
            "uns": {"pbx": dict(self.meta)},
            "shape": (self.n_cells, self.n_genes),
        }

    def to_anndata(self, *, load_counts: bool = True):
        """Materialize as an `anndata.AnnData` matching `panbiota_atlas.PbxFile.to_anndata()`."""
        import anndata as ad
        import pandas as pd

        obs: dict[str, Any] = {}
        obsm: dict[str, np.ndarray] = {}
        for col in self.cell_columns:
            if col == "barcode":
                continue
            b = self.blocks[f"cell/{col}"]
            arr = next(iter(self._read_block(b["name"]).values()))
            if "categories" in b:
                obs[col] = pd.Categorical.from_codes(arr, b["categories"])
            elif isinstance(arr, np.ndarray) and arr.ndim > 1:
                obsm["spatial" if col == "spatial" else f"X_{col}"] = arr
            else:
                obs[col] = arr
        lat = self.latent()
        if lat is not None:
            obsm["X_latent"] = lat
        X = self.read_counts_csr() if load_counts else None
        a = ad.AnnData(
            X=X,
            obs=pd.DataFrame(obs, index=pd.Index(self.barcodes(), name="barcode")),
            var=pd.DataFrame({"gene_name": self.gene_names()}, index=pd.Index(self.gene_ids(), name="gene_id")),
            obsm=obsm,
        )
        if "gene/svg" in self.blocks:
            b_svg = self.blocks["gene/svg"]
            svg = self._read_block("gene/svg")
            a.var["svg_qval"] = svg["qval"]
            cats = b_svg.get("categories")
            a.var["svg_category"] = (
                pd.Categorical.from_codes(svg["category"], cats) if cats else pd.Categorical(svg["category"])
            )
        a.uns["pbx"] = {k: v for k, v in self.meta.items() if isinstance(v, (str, int, float))}
        return a


def read_pbx(source: str | os.PathLike[str], *, as_anndata: bool = False, load_counts: bool = True) -> Any:
    """Open a `.pbx` file or URL and return an `AnnData` (if `as_anndata=True`) or plain dict."""
    with PbxReader(source) as r:
        return r.to_anndata(load_counts=load_counts) if as_anndata else r.to_dict(load_counts=load_counts)


def _open_pbx_any(source: str | os.PathLike[str] | PbxReader):
    """Open a `.pbx` source using `panbiota_atlas.PbxFile` if installed, else pure-stdlib `PbxReader`."""
    if isinstance(source, PbxReader):
        return source, False
    try:
        import panbiota_atlas  # type: ignore[import-not-found]

        if hasattr(panbiota_atlas, "PbxFile"):
            return panbiota_atlas.PbxFile(os.fspath(source)), True
    except Exception:
        pass
    return PbxReader(source), True


def summarize_pbx_expression(
    source: str | os.PathLike[str] | PbxReader,
) -> dict[str, Any]:
    """Compute per-gene single-cell expression statistics directly from a `.pbx` file or URL.

    Uses zero external dependencies beyond `numpy` and Python's standard library (streams deflate-raw
    gene shards directly without requiring `scipy`, `anndata`, `pandas`, or `zstandard`).

    Returns a dict with:
      - `n_cells`, `n_genes`, `nnz`, `meta`, `barcodes`, `clusters`, `gene_names`, `gene_ids`
      - `by_gene`: mapping from uppercase gene name and gene ID ->
          `{"gene_name", "gene_id", "expr_cells", "expr_frac", "expr_umi", "top_cluster"}`
    """
    r, owned = _open_pbx_any(source)
    try:
        # Support either PbxReader or panbiota_atlas.PbxFile seamlessly
        if not isinstance(r, PbxReader):
            with PbxReader(os.fspath(source)) as pr:
                return summarize_pbx_expression(pr)

        n_cells = int(r.n_cells)
        n_genes = int(r.n_genes)
        gene_names = r.gene_names()
        gene_ids = r.gene_ids()
        barcodes = r.barcodes()

        clusters: list[str] | None = None
        for cname in ("cluster", "cell_type", "leiden", "louvain"):
            if f"cell/{cname}" in r.blocks:
                raw_c = r.cell_column(cname)
                clusters = [str(x) for x in raw_c]
                break

        cluster_codes: np.ndarray | None = None
        cluster_labels: list[str] = []
        if clusters is not None and len(clusters) == n_cells:
            uniq_map: dict[str, int] = {}
            codes = np.empty(n_cells, dtype=np.int32)
            for ci, lbl in enumerate(clusters):
                code = uniq_map.get(lbl)
                if code is None:
                    code = len(cluster_labels)
                    uniq_map[lbl] = code
                    cluster_labels.append(lbl)
                codes[ci] = code
            cluster_codes = codes

        expr_cells = np.zeros(n_genes, dtype=np.int64)
        expr_umi = np.zeros(n_genes, dtype=np.float64)
        top_clusters: list[str] = ["."] * n_genes
        total_nnz = 0

        c = r.directory.get("counts")
        if c and "genes" in c:
            t_genes = c["genes"]
            starts = t_genes["start"]
            width = int(t_genes["index_width"])
            codec = int(t_genes["codec"])
            n_cl = len(cluster_labels)
            for i in range(len(starts) - 1):
                a, b = int(starts[i]), int(starts[i + 1])
                packed = r._fetch(r.data_offset + int(t_genes["offset"][i]), int(t_genes["size"][i]))
                if (zlib.crc32(packed) & 0xFFFFFFFF) != int(t_genes["crc"][i]):
                    raise PbxError(f"CRC-32 mismatch on gene shard {i}")
                raw = _decompress(packed, codec, int(t_genes["raw"][i]))
                sizes, cell_idx, vals = _decode_shard(raw, b - a, int(t_genes["values"][i]), width, r._lut)
                total_nnz += int(vals.size)
                pos = 0
                for g_off in range(b - a):
                    g = a + g_off
                    cnt = int(sizes[g_off])
                    if cnt <= 0:
                        continue
                    sl_v = vals[pos : pos + cnt]
                    sl_c = cell_idx[pos : pos + cnt]
                    pos += cnt
                    nz = sl_v > 0
                    nc = int(np.count_nonzero(nz))
                    if nc <= 0:
                        continue
                    expr_cells[g] = nc
                    expr_umi[g] = float(np.sum(sl_v[nz], dtype=np.float64))
                    if cluster_codes is not None and n_cl > 0:
                        cc = cluster_codes[sl_c[nz]]
                        sums = np.bincount(cc, weights=sl_v[nz], minlength=n_cl)
                        top_clusters[g] = cluster_labels[int(np.argmax(sums))]
        elif c and "cells" in c:
            n_cl = len(cluster_labels)
            cl_sums = np.zeros((n_genes, n_cl), dtype=np.float64) if (cluster_codes is not None and n_cl > 0) else None
            for a, b, indptr, g_idx, vals in r.iter_cell_chunks():
                total_nnz += int(vals.size)
                nz = vals > 0
                if not np.any(nz):
                    continue
                g_nz = g_idx[nz]
                v_nz = vals[nz]
                np.add.at(expr_cells, g_nz, 1)
                np.add.at(expr_umi, g_nz, v_nz)
                if cl_sums is not None and cluster_codes is not None:
                    row_lens = np.diff(indptr)
                    c_ids = np.repeat(np.arange(a, b, dtype=np.int32), row_lens)[nz]
                    np.add.at(cl_sums, (g_nz, cluster_codes[c_ids]), v_nz)
            if cl_sums is not None:
                has_expr = expr_cells > 0
                best_cl = np.argmax(cl_sums, axis=1)
                for g in np.flatnonzero(has_expr):
                    top_clusters[int(g)] = cluster_labels[int(best_cl[g])]

        denom = float(max(n_cells, 1))
        by_gene: dict[str, dict[str, Any]] = {}
        for g in range(n_genes):
            gname = gene_names[g]
            gid = gene_ids[g]
            rec = {
                "gene_name": gname,
                "gene_id": gid,
                "expr_cells": int(expr_cells[g]),
                "expr_frac": round(float(expr_cells[g]) / denom, 6),
                "expr_umi": round(float(expr_umi[g]), 3),
                "top_cluster": top_clusters[g],
            }
            for key in (gname, gid):
                if key:
                    uk = key.upper()
                    prev = by_gene.get(uk)
                    if prev is None or rec["expr_umi"] > prev["expr_umi"]:
                        by_gene[uk] = rec

        return {
            "n_cells": n_cells,
            "n_genes": n_genes,
            "nnz": total_nnz,
            "meta": dict(r.meta),
            "barcodes": barcodes,
            "clusters": clusters,
            "gene_names": gene_names,
            "gene_ids": gene_ids,
            "by_gene": by_gene,
        }
    finally:
        if owned and hasattr(r, "close"):
            r.close()


def _load_gene_intervals(gtf_or_bed: str | os.PathLike[str]) -> dict[str, list[tuple[int, int, str]]]:
    """Load `(start1, end1, gene_name)` intervals per chromosome from GTF, GFF3, or 4-col BED."""
    import gzip as _gzip

    p = os.fspath(gtf_or_bed)
    opener = _gzip.open if p.endswith(".gz") else open
    intervals: dict[str, list[tuple[int, int, str]]] = {}
    with opener(p, "rt") as fh:
        for line in fh:
            if not line or line.startswith("#"):
                continue
            parts = line.rstrip("\r\n").split("\t")
            if len(parts) < 4:
                continue
            # Detect GTF/GFF3 (9 columns) vs BED (>=4 columns)
            if len(parts) >= 9 and parts[3].isdigit() and parts[4].isdigit():
                ftype = parts[2].lower()
                if ftype not in ("gene", "transcript", "exon"):
                    continue
                chrom = parts[0]
                s1, e1 = int(parts[3]), int(parts[4])
                attrs = parts[8]
                gname = ""
                for tok in attrs.split(";"):
                    tok = tok.strip()
                    if not tok:
                        continue
                    if tok.startswith("gene_name"):
                        val = tok.split("=", 1)[1] if "=" in tok else tok[len("gene_name") :].strip()
                        gname = val.strip(' "\'')
                        break
                    if not gname and tok.startswith(("gene_id", "Name=", "gene=")):
                        val = tok.split("=", 1)[1] if "=" in tok else tok[len("gene_id") :].strip()
                        gname = val.strip(' "\'')
                if gname:
                    intervals.setdefault(chrom, []).append((s1, e1, gname))
            elif parts[1].isdigit() and parts[2].isdigit():
                # 0-based half-open BED -> 1-based closed
                chrom = parts[0]
                s1, e1 = int(parts[1]) + 1, int(parts[2])
                gname = parts[3].strip()
                if gname:
                    intervals.setdefault(chrom, []).append((s1, e1, gname))
    for chrom in intervals:
        intervals[chrom].sort()
    return intervals


def _sanitize_vcf_info(val: str) -> str:
    return "".join(ch if ch not in " \t;=\r\n," else "_" for ch in str(val)) or "."


_BGZF_MAX_BLOCK = 65280
_BGZF_EOF = (
    b"\x1f\x8b\x08\x04\x00\x00\x00\x00\x00\xff\x06\x00BC\x02\x00\x1b\x00"
    b"\x03\x00\x00\x00\x00\x00\x00\x00\x00\x00"
)


class _BgzfTextWriter:
    """Pure-stdlib RFC-1952 BGZF writer (compatible with htslib/samtools/tabix/pysam)."""

    def __init__(self, path: str | os.PathLike[str], level: int = 6):
        self._path = os.fspath(path)
        self._level = int(level)
        self._fh: Any = None
        self._buf = bytearray()

    def __enter__(self) -> "_BgzfTextWriter":
        self._fh = open(self._path, "wb")
        return self

    def _emit_block(self, raw: bytes) -> None:
        comp = zlib.compressobj(self._level, zlib.DEFLATED, -15)
        cdata = comp.compress(raw) + comp.flush()
        bsize = 18 + len(cdata) + 8 - 1
        hdr = struct.pack("<BBBBIBBH2sHH", 31, 139, 8, 4, 0, 0, 255, 6, b"BC", 2, bsize)
        trl = struct.pack("<II", zlib.crc32(raw) & 0xFFFFFFFF, len(raw) & 0xFFFFFFFF)
        self._fh.write(hdr)
        self._fh.write(cdata)
        self._fh.write(trl)

    def write(self, text: str) -> int:
        data = text.encode("utf-8")
        self._buf.extend(data)
        while len(self._buf) >= _BGZF_MAX_BLOCK:
            self._emit_block(bytes(self._buf[:_BGZF_MAX_BLOCK]))
            del self._buf[:_BGZF_MAX_BLOCK]
        return len(text)

    def close(self) -> None:
        if self._fh is not None:
            try:
                if self._buf:
                    self._emit_block(bytes(self._buf))
                    self._buf.clear()
                self._fh.write(_BGZF_EOF)
            finally:
                self._fh.close()
                self._fh = None

    def __exit__(self, *_: Any) -> None:
        self.close()


def _index_vcf_bgzf(path: Path) -> None:
    """Build a fresh `.tbi` tabix index for a BGZF-compressed VCF using statically linked htslib."""
    p_str = os.fspath(path)
    try:
        from ._core import index_vcf_bgzf as _native_index
        _native_index(p_str)
        return
    except Exception:
        pass
    try:
        import pysam
        pysam.tabix_index(p_str, preset="vcf", force=True)
        return
    except Exception:
        pass
    import shutil
    import subprocess
    tbx = shutil.which("tabix")
    if tbx:
        subprocess.check_call([tbx, "-f", "-p", "vcf", p_str])


def annotate_vcf_expression(
    vcf_in: str | os.PathLike[str],
    pbx_source: str | os.PathLike[str] | PbxReader,
    out_vcf: str | os.PathLike[str],
    *,
    gene_intervals: dict[str, list[tuple[int, int, str]]] | None = None,
    gtf: str | os.PathLike[str] | None = None,
    min_cells: int = 1,
    min_umi: float = 1.0,
    expressed_only: bool = False,
) -> dict[str, int]:
    """Annotate VCF records with single-cell gene expression from a `.pbx` file or URL.

    Matches each VCF record to a gene via existing `INFO/GENE=...` (if present) or coordinate
    overlap against `gene_intervals` / `gtf` (GTF, GFF3, or 4-col BED). Appends VCF INFO tags
    `SC_GENE`, `SC_EXPR_CELLS`, `SC_EXPR_FRAC`, `SC_EXPR_UMI`, and `SC_TOP_CLUSTER`.
    When `expressed_only=True`, keeps only records matching a gene with `expr_cells >= min_cells`
    and `expr_umi >= min_umi`.
    """
    import bisect

    summary = summarize_pbx_expression(pbx_source)
    by_gene = summary["by_gene"]

    ivs: dict[str, list[tuple[int, int, str]]] = {}
    if gtf is not None:
        ivs = _load_gene_intervals(gtf)
    if gene_intervals is not None:
        for ch, lst in gene_intervals.items():
            ivs[ch] = sorted(lst)

    # Pre-build prefix max-end arrays per chromosome for O(log G) interval lookup
    iv_starts: dict[str, list[int]] = {}
    iv_max_end: dict[str, list[int]] = {}
    for ch, lst in ivs.items():
        iv_starts[ch] = [x[0] for x in lst]
        me: list[int] = []
        cur = -1
        for _, e1, _ in lst:
            if e1 > cur:
                cur = e1
            me.append(cur)
        iv_max_end[ch] = me

    def lookup_gene(chrom: str, pos1: int, info_str: str) -> str | None:
        if info_str and info_str != ".":
            for item in info_str.split(";"):
                if item.startswith("GENE="):
                    val = item[5:].split(",", 1)[0].strip()
                    if val:
                        return val
        lst = ivs.get(chrom)
        if not lst:
            return None
        starts = iv_starts[chrom]
        me = iv_max_end[chrom]
        idx = bisect.bisect_right(starts, pos1) - 1
        while idx >= 0 and me[idx] >= pos1:
            s1, e1, gn = lst[idx]
            if s1 <= pos1 <= e1:
                return gn
            idx -= 1
        return None

    info_headers = [
        '##INFO=<ID=SC_GENE,Number=1,Type=String,Description="Matched gene symbol or ID from single-cell .pbx expression file">',
        '##INFO=<ID=SC_EXPR_CELLS,Number=1,Type=Integer,Description="Number of cells expressing SC_GENE in .pbx">',
        '##INFO=<ID=SC_EXPR_FRAC,Number=1,Type=Float,Description="Fraction of cells expressing SC_GENE in .pbx">',
        '##INFO=<ID=SC_EXPR_UMI,Number=1,Type=Float,Description="Total UMI/count sum for SC_GENE in .pbx">',
        '##INFO=<ID=SC_TOP_CLUSTER,Number=1,Type=String,Description="Highest-expressing single-cell cluster for SC_GENE in .pbx">',
    ]

    import contextlib
    import gzip
    import sys

    in_path = Path(vcf_in)
    out_str = os.fspath(out_vcf)
    to_stdout = out_str == "-"
    out_path = None if to_stdout else Path(out_str)
    out_gz = (not to_stdout) and out_str.lower().endswith((".gz", ".bgz"))
    with open(in_path, "rb") as _fh:
        in_gz = _fh.read(2) == b"\x1f\x8b"
    tmp_out = None if to_stdout else out_path.with_name(f".{out_path.name}.pbx_tmp.{os.getpid()}")

    n_total = n_annotated = n_expressed = n_written = 0
    headers_added = False
    _open_in = (lambda p: gzip.open(p, "rt", encoding="utf-8")) if in_gz else (lambda p: open(p, "r", encoding="utf-8"))

    if to_stdout:
        out_cm = contextlib.nullcontext(sys.stdout)
    elif out_gz:
        out_cm = _BgzfTextWriter(tmp_out)
    else:
        out_cm = open(tmp_out, "w", encoding="utf-8")

    try:
        with _open_in(in_path) as fi, out_cm as fo:
            for line in fi:
                if line.startswith("##"):
                    fo.write(line)
                    continue
                if line.startswith("#CHROM"):
                    if not headers_added:
                        for h in info_headers:
                            fo.write(h + "\n")
                        headers_added = True
                    fo.write(line)
                    continue
                if not line.strip():
                    continue
                n_total += 1
                parts = line.rstrip("\r\n").split("\t")
                chrom = parts[0]
                pos1 = int(parts[1])
                info = parts[7]
                gname = lookup_gene(chrom, pos1, info)
                rec = by_gene.get(gname.upper()) if gname else None
                is_expr = False
                if rec is not None:
                    n_annotated += 1
                    is_expr = rec["expr_cells"] >= int(min_cells) and rec["expr_umi"] >= float(min_umi)
                    if is_expr:
                        n_expressed += 1
                    tags = (
                        f"SC_GENE={_sanitize_vcf_info(rec['gene_name'])};"
                        f"SC_EXPR_CELLS={rec['expr_cells']};"
                        f"SC_EXPR_FRAC={rec['expr_frac']:.6f};"
                        f"SC_EXPR_UMI={rec['expr_umi']:.3f};"
                        f"SC_TOP_CLUSTER={_sanitize_vcf_info(rec['top_cluster'])}"
                    )
                    parts[7] = tags if (not info or info == ".") else f"{info};{tags}"
                if expressed_only and not is_expr:
                    continue
                fo.write("\t".join(parts) + "\n")
                n_written += 1

        if not to_stdout and tmp_out is not None and out_path is not None:
            for idx_ext in (".tbi", ".csi"):
                stale = Path(str(out_path) + idx_ext)
                if stale.exists():
                    stale.unlink()
            os.replace(tmp_out, out_path)
            if out_gz:
                _index_vcf_bgzf(out_path)
    except Exception:
        if tmp_out is not None and tmp_out.exists():
            tmp_out.unlink(missing_ok=True)
        raise

    return {
        "n_total": n_total,
        "n_annotated": n_annotated,
        "n_expressed": n_expressed,
        "n_written": n_written,
        "pbx_cells": summary["n_cells"],
        "pbx_genes": summary["n_genes"],
        "pbx_nnz": summary["nnz"],
    }
