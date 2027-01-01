#!/usr/bin/env python3
"""Bit-exact lossless codec benchmark for real certificate bytes.

Whole members are accepted only when their SHA-256 matches the published
SHA256SUMS list. Oversized members are represented by complete NumPy
members cut from a downloaded prefix of the zip; those rows are labeled
``zip_member_from_prefix`` and are not treated as a ratio for the whole
member. Synthetic self-checks exercise the transforms and are not entered
in the measurement table.
"""

from __future__ import annotations

import ast
import bz2
import gzip
import hashlib
import io
import json
import lzma
import math
import shutil
import struct
import subprocess
import sys
import zipfile
from pathlib import Path

R2 = 165 * 165


def fail(message: str) -> None:
    raise RuntimeError(message)


def check(condition: bool, message: str) -> None:
    if not condition:
        fail(message)


def sha256_hex(blob: bytes) -> str:
    return hashlib.sha256(blob).hexdigest()


def f6(value: float) -> str:
    return format(value, ".6f")


def ratio(raw: int, compressed: int) -> str:
    if compressed <= 0:
        fail("compressed size is zero")
    return f6(raw / compressed)


def zstd_tool() -> str | None:
    return shutil.which("zstd")


def zstd_version() -> str | None:
    tool = zstd_tool()
    if tool is None:
        return None
    proc = subprocess.run([tool, "--version"], stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    if proc.returncode != 0:
        return None
    line = proc.stdout.decode("utf-8", "replace").splitlines()
    return line[0].strip() if line else "unknown"


def zstd_compress(blob: bytes, level: int) -> bytes:
    tool = zstd_tool()
    if tool is None:
        fail("zstd is not installed")
    proc = subprocess.run(
        [tool, "-T1", "-q", f"-{level}", "-c"],
        input=blob,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    if proc.returncode != 0:
        fail("zstd compress failed")
    return proc.stdout


def zstd_decompress(blob: bytes) -> bytes:
    tool = zstd_tool()
    if tool is None:
        fail("zstd is not installed")
    proc = subprocess.run(
        [tool, "-d", "-q", "-c"],
        input=blob,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
    )
    if proc.returncode != 0:
        fail("zstd decompress failed")
    return proc.stdout


def roundtrip(label: str, blob: bytes, encode, decode) -> dict:
    encoded = encode(blob)
    decoded = decode(encoded)
    if decoded != blob or sha256_hex(decoded) != sha256_hex(blob):
        fail("roundtrip mismatch " + label)
    return {
        "compressed_bytes": len(encoded),
        "ratio_raw_over_compressed": ratio(len(blob), len(encoded)),
        "sha256_ok": True,
    }


def container_codecs(blob: bytes, heavy: bool) -> dict:
    out = {
        "gzip9": roundtrip("gzip9", blob, lambda b: gzip.compress(b, compresslevel=9, mtime=0), gzip.decompress),
        "bz2_9": roundtrip("bz2", blob, lambda b: bz2.compress(b, compresslevel=9), bz2.decompress),
        "lzma6": roundtrip("lzma6", blob, lambda b: lzma.compress(b, preset=6), lzma.decompress),
    }
    if zstd_tool() is not None:
        out["zstd3"] = roundtrip("zstd3", blob, lambda b: zstd_compress(b, 3), zstd_decompress)
        out["zstd9"] = roundtrip("zstd9", blob, lambda b: zstd_compress(b, 9), zstd_decompress)
        if heavy:
            out["zstd19"] = roundtrip("zstd19", blob, lambda b: zstd_compress(b, 19), zstd_decompress)
    return out


def parse_descr(descr: str) -> tuple[str, str, int]:
    if len(descr) < 3 or descr[0] not in "<>|":
        fail("bad descr " + descr)
    kind = descr[1]
    width = descr[2:]
    if not width.isdigit():
        fail("bad descr " + descr)
    itemsize = int(width)
    # NumPy Unicode is UCS-4: the descr width counts characters, not bytes.
    if kind == "U":
        itemsize *= 4
    return descr[0], kind, itemsize


def parse_npy(blob: bytes) -> dict:
    if not blob.startswith(b"\x93NUMPY"):
        fail("not an npy payload")
    major = blob[6]
    if major == 1:
        header_len = int.from_bytes(blob[8:10], "little")
        start = 10
    elif major == 2:
        header_len = int.from_bytes(blob[8:12], "little")
        start = 12
    else:
        fail("unsupported npy version")
    header = blob[start:start + header_len].decode("latin1").strip()
    meta = ast.literal_eval(header)
    descr = str(meta["descr"])
    shape = tuple(int(dim) for dim in meta["shape"])
    fortran = bool(meta["fortran_order"])
    _endian, kind, itemsize = parse_descr(descr)
    count = 1
    for dim in shape:
        count *= dim
    data = bytes(blob[start + header_len:])
    if len(data) != count * itemsize:
        fail("npy data length does not match shape")
    return {
        "descr": descr,
        "kind": kind,
        "itemsize": itemsize,
        "shape": shape,
        "fortran_order": fortran,
        "count": count,
        "data": data,
    }


def entropy_bits(blob: bytes) -> float:
    if not blob:
        return 0.0
    counts = [0] * 256
    for byte in blob:
        counts[byte] += 1
    total = len(blob)
    entropy = 0.0
    for count in counts:
        if count:
            prob = count / total
            entropy -= prob * math.log2(prob)
    return entropy


def lane_entropy(data: bytes, itemsize: int) -> list[str]:
    count = len(data) // itemsize
    if count == 0:
        return []
    values = []
    for lane in range(itemsize):
        values.append(f6(entropy_bits(data[lane::itemsize])))
    return values


def shannon_bytes(data: bytes, itemsize: int) -> int:
    """Order-0 per-lane Shannon size, in bytes, rounded up."""
    count = len(data) // itemsize
    if count == 0:
        return 0
    bits = 0.0
    for lane in range(itemsize):
        bits += entropy_bits(data[lane::itemsize]) * count
    return int(math.ceil(bits / 8.0))


def nonzero_bytes(data: bytes, itemsize: int) -> bytes:
    zero = b"\x00" * itemsize
    parts = []
    count = len(data) // itemsize
    for index in range(count):
        element = data[index * itemsize:(index + 1) * itemsize]
        if element != zero:
            parts.append(element)
    return b"".join(parts)


def zero_fraction(data: bytes, itemsize: int) -> tuple[int, int]:
    zero = b"\x00" * itemsize
    count = len(data) // itemsize
    zeros = 0
    for index in range(count):
        if data[index * itemsize:(index + 1) * itemsize] == zero:
            zeros += 1
    return zeros, count


def shuffle(data: bytes, itemsize: int) -> bytes:
    count = len(data) // itemsize
    out = bytearray(len(data))
    for lane in range(itemsize):
        out[lane * count:(lane + 1) * count] = data[lane::itemsize]
    return bytes(out)


def unshuffle(data: bytes, itemsize: int) -> bytes:
    count = len(data) // itemsize
    out = bytearray(len(data))
    for lane in range(itemsize):
        out[lane::itemsize] = data[lane * count:(lane + 1) * count]
    return bytes(out)


def _mask(itemsize: int) -> int:
    return (1 << (8 * itemsize)) - 1


def delta_sub(data: bytes, itemsize: int) -> bytes:
    mask = _mask(itemsize)
    count = len(data) // itemsize
    out = bytearray(len(data))
    previous = 0
    for index in range(count):
        value = int.from_bytes(data[index * itemsize:(index + 1) * itemsize], "little")
        residual = (value - previous) & mask
        out[index * itemsize:(index + 1) * itemsize] = residual.to_bytes(itemsize, "little")
        previous = value
    return bytes(out)


def undelta_sub(data: bytes, itemsize: int) -> bytes:
    mask = _mask(itemsize)
    count = len(data) // itemsize
    out = bytearray(len(data))
    previous = 0
    for index in range(count):
        residual = int.from_bytes(data[index * itemsize:(index + 1) * itemsize], "little")
        value = (residual + previous) & mask
        out[index * itemsize:(index + 1) * itemsize] = value.to_bytes(itemsize, "little")
        previous = value
    return bytes(out)


def delta_xor(data: bytes, itemsize: int) -> bytes:
    count = len(data) // itemsize
    out = bytearray(len(data))
    previous = 0
    for index in range(count):
        value = int.from_bytes(data[index * itemsize:(index + 1) * itemsize], "little")
        residual = value ^ previous
        out[index * itemsize:(index + 1) * itemsize] = residual.to_bytes(itemsize, "little")
        previous = value
    return bytes(out)


def undelta_xor(data: bytes, itemsize: int) -> bytes:
    count = len(data) // itemsize
    out = bytearray(len(data))
    previous = 0
    for index in range(count):
        residual = int.from_bytes(data[index * itemsize:(index + 1) * itemsize], "little")
        value = residual ^ previous
        out[index * itemsize:(index + 1) * itemsize] = value.to_bytes(itemsize, "little")
        previous = value
    return bytes(out)


def predict_2d(data: bytes, itemsize: int, rows: int, cols: int) -> bytes:
    mask = _mask(itemsize)
    count = len(data) // itemsize
    plane = rows * cols
    if plane <= 0 or count % plane != 0:
        fail("2d predictor shape")
    originals = [
        int.from_bytes(data[index * itemsize:(index + 1) * itemsize], "little")
        for index in range(count)
    ]
    out = bytearray(len(data))
    for base in range(0, count, plane):
        for row in range(rows):
            for col in range(cols):
                index = base + row * cols + col
                left = originals[index - 1] if col else 0
                up = originals[index - cols] if row else 0
                diag = originals[index - cols - 1] if row and col else 0
                residual = (originals[index] - (left + up - diag)) & mask
                out[index * itemsize:(index + 1) * itemsize] = residual.to_bytes(itemsize, "little")
    return bytes(out)


def unpredict_2d(data: bytes, itemsize: int, rows: int, cols: int) -> bytes:
    mask = _mask(itemsize)
    count = len(data) // itemsize
    plane = rows * cols
    values = [0] * count
    out = bytearray(len(data))
    for base in range(0, count, plane):
        for row in range(rows):
            for col in range(cols):
                index = base + row * cols + col
                residual = int.from_bytes(data[index * itemsize:(index + 1) * itemsize], "little")
                left = values[index - 1] if col else 0
                up = values[index - cols] if row else 0
                diag = values[index - cols - 1] if row and col else 0
                value = (residual + left + up - diag) & mask
                values[index] = value
                out[index * itemsize:(index + 1) * itemsize] = value.to_bytes(itemsize, "little")
    return bytes(out)


def zeropack(data: bytes, itemsize: int) -> bytes:
    count = len(data) // itemsize
    bitmap = bytearray((count + 7) // 8)
    packed = bytearray()
    zero = b"\x00" * itemsize
    for index in range(count):
        element = data[index * itemsize:(index + 1) * itemsize]
        if element != zero:
            bitmap[index >> 3] |= 1 << (index & 7)
            packed.extend(element)
    return struct.pack(">BI", itemsize, count) + bytes(bitmap) + bytes(packed)


def zerounpack(blob: bytes) -> bytes:
    itemsize, count = struct.unpack(">BI", blob[:5])
    bitmap_len = (count + 7) // 8
    bitmap = blob[5:5 + bitmap_len]
    packed = blob[5 + bitmap_len:]
    out = bytearray(count * itemsize)
    cursor = 0
    for index in range(count):
        if bitmap[index >> 3] & (1 << (index & 7)):
            out[index * itemsize:(index + 1) * itemsize] = packed[cursor:cursor + itemsize]
            cursor += itemsize
    if cursor != len(packed):
        fail("zero-pack length")
    return bytes(out)


def element_at(data: bytes, itemsize: int, index: int) -> bytes:
    return data[index * itemsize:(index + 1) * itemsize]


def conj_element(element: bytes) -> bytes:
    out = bytearray(element)
    out[-1] ^= 0x80
    return bytes(out)


def plane_flags(data: bytes, itemsize: int, shape: tuple[int, ...], kind: str) -> dict:
    if len(shape) < 2 or shape[-1] != shape[-2] or shape[-1] == 0:
        return {"square_planes": False}
    cols = shape[-1]
    plane = cols * cols
    count = len(data) // itemsize
    if count % plane != 0:
        return {"square_planes": False}
    planes = count // plane
    symmetric = 0
    hermitian = 0
    complex_kind = kind == "c"
    for base in range(0, count, plane):
        sym = True
        herm = complex_kind
        for row in range(cols):
            for col in range(row + 1, cols):
                left = element_at(data, itemsize, base + row * cols + col)
                right = element_at(data, itemsize, base + col * cols + row)
                if left != right:
                    sym = False
                if complex_kind and conj_element(left) != right:
                    herm = False
            if not sym and not herm:
                break
        if sym:
            symmetric += 1
        if herm:
            hermitian += 1
    return {
        "square_planes": True,
        "planes": planes,
        "plane_n": cols,
        "byte_symmetric_planes": symmetric,
        "conj_symmetric_planes": hermitian if complex_kind else None,
    }


def bandwidth(data: bytes, itemsize: int, shape: tuple[int, ...]) -> dict | None:
    if len(shape) != 2:
        return None
    rows, cols = shape
    count = len(data) // itemsize
    if count != rows * cols:
        return None
    zero = b"\x00" * itemsize
    max_off = 0
    nonzero = 0
    for row in range(rows):
        for col in range(cols):
            if element_at(data, itemsize, row * cols + col) != zero:
                nonzero += 1
                off = row - col if row >= col else col - row
                if off > max_off:
                    max_off = off
    return {"nonzero": nonzero, "max_abs_i_minus_j": max_off}


def triangle_pack(data: bytes, itemsize: int, cols: int, mode: str) -> bytes:
    count = len(data) // itemsize
    if count != cols * cols:
        fail("triangle pack requires one square matrix")
    packed = bytearray()
    for row in range(cols):
        for col in range(row, cols):
            packed.extend(element_at(data, itemsize, row * cols + col))
    return struct.pack(">BII", itemsize, cols, 1 if mode == "conj" else 0) + bytes(packed)


def triangle_unpack(blob: bytes) -> bytes:
    itemsize, cols, mode = struct.unpack(">BII", blob[:9])
    packed = blob[9:]
    count = cols * cols
    out = bytearray(count * itemsize)
    cursor = 0
    for row in range(cols):
        for col in range(row, cols):
            element = packed[cursor:cursor + itemsize]
            cursor += itemsize
            out[(row * cols + col) * itemsize:(row * cols + col + 1) * itemsize] = element
            if row != col:
                mirror = conj_element(element) if mode == 1 else element
                out[(col * cols + row) * itemsize:(col * cols + row + 1) * itemsize] = mirror
    if cursor != len(packed):
        fail("triangle length")
    return bytes(out)


def best_entry(codecs: dict) -> dict:
    name = min(codecs, key=lambda key: codecs[key]["compressed_bytes"])
    return {"name": name, **codecs[name]}


def analyze_numeric(parsed: dict, deep: bool) -> dict:
    data = parsed["data"]
    itemsize = parsed["itemsize"]
    zeros, count = zero_fraction(data, itemsize)
    kept = nonzero_bytes(data, itemsize)
    report = {
        "descr": parsed["descr"],
        "kind": parsed["kind"],
        "shape": list(parsed["shape"]),
        "fortran_order": parsed["fortran_order"],
        "data_bytes": len(data),
        "elements": count,
        "zero_elements": zeros,
        "zero_fraction": f6(zeros / count) if count else "0.000000",
        "lane_entropy_bits": lane_entropy(data, itemsize),
        "lane_shannon_bytes": shannon_bytes(data, itemsize),
        "nonzero_bytes": len(kept),
        "nonzero_lane_entropy_bits": lane_entropy(kept, itemsize) if kept else [],
        "nonzero_lane_shannon_bytes": shannon_bytes(kept, itemsize) if kept else 0,
        "byte_entropy_bits": f6(entropy_bits(data)),
    }
    planes = plane_flags(data, itemsize, parsed["shape"], parsed["kind"])
    report["planes"] = planes
    band = bandwidth(data, itemsize, parsed["shape"])
    if band is not None:
        report["bandwidth"] = band
    transforms = {}
    if count >= 2 and itemsize in (4, 8, 16) and parsed["kind"] in ("f", "c", "i", "u"):
        transforms["shuffle_zstd3"] = roundtrip(
            "shuffle",
            data,
            lambda blob, n=itemsize: zstd_compress(shuffle(blob, n), 3),
            lambda blob, n=itemsize: unshuffle(zstd_decompress(blob), n),
        ) if zstd_tool() else roundtrip(
            "shuffle-zlib",
            data,
            lambda blob, n=itemsize: gzip.compress(shuffle(blob, n), compresslevel=9, mtime=0),
            lambda blob, n=itemsize: unshuffle(gzip.decompress(blob), n),
        )
        transforms["xor_shuffle_zstd3"] = _xor_shuffle(data, itemsize)
        transforms["sub_shuffle_zstd3"] = _sub_shuffle(data, itemsize)
        transforms["zeropack_zstd3"] = roundtrip(
            "zeropack",
            data,
            lambda blob, n=itemsize: zstd_compress(zeropack(blob, n), 3) if zstd_tool() else gzip.compress(zeropack(blob, n), compresslevel=9, mtime=0),
            lambda blob, n=itemsize: zerounpack(zstd_decompress(blob) if zstd_tool() else gzip.decompress(blob)),
        )
        if (
            not parsed["fortran_order"]
            and len(parsed["shape"]) >= 2
            and parsed["shape"][-1] > 1
            and parsed["shape"][-2] > 1
            and count <= 400_000
        ):
            rows = parsed["shape"][-2]
            cols = parsed["shape"][-1]
            transforms["pred2d_shuffle_zstd3"] = roundtrip(
                "pred2d",
                data,
                lambda blob, n=itemsize, r=rows, c=cols: (
                    zstd_compress(shuffle(predict_2d(blob, n, r, c), n), 3)
                    if zstd_tool() else gzip.compress(shuffle(predict_2d(blob, n, r, c), n), compresslevel=9, mtime=0)
                ),
                lambda blob, n=itemsize, r=rows, c=cols: unpredict_2d(
                    unshuffle(zstd_decompress(blob) if zstd_tool() else gzip.decompress(blob), n),
                    n, r, c,
                ),
            )
        if (
            len(parsed["shape"]) == 2
            and parsed["shape"][0] == parsed["shape"][1]
            and not parsed["fortran_order"]
            and planes.get("byte_symmetric_planes") == 1
        ):
            cols = parsed["shape"][0]
            transforms["triangle_zstd3"] = roundtrip(
                "triangle",
                data,
                lambda blob, n=itemsize, c=cols: (
                    zstd_compress(triangle_pack(blob, n, c, "byte"), 3)
                    if zstd_tool() else gzip.compress(triangle_pack(blob, n, c, "byte"), compresslevel=9, mtime=0)
                ),
                lambda blob: triangle_unpack(zstd_decompress(blob) if zstd_tool() else gzip.decompress(blob)),
            )
        elif (
            len(parsed["shape"]) == 2
            and parsed["shape"][0] == parsed["shape"][1]
            and parsed["kind"] == "c"
            and not parsed["fortran_order"]
            and planes.get("conj_symmetric_planes") == 1
        ):
            cols = parsed["shape"][0]
            transforms["triangle_conj_zstd3"] = roundtrip(
                "triangle-conj",
                data,
                lambda blob, n=itemsize, c=cols: (
                    zstd_compress(triangle_pack(blob, n, c, "conj"), 3)
                    if zstd_tool() else gzip.compress(triangle_pack(blob, n, c, "conj"), compresslevel=9, mtime=0)
                ),
                lambda blob: triangle_unpack(zstd_decompress(blob) if zstd_tool() else gzip.decompress(blob)),
            )
        if deep and zstd_tool() is not None:
            transforms["shuffle_zstd19"] = roundtrip(
                "shuffle19",
                data,
                lambda blob, n=itemsize: zstd_compress(shuffle(blob, n), 19),
                lambda blob, n=itemsize: unshuffle(zstd_decompress(blob), n),
            )
    report["transforms"] = transforms
    if transforms:
        report["best_transform"] = best_entry(transforms)
    return report


def _xor_shuffle(data: bytes, itemsize: int) -> dict:
    def encode(blob: bytes, n: int = itemsize) -> bytes:
        packed = shuffle(delta_xor(blob, n), n)
        return zstd_compress(packed, 3) if zstd_tool() else gzip.compress(packed, compresslevel=9, mtime=0)

    def decode(blob: bytes, n: int = itemsize) -> bytes:
        packed = zstd_decompress(blob) if zstd_tool() else gzip.decompress(blob)
        return undelta_xor(unshuffle(packed, n), n)

    return roundtrip("xor-shuffle", data, encode, decode)


def _sub_shuffle(data: bytes, itemsize: int) -> dict:
    def encode(blob: bytes, n: int = itemsize) -> bytes:
        packed = shuffle(delta_sub(blob, n), n)
        return zstd_compress(packed, 3) if zstd_tool() else gzip.compress(packed, compresslevel=9, mtime=0)

    def decode(blob: bytes, n: int = itemsize) -> bytes:
        packed = zstd_decompress(blob) if zstd_tool() else gzip.decompress(blob)
        return undelta_sub(unshuffle(packed, n), n)

    return roundtrip("sub-shuffle", data, encode, decode)


def load_sums(path: Path) -> dict[str, str]:
    out = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line:
            continue
        digest, name = line.split("  ", 1)
        out[name] = digest
    return out


def zone_of(box: list) -> dict:
    rho0, rho1, z0, z1 = [float.fromhex(value) if isinstance(value, str) else float(value) for value in box]
    near = rho0 * rho0 + z0 * z0
    far = rho1 * rho1 + z1 * z1
    if near > R2:
        disk = "outside"
    elif far <= R2:
        disk = "inside"
    else:
        disk = "straddle"
    if rho0 >= 165 or z0 >= 165:
        square = "outside"
    elif rho1 <= 165 and z1 <= 165:
        square = "inside"
    else:
        square = "straddle"

    def axis_zone(near: float, far: float) -> str:
        if near >= 165:
            return "outside"
        if far <= 165:
            return "inside"
        return "straddle"

    return {
        "disk": disk,
        "square": square,
        "rho_axis": axis_zone(rho0, rho1),
        "z_axis": axis_zone(z0, z1),
    }


def geometry_census(cells_path: Path, sums: dict[str, str]) -> dict:
    document = json.loads(cells_path.read_text(encoding="utf-8"))
    cells = document["cells"]
    raw_h0 = document["H0"]
    h0 = float.fromhex(raw_h0) if isinstance(raw_h0, str) else float(raw_h0)
    info = {}
    cell_disk: dict[str, int] = {}
    cell_square: dict[str, int] = {}
    cell_rho: dict[str, int] = {}
    cell_z: dict[str, int] = {}
    formula_mismatches = 0
    for cell in cells:
        level, index_i, index_j = cell["id"]
        cid = "%d_%d_%d" % (level, index_i, index_j)
        zone = zone_of(cell["box"])
        info[cid] = zone
        cell_disk[zone["disk"]] = cell_disk.get(zone["disk"], 0) + 1
        cell_square[zone["square"]] = cell_square.get(zone["square"], 0) + 1
        cell_rho[zone["rho_axis"]] = cell_rho.get(zone["rho_axis"], 0) + 1
        cell_z[zone["z_axis"]] = cell_z.get(zone["z_axis"], 0) + 1
        scale = h0 / (2 ** level)
        expect = [index_i * scale, (index_i + 1) * scale, index_j * scale, (index_j + 1) * scale]
        got = [float.fromhex(value) if isinstance(value, str) else float(value) for value in cell["box"]]
        if any(left != right for left, right in zip(expect, got)):
            formula_mismatches += 1
    groups = {
        "ports": {"disk": {}, "square": {}, "rho_axis": {}, "z_axis": {}},
        "holds": {"disk": {}, "square": {}, "rho_axis": {}, "z_axis": {}},
        "models": {"disk": {}, "square": {}, "rho_axis": {}, "z_axis": {}},
    }

    def bump(table: dict, key: str) -> None:
        table[key] = table.get(key, 0) + 1

    missing = 0
    for name in sums:
        if name.startswith("count/ports/") and name.endswith(".npz"):
            cid = name.split("/")[3][:-4]
            kind = "ports"
        elif name.startswith("count/holds/") and name.endswith(".npz"):
            cid = name.split("/")[2][:-4]
            kind = "holds"
        elif name.startswith("count/models/") and name.endswith(".npz"):
            cid = name.split("/")[2][:-4]
            kind = "models"
        else:
            continue
        zone = info.get(cid)
        if zone is None:
            missing += 1
            continue
        bump(groups[kind]["disk"], zone["disk"])
        bump(groups[kind]["square"], zone["square"])
        bump(groups[kind]["rho_axis"], zone["rho_axis"])
        bump(groups[kind]["z_axis"], zone["z_axis"])
    port_total = sum(groups["ports"]["disk"].values())
    if port_total == 0:
        fail("port census is empty")
    return {
        "radius": 165,
        "box_axes": ["rho0", "rho1", "z0", "z1"],
        "box_formula": "[i*H0/2^level, (i+1)*H0/2^level, j*H0/2^level, (j+1)*H0/2^level]",
        "H0": format(h0, ".1f"),
        "formula_mismatches": formula_mismatches,
        "cells": len(info),
        "cell_disk": cell_disk,
        "cell_square": cell_square,
        "cell_rho_axis": cell_rho,
        "cell_z_axis": cell_z,
        "files": groups,
        "unmatched_files": missing,
        "file_count_total": len(sums),
        "port_files": sum(groups["ports"]["disk"].values()),
        "port_file_share": f6(sum(groups["ports"]["disk"].values()) / len(sums)),
        "port_interior": groups["ports"]["disk"].get("inside", 0),
        "port_straddle": groups["ports"]["disk"].get("straddle", 0),
        "port_strict_exterior": groups["ports"]["disk"].get("outside", 0),
        "port_interior_share_of_ports": f6(groups["ports"]["disk"].get("inside", 0) / port_total),
        "port_straddle_share_of_ports": f6(groups["ports"]["disk"].get("straddle", 0) / port_total),
        "port_strict_exterior_share_of_ports": f6(groups["ports"]["disk"].get("outside", 0) / port_total),
    }


def bucket_of(name: str) -> str:
    if "/ports/" in name:
        return "ports"
    if "/holds/" in name:
        return "holds"
    if "/models/" in name:
        return "models"
    if "/fields/" in name:
        return "fields"
    return "other"


def census_summary(path: Path) -> dict:
    counts: dict[str, int] = {}
    sizes: dict[str, int] = {}
    members = 0
    with path.open("r", encoding="utf-8") as handle:
        for line in handle:
            line = line.strip()
            if not line:
                continue
            entry = json.loads(line)
            if "name" not in entry:
                continue
            members += 1
            bucket = bucket_of(entry["name"])
            counts[bucket] = counts.get(bucket, 0) + 1
            sizes[bucket] = sizes.get(bucket, 0) + int(entry["size"])
    return {"members_walked": members, "count": counts, "bytes": sizes}


def select_prefix(path: Path) -> bool:
    """Full codec pass for informative prefix members, not every sibling block."""
    name = path.name
    if path.parent.name.startswith("count__hold_splines"):
        return path.stat().st_size >= 512
    return name in ("b_0_0.npy", "Xb_0_0.npy", "Xc_0_0.npy")


def analyze_file(path: Path, role: str, rel: str, heavy: bool) -> dict:
    blob = path.read_bytes()
    record = {
        "name": rel,
        "role": role,
        "sha256": sha256_hex(blob),
        "raw_bytes": len(blob),
        "codecs": container_codecs(blob, heavy),
    }
    record["best_codec"] = best_entry(record["codecs"])
    arrays = []
    if path.suffix == ".npz":
        with zipfile.ZipFile(io.BytesIO(blob)) as archive:
            for info in archive.infolist():
                payload = archive.read(info)
                if payload.startswith(b"\x93NUMPY"):
                    parsed = parse_npy(payload)
                    arrays.append({"member": info.filename, "zip_method": info.compress_type, **analyze_numeric(parsed, heavy)})
    elif path.suffix == ".npy" and blob.startswith(b"\x93NUMPY"):
        parsed = parse_npy(blob)
        arrays.append({"member": path.name, **analyze_numeric(parsed, heavy)})
    if arrays:
        record["arrays"] = arrays
    return record


def prefix_zero_scan(path: Path) -> dict:
    blob = path.read_bytes()
    if not blob.startswith(b"\x93NUMPY"):
        return {"name": path.name, "raw_bytes": len(blob)}
    parsed = parse_npy(blob)
    zeros, count = zero_fraction(parsed["data"], parsed["itemsize"])
    return {
        "name": path.name,
        "descr": parsed["descr"],
        "shape": list(parsed["shape"]),
        "data_bytes": len(parsed["data"]),
        "zero_fraction": f6(zeros / count) if count else "0.000000",
    }


def self_check() -> None:
    raw = bytes((index * 13 + 7) & 0xFF for index in range(64))
    check(unshuffle(shuffle(raw, 8), 8) == raw, "shuffle")
    check(undelta_xor(delta_xor(raw, 8), 8) == raw, "xor")
    check(undelta_sub(delta_sub(raw, 8), 8) == raw, "sub")
    check(zerounpack(zeropack(raw, 8)) == raw, "zero")
    square = bytearray(4 * 8)
    for index in range(4):
        square[index * 8] = index
    # Make a symmetric 2x2 of itemsize 8.
    sym = bytearray(32)
    sym[0:8] = b"\x01" + b"\x00" * 7
    sym[8:16] = b"\x02" + b"\x00" * 7
    sym[16:24] = b"\x02" + b"\x00" * 7
    sym[24:32] = b"\x03" + b"\x00" * 7
    check(triangle_unpack(triangle_pack(bytes(sym), 8, 2, "byte")) == bytes(sym), "triangle")
    plane = bytes((index * 3) & 0xFF for index in range(4 * 8))
    check(unpredict_2d(predict_2d(plane, 8, 2, 2), 8, 2, 2) == plane, "pred2d")


def main() -> None:
    self_check()
    root = Path(__file__).resolve().parent
    real = root / "real_hf"
    sums_path = real / "SHA256SUMS"
    if not sums_path.is_file():
        fail("published SHA256SUMS is not available")
    sums = load_sums(sums_path)
    files_root = real / "files"
    rows = []
    verified = []
    for path in sorted(files_root.rglob("*")) if files_root.is_dir() else []:
        if not path.is_file() or "prefix_members" in path.parts:
            continue
        rel = path.relative_to(files_root).as_posix()
        digest = sha256_hex(path.read_bytes())
        if sums.get(rel) != digest:
            continue
        heavy = path.stat().st_size >= 32_768
        record = analyze_file(path, "whole_member", rel, heavy)
        rows.append(record)
        verified.append(rel)
    sample_roots = []
    for candidate in (root / "samples", root.parent / "samples"):
        if candidate.is_dir() and candidate not in sample_roots:
            sample_roots.append(candidate)
    for samples in sample_roots:
        for path in sorted(samples.rglob("*")):
            if not path.is_file():
                continue
            rel = path.relative_to(samples).as_posix()
            # Accept a sample only when its path relative to samples matches SHA256SUMS.
            digest = sha256_hex(path.read_bytes())
            key = rel[len("alpha1/"):] if rel.startswith("alpha1/") else rel
            if sums.get(key) == digest and key not in verified and path.stat().st_size <= 8_000_000:
                rows.append(analyze_file(path, "whole_member", key, path.stat().st_size >= 32_768))
                verified.append(key)
    prefix_root = files_root / "prefix_members"
    prefix_notes = []
    if prefix_root.is_dir():
        for parent in sorted(p for p in prefix_root.iterdir() if p.is_dir()):
            scans = []
            for path in sorted(parent.glob("*.npy")):
                scans.append(prefix_zero_scan(path))
                if select_prefix(path):
                    rel = "prefix_members/" + parent.name + "/" + path.name
                    deep = path.stat().st_size >= 16_384
                    rows.append(analyze_file(path, "zip_member_from_prefix", rel, deep))
            prefix_notes.append({
                "source_member": parent.name.replace("__", "/"),
                "extracted_members": len(scans),
                "extracted_data_bytes": sum(item.get("data_bytes", item.get("raw_bytes", 0)) for item in scans),
                "zero_scan": scans,
            })
    geometry = None
    cells_path = files_root / "count" / "cells.json"
    if cells_path.is_file() and sha256_hex(cells_path.read_bytes()) == sums.get("count/cells.json"):
        geometry = geometry_census(cells_path, sums)
    walk = None
    meta_path = real / "fetch_meta.json"
    census_path = real / "header_census.jsonl"
    if meta_path.is_file():
        meta = json.loads(meta_path.read_text(encoding="utf-8"))
        walk = {
            "walk_stop": meta.get("walk_stop"),
            "headers_recorded": meta.get("headers_recorded"),
            "class_count": meta.get("class_count"),
            "class_bytes": meta.get("class_bytes"),
            "network_bytes": meta.get("network_bytes"),
            "part00_bytes": meta.get("part00_content_range_total"),
            "part06_bytes": meta.get("part06_content_range_total"),
            "archive_bytes": meta.get("archive_bytes"),
            "downloaded_whole": [
                {"name": item["name"], "size": item["size"], "sha256": item["sha256"]}
                for item in meta.get("downloaded", [])
            ],
            "prefixes": [
                {
                    "name": item["name"],
                    "file_size": item["file_size"],
                    "prefix_bytes": item["prefix_bytes"],
                    "members": [
                        {"member": member["member"], "nbytes": member["nbytes"], "sha256": member["sha256"]}
                        for member in item.get("members", [])
                    ],
                }
                for item in meta.get("prefixes", [])
            ],
            "tail_members": meta.get("tail_members", []),
        }
    elif census_path.is_file():
        walk = census_summary(census_path)
    report = {
        "result": "PASS",
        "codecs_detected": {
            "gzip": True,
            "bz2": True,
            "lzma": True,
            "zstd_cli": zstd_version(),
        },
        "verified_whole_members": verified,
        "files": rows,
        "prefix_sources": prefix_notes,
        "geometry": geometry,
        "walk": walk,
        "rules": {
            "whole_member": "SHA-256 matches the published SHA256SUMS entry. Ratios are for that complete file.",
            "zip_member_from_prefix": "A complete zip local member inside a prefix of a larger file. Not a ratio for the whole file.",
            "ratio": "raw_bytes / compressed_bytes. Greater than 1 means the compressed form is smaller.",
            "lane0": "For little-endian IEEE storage, lane 0 is the least-significant mantissa byte.",
        },
    }
    text = json.dumps(report, indent=2, sort_keys=True) + "\n"
    (root / "codec_bench_report.json").write_text(text, encoding="utf-8")
    sys.stdout.write(text)


if __name__ == "__main__":
    main()
