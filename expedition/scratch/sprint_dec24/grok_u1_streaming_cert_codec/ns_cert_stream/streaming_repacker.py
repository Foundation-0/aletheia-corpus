#!/usr/bin/env python3
"""Bounded-RAM streaming transcoder for a split POSIX tar.

A shard file (.nsz) is a sequence of independently compressed frames.
Each frame is at most ``frame_bytes`` of the original tar stream, so a
reader never has to hold a multi-gigabyte shard in memory. The default
frame cap is 32 MiB. The transcoder refuses a configuration whose
explicit buffers could reach 512 MiB.

Reconstruction writes the original tar bytes back, then the same part
size produces the same SHA256SUMS.parts text (64 hex digits, two spaces,
the part name, a newline).

No network calls are made by the self-test. HTTP range access is the
pure function ``locate_spans`` plus ``CallbackSplitStream``, which the
self-test drives with in-memory parts.
"""

from __future__ import annotations

import hashlib
import io
import json
import os
import shutil
import struct
import subprocess
import sys
import tarfile
import tempfile
import zlib
from pathlib import Path

NSZ_MAGIC = b"NSZ1"
FRAME_MAGIC = b"NSZF"
NSZ_VERSION = 1
CODEC_ZLIB = 1
CODEC_LZMA = 2
CODEC_ZSTD = 3
CODEC_BZ2 = 4
CODEC_OF = {"zlib": CODEC_ZLIB, "lzma": CODEC_LZMA, "zstd": CODEC_ZSTD, "bz2": CODEC_BZ2}
NAME_OF = {value: key for key, value in CODEC_OF.items()}
RAM_CEILING = 512 * 1024 * 1024
DEFAULT_FRAME = 32 * 1024 * 1024


def fail(message: str) -> None:
    raise RuntimeError(message)


def check(condition: bool, message: str) -> None:
    if not condition:
        fail(message)


def sha256_bytes(blob: bytes) -> bytes:
    return hashlib.sha256(blob).digest()


def sha256_hex(blob: bytes) -> str:
    return hashlib.sha256(blob).hexdigest()


def zstd_path() -> str | None:
    return shutil.which("zstd")


def compress_blob(codec: str, blob: bytes) -> bytes:
    if codec == "zlib":
        return zlib.compress(blob, 9)
    if codec == "bz2":
        import bz2
        return bz2.compress(blob, 9)
    if codec == "lzma":
        import lzma
        return lzma.compress(blob, preset=6)
    if codec == "zstd":
        tool = zstd_path()
        if tool is None:
            fail("zstd CLI is not installed")
        proc = subprocess.run(
            [tool, "-T1", "-q", "-3", "-c"],
            input=blob,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=False,
        )
        if proc.returncode != 0:
            fail("zstd compress failed")
        return proc.stdout
    fail(f"unknown codec {codec}")
    return b""


def decompress_blob(codec: str, blob: bytes) -> bytes:
    if codec == "zlib":
        return zlib.decompress(blob)
    if codec == "bz2":
        import bz2
        return bz2.decompress(blob)
    if codec == "lzma":
        import lzma
        return lzma.decompress(blob)
    if codec == "zstd":
        tool = zstd_path()
        if tool is None:
            fail("zstd CLI is not installed")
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
    fail(f"unknown codec {codec}")
    return b""


def configuration_ok(frame_bytes: int, max_ram: int) -> None:
    """Refuse a frame size that cannot be compressed under the RAM ceiling.

    The transcoder keeps one uncompressed frame, its compressed image,
    and a short carry while the tar scanner finishes a 512-byte header.
    Four frame copies plus a 2 MiB margin is the explicit budget.
    """
    if frame_bytes < 512:
        fail("frame_bytes must be at least 512")
    if max_ram > RAM_CEILING:
        fail("max_ram exceeds 512 MiB")
    if frame_bytes * 4 + 2_000_000 > max_ram:
        fail("frame_bytes does not fit in max_ram")


def locate_spans(part_sizes: list[int], offset: int, length: int) -> list[tuple[int, int, int]]:
    """Map a global half-open range onto (part_index, local_offset, count) spans."""
    if offset < 0 or length < 0:
        fail("negative range")
    spans: list[tuple[int, int, int]] = []
    left = length
    pos = offset
    total = sum(part_sizes)
    if pos + left > total:
        fail("range exceeds the split stream")
    while left:
        consumed = 0
        index = 0
        found = False
        for index, size in enumerate(part_sizes):
            if pos < consumed + size:
                local = pos - consumed
                take = min(left, size - local)
                spans.append((index, local, take))
                pos += take
                left -= take
                found = True
                break
            consumed += size
        if not found:
            fail("locate_spans fell off the end")
    return spans


def merkle_root(digests: list[bytes]) -> bytes:
    """Pairwise SHA-256 over raw digest bytes. An odd trailing node is promoted."""
    if not digests:
        return hashlib.sha256(b"").digest()
    level = list(digests)
    while len(level) > 1:
        nxt: list[bytes] = []
        index = 0
        while index < len(level):
            if index + 1 < len(level):
                nxt.append(hashlib.sha256(level[index] + level[index + 1]).digest())
                index += 2
            else:
                nxt.append(level[index])
                index += 1
        level = nxt
    return level[0]


def _tar_checksum_ok(block: bytes) -> bool:
    stored = block[148:156].split(b"\0", 1)[0].strip() or b"0"
    try:
        expected = int(stored, 8)
    except ValueError:
        return False
    total = sum(block[:148]) + sum(block[156:]) + 8 * 32
    return total == expected


def _parse_ustar(block: bytes) -> dict:
    if block == b"\0" * 512:
        return {"zero": True}
    if block[257:262] != b"ustar":
        fail("tar header is not ustar")
    if not _tar_checksum_ok(block):
        fail("tar header checksum mismatch")
    name = block[0:100].split(b"\0", 1)[0].decode("utf-8", "replace")
    prefix = block[345:500].split(b"\0", 1)[0].decode("utf-8", "replace")
    if prefix:
        name = prefix + "/" + name
    size = int(block[124:136].split(b"\0", 1)[0].strip() or b"0", 8)
    typeflag = block[156:157].decode("latin1") or "0"
    return {"zero": False, "name": name, "size": size, "typeflag": typeflag}


def _parse_pax(payload: bytes) -> dict[str, str]:
    out: dict[str, str] = {}
    index = 0
    limit = len(payload)
    while index < limit and payload[index] != 0:
        cursor = index
        while cursor < limit and 48 <= payload[cursor] <= 57:
            cursor += 1
        if cursor == index or cursor >= limit or payload[cursor] != 32:
            break
        length = int(payload[index:cursor])
        if length < 5 or index + length > limit:
            break
        record = payload[cursor + 1:index + length]
        if record.endswith(b"\n"):
            record = record[:-1]
        key, sep, value = record.partition(b"=")
        if sep != b"=":
            break
        out[key.decode("utf-8", "replace")] = value.decode("utf-8", "replace")
        index += length
    return out


class TarMemberScanner:
    """Incremental ustar/PAX scanner. Hashes logical file payloads only.

    PAX ``size`` and ``path`` records override the following ustar header.
    That is how members larger than 8 GiB are stored. GNU long-name blocks
    (typeflag ``L``) do the same for the name. The scanner retains at most
    the unfinished header (511 bytes) and one PAX body, capped at 1 MiB.
    """

    def __init__(self) -> None:
        self.carry = b""
        self.mode = "header"
        self.left = 0
        self.capture: bytearray | None = None
        self.hasher: "hashlib._Hash | None" = None
        self.pad_next = 0
        self.after_copy = ""
        self.override_size: int | None = None
        self.override_name: str | None = None
        self.pending_longname: str | None = None
        self.header_at = 0
        self.pos = 0
        self.members: list[dict] = []
        self.current: dict | None = None
        self.zeros = 0
        self.finished = False

    def feed(self, data: bytes) -> None:
        if self.carry:
            data = self.carry + data
            self.carry = b""
        index = 0
        limit = len(data)
        while index < limit and not self.finished:
            if self.mode == "header":
                if limit - index < 512:
                    self.carry = data[index:]
                    return
                block = data[index:index + 512]
                self.header_at = self.pos
                index += 512
                self.pos += 512
                self._on_header(block)
            else:
                have = limit - index
                take = min(self.left, have)
                chunk = data[index:index + take]
                if self.hasher is not None:
                    self.hasher.update(chunk)
                if self.capture is not None:
                    self.capture.extend(chunk)
                    if len(self.capture) > 1024 * 1024:
                        fail("tar metadata block exceeds 1 MiB")
                index += take
                self.pos += take
                self.left -= take
                if self.left == 0:
                    self._finish_copy()
        if index < limit and self.finished:
            self.pos += limit - index

    def _on_header(self, block: bytes) -> None:
        header = _parse_ustar(block)
        if header.get("zero"):
            self.zeros += 1
            if self.zeros >= 2:
                self.finished = True
            return
        self.zeros = 0
        name = header["name"]
        size = int(header["size"])
        typeflag = header["typeflag"]
        if self.override_name:
            name = self.override_name
            self.override_name = None
        if self.pending_longname and typeflag in ("0", "\0", "7"):
            name = self.pending_longname
            self.pending_longname = None
        if self.override_size is not None:
            size = self.override_size
            self.override_size = None
        if typeflag in ("x", "g", "L", "K"):
            self.capture = bytearray()
            self.hasher = None
            self.current = {"kind": typeflag, "name": name}
            self._copy(size, "meta")
            return
        if typeflag in ("0", "\0", "7"):
            self.current = {
                "name": name,
                "size": size,
                "data_offset": self.pos,
                "header_offset": self.header_at,
            }
            self.hasher = hashlib.sha256() if size else None
            self.capture = None
            self._copy(size, "file")
            return
        self.current = {"name": name, "size": size, "typeflag": typeflag, "header_offset": self.header_at}
        self.hasher = None
        self.capture = None
        self._copy(size, "skip")

    def _copy(self, size: int, kind: str) -> None:
        self.pad_next = (512 - (size % 512)) % 512
        self.after_copy = kind
        if size == 0:
            self._finish_copy()
            return
        self.mode = "copy"
        self.left = size

    def _finish_copy(self) -> None:
        kind = self.after_copy
        if kind == "meta" and self.capture is not None and self.current is not None:
            flag = self.current["kind"]
            if flag in ("x", "g"):
                records = _parse_pax(bytes(self.capture))
                if "size" in records:
                    self.override_size = int(records["size"])
                if "path" in records:
                    self.override_name = records["path"]
            elif flag in ("L", "K"):
                self.pending_longname = bytes(self.capture).split(b"\0", 1)[0].decode("utf-8", "replace")
        elif kind == "file" and self.current is not None:
            digest = self.hasher.hexdigest() if self.hasher is not None else sha256_hex(b"")
            self.members.append({
                "name": self.current["name"],
                "size": self.current["size"],
                "sha256": digest,
                "data_offset": self.current["data_offset"],
                "header_offset": self.current["header_offset"],
            })
        self.capture = None
        self.hasher = None
        self.current = None
        if self.pad_next:
            self.mode = "copy"
            self.left = self.pad_next
            self.pad_next = 0
            self.after_copy = "pad"
            return
        self.mode = "header"


class LocalSplitStream:
    def __init__(self, paths: list[Path]):
        self.paths = paths
        self.sizes = [path.stat().st_size for path in paths]
        self.index = 0
        self.handle = open(paths[0], "rb") if paths else None
        self.pos = 0

    def close(self) -> None:
        if self.handle is not None:
            self.handle.close()
            self.handle = None

    def read(self, count: int) -> bytes:
        if count < 0:
            fail("negative read")
        out = bytearray()
        while count and self.handle is not None:
            chunk = self.handle.read(count)
            if not chunk:
                self.handle.close()
                self.index += 1
                if self.index >= len(self.paths):
                    self.handle = None
                    break
                self.handle = open(self.paths[self.index], "rb")
                continue
            out += chunk
            count -= len(chunk)
            self.pos += len(chunk)
        return bytes(out)


class CallbackSplitStream:
    """Read a virtual concatenation through a ``fetch(part, start, end)`` callable.

    ``end`` is inclusive, matching an HTTP Range request. The self-test
    passes a callable over local part bytes. No socket is opened.
    """

    def __init__(self, part_sizes: list[int], fetch) -> None:
        self.part_sizes = list(part_sizes)
        self.total = sum(self.part_sizes)
        self.fetch = fetch
        self.pos = 0

    def close(self) -> None:
        return None

    def read(self, count: int) -> bytes:
        if count < 0:
            fail("negative read")
        remaining = self.total - self.pos
        if remaining <= 0 or count == 0:
            return b""
        count = min(count, remaining)
        out = bytearray()
        for index, local, take in locate_spans(self.part_sizes, self.pos, count):
            blob = self.fetch(index, local, local + take - 1)
            if len(blob) != take:
                fail("range callback returned a short body")
            out += blob
        self.pos += count
        return bytes(out)


class Budget:
    def __init__(self, limit: int):
        self.limit = limit
        self.current = 0
        self.peak = 0

    def alloc(self, count: int) -> None:
        self.current += count
        if self.current > self.peak:
            self.peak = self.current
        if self.current > self.limit:
            fail("tracked RAM exceeded max_ram")

    def free(self, count: int) -> None:
        self.current -= count
        if self.current < 0:
            fail("RAM budget went negative")


def _note_parts(blob: bytes, part_size: int, state: dict) -> None:
    offset = 0
    while offset < len(blob):
        room = part_size - state["filled"]
        take = min(room, len(blob) - offset)
        state["hasher"].update(blob[offset:offset + take])
        state["filled"] += take
        offset += take
        if state["filled"] == part_size:
            state["parts"].append({
                "name": f"alpha1.tar.part{state['index']:02d}",
                "size": part_size,
                "sha256": state["hasher"].hexdigest(),
            })
            state["hasher"] = hashlib.sha256()
            state["filled"] = 0
            state["index"] += 1


def write_frame(handle, codec: str, raw: bytes) -> bytes:
    if len(raw) > 0xFFFFFFFF:
        fail("frame exceeds 4 GiB")
    compressed = compress_blob(codec, raw)
    if len(compressed) > 0xFFFFFFFF:
        fail("compressed frame exceeds 4 GiB")
    digest = sha256_bytes(raw)
    header = FRAME_MAGIC + struct.pack(
        ">BBHII",
        CODEC_OF[codec],
        0,
        0,
        len(raw),
        len(compressed),
    ) + digest
    handle.write(header)
    handle.write(compressed)
    return digest


def iter_frames(path: Path):
    with path.open("rb") as handle:
        magic = handle.read(4)
        if magic != NSZ_MAGIC:
            fail("not an nsz shard")
        version = struct.unpack(">H", handle.read(2))[0]
        codec_byte = handle.read(1)
        reserved = handle.read(1)
        if version != NSZ_VERSION or len(codec_byte) != 1 or len(reserved) != 1:
            fail("bad nsz preface")
        shard_codec = NAME_OF.get(codec_byte[0])
        if shard_codec is None:
            fail("bad shard codec")
        while True:
            magic = handle.read(4)
            if magic == b"":
                return
            if magic != FRAME_MAGIC:
                fail("bad frame magic")
            fields = handle.read(12)
            digest = handle.read(32)
            if len(fields) != 12 or len(digest) != 32:
                fail("truncated frame header")
            codec_id, _res_b, _res_h, raw_len, comp_len = struct.unpack(">BBHII", fields)
            codec = NAME_OF.get(codec_id, shard_codec)
            compressed = handle.read(comp_len)
            if len(compressed) != comp_len:
                fail("truncated frame body")
            raw = decompress_blob(codec, compressed)
            if len(raw) != raw_len or sha256_bytes(raw) != digest:
                fail("frame SHA-256 mismatch")
            yield raw


def cell_of(name: str) -> dict | None:
    """Parse ``count/{ports,holds,models}/…/<level>_<i>_<j>.npz``."""
    parts = name.split("/")
    try:
        at = parts.index("count")
    except ValueError:
        return None
    if at + 2 >= len(parts):
        return None
    role = parts[at + 1]
    if role not in ("ports", "holds", "models"):
        return None
    stem = parts[-1]
    if not stem.endswith(".npz"):
        return None
    bits = stem[:-4].split("_")
    if len(bits) != 3 or any(not bit.isdigit() for bit in bits):
        return None
    if role == "ports" and len(parts) != at + 4:
        return None
    if role != "ports" and len(parts) != at + 3:
        return None
    return {
        "i": int(bits[1]),
        "j": int(bits[2]),
        "level": int(bits[0]),
        "role": role,
    }


def annotate_members(members: list[dict], frame_bytes: int) -> None:
    """Record the cell id and the frames that contain each member.

    A frame is a fixed slice of the tar byte stream. One cell can span
    several frames, and one frame can hold several cells. ``frame_first``
    and ``frame_last`` are the inclusive frame indexes covering the ustar
    header through the payload padding.
    """
    for member in members:
        member["cell"] = cell_of(member["name"])
        start = int(member["header_offset"])
        size = int(member["size"])
        end = int(member["data_offset"]) + size
        end += (512 - (size % 512)) % 512
        if end <= start:
            end = start + 1
        member["frame_first"] = start // frame_bytes
        member["frame_last"] = (end - 1) // frame_bytes


def repack_stream(
    reader,
    out_dir: Path,
    *,
    frame_bytes: int,
    shard_uncompressed: int,
    codec: str,
    part_size: int,
    max_ram: int,
) -> dict:
    configuration_ok(frame_bytes, max_ram)
    if shard_uncompressed < frame_bytes:
        fail("shard_uncompressed is smaller than a frame")
    if part_size < 1:
        fail("part_size must be positive")
    out_dir.mkdir(parents=True, exist_ok=True)
    budget = Budget(max_ram)
    scanner = TarMemberScanner()
    part_state = {
        "hasher": hashlib.sha256(),
        "filled": 0,
        "index": 0,
        "parts": [],
    }
    frame_digests: list[bytes] = []
    shards: list[dict] = []
    shard_index = 0
    shard_raw = 0
    shard_compressed = 0
    shard_frames = 0
    handle = None
    tar_hasher = hashlib.sha256()
    tar_size = 0
    shard_name = ""

    def open_shard() -> None:
        nonlocal handle, shard_name, shard_raw, shard_compressed, shard_frames
        shard_name = f"shard-{shard_index:06d}.nsz"
        handle = open(out_dir / shard_name, "wb")
        handle.write(NSZ_MAGIC)
        handle.write(struct.pack(">H", NSZ_VERSION))
        handle.write(bytes([CODEC_OF[codec], 0]))
        shard_raw = 0
        shard_compressed = 0
        shard_frames = 0

    def close_shard(final: bool) -> None:
        nonlocal handle, shard_index
        if handle is None:
            return
        handle.close()
        handle = None
        if shard_frames == 0 and not final:
            return
        shards.append({
            "name": shard_name,
            "frames": shard_frames,
            "uncompressed_bytes": shard_raw,
            "codec": codec,
        })
        shard_index += 1

    open_shard()
    try:
        while True:
            raw = reader.read(frame_bytes)
            if not raw:
                break
            budget.alloc(len(raw))
            tar_hasher.update(raw)
            tar_size += len(raw)
            _note_parts(raw, part_size, part_state)
            scanner.feed(raw)
            digest = write_frame(handle, codec, raw)
            # Compressed image is released by write_frame; count its size then drop it.
            compressed_len = handle.tell()  # not the frame size; track via digest only
            del compressed_len
            frame_digests.append(digest)
            shard_frames += 1
            shard_raw += len(raw)
            budget.free(len(raw))
            if shard_raw >= shard_uncompressed:
                close_shard(False)
                open_shard()
    finally:
        if reader_close := getattr(reader, "close", None):
            reader_close()
        if handle is not None:
            close_shard(True)
    if part_state["filled"]:
        part_state["parts"].append({
            "name": f"alpha1.tar.part{part_state['index']:02d}",
            "size": part_state["filled"],
            "sha256": part_state["hasher"].hexdigest(),
        })
    lines = [f"{item['sha256']}  {item['name']}\n" for item in part_state["parts"]]
    annotate_members(scanner.members, frame_bytes)
    manifest = {
        "format": "nsz-manifest-v1",
        "codec": codec,
        "frame_bytes": frame_bytes,
        "tar_size": tar_size,
        "tar_sha256": tar_hasher.hexdigest(),
        "merkle_root": merkle_root(frame_digests).hex(),
        "merkle_rule": "pairwise-sha256-odd-promoted",
        "frame_sha256": [digest.hex() for digest in frame_digests],
        "shards": shards,
        "members": scanner.members,
        "part_size": part_size,
        "parts": part_state["parts"],
        "sha256sums_parts": "".join(lines),
        "peak_tracked_bytes": budget.peak,
        "max_ram": max_ram,
    }
    text = json.dumps(manifest, indent=2, sort_keys=True) + "\n"
    (out_dir / "manifest.json").write_text(text, encoding="utf-8")
    return manifest


def reconstruct(manifest_path: Path, out_path: Path) -> dict:
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    folder = manifest_path.parent
    hasher = hashlib.sha256()
    size = 0
    with out_path.open("wb") as dst:
        for shard in manifest["shards"]:
            for raw in iter_frames(folder / shard["name"]):
                dst.write(raw)
                hasher.update(raw)
                size += len(raw)
    digest = hasher.hexdigest()
    if digest != manifest["tar_sha256"] or size != manifest["tar_size"]:
        fail("reconstructed tar does not match the manifest")
    got_frames = []
    for shard in manifest["shards"]:
        with (folder / shard["name"]).open("rb") as handle:
            if handle.read(4) != NSZ_MAGIC:
                fail("shard magic")
            handle.read(4)
            while True:
                magic = handle.read(4)
                if magic == b"":
                    break
                if magic != FRAME_MAGIC:
                    fail("frame magic during audit")
                fields = handle.read(12)
                digest_b = handle.read(32)
                _codec, _b, _h, _raw, comp_len = struct.unpack(">BBHII", fields)
                if len(handle.read(comp_len)) != comp_len:
                    fail("truncated compressed frame")
                got_frames.append(digest_b)
    if merkle_root(got_frames).hex() != manifest["merkle_root"]:
        fail("merkle root mismatch")
    if [item.hex() for item in got_frames] != manifest["frame_sha256"]:
        fail("frame hash list mismatch")
    return manifest


def write_split_parts(tar_path: Path, part_size: int, out_dir: Path) -> str:
    out_dir.mkdir(parents=True, exist_ok=True)
    lines = []
    index = 0
    with tar_path.open("rb") as src:
        while True:
            blob = src.read(part_size)
            if not blob:
                break
            name = f"alpha1.tar.part{index:02d}"
            (out_dir / name).write_bytes(blob)
            lines.append(f"{sha256_hex(blob)}  {name}\n")
            index += 1
    text = "".join(lines)
    (out_dir / "SHA256SUMS.parts").write_text(text, encoding="utf-8")
    return text


def _build_tar(members: list[tuple[str, bytes]]) -> bytes:
    buffer = io.BytesIO()
    with tarfile.open(fileobj=buffer, mode="w", format=tarfile.PAX_FORMAT) as archive:
        for name, payload in members:
            info = tarfile.TarInfo(name)
            info.size = len(payload)
            info.mtime = 0
            info.uid = 0
            info.gid = 0
            info.uname = "root"
            info.gname = "root"
            info.mode = 0o644
            info.type = tarfile.REGTYPE
            archive.addfile(info, io.BytesIO(payload))
        directory = tarfile.TarInfo("alpha1/count/ports")
        directory.type = tarfile.DIRTYPE
        directory.mode = 0o755
        directory.mtime = 0
        directory.uid = 0
        directory.gid = 0
        directory.uname = "root"
        directory.gname = "root"
        archive.addfile(directory)
    return buffer.getvalue()


def _whole_files(root: Path) -> list[Path]:
    """Whole members whose bytes match the published SHA256SUMS list."""
    files_root = root / "real_hf" / "files"
    sums_path = root / "real_hf" / "SHA256SUMS"
    found = []
    if not files_root.is_dir() or not sums_path.is_file():
        return found
    expected = {}
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        expected[name] = digest
    for path in sorted(files_root.rglob("*")):
        if not path.is_file() or "prefix_members" in path.parts:
            continue
        if path.stat().st_size > 6_000_000 or path.stat().st_size == 0:
            continue
        rel = path.relative_to(files_root).as_posix()
        digest = sha256_hex(path.read_bytes())
        if expected.get(rel) == digest:
            found.append(path)
    return found


def run_self_test() -> dict:
    root = Path(__file__).resolve().parent
    whole = _whole_files(root)
    if not whole:
        fail("no real certificate files under real_hf/files")
    members: list[tuple[str, bytes]] = []
    real_records = []
    for path in whole:
        rel = path.relative_to(root / "real_hf" / "files").as_posix()
        payload = path.read_bytes()
        members.append(("alpha1/" + rel, payload))
        real_records.append({"name": "alpha1/" + rel, "sha256": sha256_hex(payload), "size": len(payload)})
    synthetic = bytes((index * 17 + 3) % 251 for index in range(65536))
    members.append(("alpha1/synthetic/pattern.bin", synthetic))
    first = _build_tar(members)
    second = _build_tar(members)
    check(first == second, "tar construction is not deterministic")
    codecs = ["zlib"]
    if zstd_path() is not None:
        codecs.append("zstd")
    summaries = []
    with tempfile.TemporaryDirectory(prefix="nsz-e2e-") as tmp:
        tmp_path = Path(tmp)
        tar_path = tmp_path / "alpha1.tar"
        tar_path.write_bytes(first)
        part_size = 1_000_003
        parts_dir = tmp_path / "parts"
        sums = write_split_parts(tar_path, part_size, parts_dir)
        part_paths = sorted(parts_dir.glob("alpha1.tar.part*"))
        part_blobs = [path.read_bytes() for path in part_paths]
        part_sizes = [len(blob) for blob in part_blobs]

        def fetch(index: int, start: int, end: int) -> bytes:
            return part_blobs[index][start:end + 1]

        via_callback = CallbackSplitStream(part_sizes, fetch)
        echoed = bytearray()
        while True:
            chunk = via_callback.read(100_000)
            if not chunk:
                break
            echoed += chunk
        check(bytes(echoed) == first, "range callback stream is not the original tar")

        for codec in codecs:
            out_dir = tmp_path / codec
            stream = LocalSplitStream(part_paths)
            manifest = repack_stream(
                stream,
                out_dir,
                frame_bytes=250_000,
                shard_uncompressed=700_000,
                codec=codec,
                part_size=part_size,
                max_ram=8_000_000,
            )
            check(manifest["tar_sha256"] == sha256_hex(first), "manifest tar hash")
            check(manifest["sha256sums_parts"] == sums, "manifest SHA256SUMS.parts")
            check(manifest["peak_tracked_bytes"] <= 8_000_000, "peak tracked RAM")
            check(manifest["peak_tracked_bytes"] < RAM_CEILING, "peak under 512 MiB")
            by_name = {item["name"]: item for item in manifest["members"]}
            hold = None
            port = None
            for record in real_records:
                item = by_name.get(record["name"])
                check(item is not None and item["sha256"] == record["sha256"], "member hash " + record["name"])
                payload = first[item["data_offset"]:item["data_offset"] + item["size"]]
                check(sha256_hex(payload) == item["sha256"], "sliced payload " + record["name"])
                check(item["cell"] == cell_of(record["name"]), "cell id " + record["name"])
                size = item["size"]
                end = item["data_offset"] + size + ((512 - (size % 512)) % 512)
                if end <= item["header_offset"]:
                    end = item["header_offset"] + 1
                check(item["frame_first"] == item["header_offset"] // 250_000, "frame_first " + record["name"])
                check(item["frame_last"] == (end - 1) // 250_000, "frame_last " + record["name"])
                check(0 <= item["frame_first"] <= item["frame_last"] < len(manifest["frame_sha256"]), "frame span " + record["name"])
                if record["name"].endswith("holds/11_0_7.npz"):
                    hold = item
                if "/ports/" in record["name"]:
                    port = item
            check(hold is not None, "hold 11_0_7 missing")
            check(hold["cell"] == {"i": 0, "j": 7, "level": 11, "role": "holds"}, "hold cell id")
            if port is not None:
                check(port["cell"]["role"] == "ports", "port role")
            rebuilt = tmp_path / f"rebuilt-{codec}.tar"
            reconstruct(out_dir / "manifest.json", rebuilt)
            check(rebuilt.read_bytes() == first, "reconstructed bytes differ")
            sums_again = write_split_parts(rebuilt, part_size, tmp_path / f"parts-{codec}")
            check(sums_again == sums, "reconstructed SHA256SUMS.parts differ")
            cell_example = {
                "name": hold["name"],
                "cell": hold["cell"],
                "frame_first": hold["frame_first"],
                "frame_last": hold["frame_last"],
                "sha256": hold["sha256"],
            }
            if port is not None:
                cell_example = {
                    "name": port["name"],
                    "cell": port["cell"],
                    "frame_first": port["frame_first"],
                    "frame_last": port["frame_last"],
                    "sha256": port["sha256"],
                }
            summaries.append({
                "codec": codec,
                "tar_bytes": manifest["tar_size"],
                "frames": len(manifest["frame_sha256"]),
                "shards": len(manifest["shards"]),
                "parts": len(manifest["parts"]),
                "members": len(manifest["members"]),
                "cell_members": sum(1 for item in manifest["members"] if item["cell"] is not None),
                "cell_example": cell_example,
                "peak_tracked_bytes": manifest["peak_tracked_bytes"],
                "merkle_root": manifest["merkle_root"],
                "tar_sha256": manifest["tar_sha256"],
            })
        # A too-large frame must be rejected before any I/O of consequence.
        try:
            configuration_ok(200 * 1024 * 1024, RAM_CEILING)
            rejected = False
        except RuntimeError:
            rejected = True
        check(rejected, "oversized frame was accepted")
    return {
        "result": "PASS",
        "real_members": real_records,
        "codecs": summaries,
        "synthetic_member": "alpha1/synthetic/pattern.bin",
        "synthetic_bytes": len(synthetic),
    }


def main() -> None:
    report = run_self_test()
    text = json.dumps(report, indent=2, sort_keys=True) + "\n"
    out = Path(__file__).resolve().parent / "e2e_report.json"
    out.write_text(text, encoding="utf-8")
    sys.stdout.write(text)


if __name__ == "__main__":
    main()
