import zlib

from ..deflate import BadFile, inflate, le16, le32, require, zlib_inflate

MAGIC = b"\x1f\x8b\x08"
FEXTRA, FNAME = 4, 8

# an empty stream with its checksum and size
EMPTY = b"\x03\0" + bytes(8)


def gzip_header(flags=0):
    """The first 10 bytes, without a time stamp and for an unknown system."""
    return MAGIC + bytes([flags]) + bytes(5) + b"\xff"


def extra_field(size):
    """The length of an extra field, and the header of its only subfield."""
    if size > 65535:
        raise ValueError(
            "the program is too big: a jump has at most 65535 bytes"
        )
    return le16(size) + b"TM" + le16(size - 4)


def name_member(name):
    """A member that prints nothing and only stores a file name.

    It has no other optional fields, because some extractors look for the name
    at a fixed position.
    """
    return gzip_header(FNAME) + name.encode("ascii") + b"\0" + EMPTY


def trailer(data):
    return le32(zlib.crc32(data)) + le32(len(data) & 0xFFFFFFFF)


def read_header(data, at=0):
    """Returns (stored name or None, size of the extra field, end)."""
    require(data[at : at + 3] == MAGIC, "not in gzip format")
    require(len(data) >= at + 10, "truncated")
    flags = data[at + 3]
    require(not flags & ~(FEXTRA | FNAME), "unexpected flags")
    at += 10

    extra, name = 0, None
    if flags & FEXTRA:
        extra = int.from_bytes(data[at : at + 2], "little")
        at += 2
        end = at + extra
        require(end <= len(data), "truncated")
        while at < end:
            at += 4 + int.from_bytes(data[at + 2 : at + 4], "little")
        require(at == end, "the subfields do not fill the extra field")
    if flags & FNAME:
        end = data.find(b"\0", at)
        require(end >= 0, "truncated")
        name, at = data[at:end].decode("latin-1"), end + 1
    return name, extra, at


def extract(data, decode=inflate):
    """What gunzip does to a whole file. Returns (output, stored name)."""
    require(data, "empty file")
    parts, at, first_name = [], 0, None
    while at < len(data):
        name, _, start = read_header(data, at)
        if at == 0:
            first_name = name
        part, at = decode(data, start)
        require(data[at : at + 8] == trailer(part), "wrong checksum or size")
        at += 8
        parts.append(part)
    return b"".join(parts), first_name


def extract_with_own_decoder(data):
    return extract(data, inflate)[0]


def extract_with_zlib_streams(data):
    """Headers and trailers are read here, and only the streams by zlib."""
    return extract(data, zlib_inflate)[0]


def extract_with_zlib(data):
    """Everything is read by zlib, also headers and trailers."""
    parts = []
    while data:
        decoder = zlib.decompressobj(zlib.MAX_WBITS + 16)
        try:
            parts.append(decoder.decompress(data))
        except zlib.error as error:
            raise BadFile(str(error)) from None
        require(decoder.eof, "truncated")
        data = decoder.unused_data
    return b"".join(parts)
