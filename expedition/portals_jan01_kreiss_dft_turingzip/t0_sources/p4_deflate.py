import zlib

WINDOW = 32768


def code_ranges(value, extra_bits):
    """The smallest value and the number of extra bits of consecutive codes."""
    ranges = []
    for extra in extra_bits:
        ranges.append((value, extra))
        value += 1 << extra
    return ranges


# the length codes 257 to 285 and the distance codes 0 to 29
LENGTHS = code_ranges(3, [0] * 8 + [i // 4 for i in range(4, 24)]) + [(258, 0)]
DISTANCES = code_ranges(1, [0] * 4 + [i // 2 for i in range(2, 28)])


class BadFile(Exception):
    pass


def require(condition, problem):
    if not condition:
        raise BadFile(problem)


def le16(value):
    return value.to_bytes(2, "little")


def le32(value):
    return value.to_bytes(4, "little")


def number_bits(value, count):
    """Numbers are stored with the lowest bit first."""
    return [value >> i & 1 for i in range(count)]


def code_bits(value, count):
    """Huffman codes are stored with the highest bit first."""
    return number_bits(value, count)[::-1]


FIXED = [0, 1, 0]  # header of a block with fixed codes
FIXED_LAST = [1, 1, 0]
END = [0] * 7  # end of such a block


def copy_token(length, distance):
    """The instruction <length, distance> in the fixed Huffman code."""
    if length == 258:
        code = 28
    else:
        code = max(i for i in range(28) if LENGTHS[i][0] <= length)
    base, extra = LENGTHS[code]
    code += 257
    if code < 280:
        bits = code_bits(code - 256, 7)
    else:
        bits = code_bits(code - 280 + 0b11000000, 8)
    bits += number_bits(length - base, extra)

    code = max(i for i in range(30) if DISTANCES[i][0] <= distance)
    base, extra = DISTANCES[code]
    return bits + code_bits(code, 5) + number_bits(distance - base, extra)


def copy_tokens(count, distance):
    """Instructions that copy `count` bytes in as few pieces as possible."""
    if not 1 <= distance <= WINDOW:
        raise ValueError(
            f"the program is too big: a copy would need distance {distance}, "
            f"but the window is {WINDOW}"
        )
    bits = []
    while count:
        length = min(count, 258)
        if 0 < count - length < 3:
            length = count - 3
        bits += copy_token(length, distance)
        count -= length
    return bits


def pack(bits, size=0):
    """Bits to bytes, with empty blocks in front to reach `size` bytes."""
    while len(bits) + 7 < 8 * size:
        bits = FIXED + END + bits
    return bytes(
        sum(bit << i for i, bit in enumerate(bits[at : at + 8]))
        for at in range(0, len(bits), 8)
    )


def stored(size, last=False):
    """Header of a stored block that begins at a byte boundary."""
    if size > 65535:
        raise ValueError(
            "the program is too big: a stored block has at most 65535 bytes"
        )
    return bytes([last]) + le16(size) + le16(size ^ 0xFFFF)


def self_printing(start, header):
    """A stream prefix that prints itself and then the 5 bytes of `header`.

    `start` are 15 bytes that print the 20 bytes from their own beginning on.
    Adapted from the self-reproducing program of Russ Cox,
    https://research.swtch.com/zip.
    """
    print4 = stored(20)
    repeat4 = pack(FIXED + copy_token(10, 20) * 2 + END)
    repeat = pack(FIXED + copy_token(5, 20) * 2 + END)
    return (
        (start + print4) * 2
        + (repeat4 + print4) * 4
        + repeat
        + header
        + stored(0) * 2
        + repeat
    )


class BitReader:
    def __init__(self, data, at):
        self.data = data
        self.bit = 8 * at

    @property
    def at_end(self):
        return self.bit == 8 * len(self.data)

    @property
    def byte(self):
        return -(-self.bit // 8)

    def number(self, count):
        require(self.bit + count <= 8 * len(self.data), "truncated")
        value = 0
        for i in range(count):
            value |= (self.data[self.bit >> 3] >> (self.bit & 7) & 1) << i
            self.bit += 1
        return value

    def code(self, count):
        value = 0
        for _ in range(count):
            value = value << 1 | self.number(1)
        return value

    def symbol(self):
        """One symbol of the fixed literal and length code."""
        code = self.code(7)
        if code < 0b0011000:
            return code + 256
        code = code << 1 | self.number(1)
        if code < 0b11000000:
            return code - 0b00110000
        if code < 0b11001000:
            return code - 0b11000000 + 280
        return (code << 1 | self.number(1)) - 0b110010000 + 144

    def copy(self, symbol):
        """The length for `symbol`, and the distance that follows it."""
        require(symbol <= 285, "invalid length code")
        base, extra = LENGTHS[symbol - 257]
        length = base + self.number(extra)
        require(symbol == 285 or length < 258, "length 258 has its own code")

        code = self.code(5)
        require(code <= 29, "invalid distance code")
        base, extra = DISTANCES[code]
        return length, base + self.number(extra)


def inflate(data, at=0, history=None, inside=False, finish="done"):
    """Decode stored and fixed blocks strictly. Returns (output, end).

    With `history`, a list with the output so far, `data` is only a part of a
    stream. The items of the history may be any objects, so that unknown bytes
    can be traced through copies. `inside` tells that the part begins inside
    an open fixed block. `finish` tells where it must end: "done" after the
    last block, "outside" between two blocks, or "open" between two symbols of
    a fixed block.
    """
    out = bytearray() if history is None else list(history)
    before = len(out)
    reader = BitReader(data, at)

    def result(end):
        return (bytes(out) if history is None else out[before:]), end

    last = 0
    while not last:
        if inside:
            kind, inside = 1, False
        elif finish == "outside" and reader.at_end:
            break
        else:
            last, kind = reader.number(1), reader.number(2)
            require(not last or finish == "done", "unexpected last block")

        if kind == 0:
            reader.bit = 8 * reader.byte
            size, check = reader.number(16), reader.number(16)
            require(size == check ^ 0xFFFF, "wrong length of a stored block")
            start = reader.byte
            require(start + size <= len(data), "truncated")
            out += data[start : start + size]
            reader.bit += 8 * size
            continue

        require(kind == 1, "only stored and fixed blocks are supported")
        while True:
            if finish == "open" and reader.at_end:
                return result(len(data))
            symbol = reader.symbol()
            if symbol < 256:
                out.append(symbol)
                continue
            if symbol == 256:
                break
            length, distance = reader.copy(symbol)
            require(distance <= min(WINDOW, len(out)), "distance too far back")
            source = out[len(out) - distance :][:length]
            out += (source * (length // len(source) + 1))[:length]
    return result(reader.byte)


def zlib_inflate(data, at=0):
    """Decode one stream with zlib. Returns (output, end), like `inflate`."""
    decoder = zlib.decompressobj(-zlib.MAX_WBITS)
    try:
        out = decoder.decompress(memoryview(data)[at:])
    except zlib.error as error:
        raise BadFile(str(error)) from None
    require(decoder.eof, "truncated")
    return out, len(data) - len(decoder.unused_data)
