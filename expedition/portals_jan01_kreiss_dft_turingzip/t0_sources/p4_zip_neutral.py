from functools import lru_cache

from ..deflate import DISTANCES, code_bits, copy_token
from ..fitting import IDLE, NoFit

# The data of a cell is also executed, once, at the left end of the tape. So
# all of it must be neutral: code that begins and ends inside an open block, at
# byte boundaries, and that prints nothing but no-ops after no-ops. For this,
# every distance must be a multiple of 5, and the whole output, too. Constants
# that are not neutral are hidden inside of neutral code.


def bits_to_number(bits):
    return sum(bit << i for i, bit in enumerate(bits))


def _length_tokens():
    """(size in bits, length modulo 5, bits) of every length."""
    tokens = []
    for length in range(3, 259):
        bits = copy_token(length, 1)[:-5]
        tokens.append((len(bits), length % 5, bits_to_number(bits)))
    return tokens


LENGTH_TOKENS = _length_tokens()
DISTANCE_TOKENS = [
    (bits_to_number(code_bits(code, 5)), base, extra)
    for code, (base, extra) in enumerate(DISTANCES)
]
IDLE_NUMBER = bits_to_number(IDLE)


@lru_cache(None)
def neutral(size, payload=b"", at=0):
    """Neutral code of `size` bytes with `payload` at offset `at`, or None."""
    total = 8 * size
    mask = (1 << 8 * len(payload)) - 1 << 8 * at
    wanted = int.from_bytes(payload, "little") << 8 * at

    def fits(bits, count, position):
        if position + count > total:
            return False
        window = mask & (1 << count) - 1 << position
        return not (bits << position ^ wanted) & window

    @lru_cache(None)
    def lengths(position):
        found = {}
        for count, rest, bits in LENGTH_TOKENS:
            if (count, rest) not in found and fits(bits, count, position):
                found[count, rest] = bits
        return found.items()

    @lru_cache(None)
    def distances(position):
        found = {}
        start = position + 5
        for code, base, extra in DISTANCE_TOKENS:
            if extra in found or start + extra > total:
                continue
            if not fits(code, 5, position):
                continue
            # The payload fixes some of the extra bits. The others are free.
            fixed = mask >> start & (1 << extra) - 1
            value = wanted >> start & fixed
            step = fixed + 1 & ~fixed  # the lowest free bit
            for _ in range(5):
                if (
                    value < 1 << extra
                    and (base + value) % 5 == 0
                    and fits(value, extra, start)
                ):
                    found[extra] = start + extra, code | value << 5
                    break
                value += step
        return list(found.values())

    @lru_cache(None)
    def complete(position, printed):
        if position == total:
            return None if printed else 0
        if fits(IDLE_NUMBER, 10, position):
            rest = complete(position + 10, printed)
            if rest is not None:
                return IDLE_NUMBER | rest << 10
        for (count, length), bits in lengths(position):
            for end, distance in distances(position + count):
                rest = complete(end, (printed + length) % 5)
                if rest is not None:
                    return bits | distance << count | rest << end - position
        return None

    bits = complete(0, 0)
    return None if bits is None else bits.to_bytes(size, "little")


@lru_cache(None)
def hide(payload, start, residue):
    """Neutral code for offset `start` that contains `payload`.

    The offset of the payload is `residue` modulo 5. Returns the code and the
    offset of the payload in it.
    """
    for extra in range(2, 9):
        for at in range(extra + 1):
            if (start + at) % 5 == residue:
                code = neutral(extra + len(payload), payload, at)
                if code:
                    return code, at
    raise NoFit("cannot hide a constant")


@lru_cache(None)
def hide_pieces(payload, start, residue):
    """The same in two or three pieces: (code, [(offset, length), ...])."""
    size = len(payload)
    cuts = [(a,) for a in range(3, size - 2)]
    cuts += [
        (a, b) for a in range(3, size - 5) for b in range(a + 3, size - 2)
    ]
    for cut in cuts:
        code, places = b"", []
        try:
            for begin, end in zip((0, *cut), (*cut, size)):
                here = start + len(code)
                piece, at = hide(
                    payload[begin:end], here, (residue + begin) % 5
                )
                places.append((here + at, end - begin))
                code += piece
            return code, places
        except NoFit:
            continue
    raise NoFit("cannot hide a constant")
