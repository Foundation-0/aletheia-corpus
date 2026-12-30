"""Non-authoritative acceleration for proposals."""

from array import array
from struct import pack
from subprocess import check_output
from triangular import DEN


def assemble(vs, E, g, b):
    n = len(vs)
    I = [n] * 65536
    S = [0] * 65536
    for i, v in enumerate(vs):
        for s, t in v.items():
            I[s] = i
            S[s] = t
    z = 3 * DEN * (16 + g) // 64 + 64 * b
    data = pack("<3q", n, len(E), z) + b"".join(
        array("i", xs).tobytes()
        for xs in ([next(iter(v)) for v in vs], list(map(len, vs)), I, S)
    )
    data += b"".join(
        pack("<q8i", x, *(sum(w, ()) + (0, 0) * (4 - len(w)))) for w, x in E.items()
    )
    return check_output(["work/assemble"], input=data)
