"""Golay hexads in bit order for the design searches."""


def design():
    g = 0b101011100011
    words = []
    for j in range(4096):
        v = 0
        for k in range(12):
            if (j >> k) & 1:
                v ^= g << k
        if v.bit_count() == 7 and (v >> 22) & 1:
            words.append([8 if (v >> k) & 1 else -3 for k in range(22)])
    if len(words) != 77:
        raise ValueError(len(words))
    return words
