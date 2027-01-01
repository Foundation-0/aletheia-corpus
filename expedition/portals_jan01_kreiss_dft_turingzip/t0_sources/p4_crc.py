from zlib import crc32


def solve(columns, target):
    """Find bits whose columns have the XOR `target`."""
    basis = {}
    for i, column in enumerate(columns):
        bits = 1 << i
        while column:
            top = column.bit_length()
            if top not in basis:
                basis[top] = column, bits
                break
            column ^= basis[top][0]
            bits ^= basis[top][1]

    solution = 0
    while target:
        if target.bit_length() not in basis:
            raise ValueError("the checksum equations have no solution")
        column, bits = basis[target.bit_length()]
        target ^= column
        solution ^= bits
    return solution


def crc_effect(size, places):
    """How the bits of 4 bytes that occur at all `places` change the CRC-32."""
    zero = crc32(bytes(size))
    columns = []
    for i in range(32):
        message = bytearray(size)
        for place in places:
            message[place + i // 8] ^= 1 << i % 8
        columns.append(crc32(message) ^ zero)
    return columns


def own_crc(build):
    """Find c such that the bytes build(c), which contain c, have CRC-32 c."""
    zero = crc32(build(0))
    columns = [crc32(build(1 << i)) ^ zero ^ 1 << i for i in range(32)]
    return solve(columns, zero)
