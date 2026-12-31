"""Exact audit of the adjacent, read-only t0_raw snapshot. Run with Python 3.11+."""

import ast
import gzip
import json
import pickletools
import re
import struct
import zipfile
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb, gcd, lcm, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
RAW = HERE.parent / "t0_raw"
F = RAW / "fastmatrixmultiplication" / "schemes"
ARCHIVE = F / "known/alpha_tensor/factorizations_f2.npz"


def check(test, msg="verification failed"):
    if not test:
        raise ValueError(msg)


def bits(x):
    while x:
        t = x & -x
        yield t.bit_length() - 1
        x ^= t


def read_npy(b, dims):
    check(b[:8] == b"\x93NUMPY\x01\x00")
    start = 10 + struct.unpack_from("<H", b, 8)[0]
    h = ast.literal_eval(b[10:start].decode("ascii"))
    check(h["fortran_order"] is False)
    data = b[start:]
    if h["descr"] == "|O":
        # Inert opcode tokenizer only. Never unpickle or resolve a GLOBAL.
        check(h["shape"] == (3,))
        ops = [(op.name, arg) for op, arg, _ in pickletools.genops(data)]
        check([v for name, v in ops if name == "BINUNICODE"] == ["O8", "|", "i8", "<"])
        blobs = [
            v
            for i, (name, v) in enumerate(ops)
            if name == "BINBYTES" and ops[i - 1][0] == "NEWFALSE"
        ]
        sizes = [
            tuple(v for _, v in ops[i - 2 : i])
            for i, (name, v) in enumerate(ops)
            if name == "TUPLE2"
        ]
        check(len(blobs) == len(sizes) == 3)
        R = sizes[0][1]
        check(sizes == [(d, R) for d in dims])
    else:
        a, d, R = h["shape"]
        check(
            h["descr"] == "<i8"
            and a == 3
            and dims == (d,) * 3
            and len(data) == 24 * d * R
        )
        blobs = [data[i : i + 8 * d * R] for i in range(0, len(data), 8 * d * R)]
    A = [struct.unpack(f"<{d * R}q", v) for d, v in zip(dims, blobs)]
    check(all(set(a) == {0, 1} for a in A))
    return [[list(a[r::R]) for a in A] for r in range(R)]


def tensor(shape, terms, build=False):
    m, n, k = shape
    a, b, c = m * n, n * k, k * m
    t = [0] * (a * b * c)
    for i, j, h in product(range(m), range(n), range(k)):
        t[((i * n + j) * b + j * k + h) * c + h * m + i] = -1
    if build:
        rows = [0] * len(t)
        support = 0
        summands = [0] * len(terms)
    for r, (u, v, w) in enumerate(terms):
        p = r * (a + b + c)
        U, V, W = [[i for i, x in enumerate(f) if x] for f in (u, v, w)]
        for x, y, z in product(U, V, W):
            q = (x * b + y) * c + z
            t[q] += u[x] * v[y] * w[z]
            if build:
                summands[r] |= 1 << q
        if build:
            for i in U + [a + j for j in V] + [a + b + j for j in W]:
                support |= 1 << (p + i)
            for x, y, z in product(range(a), V, W):
                rows[(x * b + y) * c + z] |= 1 << (p + x)
            for x, y, z in product(U, range(b), W):
                rows[(x * b + y) * c + z] |= 1 << (p + a + y)
            for x, y, z in product(U, V, range(c)):
                rows[(x * b + y) * c + z] |= 1 << (p + a + b + z)
    if build:
        return t, rows, support, summands
    return t


def solve(rows, rhs, mask=-1):
    piv = {}
    bad = None
    for i, s in enumerate(rows):
        x = s & mask
        y = rhs[i]
        while x:
            j = x.bit_length() - 1
            if j not in piv:
                piv[j] = (x, y, i)
                break
            u, v, _ = piv[j]
            x ^= u
            y ^= v
        if not x and y and bad is None:
            bad = i
    if bad is not None:
        # Recover the fundamental circuit using the original independent rows.
        # Track the selected row indices during a second elimination.
        dep = {}
        for i in sorted([i for _, _, i in piv.values() if i < bad] + [bad]):
            x = rows[i] & mask
            d = 1 << i
            while x:
                j = x.bit_length() - 1
                if j not in dep:
                    dep[j] = x, d
                    break
                u, v = dep[j]
                x ^= u
                d ^= v
        check(not x)
        return len(piv), None, d
    ans = 0
    for j, (x, y, _) in sorted(piv.items()):
        if ((ans & x).bit_count() ^ y) & 1:
            ans |= 1 << j
    return len(piv), ans, None


def add(terms, x, scale):
    it = iter((x >> i) & 1 for i in range(sum(len(f) for term in terms for f in term)))
    return [[[v + scale * next(it) for v in f] for f in term] for term in terms]


CERT = {
    "444": 0x49002090000000004B900800880B4808001048D0808900008012000000000000495000980000001069E000B020120000000020000010000004020E400010000000100000000000820000001300112040004000000212000000000000000020200B6A009000000000808000000000200000100C200000205020A020202200080042600120000080008040D4800400000000020900000000000044000000100800400000000000000040000A000900000000000000000000000000020000000000000021000000000000000000000009000000290009000100000000000040A0220A400000000000004040000001000000000004000000010002602220000000802270002000004C04CB8020C2200302020040072020220090202200000000C404100000C00000000022600120000000000000000000000000000000000000000000000000000000000000000000000010001000000010000000000000000000800222002000008000001001800000000000000000000000900000010000100000222000200000800000000081000000000000000000000000000000000000000017000071000000002040220000000000000000000000000000000100022000002000000000008010088000000080000002E00020000000000000000000100000000000000000000000000000002000000000000000000000008022000000,
    "445": 0x220000100000000D000000000000000000000000000000000000000000110000000000000D04810000000D00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000908000000000000000900000000020001100000000E0000000C0C000200200E0000000000000000000000000000010000000300010B000801000089000000000000000000000003000000000200001000000000300000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000040000002200000000000404000000000220001100000000000000000000000110000000000000000000000000000000044001018000040000000000000000000000000000000000000000000000000000000000020000000000000000000000004000000000000000000000000000000000000400000C00080800000000000000000000400000000000400000022000110000300000000000000003000010000309000000000000000000000010900000000300010000000000300023000000000000000100000010000120000000000000000220000002000020000200000022000000102200A20000000003B00000000000000000022020220222000002020000000002010000000000000000000000000000000020000101100000030B20000005006100000003400086000000000000000000000000000000020000201102000000220000005000005064000000000000000000000011030000000000000000220300000022830B20208000000000000000000000000000010080020020000010001100010090000000010000800100009006000000000001029200000300003000030800001100420A001100116000000001100000000800000004011011018111000000032000000003002200000901000000000000002300000A30800008000080830A3000A0850170000000023000070000004000404000000000000000000802201A00080800000020000A0000000000000000020A9000000A2000800302200000024002,
    "555": 0x5A000011400000840000000000000000400000220000010540000000000000000000000000000000000000000000000000000004000000000000000110000000000820910000400000000200000004200800A000010802000000004000002000001100000200100000000210038008020004000002000020000000000000000002000A00000000000000200000000000044200000000000000000000000000000000000000000000000000000000000000000108000400000000010020000110000020400030000000000000000003000400000000000000000000000048000000000000000000000000800000000000000000000000000000000000000000800088420400020000000040000080000000000010000000000800000001000000000000400000000000C00020000000000000080000000000000000000000000000000000000000004000000080292000016000080700000000000000000000025001010040000000000000000802000000000000900030500000000000020004020000000000000000001000000800000000000600080100000080200000330000000000000000000000020000000820000000000040000020200000400000000000008000000000000008001000000000000000000000000000000000000000000000000000000000000000000000000008400000000000000000080200040100000000000000100020000000000000020004000000000000000200800000000000000000000000000000000000000000000000000000000000000000000000000A00800101000080800000C000000000000000000000100000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000002000000000000200040000080000000300000000000000000000000000000000000000000000000C0000000000000000000000000000000000000000080000000000000040000000000000000000000400000000010000008000000000000000000000A00000000000280000000000000000000000000000000061800680000010000008000006000002000020000010000000000000000000002000040000000002000000008000060000000000000000000000000001000000000440001000000A4300800024800000A00000000000200000000000008084000A000000000110008420000000080008008004000000000000000000800000000000000004100000000000000108800000000000000000000000000000000000000000001000000000009200004348000004000088000004000002044000400000000000000000000000100000000000000000180000000000010400000000000000010100000000000000000120000000000000000000000000000000000000000000040000000000000000008000000000000000000000000000000000000420000010020800000020000000001000000001001000004000001100000000A40952000000000010020059000081C000240000002001000000050000040400010000000000000000000000000000000080000040000000048000000000000000400000000000026C00080000016000000000000012000000100000000000000000000000000000000000000000000000000000000020000000000000000000000002000000020000000000000000000000000000000000000000000000000000000000000090000000000000000000000001400000810008400000000000000000000800000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000010008200000050000004800040000000000000000000800000000000000000000000040010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400A0000000140000080000000000002000000000000000000000000000000000000000200000000000000000000000000000000000010000001C4000406000000000000800000000080000000000000000000080000000000004000000000206000000000000000000C000000000001882500660001006900000000010240008400002004000018000000000000100000000000200010000840000200000000000081080080000000000291200000100200000410000000000015000000880000040800010800004000844120022200011848040D0010800000000000008040000200050200000000000000000000000400080000000000000C80080024000004528012482000000000000001000000000000000000000242C00000000000002400000020000000000000004010028402021204000000000000000000000400000000000000000004000200000008000004000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000008000000000000000000000000200020000000000000000000000000000000000000000000000000000000000014400000100080010084870000000004810200022000000000000001000000000000409000000000000000000000400000000000000000110480104A4000052282209442000000,
}


def inventory():
    inventory = Counter()
    for p in sorted(F.rglob("*")):
        if not p.is_file():
            continue
        b = p.read_bytes()
        ext = p.suffix
        inventory[ext] += 1
        if ext == ".json":
            check(not json.loads(b, parse_float=str).get("z2", False), p)
        elif ext == ".m":
            check(b"-1" in b, p)
        elif ext == ".exp":
            check(re.search(b"-[abc]", b.replace(b" ", b"")), p)
        elif ext == ".txt":
            check(
                any(
                    int(x) < 0
                    for line in b.splitlines()
                    if not line.startswith(b"#")
                    for x in line.split()
                ),
                p,
            )
        elif ext == ".mpl":
            check(p.name.endswith("_tensor.mpl") and b"-1" in b, p)
        else:
            check(p.name in ("factorizations_r.npz", ARCHIVE.name))
    print(
        "Inventory", sorted(inventory.items()), sha256(ARCHIVE.read_bytes()).hexdigest()
    )


def dual(rows, rhs, D):
    v = w = 0
    sub = []
    for i in bits(D):
        v ^= rows[i]
        w ^= rhs[i]
        sub.append(rows[i])
    check(v == 0 and w == 1 and solve(sub, [0] * len(sub))[0] == len(sub) - 1)


def alpha():
    inventory()
    count = 0
    with zipfile.ZipFile(ARCHIVE) as z:
        check(
            sorted(z.namelist())
            == [
                f"{m},{n},{k}.npy"
                for m, n, k in product(range(2, 6), repeat=3)
                if m <= n <= k
            ]
        )
        for name in sorted(z.namelist()):
            m, n, k = shape = tuple(map(int, name[:-4].split(",")))
            tag = f"{m}{n}{k}"
            terms = read_npy(z.read(name), (m * n, n * k, k * m))
            t, rows, s, w = tensor(shape, terms, True)
            check(all(i % 2 == 0 for i in t), shape)
            rhs = [(i // 2) & 1 for i in t]
            r, x, d = solve(rows, rhs)
            rs, xs, _ = solve(rows, rhs, s)
            # Columns for diagonal signs on each leg and on each summand.
            target = [0] * len(t)
            for i, j, h in product(range(m), range(n), range(k)):
                target[((i * n + j) * n * k + j * k + h) * k * m + h * m + i] = 1
            diag = [
                (1 << i) | (1 << (m * n + j)) | (1 << (m * n + n * k + z0)) if b else 0
                for (i, j, z0), b in zip(
                    product(range(m * n), range(n * k), range(k * m)), target
                )
            ]
            termsign = [0] * len(t)
            for i, u in enumerate(w):
                for j in bits(u):
                    termsign[j] |= 1 << i
            rd, xd, _ = solve(diag, rhs)
            rt, xt, _ = solve(termsign, rhs)
            rb, xb, _ = solve([(u << len(w)) | v for u, v in zip(diag, termsign)], rhs)
            check(
                xd is None
                and xt is None
                and (xb is not None) == (tag in ("222", "225"))
            )
            check(rd == m * n + n * k + k * m - m - n - k + 1)
            check(all(f and any(f) for term in terms for f in term))
            if x is not None:
                check(xs is not None and not (xs & ~s))
                check(not any(tensor(shape, add(terms, xs, -2))))
                count += 1
            else:
                check(xs is None)
                dual(rows, rhs, d)
                dual(rows, rhs, CERT[tag])
            print(
                "|",
                " | ".join(
                    map(
                        str,
                        (
                            tag,
                            len(terms),
                            sum(rhs),
                            r,
                            len(t) - r,
                            s.bit_count(),
                            rs,
                            rd,
                            rt,
                            rb,
                            "Z" if x is not None else "fail",
                        ),
                    )
                ),
                "|",
            )
    check(count == 17)
    print("Circuit weights", [(tag, d.bit_count()) for tag, d in CERT.items()])


def v2(x):
    check(x != 0)
    return (x & -x).bit_length() - 1


def dyadic():
    for path in sorted(
        (RAW / "fmm-oblique-records/schemes_classic_le16").glob("*.json.gz")
    ):
        data = json.loads(gzip.decompress(path.read_bytes()), parse_float=str)
        m, n, k = data["format"]
        a, b, c = m * n, n * k, m * k
        R = data["rank"]
        matrices = []
        dlist = []
        D = 1
        for key, size in zip("uvw", (a, b, c)):
            M = []
            den = 1
            for raw in data[key + "_sparse"]:
                row = {}
                for i, s in raw:
                    check(type(i) == int and 0 <= i < size and i not in row)
                    h, _, l = str(s).partition("/")
                    x, y = int(h), int(l or 1)
                    check(x and y > 0 and gcd(x, y) == 1)
                    den = lcm(den, y)
                    row[i] = x, y
                check(row)
                M.append(row)
            check(len(M) == R)
            dlist.append(den)
            D *= den
            matrices.append(M)
        check(D == data["denominator"])
        if D & (D - 1):
            check(data["ring"] != "Z[1/2]")
            continue
        check(data["ring"] == "Z[1/2]" and dlist[:2] == [1, 1])
        layers = Counter()
        normalized = []
        bound = D
        for triple in zip(*matrices):
            level = v2(D)
            parts = []
            for row in triple:
                v = min(v2(x) - v2(y) for x, y in row.values())
                level += v
                parts.append(
                    [
                        (i, (x << max(0, -v)) // (y << max(0, v)))
                        for i, (x, y) in row.items()
                    ]
                )
            check(level >= 0)
            layers[level] += 1
            normalized.append((level, *parts))
            bound += prod(max(abs(x) for _, x in row) for row in parts) << level
        E = v2(D) - min(layers)
        # Signed packed W vectors with guard space for every intermediate sum.
        width = bound.bit_length() + 2
        low = sum(1 << (i * width) for i in range(c))
        bias = low << (width - 1)
        buf = [0] * (a * b)
        target = [0] * (a * b)
        for i, j, h in product(range(m), range(n), range(k)):
            target[(i * n + j) * b + j * k + h] = 1 << ((i * k + h) * width)
        check(E == v2(D) == max(layers))
        odd = []
        leading = [0] * (a * b)
        total = 0
        for idx, U, V, W in normalized:
            if idx:
                continue
            w = sum(1 << i for i, x in W if x & 1)
            for i, x in U:
                if x & 1:
                    for j, y in V:
                        if y & 1:
                            leading[i * b + j] |= w
                            total += w.bit_count()
        touched = sum(x.bit_count() for x in leading)
        nz = []
        high = low << (width - 1)
        for lev in range(min(layers), v2(D) + 1):
            for idx, U, V, W in normalized:
                if idx != lev:
                    continue
                w = sum(x << (i * width) for i, x in W)
                for i, x in U:
                    z = x * w
                    off = i * b
                    for j, y in V:
                        buf[off + j] += z * y
            if lev == 0:
                leading_v = 0
                test = buf
                check(any(test))
                while not any((z + bias) & low for z in test):
                    test = [z >> 1 for z in test]
                    leading_v += 1
            if lev == v2(D):
                check(buf == target)
            else:
                check(not any((z + bias) & low for z in buf))
                buf = [z >> 1 for z in buf]
                nz.append(
                    sum(
                        (
                            ((z + bias) & high) ^ high | ((z + bias - low) & high)
                        ).bit_count()
                        for z in buf
                    )
                )
                odd.append(sum(((z + bias) & low).bit_count() for z in buf))
        print(
            m,
            n,
            k,
            R,
            D,
            E,
            sorted(layers.items()),
            total,
            touched,
            leading_v,
            nz,
            odd,
            flush=True,
        )


def independent(B):
    piv = {}
    for x in B:
        while x:
            k = x.bit_length()
            if k not in piv:
                piv[k] = x
                break
            x ^= piv[k]
        if not x:
            return False
    return True


def basis_masks(S, d):
    masks = dict.fromkeys(S, 0)
    q = 1
    for B in combinations(S, d):
        if independent(B):
            for v in B:
                masks[v] |= q
            q <<= 1
    return masks, q - 1


def test_odds(M, J, pairs, P, Q, extra=False):
    count = negative = 0
    for i, j in pairs:
        A = M[i] & M[j] & J
        B = (M[i] & J) ^ A
        C = (M[j] & J) ^ A
        types = (A, B, C, J ^ A ^ B ^ C)
        for k in M:
            if k in (i, j):
                continue
            vary = M[k]
            cases = (
                [(None, 1, 1)]
                if not extra
                else [
                    (M[h], a, b)
                    for h in M
                    if h not in (i, j, k)
                    for a, b in ((1, 2), (2, 1))
                ]
            )
            for fix, a, b in cases:

                def mass(T, fix=fix, a=a, b=b):
                    return (
                        T.bit_count()
                        if fix is None
                        else b * T.bit_count() + (a - b) * (T & fix).bit_count()
                    )

                (a0, a1), (b0, b1), (c0, c1), (d0, d1) = [
                    (mass(T & ~vary), mass(T & vary)) for T in types
                ]
                if len(M) == 8 and (i, j, k) == (8, 15, 1):
                    check((a0, a1, b0, b1, c0, c1, d0, d1) == (8, 4, 8, 8, 4, 4, 4, 8))
                x = P * b1 * c1 - Q * a1 * d1
                y = P * (b1 * c0 + b0 * c1) - Q * (a1 * d0 + a0 * d1)
                z = P * b0 * c0 - Q * a0 * d0
                check(x >= 0 and z >= 0 and (y >= 0 or y * y <= 4 * x * z))
                count += 1
                negative += y < 0
    return count, negative


def matroid():
    S = [1, 2, 4, 8, 14, 13, 11, 15]
    X = sorted(set(range(1, 16)) - set(S))
    M, J = basis_masks(S + X, 4)
    tot = neg = 0
    for mask in range(128):
        T = S + [X[i] for i in bits(mask)]
        j = J
        for u in X:
            if u not in T:
                j &= ~M[u]
        c, h = test_odds({v: M[v] for v in T}, j, combinations(T, 2), 9, 8)
        tot += c
        neg += h
    print("S8 extensions", tot, neg)
    # Independent complete proof for all simple rank-four sets by GL orbits of (i,j,k).
    for k in (3, 4):
        X = sorted(set(M) - {1, 2, k})
        for mask in range(4096):
            j = J
            for u in bits(mask):
                j &= ~M[X[u]]
            test_odds({v: M[v] for v in (1, 2, k)}, j, [(1, 2)], 9, 8)
    T = [1, 2, 4, 8, 16, 30, 29, 27, 23, 31]
    X = sorted(set(range(1, 32)) - set(T))
    c1 = c2 = 0
    for ext in [()] + [(i,) for i in X] + list(combinations(X, 2)):
        M, J = basis_masks(T + list(ext), 5)
        if not ext:
            print(
                "rank5",
                [
                    (M[31] & M[16]).bit_count(),
                    (M[31] & ~M[16]).bit_count(),
                    (M[16] & ~M[31]).bit_count(),
                    (J & ~M[31] & ~M[16]).bit_count(),
                ],
            )
        c1 += test_odds(M, J, combinations(M, 2), 8, 7)[0]
        c2 += test_odds(M, J, [(31, 16)], 8, 7, True)[0]
    print("Rank-five extension counts", c1, c2)
    M, J = basis_masks(
        [1 << i for i in range(9)]
        + [sum(1 << ((i + j) % 9) for j in (0, 1, 3, 6)) for i in range(9)],
        9,
    )
    print("Larson", J.bit_count(), test_odds(M, J, combinations(M, 2), 8, 7))


def perm(n, alt):
    P = [
        p
        for p in permutations(range(n))
        if not alt or sum(i > j for i, j in combinations(p, 2)) % 2 == 0
    ]
    return [[P.index(tuple(p[i] for i in q)) for q in P] for p in P]


def columns(G, A, right):
    return [
        sum(1 << (G[a][x] if right else G[x][a]) for a in bits(A))
        for x in range(len(G))
    ]


def spans(cols, J):
    piv = {}
    for c in cols:
        while c:
            j = c.bit_length()
            if j not in piv:
                piv[j] = c
                break
            c ^= piv[j]
    while J:
        if J.bit_length() not in piv:
            return False
        J ^= piv[J.bit_length()]
    return True


def carry(G, A, B):
    n = len(G)
    vals = [0] * n
    for i in bits(A):
        for j in bits(B):
            vals[G[i][j]] += 1
    check(all(x % 2 for x in vals))
    z = sum(((x // 2) & 1) << i for i, x in enumerate(vals))
    c = columns(G, A, True) + columns(G, B, False)
    return (
        tuple(sorted(Counter(vals).items())),
        spans(c, z),
        spans([c[i] for i in bits(B | (A << n))], z),
    )


def orders(G):
    out = []
    for i in range(len(G)):
        x = i
        k = 1
        while x:
            x = G[x][i]
            k += 1
        out.append(k)
    return out


def isos(G, H):
    # Partial maps closed under products. Pick the next generator outside the subgroup.
    a, b = orders(G), orders(H)

    def recurse(M):
        if len(M) == len(G):
            yield tuple(M[i] for i in range(len(G)))
            return
        g = next(i for i in range(len(G)) if i not in M)
        for h, v in enumerate(b):
            if v != a[g] or h in M.values():
                continue
            D = M.copy()
            todo = [(g, h)]
            while todo:
                x, y = todo.pop()
                if x in D:
                    if D[x] != y:
                        break
                    continue
                if a[x] != b[y] or y in D.values():
                    break
                D[x] = y
                for i, j in D.items():
                    todo.extend(((G[i][x], H[j][y]), (G[x][i], H[y][j])))
            else:
                yield from recurse(D)

    yield from recurse({0: 0})


def extensions(G, p):
    n = len(G)
    for phi in isos(G, G):
        powers = [tuple(range(n))]
        for _ in range(p):
            powers.append(tuple(phi[x] for x in powers[-1]))
        for h in range(n):
            if phi[h] != h or any(G[powers[p][i]][h] != G[h][i] for i in range(n)):
                continue
            # normal form x*t^i, with t^p=h
            yield [
                [
                    G[G[x][powers[i][y]]][h if i + j >= p else 0] + n * ((i + j) % p)
                    for j in range(p)
                    for y in range(n)
                ]
                for i in range(p)
                for x in range(n)
            ]


def signature(G):
    ords = orders(G)
    return tuple(
        sorted(
            (ords[x], sum(G[y][x] == z for y, z in enumerate(row)))
            for x, row in enumerate(G)
        )
    )


def groups():
    db = {1: [[[0]]]}
    for n in range(2, 25):
        found = {}
        for p in range(2, n + 1):
            if n % p or any(p % i == 0 for i in range(2, p)):
                continue
            for G in db[n // p]:
                for H in extensions(G, p):
                    bucket = found.setdefault(signature(H), [])
                    if not any(next(isos(H, K), None) for K in bucket):
                        bucket.append(H)
        db[n] = [H for bucket in found.values() for H in bucket]
        for G in db[n]:
            check(
                all(
                    G[G[x][y]][z] == G[x][G[y][z]]
                    for x, y, z in product(range(n), repeat=3)
                )
            )
            if any(G[x][y] != G[y][x] for x, y in combinations(range(n), 2)):
                yield G


def normal(G):
    O = [i for i, x in enumerate(orders(G)) if x & 1]
    n = len(G)
    return len(O) == n // (n & -n) and all(G[i][j] in O for i in O for j in O)


def weak(G):
    n = len(G)
    J = (1 << n) - 1
    for g in range(n):
        H = {0}
        x = g
        while x:
            H.add(x)
            x = G[x][g]
        for i in range(n):
            for j in H:
                k = G[j][i]
                if k not in {G[i][h] for h in H}:
                    # A transversal of xH with i,k in the same Hx.
                    A = set()
                    for u in [i, k] + list(range(n)):
                        if not any(G[u][h] in A for h in H):
                            A.add(u)
                    check(
                        len(A) * len(H) == n
                        and len({G[a][b] for a in A for b in H}) == n
                    )
                    check(len({G[b][a] for a in A for b in H}) < n)
                    return True
    for A in range(1, J + 1):
        piv = {}
        bad = False
        for x, y in zip(columns(G, A, True), columns(G, A, False)):
            while x:
                k = x.bit_length()
                if k not in piv:
                    piv[k] = x, y
                    break
                u, v = piv[k]
                x ^= u
                y ^= v
            if not x and y:
                bad = True
        x = J
        y = 0
        while x and x.bit_length() in piv:
            u, v = piv[x.bit_length()]
            x ^= u
            y ^= v
        if not x and (y != J or bad):
            return True
    return False


def cover():
    P = [
        (a, b, c, d)
        for a, b, c, d in product(range(3), repeat=4)
        if (a * d - b * c) % 3 == 1
    ]
    P.remove((1, 0, 0, 1))
    P.insert(0, (1, 0, 0, 1))
    return [
        [
            P.index(
                (
                    (a * e + b * g) % 3,
                    (a * f + b * h) % 3,
                    (c * e + d * g) % 3,
                    (c * f + d * h) % 3,
                )
            )
            for e, f, g, h in P
        ]
        for a, b, c, d in P
    ]


def tables(G):
    def chunks(p):
        out = []
        for l in range(0, len(p), 8):
            X = [0]
            for i in p[l : l + 8]:
                X += [x | (1 << i) for x in X]
            out.append(X)
        return out

    return [chunks(p) for p in G]


def orbit_census(G):
    n = len(G)
    J = (1 << n) - 1
    L = tables(G)
    R = tables(zip(*G))
    counts = [0] * 4
    seen = bytearray(1 << n)
    reps = 0
    A = 0
    while True:
        A = seen.find(0, A + 1)
        if A < 0:
            break
        reps += 1
        i, j, k = A & 255, A >> 8 & 255, A >> 16
        l = [a[i] | b[j] | c[k] for a, b, c in L]
        r = [a[i] | b[j] | c[k] for a, b, c in R]
        h = spans(l, J) * 2 + spans(r, J)
        for v in set(l):
            i, j, k = v & 255, v >> 8 & 255, v >> 16
            for a, b, c in R:
                u = a[i] | b[j] | c[k]
                if not seen[u]:
                    seen[u] = 1
                    counts[h] += 1
    check(sum(counts) == J)
    return reps, counts


def cyclic_product(G, r):
    n = len(G)
    return [
        [G[i % n][j % n] + n * ((i // n + j // n) % r) for j in range(n * r)]
        for i in range(n * r)
    ]


def convolve(G, A, B):
    out = [0] * len(G)
    for i, x in enumerate(A):
        for j, y in enumerate(B):
            out[G[i][j]] += x * y
    return out


def canon(G, A, B, V, D, sign=False):
    n = len(G)
    J = (1 << n) - 1
    check(0 < A <= J and 0 < B <= J and 0 < V <= J and V.bit_count() % 2)
    c = columns(G, A, True) + columns(G, B, False)

    def vec(u):
        return [(u >> i) & 1 for i in range(n)]

    check(all(x % 2 == 0 for x in convolve(G, vec(A), vec(V))))
    h = convolve(G, vec(A), vec(B))
    check(all(x % 2 for x in h))
    z = [x // 2 % 2 for x in h]
    rows = [sum(((x >> i) & 1) << j for j, x in enumerate(c)) for i in range(n)]
    mask = B | (A << n) if sign else (1 << (2 * n)) - 1
    check(
        0 < D <= J
        and sum(z[i] for i in bits(D)) % 2
        and all((D & c[j]).bit_count() % 2 == 0 for j in bits(mask))
    )
    check(solve(rows, z, mask)[1] is None)
    if sign:
        check(solve(rows, z)[1] is not None)


def ternary():
    G = perm(3, False)
    J = (1,) * 6

    def mul(a, b):
        return tuple(x % 3 for x in convolve(G, a, b))

    X = (0, 0, 1, 2, 1, 2)
    Y = (0, 0, 0, 0, 1, 1)
    V = (0, 0, 0, 1, 0, 1)
    check(mul(X, Y) == J and not any(mul(X, V)) and sum(V) % 3)
    P = list(product(range(3), repeat=6))
    pairs = [(a, b) for a in P for b in P if mul(a, b) == J]
    right = {a for a, b in pairs}
    left = {b for a, b in pairs}
    check(not any(max(a) == 1 for a in right - left))
    print("F3 S3 pairs / R / R-only", len(pairs), len(right), len(right - left))
    H = cyclic_product(G, 2)
    A = [int(x > j) for j in range(2) for x in X]
    check(all(x % 3 == 1 for x in convolve(H, A, Y + Y)))
    check(all(x % 3 == 0 for x in convolve(H, A, V + V)) and 2 * sum(V) % 3)
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        H = dihedral(p)
        A = [0] * (2 * p)
        A[0], A[1], A[p], A[p + 1] = 1, -1, -1, 1
        B = [(-1) ** i * comb(p - 2, i) * ((p + 1) // 2) for i in range(p)] * 2
        check(all(x % p == 1 for x in convolve(H, A, B)))
        check(not any(convolve(H, A, [1] + [0] * (p - 1) + [1] + [0] * (p - 1))))


def dihedral(n):
    return [
        [
            (i + (-1) ** (i // n) * (j % n)) % n + n * ((i // n) ^ (j // n))
            for j in range(2 * n)
        ]
        for i in range(2 * n)
    ]


def group_tests():
    G = perm(4, True)
    H = cyclic_product(G, 2)
    special = [G, H, cover(), perm(4, False)]
    census = {}
    classified = []
    for T in groups():
        n = len(T)
        stats = census.setdefault(n, [0, 0, 0])
        stats[0] += 1
        stats[1] += int(weak(T))
        if normal(T):
            stats[2] += 1
        else:
            matches = [
                i
                for i, U in enumerate(special)
                if n == len(U) and next(isos(T, U), None)
            ]
            check(len(matches) == 1)
            classified.extend(matches)
    check(sorted(classified) == list(range(4)))
    print("Orders / group counts, weak, normal odd Hall", sorted(census.items()))
    for n in range(2, 7):
        T = dihedral(n)
        J = (1 << (2 * n)) - 1
        q = n & -n
        count = 0
        for A in range(1, J + 1):
            pred = any(
                sum((A >> (i + j)) & 1 for j in range(0, n, q)) % 2
                for i in list(range(q)) + list(range(n, n + q))
            )
            check(
                pred == spans(columns(T, A, True), J) == spans(columns(T, A, False), J)
            )
            count += pred
        print("Dihedral", 2 * n, count)
    check((1 << 24) - (1 << 16) == 16711680)
    S = perm(3, False)
    for T, A, B in [(S, 3, 13), (G, 29, 56)]:
        a, b = ([int(i in bits(x)) for i in range(len(T))] for x in (A, B))
        check(
            convolve(T, a, b) == [1] * len(T)
            and any(x % 2 == 0 for x in convolve(T, b, a))
        )
    check(not any(x % 2 for x in convolve(G, a, [1] * 3 + [0] * 9)))
    canons = Counter()
    seen = set()
    exact = Counter()
    counts = [0] * 4
    for A in range(1, 4096):
        c = columns(G, A, True)
        h = spans(c, 4095) + 2 * spans(columns(G, A, False), 4095)
        counts[h] += 1
        if h == 1:
            products = [0]
            for k in c:
                products += [x ^ k for x in products]
            for B, x in enumerate(products):
                if x == 4095:
                    _, free, sign = carry(G, A, B)
                    if (A, B) not in seen:
                        orbit, z8, m = count_sign(G, A, B)
                        check(not (seen & orbit) and (A, B) in orbit)
                        seen.update(orbit)
                        exact[sign, z8, m] += len(orbit)
                    canons[free, sign, A.bit_count() * B.bit_count() == 12] += 1
    check(len(seen) == sum(canons.values()))
    print("Exact A4 signs", sorted(exact.items()))
    print("A4", counts, sorted(canons.items()))
    canon(G, 29, 105, 3584, 462, True)
    A, B, V, D = 11705415, 6825229, 16518656, 368946
    canon(H, A, B, V, D)
    for m in (3, 5):
        f = sum(1 << (24 * i) for i in range(m))
        canon(cyclic_product(H, m), A * f, B, V, D * f)
    ternary()
    for name, T in zip(["A4xC2", "SL(2,3)", "S4"], special[1:]):
        print(name, *orbit_census(T), flush=True)


def count_sign(G, A, B):
    bc = columns(G, B, False)
    ac = columns(G, A, True)
    orbit = set()
    for h in range(12):
        j = G[h].index(0)
        a = set(columns(G, ac[h], False))
        b = set(columns(G, bc[j], True))
        orbit.update(product(a, b))
    I = list(bits(A))
    J = list(bits(B))
    pairs = [[] for _ in range(12)]
    for i, x in enumerate(I):
        for j, y in enumerate(J):
            pairs[G[x][y]].append((1 << i) | (1 << (len(I) + j)))
    mask = (1 << (len(I) + len(J))) - 2
    m = z8 = 0
    for u in range(0, mask + 1, 2):
        res = [sum(1 - 2 * ((z & u).bit_count() & 1) for z in q) - 1 for q in pairs]
        if all(x % 8 == 0 for x in res):
            z8 = 1
        if not any(res):
            m = 1
            break
    return orbit, z8, m


def filtration(f):
    check(f)
    # Coefficient of t^j in f(1+t), via Lucas.
    for j in range(f.bit_length()):
        if sum((i & j) == j for i in bits(f)) % 2:
            return j
    raise ValueError("valuation")


def cyclic_tests():
    stats = Counter()
    for k in range(2, 5):
        edges = list(combinations(range(k), 2))
        for q in range(1, 1 << len(edges)):
            B = [0] * k
            for t in bits(q):
                i, j = edges[t]
                B[j - i] |= 1 << i
            e = min(filtration(x) for x in B if x)
            D = [d for d, x in enumerate(B) if x and filtration(x) == e]
            r = filtration(sum((1 << (k - 1 + d)) + (1 << (k - 1 - d)) for d in D))
            n = 1 << (max(2 * k - 1, 1 + e + r, 2 * r) - 1).bit_length()
            mask = (1 << n) - 1
            v = sum((comb(n - 1 - e, i) & 1) << i for i in range(n))

            def rotate(x, j, n=n, mask=mask):
                return ((x << j) | (x >> (n - j))) & mask

            for d in range(1, k):
                u = 0
                for j in bits(B[d]):
                    u ^= rotate(v, j)
                check(u == (mask if d in D else 0))
            rows = [
                sum((1 << ((i + d) % n)) + (1 << ((i - d) % n)) for d in D)
                for i in range(n)
            ]
            check(solve(rows, [0] * n)[0] == n - r)
            spectrum = [0] * (1 << k)
            L = [rotate(v, j) for j in range(k)]
            for x in range(1 << n):
                idx = sum(((x & u).bit_count() & 1) << j for j, u in enumerate(L))
                spectrum[idx] += 1 - 2 * (
                    sum((x & rotate(x, d)).bit_count() for d in D) & 1
                )
            for a in range(1 << k):
                W = sum(
                    z * (-1) ** ((i & a).bit_count() & 1)
                    for i, z in enumerate(spectrum)
                )
                check(W * W == 1 << (n + r))
                stats[k, n] += 2  # the constant only changes sign

    # Simultaneous application twice at coordinate 0 depends on sites -2 through 4.
    def local(a, b, c, d):
        return b ^ ((1 - a) & c & (1 - d))

    for s in product(range(2), repeat=7):
        check(local(*(local(*s[i : i + 4]) for i in range(4))) == s[2])
    print("Quadratics at first threshold", sorted(stats.items()), "cubic contexts", 128)


def intersection_tests():
    count = 0
    for p, q in [(2, 2), (3, 3), (2, 4), (5, 5), (7, 7), (2, 8), (3, 9)]:
        for s in range(3 * q):
            for r in range(q):
                check(comb(s + q - 1 - r, q - 1) % p == int(s % q == r))
        for n in range(1, 2 * q - 3):
            check(comb(n, max(1, n // 2)) > comb(n, q - 1))
    for n in range(1, 11):
        for t in (1, 2, 3):
            if n < (5, 3, 1)[t - 1]:
                continue
            for R in combinations(range(4), t):
                B = sum(comb(n, j) for j in range(4 - t, 4))
                rows = []
                for x in range(1 << n):
                    if x.bit_count() % 4 not in R:
                        continue
                    y = x
                    row = 1
                    while y:
                        if y.bit_count() <= 3:
                            row |= 1 << y
                        y = (y - 1) & x
                    rows.append(row)
                check(solve(rows, [0] * len(rows))[0] <= B or comb(n, n // 2) <= B)
                count += 1
    print("Mod-four restrictions", count)


def main():
    papers = sorted((RAW / "budnitz_pdfs").glob("*.txt"))
    check(len(papers) == 16)
    print(
        "Manuscripts",
        len(papers),
        sha256(b"".join(p.read_bytes() for p in papers)).hexdigest(),
    )
    alpha()
    dyadic()
    matroid()
    cyclic_tests()
    intersection_tests()
    group_tests()


if __name__ == "__main__":
    import io
    from contextlib import redirect_stdout

    transcript = io.StringIO()
    with redirect_stdout(transcript):
        main()
    evidence = transcript.getvalue()
    fingerprint = sha256(evidence.encode("ascii")).hexdigest()
    check(
        fingerprint
        == "d23edaf92892ef80680d10b975a56e996055add0992eddc814cb57619253f0cf",
        "Computed census differs from report",
    )
    print(evidence, end="")
    print("PASS", fingerprint)
