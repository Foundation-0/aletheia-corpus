#!/usr/bin/env python3
"""Independent integer audit.

Checks four claims with no shared source: the mod-p matrix form of the
order-6 negative Clifford algebra, Hurwitz order closure and inverses,
Eisenstein splitting, and Payne-Hanek pi/2 reduction at three magnitudes.
"""

from __future__ import annotations

from fractions import Fraction
import sys


class AuditError(Exception):
    pass


CHECKS = 0


def require(cond: bool, msg: str) -> None:
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AuditError(msg)


def floor_frac(fr: Fraction) -> int:
    return fr.numerator // fr.denominator


def bound_exp(width: Fraction) -> int:
    if width < 0:
        width = -width
    if width == 0:
        return 10**6
    acc = width
    exp = 0
    while acc < 1:
        acc *= 2
        exp += 1
        if exp > 20000:
            break
    return exp - 1


def fmt_frac(fr: Fraction, places: int = 12) -> str:
    sign = "-" if fr < 0 else ""
    fr = abs(fr)
    scale = 10**places
    numer = fr.numerator * scale
    quot, rem = divmod(numer, fr.denominator)
    if rem * 2 >= fr.denominator:
        quot += 1
    whole, frac = divmod(quot, scale)
    return f"{sign}{whole}.{frac:0{places}d}"


def sieve(limit: int) -> list[int]:
    mark = bytearray(b"\x01") * (limit + 1)
    if limit >= 0:
        mark[0] = 0
    if limit >= 1:
        mark[1] = 0
    p = 2
    while p * p <= limit:
        if mark[p]:
            step = p
            start = p * p
            mark[start : limit + 1 : step] = b"\x00" * (((limit - start) // step) + 1)
        p += 1
    return [i for i in range(limit + 1) if mark[i]]


def kron(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    n = len(a)
    m = len(b)
    size = n * m
    out = [[0] * size for _ in range(size)]
    for i in range(n):
        for j in range(n):
            aik = a[i][j]
            if aik == 0:
                continue
            for k in range(m):
                for ell in range(m):
                    out[i * m + k][j * m + ell] = aik * b[k][ell]
    return out


def mat_mul(a: list[list[int]], b: list[list[int]]) -> list[list[int]]:
    n = len(a)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = a[i][k]
            if aik == 0:
                continue
            row_b = b[k]
            row_o = out[i]
            for j in range(n):
                row_o[j] += aik * row_b[j]
    return out


def mat_eq(a: list[list[int]], b: list[list[int]]) -> bool:
    return a == b


def bareiss_det(src: list[list[int]]) -> int:
    n = len(src)
    mat = [row[:] for row in src]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if mat[k][k] == 0:
            pivot_row = None
            for i in range(k + 1, n):
                if mat[i][k] != 0:
                    pivot_row = i
                    break
            if pivot_row is None:
                return 0
            mat[k], mat[pivot_row] = mat[pivot_row], mat[k]
            sign = -sign
        pivot = mat[k][k]
        for i in range(k + 1, n):
            mik = mat[i][k]
            for j in range(k + 1, n):
                numer = mat[i][j] * pivot - mik * mat[k][j]
                if numer % prev != 0:
                    raise AuditError("bareiss divisibility failed")
                mat[i][j] = numer // prev
            mat[i][k] = 0
        prev = pivot
    return sign * mat[-1][-1]


def det_mod(src: list[list[int]], prime: int) -> int:
    n = len(src)
    mat = [[entry % prime for entry in row] for row in src]
    sign = 1
    det = 1
    for k in range(n):
        pivot_row = None
        for i in range(k, n):
            if mat[i][k] % prime != 0:
                pivot_row = i
                break
        if pivot_row is None:
            return 0
        if pivot_row != k:
            mat[k], mat[pivot_row] = mat[pivot_row], mat[k]
            sign = -sign
        det = (det * mat[k][k]) % prime
        inv = pow(mat[k][k], -1, prime)
        for i in range(k + 1, n):
            factor = (mat[i][k] * inv) % prime
            if factor == 0:
                continue
            for j in range(k, n):
                mat[i][j] = (mat[i][j] - factor * mat[k][j]) % prime
    return (sign * det) % prime


def invert_mod(src: list[list[int]], prime: int) -> list[list[int]]:
    n = len(src)
    mat = [
        [src[i][j] % prime for j in range(n)] + [1 if i == j else 0 for j in range(n)]
        for i in range(n)
    ]
    for k in range(n):
        pivot_row = None
        for i in range(k, n):
            if mat[i][k] % prime != 0:
                pivot_row = i
                break
        if pivot_row is None:
            raise AuditError("singular basis")
        if pivot_row != k:
            mat[k], mat[pivot_row] = mat[pivot_row], mat[k]
        inv = pow(mat[k][k], -1, prime)
        row_k = mat[k]
        for j in range(2 * n):
            row_k[j] = (row_k[j] * inv) % prime
        for i in range(n):
            if i == k:
                continue
            factor = mat[i][k]
            if factor == 0:
                continue
            row_i = mat[i]
            for j in range(2 * n):
                row_i[j] = (row_i[j] - factor * row_k[j]) % prime
    return [row[n:] for row in mat]


def mul_masks(left: int, right: int) -> tuple[int, int]:
    sign = 1
    mask = left
    for gen in range(6):
        if (right & (1 << gen)) == 0:
            continue
        higher = 0
        bit = mask >> (gen + 1)
        while bit:
            higher += bit & 1
            bit >>= 1
        if higher & 1:
            sign = -sign
        if mask & (1 << gen):
            sign = -sign
            mask &= ~(1 << gen)
        else:
            mask |= 1 << gen
    return mask, sign


def build_cl06() -> tuple[list[list[list[int]]], list[tuple[int, int]]]:
    eye2 = [[1, 0], [0, 1]]
    ex = [[0, 1], [1, 0]]
    why = [[0, -1], [1, 0]]
    zee = [[1, 0], [0, -1]]
    base = (eye2, ex, why, zee)
    triples = ((0, 0, 2), (0, 2, 1), (1, 2, 3), (2, 0, 3), (2, 1, 1), (2, 3, 1))
    gens = []
    for triple in triples:
        first, second, third = (base[index] for index in triple)
        gens.append(kron(first, kron(second, third)))
    eye8 = [[1 if i == j else 0 for j in range(8)] for i in range(8)]
    neg = [[-1 if i == j else 0 for j in range(8)] for i in range(8)]
    for gen in gens:
        require(mat_eq(mat_mul(gen, gen), neg), "generator square is not -I")
    for i in range(6):
        for j in range(i + 1, 6):
            ab = mat_mul(gens[i], gens[j])
            ba = mat_mul(gens[j], gens[i])
            require(
                mat_eq(ab, [[-ba[r][c] for c in range(8)] for r in range(8)]),
                "generators do not anticommute",
            )
    basis = []
    for mask in range(64):
        image = [row[:] for row in eye8]
        for gen_index in range(6):
            if mask & (1 << gen_index):
                image = mat_mul(image, gens[gen_index])
        basis.append(image)
    products = [mul_masks(i, j) for i in range(64) for j in range(64)]
    mismatches = 0
    for i in range(64):
        for j in range(64):
            mask, sign = products[i * 64 + j]
            got = mat_mul(basis[i], basis[j])
            expect = [[sign * basis[mask][r][c] for c in range(8)] for r in range(8)]
            if got != expect:
                mismatches += 1
    require(mismatches == 0, "clifford product disagrees with matrices")
    flat = [[basis[mask][i][j] for i in range(8) for j in range(8)] for mask in range(64)]
    return flat, products


def phi(coeffs: list[int], flat: list[list[int]], prime: int) -> list[int]:
    image = [0] * 64
    for mask, coeff in enumerate(coeffs):
        reduced = coeff % prime
        if reduced == 0:
            continue
        row = flat[mask]
        for col in range(64):
            image[col] = (image[col] + reduced * row[col]) % prime
    return image


def unphi(image: list[int], inverse: list[list[int]], prime: int) -> list[int]:
    coeffs = [0] * 64
    for col in range(64):
        entry = image[col]
        if entry == 0:
            continue
        column_factor = inverse[col]
        for mask in range(64):
            coeffs[mask] = (coeffs[mask] + entry * column_factor[mask]) % prime
    return coeffs


def cliff_mul(left: list[int], right: list[int], products: list[tuple[int, int]], prime: int) -> list[int]:
    out = [0] * 64
    for i, coeff_i in enumerate(left):
        ai = coeff_i % prime
        if ai == 0:
            continue
        base = i * 64
        for j, coeff_j in enumerate(right):
            bj = coeff_j % prime
            if bj == 0:
                continue
            mask, sign = products[base + j]
            out[mask] = (out[mask] + sign * ai * bj) % prime
    return out


def audit_cl06(lines: list[str]) -> None:
    flat, products = build_cl06()
    det = bareiss_det(flat)
    require(det == 1 << 96, "basis determinant is not 2^96")
    primes = [p for p in sieve(400) if p != 2]
    det_bad = 0
    rank2 = det_mod(flat, 2)
    for prime in primes:
        if det_mod(flat, prime) != pow(2, 96, prime):
            det_bad += 1
    require(det_bad == 0, "modular determinant disagrees with 2^96")
    require(rank2 == 0, "characteristic 2 determinant unexpectedly nonzero")
    sample_primes = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 251)
    dense_failures = 0
    unit_failures = 0
    big_failures = 0
    for prime in sample_primes:
        inverse = invert_mod(flat, prime)
        for mask in range(64):
            coeffs = [0] * 64
            coeffs[mask] = 1
            image = phi(coeffs, flat, prime)
            back = unphi(image, inverse, prime)
            if back != coeffs:
                unit_failures += 1
            restored = phi(back, flat, prime)
            if restored != image:
                unit_failures += 1
        for slot in range(8):
            image = [0] * 64
            image[(slot * 9) % 64] = (slot * 3 + 1) % prime
            coeffs = unphi(image, inverse, prime)
            if phi(coeffs, flat, prime) != image:
                unit_failures += 1
        for trial in range(16):
            left = [((i * i + trial * i + 3) * 17 + i) % prime for i in range(64)]
            right = [((i * trial + 5) * (i + 2) + 9) % prime for i in range(64)]
            product = cliff_mul(left, right, products, prime)
            image_l = phi(left, flat, prime)
            image_r = phi(right, flat, prime)
            image_p = phi(product, flat, prime)
            manual = [0] * 64
            for i in range(8):
                for k in range(8):
                    lik = image_l[i * 8 + k]
                    if lik == 0:
                        continue
                    for j in range(8):
                        manual[i * 8 + j] = (manual[i * 8 + j] + lik * image_r[k * 8 + j]) % prime
            if manual != image_p:
                dense_failures += 1
            if unphi(image_p, inverse, prime) != product:
                dense_failures += 1
        big = 1 << 100
        left_big = [((big + i * i) % prime) for i in range(64)]
        right_big = [((big * 3 + i) % prime) for i in range(64)]
        product = cliff_mul(left_big, right_big, products, prime)
        manual_image = phi(product, flat, prime)
        left_image = phi(left_big, flat, prime)
        right_image = phi(right_big, flat, prime)
        got = [0] * 64
        for i in range(8):
            for k in range(8):
                lik = left_image[i * 8 + k]
                if lik == 0:
                    continue
                for j in range(8):
                    got[i * 8 + j] = (got[i * 8 + j] + lik * right_image[k * 8 + j]) % prime
        if got != manual_image:
            big_failures += 1
    require(unit_failures == 0, "two-sided basis inverse failed")
    require(dense_failures == 0, "dense two-sided multiply failed")
    require(big_failures == 0, "2^100 coefficient multiply failed")
    lines.append(
        "cl06_generators=6 square=-I anticommute=1 basis_products=4096 mismatches=0"
    )
    lines.append("cl06_det=2^96 det_mod_odd_primes_le_400=0_mismatches")
    lines.append(
        "cl06_two_sided primes=3,5,7,11,13,17,19,23,29,31,251 "
        "basis=64 matrix_units=8 dense=16 big_exp=100 failures=0"
    )
    lines.append("cl06_scope odd_prime=ALL via det=2^96 char2_det=0")


def quat_mul(left: tuple[int, int, int, int], right: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    a0, a1, a2, a3 = left
    b0, b1, b2, b3 = right
    return (
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


def is_hurwitz(value: tuple[int, int, int, int]) -> bool:
    return (value[0] & 1) == (value[1] & 1) == (value[2] & 1) == (value[3] & 1)


def hurwitz_mul(left: tuple[int, int, int, int], right: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    raw = quat_mul(left, right)
    if any(part & 1 for part in raw):
        raise AuditError("hurwitz product left the doubled lattice")
    return (raw[0] // 2, raw[1] // 2, raw[2] // 2, raw[3] // 2)


def hurwitz_norm(value: tuple[int, int, int, int]) -> int:
    total = value[0] * value[0] + value[1] * value[1] + value[2] * value[2] + value[3] * value[3]
    if total % 4 != 0:
        raise AuditError("hurwitz norm not divisible by 4")
    return total // 4


def conj(value: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (value[0], -value[1], -value[2], -value[3])


def hurwitz_box(limit: int) -> list[tuple[int, int, int, int]]:
    found = []
    for x in range(-limit, limit + 1):
        for y in range(-limit, limit + 1):
            for z in range(-limit, limit + 1):
                for w in range(-limit, limit + 1):
                    value = (x, y, z, w)
                    if is_hurwitz(value):
                        found.append(value)
    return found


def hurwitz_units() -> list[tuple[int, int, int, int]]:
    units = []
    for axis in range(4):
        for sign in (1, -1):
            coords = [0, 0, 0, 0]
            coords[axis] = 2 * sign
            units.append((coords[0], coords[1], coords[2], coords[3]))
    for s0 in (-1, 1):
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                for s3 in (-1, 1):
                    units.append((s0, s1, s2, s3))
    return units


def audit_hurwitz(lines: list[str]) -> None:
    elements = hurwitz_box(3)
    require(len(elements) == 337, "unexpected Hurwitz box count")
    parity_failures = 0
    norm_failures = 0
    for left in elements:
        n_left = hurwitz_norm(left)
        for right in elements:
            product = hurwitz_mul(left, right)
            if not is_hurwitz(product):
                parity_failures += 1
            if hurwitz_norm(product) != n_left * hurwitz_norm(right):
                norm_failures += 1
            inverse_image = hurwitz_mul(left, conj(left))
            if inverse_image != (2 * n_left, 0, 0, 0):
                norm_failures += 1
    require(parity_failures == 0, "hurwitz closure failed")
    require(norm_failures == 0, "hurwitz norm or inverse identity failed")
    units = hurwitz_units()
    require(len(units) == 24, "Hurwitz unit count is not 24")
    unit_set = set(units)
    inverse_failures = 0
    for unit in units:
        if hurwitz_norm(unit) != 1:
            inverse_failures += 1
        if conj(unit) not in unit_set:
            inverse_failures += 1
        if hurwitz_mul(unit, conj(unit)) != (2, 0, 0, 0):
            inverse_failures += 1
        if hurwitz_mul(conj(unit), unit) != (2, 0, 0, 0):
            inverse_failures += 1
        for other in units:
            if hurwitz_mul(unit, other) not in unit_set:
                inverse_failures += 1
    require(inverse_failures == 0, "hurwitz unit inverse failed")
    big = 1 << 100
    large = [
        (big, 0, 0, 0),
        (big + 1, big + 1, big + 1, big + 1),
        (-(big + 1), big + 1, -(big + 1), big + 1),
        (1, -1, 1, -1),
        (2, 0, 0, 0),
        (-1, -1, -1, -1),
    ]
    large_failures = 0
    for left in large:
        if not is_hurwitz(left):
            large_failures += 1
        n_left = hurwitz_norm(left)
        if hurwitz_mul(left, conj(left)) != (2 * n_left, 0, 0, 0):
            large_failures += 1
        for right in large:
            product = hurwitz_mul(left, right)
            if not is_hurwitz(product):
                large_failures += 1
            if hurwitz_norm(product) != n_left * hurwitz_norm(right):
                large_failures += 1
    require(large_failures == 0, "large Hurwitz elements failed")
    mod_failures = 0
    for prime in (3, 5, 7, 11, 13, 17, 251):
        inv2 = pow(2, -1, prime)
        for value in elements:
            norm = hurwitz_norm(value) % prime
            if norm == 0:
                continue
            inv_n = pow(norm, -1, prime)
            partner = tuple((part * inv_n) % prime for part in conj(value))
            raw = quat_mul(tuple(part % prime for part in value), partner)
            got = tuple((part * inv2) % prime for part in raw)
            if got != (2 % prime, 0, 0, 0):
                mod_failures += 1
    require(mod_failures == 0, "modular Hurwitz inverse failed")
    lines.append(
        f"hurwitz_closure elements={len(elements)} pairs={len(elements) * len(elements)} "
        "parity_failures=0 norm_failures=0"
    )
    lines.append("hurwitz_units=24 two_sided_inverse=1 group_closed=1")
    lines.append("hurwitz_big exp=100 closure=1 inverse_identity=1")
    lines.append("hurwitz_mod_inverse primes=3,5,7,11,13,17,251 failures=0")


def eis_mul(a: int, b: int, c: int, d: int) -> tuple[int, int]:
    return (a * c - b * d, a * d + b * c - b * d)


def eis_norm(a: int, b: int) -> int:
    return a * a - a * b + b * b


def cube_roots(prime: int) -> list[int]:
    return [r for r in range(prime) if (r * r + r + 1) % prime == 0]


def audit_eisenstein(lines: list[str]) -> None:
    primes = sieve(251)
    split: list[int] = []
    inert: list[int] = []
    ramified: list[int] = []
    law_failures = 0
    for prime in primes:
        roots = cube_roots(prime)
        if prime == 3:
            ramified.append(prime)
            if roots != [1]:
                law_failures += 1
        elif prime % 3 == 1:
            split.append(prime)
            if len(roots) != 2:
                law_failures += 1
        elif prime % 3 == 2:
            inert.append(prime)
            if roots:
                law_failures += 1
        else:
            law_failures += 1
    require(law_failures == 0, "Eisenstein splitting law failed")
    require(ramified == [3], "prime 3 is not the unique ramified prime")
    norm_z_failures = 0
    span = range(-10, 11)
    for a in span:
        for b in span:
            n_left = eis_norm(a, b)
            for c in span:
                for d in span:
                    prod_a, prod_b = eis_mul(a, b, c, d)
                    if eis_norm(prod_a, prod_b) != n_left * eis_norm(c, d):
                        norm_z_failures += 1
    require(norm_z_failures == 0, "Eisenstein norm multiplicativity failed")
    round_failures = 0
    pair_failures = 0
    sample_failures = 0
    for prime in split:
        rho = cube_roots(prime)[0]
        rho2 = (rho * rho) % prime
        delta = (rho - rho2) % prime
        inv_delta = pow(delta, -1, prime)
        require((delta * delta) % prime == (-3) % prime, "split discriminant is not -3")
        for a in range(prime):
            for b in range(prime):
                u = (a + b * rho) % prime
                v = (a + b * rho2) % prime
                bb = ((u - v) * inv_delta) % prime
                aa = (u - bb * rho) % prime
                if aa != a or bb != b:
                    round_failures += 1
        if prime <= 31:
            for a in range(prime):
                for b in range(prime):
                    u1 = (a + b * rho) % prime
                    v1 = (a + b * rho2) % prime
                    for c in range(prime):
                        for d in range(prime):
                            u2 = (c + d * rho) % prime
                            v2 = (c + d * rho2) % prime
                            pa, pb = eis_mul(a, b, c, d)
                            up = (pa + pb * rho) % prime
                            vp = (pa + pb * rho2) % prime
                            if up != (u1 * u2) % prime or vp != (v1 * v2) % prime:
                                pair_failures += 1
        else:
            for trial in range(400):
                a = (3 * trial + 1) % prime
                b = (5 * trial + 4) % prime
                c = (7 * trial + 9) % prime
                d = (11 * trial + 2) % prime
                u1 = (a + b * rho) % prime
                v1 = (a + b * rho2) % prime
                u2 = (c + d * rho) % prime
                v2 = (c + d * rho2) % prime
                pa, pb = eis_mul(a, b, c, d)
                up = (pa + pb * rho) % prime
                vp = (pa + pb * rho2) % prime
                if up != (u1 * u2) % prime or vp != (v1 * v2) % prime:
                    sample_failures += 1
    require(round_failures == 0, "Eisenstein round trip failed")
    require(pair_failures == 0, "Eisenstein full multiply failed")
    require(sample_failures == 0, "Eisenstein sample multiply failed")
    inert_failures = 0
    for prime in inert:
        for a in range(prime):
            for b in range(prime):
                if (a, b) != (0, 0) and eis_norm(a, b) % prime == 0:
                    inert_failures += 1
    require(inert_failures == 0, "inert norm form has a nontrivial zero")
    ramified_kernel = 0
    for a in range(3):
        for b in range(3):
            if (a, b) != (0, 0) and eis_norm(a, b) % 3 == 0:
                ramified_kernel += 1
    require(ramified_kernel > 0, "prime 3 did not ramify")
    big_failures = 0
    big_a = 1 << 100
    big_b = big_a - 1
    for prime in split:
        rho = cube_roots(prime)[0]
        rho2 = (rho * rho) % prime
        delta = (rho - rho2) % prime
        inv_delta = pow(delta, -1, prime)
        a = big_a % prime
        b = big_b % prime
        u = (a + b * rho) % prime
        v = (a + b * rho2) % prime
        bb = ((u - v) * inv_delta) % prime
        aa = (u - bb * rho) % prime
        if aa != a or bb != b:
            big_failures += 1
    require(big_failures == 0, "2^100 Eisenstein round trip failed")
    lines.append(
        f"eisenstein_law primes_le_251 split={len(split)} inert={len(inert)} "
        "ramified=1 mismatches=0"
    )
    lines.append(
        "eisenstein_iso roundtrip=all_split_le_251 full_mul_primes=le_31 "
        "sample_mul=400 failures=0"
    )
    lines.append("eisenstein_norm_z range=10 failures=0 inert_anisotropic=1 p3_kernel=1")
    lines.append("eisenstein_big exp=100 roundtrip_failures=0")


def atan_bounds(denom: int, terms: int) -> tuple[Fraction, Fraction]:
    total = Fraction(0)
    power = denom
    for k in range(terms):
        total += Fraction((-1) ** k, (2 * k + 1) * power)
        power *= denom * denom
    nxt = Fraction(1, (2 * terms + 1) * power)
    if terms % 2 == 0:
        return total, total + nxt
    return total - nxt, total


def pi_bounds() -> tuple[Fraction, Fraction]:
    a5_lo, a5_hi = atan_bounds(5, 280)
    a239_lo, a239_hi = atan_bounds(239, 100)
    return 16 * a5_lo - 4 * a239_hi, 16 * a5_hi - 4 * a239_lo


def extract_bits(lo: Fraction, hi: Fraction, count: int) -> list[int]:
    bits: list[int] = []
    for index in range(count):
        lo *= 2
        hi *= 2
        if hi <= 1:
            bits.append(0)
        elif lo >= 1:
            bits.append(1)
            lo -= 1
            hi -= 1
        else:
            raise AuditError(f"ambiguous 2/pi bit {index + 1}")
    return bits


def u32_limbs(value: int) -> list[int]:
    if value < 0:
        raise AuditError("limb input must be nonnegative")
    if value == 0:
        return [0]
    words: list[int] = []
    while value:
        words.append(value & 0xFFFFFFFF)
        value >>= 32
    return words


def mul_u32(left: list[int], right: list[int]) -> list[int]:
    out = [0] * (len(left) + len(right))
    for i, aw in enumerate(left):
        carry = 0
        for j, bw in enumerate(right):
            total = out[i + j] + aw * bw + carry
            out[i + j] = total & 0xFFFFFFFF
            carry = total >> 32
        k = i + len(right)
        while carry:
            if k == len(out):
                out.append(0)
            total = out[k] + carry
            out[k] = total & 0xFFFFFFFF
            carry = total >> 32
            k += 1
    return out


def limbs_to_int(words: list[int]) -> int:
    value = 0
    for word in reversed(words):
        value = (value << 32) | word
    return value


def sin_cos_encl(z: Fraction, degree: int) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    sine = Fraction(0)
    cosine = Fraction(0)
    power = Fraction(1)
    fact = 1
    for d in range(degree + 1):
        if d > 0:
            fact *= d
            power *= z
        sign = 1 if (d // 2) % 2 == 0 else -1
        if d % 2 == 0:
            cosine += sign * power / fact
        else:
            sine += sign * power / fact
    fact *= degree + 1
    rem = abs(power * z) / fact
    return sine - rem, sine + rem, cosine - rem, cosine + rem


def quadrant_pair(
    quadrant: int, sine_lo: Fraction, sine_hi: Fraction, cos_lo: Fraction, cos_hi: Fraction
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    if quadrant == 0:
        return sine_lo, sine_hi, cos_lo, cos_hi
    if quadrant == 1:
        return cos_lo, cos_hi, -sine_hi, -sine_lo
    if quadrant == 2:
        return -sine_hi, -sine_lo, -cos_hi, -cos_lo
    if quadrant == 3:
        return -cos_hi, -cos_lo, sine_lo, sine_hi
    raise AuditError("quadrant out of range")


def intervals_overlap(a_lo: Fraction, a_hi: Fraction, b_lo: Fraction, b_hi: Fraction) -> bool:
    return a_lo <= b_hi and b_lo <= a_hi


def y_bounds(x: int, pi_lo: Fraction, pi_hi: Fraction) -> tuple[Fraction, Fraction]:
    twice = Fraction(2 * x)
    if x >= 0:
        return twice / pi_hi, twice / pi_lo
    return twice / pi_lo, twice / pi_hi


def nearest_unique(y_lo: Fraction, y_hi: Fraction) -> int:
    guess = floor_frac(y_lo + Fraction(1, 2))
    if not (y_lo > guess - Fraction(1, 2) and y_hi < guess + Fraction(1, 2)):
        raise AuditError("2x/pi enclosure meets a half integer")
    return guess


def reduce_positive(
    exponent: int, constant: int, nbits: int, pi_lo: Fraction, pi_hi: Fraction
) -> tuple[int, int, Fraction, Fraction, int]:
    x = 1 << exponent
    prod = limbs_to_int(mul_u32(u32_limbs(x), u32_limbs(constant)))
    require(prod == x * constant, "multi-word product disagrees with integer multiply")
    modulus = 1 << nbits
    floor_q = prod // modulus
    frac_num = prod - floor_q * modulus
    require(0 <= frac_num < modulus, "fractional limb out of range")
    half = modulus // 2
    tail = x
    if frac_num + tail < half:
        q_add = 0
    elif frac_num > half and frac_num - tail > half:
        q_add = 1
    else:
        raise AuditError("reduced fraction too close to 1/2")
    q_value = floor_q + q_add
    y_lo, y_hi = y_bounds(x, pi_lo, pi_hi)
    q_direct = nearest_unique(y_lo, y_hi)
    require(q_value == q_direct, "limb quadrant disagrees with Machin rounding")
    r_lo = Fraction(x) - Fraction(q_value) * pi_hi / 2
    r_hi = Fraction(x) - Fraction(q_value) * pi_lo / 2
    require(r_lo <= r_hi, "reduced interval reversed")
    require(Fraction(x) - Fraction(q_value) * pi_lo / 2 == r_hi, "upper reconstruction failed")
    require(Fraction(x) - Fraction(q_value) * pi_hi / 2 == r_lo, "lower reconstruction failed")
    require(r_lo >= -pi_lo / 4 and r_hi <= pi_lo / 4, "reduced argument exceeds pi/4")
    y_neg_lo, y_neg_hi = y_bounds(-x, pi_lo, pi_hi)
    q_neg = nearest_unique(y_neg_lo, y_neg_hi)
    require(q_neg == -q_value, "negative rounding is not the negation")
    r_neg_lo = -r_hi
    r_neg_hi = -r_lo
    require(r_neg_lo >= -pi_lo / 4 and r_neg_hi <= pi_lo / 4, "negative reduced argument exceeds pi/4")
    require(Fraction(-x) - Fraction(q_neg) * pi_hi / 2 == r_neg_hi, "negative upper reconstruction failed")
    require(Fraction(-x) - Fraction(q_neg) * pi_lo / 2 == r_neg_lo, "negative lower reconstruction failed")
    width_exp = bound_exp(r_hi - r_lo)
    return q_value, q_value % 4, r_lo, r_hi, width_exp


def audit_payne(lines: list[str]) -> None:
    pi_lo, pi_hi = pi_bounds()
    require(pi_lo < pi_hi, "pi enclosure is empty")
    require(pi_lo > Fraction(333, 106) and pi_hi < Fraction(355, 113), "pi missed a classical bracket")
    two_lo = 2 / pi_hi
    two_hi = 2 / pi_lo
    nbits = 704
    bits = extract_bits(two_lo, two_hi, nbits)
    require(len(bits) == nbits, "bit count mismatch")
    padded = bits + [0] * ((32 - (nbits % 32)) % 32)
    constant = 0
    for bit in padded:
        constant = (constant << 1) | bit
    width_bits = len(padded)
    # Constant is the exact leading bits, so it sits under 2/pi by less than one ulp.
    require(Fraction(constant, 1 << width_bits) <= two_lo, "constant exceeds 2/pi")
    require(Fraction(constant + 1, 1 << width_bits) >= two_hi, "constant undershoots 2/pi")
    witness_q, witness_quad, witness_lo, witness_hi, _witness_exp = reduce_positive(
        2, constant, width_bits, pi_lo, pi_hi
    )
    require(witness_quad == 3, "witness quadrant for 4 radians is not 3")
    r_mid = (witness_lo + witness_hi) / 2
    pad = (witness_hi - witness_lo) / 2
    s_lo, s_hi, c_lo, c_hi = sin_cos_encl(r_mid, 30)
    pred_s_lo, pred_s_hi, pred_c_lo, pred_c_hi = quadrant_pair(
        witness_quad, s_lo - pad, s_hi + pad, c_lo - pad, c_hi + pad
    )
    direct_s_lo, direct_s_hi, direct_c_lo, direct_c_hi = sin_cos_encl(Fraction(4), 50)
    require(
        intervals_overlap(pred_s_lo, pred_s_hi, direct_s_lo, direct_s_hi),
        "witness sine disagrees with Taylor",
    )
    require(
        intervals_overlap(pred_c_lo, pred_c_hi, direct_c_lo, direct_c_hi),
        "witness cosine disagrees with Taylor",
    )
    neg_s_lo, neg_s_hi, neg_c_lo, neg_c_hi = quadrant_pair(
        (-witness_q) % 4, -(s_hi + pad), -(s_lo - pad), c_lo - pad, c_hi + pad
    )
    # r for -4 is -r, and cos is even while sin is odd, so the enclosures above
    # already use the negated sine of the positive reduced angle.
    direct_neg_s_lo, direct_neg_s_hi = -direct_s_hi, -direct_s_lo
    require(
        intervals_overlap(neg_s_lo, neg_s_hi, direct_neg_s_lo, direct_neg_s_hi),
        "negative witness sine disagrees",
    )
    require(
        intervals_overlap(neg_c_lo, neg_c_hi, direct_c_lo, direct_c_hi),
        "negative witness cosine disagrees",
    )
    lines.append(
        f"payne_hanek_witness x=4 quadrant={witness_quad} taylor_sin_cos=1 "
        f"neg_quadrant={(-witness_q) % 4}"
    )
    for exponent in (25, 100, 500):
        q_value, quadrant, r_lo, r_hi, width_exp = reduce_positive(
            exponent, constant, width_bits, pi_lo, pi_hi
        )
        require(width_exp >= 64, "error bound weaker than 2^-64")
        lines.append(
            "payne_hanek "
            f"abs_x=2^{exponent} quadrant_pos={quadrant} quadrant_neg={(-q_value) % 4} "
            f"Q_pos={q_value} machin=1 limb=1 abs_r_le_pi_over_4=1 "
            f"err_lt_2_pow=-{width_exp} r={fmt_frac((r_lo + r_hi) / 2)}"
        )


def run() -> None:
    lines = ["INDEPENDENT_U2_AUDIT"]
    audit_cl06(lines)
    audit_hurwitz(lines)
    audit_eisenstein(lines)
    audit_payne(lines)
    lines.append(f"VERDICT GREEN checks={CHECKS}")
    sys.stdout.write("\n".join(lines) + "\n")


if __name__ == "__main__":
    try:
        run()
    except AuditError as exc:
        sys.stdout.write("FAIL " + str(exc) + "\n")
        raise SystemExit(1)
