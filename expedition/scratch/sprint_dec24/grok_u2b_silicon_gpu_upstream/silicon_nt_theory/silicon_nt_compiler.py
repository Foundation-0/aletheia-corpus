"""Artin--Wedderburn RNS tensor-core compiler.

Exact integer/Fraction verifier and Pareto selector for residue-number
matrix multiplication over algebraic orders. No binary floating point is
used in any comparison, bound, or reported ratio.

Channel cost of one prime is the number of real N^3 INT8 GEMM units after
the Wedderburn splitting. The naive baseline on the same prime is r^2,
the dense bilinear expansion in a Z-basis of rank r.
"""

from fractions import Fraction
import math


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sieve_primes(limit):
    if limit < 2:
        return []
    marks = bytearray(b"\x01") * (limit + 1)
    marks[0] = 0
    marks[1] = 0
    root = int(limit ** 0.5)
    for i in range(2, root + 1):
        if marks[i]:
            start = i * i
            step = i
            marks[start:limit + 1:step] = b"\x00" * (((limit - start) // step) + 1)
    return [i for i in range(2, limit + 1) if marks[i]]


def euler_phi(modulus):
    require(modulus >= 1, "phi modulus")
    value = modulus
    factor = modulus
    prime = 2
    while prime * prime <= factor:
        if factor % prime == 0:
            while factor % prime == 0:
                factor //= prime
            value -= value // prime
        prime += 1 if prime == 2 else 2
    if factor > 1:
        value -= value // factor
    return value


def multiplicative_order(residue, modulus):
    """Order of residue in (Z/modulus Z)*. None if not coprime. modulus 1 -> 1."""
    if modulus == 1:
        return 1
    if math.gcd(residue, modulus) != 1:
        return None
    group = euler_phi(modulus)
    power = 1
    for exponent in range(1, group + 1):
        power = (power * residue) % modulus
        if power == 1:
            return exponent
    raise RuntimeError("multiplicative order did not divide phi")


_C_EXT = {1: 1, 2: 3, 3: 6}


def c_ext(degree):
    """Certified bilinear multiplication count for F_{p^degree}.

    Constant multiplies by elements of the prime field are entrywise O(N^2)
    scalings of a GEMM panel, so they are not counted. The count is the
    number of products of two variable coefficients.

    degree 1: 1
    degree 2: Karatsuba, 3
    degree 3: the 6-product cubic identity
    even degree 2d: 3 times the count at d
    odd degree > 3: schoolbook f^2, or the leading-coefficient split
        c(f-1) + 2(f-1) + 1, whichever is smaller
    """
    require(degree >= 1, "degree")
    cached = _C_EXT.get(degree)
    if cached is not None:
        return cached
    school = degree * degree
    if degree % 2 == 0:
        value = min(school, 3 * c_ext(degree // 2))
    else:
        value = min(school, c_ext(degree - 1) + 2 * (degree - 1) + 1)
    _C_EXT[degree] = value
    return value


def schoolbook_poly(left, right):
    width = len(left)
    out = [0] * (2 * width - 1)
    for i, coeff in enumerate(left):
        for j, other in enumerate(right):
            out[i + j] += coeff * other
    return out


def certified_poly_mul(left, right, counter):
    """Polynomial product whose bilinear-product count follows c_ext."""
    require(len(left) == len(right) and len(left) >= 1, "poly shape")
    width = len(left)
    if width == 1:
        counter[0] += 1
        return [left[0] * right[0]]
    if width == 3:
        return _cubic_six(left, right, counter)
    if width % 2 == 0:
        half = width // 2
        low_l, high_l = left[:half], left[half:]
        low_r, high_r = right[:half], right[half:]
        z0 = certified_poly_mul(low_l, low_r, counter)
        z2 = certified_poly_mul(high_l, high_r, counter)
        sum_l = [low_l[i] + high_l[i] for i in range(half)]
        sum_r = [low_r[i] + high_r[i] for i in range(half)]
        z1 = certified_poly_mul(sum_l, sum_r, counter)
        mid = [z1[i] - z0[i] - z2[i] for i in range(len(z0))]
        out = [0] * (2 * width - 1)
        for i, coeff in enumerate(z0):
            out[i] += coeff
        for i, coeff in enumerate(mid):
            out[i + half] += coeff
        for i, coeff in enumerate(z2):
            out[i + 2 * half] += coeff
        return out
    lead_l = left[-1]
    lead_r = right[-1]
    body = certified_poly_mul(left[:-1], right[:-1], counter)
    shift = width - 1
    out = [0] * (2 * width - 1)
    for i, coeff in enumerate(body):
        out[i] += coeff
    for i, coeff in enumerate(right[:-1]):
        counter[0] += 1
        out[i + shift] += lead_l * coeff
    for i, coeff in enumerate(left[:-1]):
        counter[0] += 1
        out[i + shift] += lead_r * coeff
    counter[0] += 1
    out[2 * shift] += lead_l * lead_r
    return out


def _cubic_six(left, right, counter):
    a0, a1, a2 = left
    b0, b1, b2 = right
    counter[0] += 6
    m0 = a0 * b0
    m1 = a1 * b1
    m2 = a2 * b2
    m3 = (a0 + a1) * (b0 + b1)
    m4 = (a0 + a2) * (b0 + b2)
    m5 = (a1 + a2) * (b1 + b2)
    p0 = m0
    p1 = m3 - m0 - m1
    p2 = m4 + m1 - m0 - m2
    p3 = m5 - m1 - m2
    p4 = m2
    return [p0, p1, p2, p3, p4]


def channel_cost_of_factors(factors):
    total = 0
    for matrix_size, degree in factors:
        total += matrix_size ** 3 * c_ext(degree)
    return total


def gamma_of(rank, factors):
    return Fraction(channel_cost_of_factors(factors), rank * rank)


# --------------------------------------------------------------------------
# Hardware overflow guards. All comparisons are exact integers.
# --------------------------------------------------------------------------

def signed_half(prime):
    return (prime - 1) // 2


def int32_limit(acc_bits):
    require(acc_bits >= 2, "acc_bits")
    return 1 << (acc_bits - 1)


def signed_symmetric_holds(prime, inner_k, acc_bits):
    half = signed_half(prime)
    return inner_k * half * half < int32_limit(acc_bits)


def unsigned_residue_holds(prime, inner_k, acc_bits):
    span = prime - 1
    return inner_k * span * span < int32_limit(acc_bits)


def fp64_integer_holds(prime, inner_k):
    span = prime - 1
    return inner_k * span * span <= (1 << 53)


def max_inner_for_prime(prime, hardware, acc_bits):
    if hardware == "FP64_DGEMM":
        span = prime - 1
        if span == 0:
            return 0
        return (1 << 53) // (span * span)
    if hardware == "INT8_TC_UNSIGNED":
        span = prime - 1
        if span <= 0 or span > 127:
            return 0
        bound = span * span
        return (int32_limit(acc_bits) - 1) // bound
    half = signed_half(prime)
    if half <= 0 or half > 127:
        return 0
    bound = half * half
    return (int32_limit(acc_bits) - 1) // bound


def prime_fits_hardware(prime, inner_k, hardware, acc_bits):
    if prime < 3:
        return False
    if hardware == "FP64_DGEMM":
        return fp64_integer_holds(prime, inner_k)
    if hardware == "INT8_TC_UNSIGNED":
        if prime - 1 > 127:
            return False
        return unsigned_residue_holds(prime, inner_k, acc_bits)
    if hardware in ("INT8_TC", "AMX_INT8"):
        if signed_half(prime) > 127:
            return False
        if prime > 251 and hardware != "FP64_DGEMM":
            return False
        return signed_symmetric_holds(prime, inner_k, acc_bits)
    raise RuntimeError("unknown hardware " + hardware)


def amx_tile_k(prime, acc_bits):
    """Largest multiple of 64 whose centered dot fits in the accumulator."""
    cap = max_inner_for_prime(prime, "AMX_INT8", acc_bits)
    return (cap // 64) * 64


# --------------------------------------------------------------------------
# Buckmaster residue_product.choose_moduli, copied in structure.
# Moduli are pairwise coprime integers <= 256, not necessarily prime.
# need = 2^(bits+9) + 2^(bits-11). Complex channels are 2 per split modulus
# and 3 per inert modulus. The naive complex count is 4 real channels for
# each real modulus required by the same need.
# --------------------------------------------------------------------------

def coprime_descending(candidates, count, avoid=()):
    kept = []
    blocked = list(avoid)
    for number in candidates:
        if len(kept) == count:
            break
        if all(math.gcd(number, other) == 1 for other in blocked) and all(
            math.gcd(number, other) == 1 for other in kept
        ):
            kept.append(number)
    return kept


def has_root_of_minus_one(modulus):
    return any((root * root + 1) % modulus == 0 for root in range(modulus))


def buckmaster_tables():
    real = coprime_descending(range(256, 1, -1), 40)
    split = coprime_descending(
        [n for n in range(255, 2, -2) if has_root_of_minus_one(n)], 22
    )
    inert = coprime_descending(range(256, 1, -1), 18, avoid=split)
    return real, split, inert


def prefix_product(moduli, count):
    product = 1
    for modulus in moduli[:count]:
        product *= modulus
    return product


def buckmaster_need(bits):
    require(bits >= 11, "buckmaster bits")
    return (1 << (bits + 9)) + (1 << (bits - 11))


def buckmaster_gaussian_plan(bits):
    real, split, inert = buckmaster_tables()
    need = buckmaster_need(bits)
    real_count = None
    for count in range(len(real) + 1):
        if prefix_product(real, count) >= need:
            real_count = count
            break
    require(real_count is not None, "real table cannot cover the need")
    admissible = []
    for split_count in range(len(split) + 1):
        for inert_count in range(len(inert) + 1):
            if prefix_product(split, split_count) * prefix_product(inert, inert_count) >= need:
                admissible.append((2 * split_count + 3 * inert_count, split_count, inert_count))
    require(admissible, "gaussian table cannot cover the need")
    channels, split_count, inert_count = min(admissible)
    return {
        "bits": bits,
        "need": need,
        "real_count": real_count,
        "naive4_channels": 4 * real_count,
        "karatsuba3_channels": 3 * real_count,
        "split_count": split_count,
        "inert_count": inert_count,
        "channels": channels,
        "ratio_naive4_over_opt": Fraction(4 * real_count, channels),
        "split_moduli": tuple(split[:split_count]),
        "inert_moduli": tuple(inert[:inert_count]),
        "real_moduli": tuple(real[:real_count]),
        "product": prefix_product(split, split_count) * prefix_product(inert, inert_count),
    }


# --------------------------------------------------------------------------
# Splitting laws.
# --------------------------------------------------------------------------

def cyclotomic_factors(conductor, prime):
    if math.gcd(prime, conductor) != 1:
        return None
    degree = multiplicative_order(prime, conductor)
    rank = euler_phi(conductor)
    if degree is None or degree == 0 or rank % degree != 0:
        return None
    copies = rank // degree
    return tuple((1, degree) for _ in range(copies))


def algebra_rank(name):
    table = {
        "Z[i]": 2,
        "Z[w]": 2,
        "Z[zeta_8]": 4,
        "Z[zeta_12]": 4,
        "H_Hurw(Z)": 4,
        "Cl_{2,0}": 4,
        "Cl_{3,0}": 8,
        "Cl_{2,1}": 8,
        "Cl_{1,3}": 16,
        "Cl_{3,1}": 16,
        "Cl_{0,6}": 64,
        "Cl_{0,8}": 256,
        "O_E8": 8,
    }
    require(name in table, "unknown algebra " + name)
    return table[name]


def splitting_factors(name, prime):
    """Unramified Wedderburn type of O/pO. None if the prime is excluded."""
    if prime == 2:
        return None
    if name == "Z[i]":
        if prime % 4 == 1:
            return ((1, 1), (1, 1))
        if prime % 4 == 3:
            return ((1, 2),)
        return None
    if name == "Z[w]":
        if prime == 3:
            return None
        if prime % 3 == 1:
            return ((1, 1), (1, 1))
        if prime % 3 == 2:
            return ((1, 2),)
        return None
    if name == "Z[zeta_8]":
        return cyclotomic_factors(8, prime)
    if name == "Z[zeta_12]":
        if prime == 3:
            return None
        return cyclotomic_factors(12, prime)
    if name in ("H_Hurw(Z)", "Cl_{2,0}"):
        return ((2, 1),)
    if name == "Cl_{3,0}":
        if prime % 4 == 1:
            return ((2, 1), (2, 1))
        if prime % 4 == 3:
            return ((2, 2),)
        return None
    if name == "Cl_{2,1}":
        return ((2, 1), (2, 1))
    if name in ("Cl_{1,3}", "Cl_{3,1}"):
        return ((4, 1),)
    if name == "Cl_{0,6}":
        return ((8, 1),)
    if name == "Cl_{0,8}":
        return ((16, 1),)
    if name == "O_E8":
        # Split octonions are not a Wedderburn matrix algebra. The 32-monomial
        # Zorn schedule is charged in per_prime_channel_cost.
        return None
    raise RuntimeError("unknown algebra " + name)


def per_prime_channel_cost(name, prime):
    if name == "O_E8":
        if prime < 3:
            return None
        return 32
    factors = splitting_factors(name, prime)
    if factors is None:
        return None
    return channel_cost_of_factors(factors)


# --------------------------------------------------------------------------
# Exact prime-set selector.
# --------------------------------------------------------------------------

def floor_log2(number):
    require(number >= 1, "floor_log2")
    return number.bit_length() - 1


def select_min_cost(items, need, cost_cap=None):
    """Minimum total channel cost of a set of distinct primes with product >= need.

    items is a list of (channel_cost, prime). Returns None when the pool is
    short of the need, or when every cover costs more than cost_cap. Among
    minimum-cost covers the product is maximized. Distinct primes make that
    product determine the set.
    """
    require(need >= 2, "need")
    if not items:
        return None
    usable = []
    for cost, prime in items:
        if cost <= 0:
            raise RuntimeError("channel cost")
        if cost_cap is not None and cost > cost_cap:
            continue
        usable.append((cost, prime))
    if not usable:
        return None
    costs = [cost for cost, _prime in usable]
    if all(cost == costs[0] for cost in costs):
        selected = _select_equal_cost(usable, need)
        if selected is None:
            return None
        if cost_cap is not None and selected["channels"] > cost_cap:
            return None
        return selected
    return _select_dp(usable, need, cost_cap)


def _select_equal_cost(items, need):
    unit = items[0][0]
    primes = sorted((prime for _cost, prime in items), reverse=True)
    product = 1
    chosen = []
    for prime in primes:
        chosen.append(prime)
        product *= prime
        if product >= need:
            ordered = tuple(sorted(chosen))
            return {
                "channels": unit * len(ordered),
                "product": product,
                "primes": ordered,
                "feasible": True,
            }
    return None


def _pool_covers(items, need):
    product = 1
    for _cost, prime in items:
        product *= prime
        if product >= need:
            return True
    return False


def _select_dp(items, need, cost_cap):
    if not _pool_covers(items, need):
        return None
    ordered = sorted(items, key=lambda pair: (pair[0], -pair[1]))
    product = 1
    greedy = 0
    for cost, prime in ordered:
        product *= prime
        greedy += cost
        if product >= need:
            break
    upper = greedy
    if cost_cap is not None and cost_cap < upper:
        upper = cost_cap
    sequence = sorted(items, key=lambda pair: pair[1])
    # product, prime tuple. The tuple is stored with the state so a later
    # improvement of an ancestor cannot desynchronize the set from the product.
    states = {0: (1, ())}
    for cost, prime in sequence:
        if cost > upper:
            continue
        updates = []
        for spent, (prod, chosen) in states.items():
            spent_new = spent + cost
            if spent_new > upper:
                continue
            updates.append((spent_new, prod * prime, chosen + (prime,)))
        for spent_new, prod_new, chosen_new in updates:
            ordered_new = tuple(sorted(chosen_new))
            old = states.get(spent_new)
            if old is None or prod_new > old[0]:
                states[spent_new] = (prod_new, ordered_new)
    best_cost = None
    best_prod = None
    best_primes = None
    for spent, (prod, chosen) in states.items():
        if prod < need:
            continue
        if best_cost is None or spent < best_cost or (spent == best_cost and prod > best_prod):
            best_cost = spent
            best_prod = prod
            best_primes = chosen
    if best_cost is None:
        return None
    return {
        "channels": best_cost,
        "product": best_prod,
        "primes": best_primes,
        "feasible": True,
    }


def pool_product(items):
    product = 1
    for _cost, prime in items:
        product *= prime
    return product


def admissible_items(name, primes, inner_k, hardware, acc_bits):
    items = []
    for prime in primes:
        if not prime_fits_hardware(prime, inner_k, hardware, acc_bits):
            continue
        cost = per_prime_channel_cost(name, prime)
        if cost is None:
            continue
        items.append((cost, prime))
    return items


def smallest_power_covering(base, need):
    """Smallest d >= 1 with base^d >= need, and the power itself."""
    require(base >= 2, "digit base")
    if base >= need:
        return 1, base
    lower = max(1, floor_log2(need) // (floor_log2(base) + 1))
    digits = lower
    while pow(base, digits) < need:
        digits += 1
        if digits > 4096:
            raise RuntimeError("digit depth ran away")
    return digits, pow(base, digits)


def select_multi_digit(items, need):
    """Minimum d * cost(S) over nonempty S with (product S)^d >= need."""
    if not items:
        return None
    costs = [cost for cost, _prime in items]
    if all(cost == costs[0] for cost in costs):
        return _multi_equal_cost(items, need)
    full_need_proxy = pool_product(items)
    full_cost = sum(cost for cost, _prime in items)
    sequence = sorted(items, key=lambda pair: pair[1])
    states = {0: (1, ())}
    for cost, prime in sequence:
        updates = []
        for spent, (prod, chosen) in states.items():
            updates.append((spent + cost, prod * prime, chosen + (prime,)))
        for spent_new, prod_new, chosen_new in updates:
            if spent_new > full_cost:
                continue
            ordered_new = tuple(sorted(chosen_new))
            old = states.get(spent_new)
            if old is None or prod_new > old[0]:
                states[spent_new] = (prod_new, ordered_new)
    best = None
    for spent, (prod, chosen) in states.items():
        if spent == 0 or prod < 2:
            continue
        digits, _magnitude = smallest_power_covering(prod, need)
        total = digits * spent
        candidate = (total, -prod, digits, spent, chosen)
        if best is None or candidate < best:
            best = candidate
    if best is None:
        return None
    total, neg_prod, digits, spent, chosen = best
    return {
        "channels": total,
        "digits": digits,
        "per_digit_channels": spent,
        "product": -neg_prod,
        "primes": chosen,
        "feasible": True,
        "pool_product": full_need_proxy,
    }


def _multi_equal_cost(items, need):
    unit = items[0][0]
    primes = sorted((prime for _cost, prime in items), reverse=True)
    prefix = [1]
    for prime in primes:
        prefix.append(prefix[-1] * prime)
    best = None
    for count in range(1, len(primes) + 1):
        base = prefix[count]
        digits, _magnitude = smallest_power_covering(base, need)
        total = digits * count * unit
        chosen = tuple(sorted(primes[:count]))
        candidate = (total, -base, digits, count, chosen)
        if best is None or candidate < best:
            best = candidate
    total, neg_base, digits, count, chosen = best
    return {
        "channels": total,
        "digits": digits,
        "per_digit_channels": count * unit,
        "product": -neg_base,
        "primes": chosen,
        "feasible": True,
        "pool_product": prefix[-1],
    }


def pareto_staircase(items):
    """Nondominated (channels, floor_log2(product)) from the minimum-cost covers.

    A point is kept when it is the cheapest way to reach at least that many
    certified bits, and the bit count is strictly larger than the previous point.
    """
    if not items:
        return []
    costs = [cost for cost, _prime in items]
    points = []
    if all(cost == costs[0] for cost in costs):
        unit = costs[0]
        primes = sorted((prime for _cost, prime in items), reverse=True)
        product = 1
        for index, prime in enumerate(primes, start=1):
            product *= prime
            points.append((unit * index, floor_log2(product), product))
        return points
    full_cost = sum(costs)
    states = {0: 1}
    for cost, prime in sorted(items, key=lambda pair: pair[1]):
        updates = []
        for spent, prod in states.items():
            updates.append((spent + cost, prod * prime))
        for spent_new, prod_new in updates:
            if spent_new > full_cost:
                continue
            old = states.get(spent_new)
            if old is None or prod_new > old:
                states[spent_new] = prod_new
    best_bits = -1
    for spent in sorted(states):
        if spent == 0:
            continue
        bits = floor_log2(states[spent])
        if bits > best_bits:
            points.append((spent, bits, states[spent]))
            best_bits = bits
    return points


def strict_need(target_bits):
    require(target_bits >= 1, "target_bits")
    return 1 << target_bits


def plan_for(name, target_bits, inner_k, hardware, acc_bits, primes, mode="strict"):
    if mode == "strict":
        need = strict_need(target_bits)
    elif mode == "buckmaster":
        need = buckmaster_need(target_bits)
    else:
        raise RuntimeError("unknown mode")
    items = admissible_items(name, primes, inner_k, hardware, acc_bits)
    pool = pool_product(items) if items else 1
    single = select_min_cost(items, need) if items else None
    rank = algebra_rank(name)
    if single is None:
        multi = select_multi_digit(items, need) if items else None
        return {
            "algebra": name,
            "rank": rank,
            "target_bits": target_bits,
            "mode": mode,
            "hardware": hardware,
            "inner_k": inner_k,
            "single": None,
            "multi": multi,
            "pool_floor_log2": floor_log2(pool) if pool > 1 else 0,
            "pool_product": pool,
        }
    prime_count = len(single["primes"])
    naive = rank * rank * prime_count
    single = dict(single)
    single["naive_channels"] = naive
    single["speedup"] = Fraction(naive, single["channels"])
    single["floor_log2"] = floor_log2(single["product"])
    return {
        "algebra": name,
        "rank": rank,
        "target_bits": target_bits,
        "mode": mode,
        "hardware": hardware,
        "inner_k": inner_k,
        "single": single,
        "multi": None,
        "pool_floor_log2": floor_log2(pool),
        "pool_product": pool,
    }


# --------------------------------------------------------------------------
# m-star for cyclotomic conductors.
# --------------------------------------------------------------------------

def cyclotomic_items(conductor, primes, inner_k, hardware, acc_bits, total_split_only):
    items = []
    rank = euler_phi(conductor)
    for prime in primes:
        if not prime_fits_hardware(prime, inner_k, hardware, acc_bits):
            continue
        if conductor > 1 and math.gcd(prime, conductor) != 1:
            continue
        factors = cyclotomic_factors(conductor, prime)
        if factors is None:
            continue
        if total_split_only:
            if any(degree != 1 for _size, degree in factors):
                continue
        items.append((channel_cost_of_factors(factors), prime))
    return rank, items


def _lower_channel_bound(items, need):
    """k * (minimum per-prime cost), k the fewest primes whose product can cover need."""
    minimum = min(cost for cost, _prime in items)
    product = 1
    count = 0
    for prime in sorted((prime for _cost, prime in items), reverse=True):
        product *= prime
        count += 1
        if product >= need:
            return count * minimum
    return None


def _cover_from_classes(classes, rank, need, speed_floor):
    """Max-speed cover when each class is (unit_cost, primes_descending).

    Every prime of unit cost c contributes 1 to the count and c to the
    channel cost, so the realized speedup is rank^2 / (average cost).
    If a feasible set uses a prime of cost c and omits a prime of cost
    strictly below c, adjoining the omitted prime strictly raises the
    ratio: the average was already strictly above the omitted cost.
    An optimal set is therefore downward closed in cost. Only the most
    expensive class it touches can be partial, and because that class is
    strictly more expensive than the average of the classes below it, the
    shortest prefix of its largest primes is the unique maximum-ratio
    choice. Among equal ratios the shortest prefix also has the least
    channel cost. The largest primes maximize the product at that unique
    (ratio, cost) pair.
    """
    base_prod = 1
    base_count = 0
    base_cost = 0
    base_primes = ()
    for cost, primes in classes:
        if base_count > 0 and base_prod >= need:
            break
        prefix = 1
        k_found = None
        for k, prime in enumerate(primes, start=1):
            prefix *= prime
            if base_prod * prefix >= need:
                k_found = k
                break
        if k_found is None:
            for prime in primes:
                base_prod *= prime
            base_count += len(primes)
            base_cost += len(primes) * cost
            base_primes = base_primes + primes
            continue
        count = base_count + k_found
        spent = base_cost + k_found * cost
        chosen = tuple(sorted(base_primes + primes[:k_found]))
        prod = base_prod
        for prime in primes[:k_found]:
            prod *= prime
        return _finish_cover(rank, count, spent, prod, chosen, speed_floor)
    if base_count > 0 and base_prod >= need:
        chosen = tuple(sorted(base_primes))
        return _finish_cover(rank, base_count, base_cost, base_prod, chosen, speed_floor)
    return None


def _finish_cover(rank, count, spent, prod, chosen, speed_floor):
    require(count == len(chosen) and spent > 0, "cover shape")
    check = 1
    for prime in chosen:
        check *= prime
    require(check == prod and prod >= 1, "cover product")
    speed = Fraction(rank * rank * count, spent)
    if speed_floor is not None and speed < speed_floor:
        return None
    return {
        "channels": spent,
        "product": prod,
        "primes": chosen,
        "count": count,
        "feasible": True,
    }


def _max_speedup_cover(items, rank, need, speed_floor):
    """Feasible prime set maximizing rank^2 * count / channel_cost.

    speed_floor, when set, discards only plans whose speed is strictly
    smaller. An equal speed is returned so the caller can apply the
    channel-count and conductor tie breaks.

    A partial residue degree costs strictly more than phi(m) per prime, so a
    cheaper class is not automatically filled before a dearer one: skipping a
    small prime can raise the ratio. The state is (channel cost, prime count).
    Subsets that share that pair keep the larger product. The prime set is a
    bit mask, so the reconstruction is exact.
    """
    if not items or not _pool_covers(items, need):
        return None
    indexed = list(items)
    states = {(0, 0): (1, 0)}
    for index, (cost, prime) in enumerate(indexed):
        bit = 1 << index
        updates = []
        for (spent, count), (prod, mask) in states.items():
            updates.append((spent + cost, count + 1, prod * prime, mask | bit))
        for spent, count, prod, mask in updates:
            key = (spent, count)
            old = states.get(key)
            if old is None or prod > old[0]:
                states[key] = (prod, mask)
    best_key = None
    best_spent = None
    best_count = None
    best_prod = None
    best_mask = None
    for (spent, count), (prod, mask) in states.items():
        if count == 0 or spent <= 0 or prod < need:
            continue
        speed = Fraction(rank * rank * count, spent)
        if speed_floor is not None and speed < speed_floor:
            continue
        record = (speed, -spent, prod)
        if best_key is None or record > best_key:
            best_key = record
            best_spent = spent
            best_count = count
            best_prod = prod
            best_mask = mask
    if best_key is None:
        return None
    chosen = []
    for index, (_cost, prime) in enumerate(indexed):
        if best_mask & (1 << index):
            chosen.append(prime)
    return _finish_cover(rank, best_count, best_spent, best_prod, tuple(sorted(chosen)), speed_floor)


def _better_speedup(record, best):
    """Maximize realized speedup, then minimize channels, then minimize m."""
    if best is None:
        return True
    if record["speedup"] != best["speedup"]:
        return record["speedup"] > best["speedup"]
    if record["channels"] != best["channels"]:
        return record["channels"] < best["channels"]
    return record["m"] < best["m"]


def m_star(target_bits, inner_k, hardware, acc_bits, primes, total_split_only, conductors):
    """Conductor maximizing realized speedup of a feasible single-CRT plan.

    Realized speedup is (phi(m)^2 * prime_count) / channel_cost, the ratio of
    the dense bilinear baseline to the Wedderburn channel count on the chosen
    primes. Totally split primes each cost phi(m), so their speedup is exactly
    phi(m). A partial prime costs (phi/f) * c_ext(f) >= phi(m), so it cannot
    raise the speedup above phi(m).
    """
    need = strict_need(target_bits)
    best = None
    for conductor in conductors:
        rank, items = cyclotomic_items(
            conductor, primes, inner_k, hardware, acc_bits, total_split_only
        )
        if rank < 1 or not items:
            continue
        # Speedup is at most phi(m). A conductor cannot beat the incumbent ceiling.
        if best is not None and Fraction(rank, 1) < best["speedup"]:
            # Every plan satisfies speedup <= phi(m), so this conductor cannot win.
            continue
        if total_split_only:
            selected = select_min_cost(items, need)
            prime_count = None if selected is None else len(selected["primes"])
            channel_cost = None if selected is None else selected["channels"]
            product = None if selected is None else selected["product"]
            prime_tuple = None if selected is None else selected["primes"]
        else:
            found = _max_speedup_cover(items, rank, need, None if best is None else best["speedup"])
            if found is None:
                selected = None
                prime_count = None
                channel_cost = None
                product = None
                prime_tuple = None
            else:
                selected = found
                prime_count = found["count"]
                channel_cost = found["channels"]
                product = found["product"]
                prime_tuple = found["primes"]
        if selected is None:
            continue
        prime_count = len(selected["primes"])
        naive = rank * rank * prime_count
        record = {
            "m": conductor,
            "phi": rank,
            "channels": selected["channels"],
            "naive": naive,
            "speedup": Fraction(naive, selected["channels"]),
            "primes": selected["primes"],
            "product": selected["product"],
            "floor_log2": floor_log2(selected["product"]),
        }
        if _better_speedup(record, best):
            best = record
    return best


# --------------------------------------------------------------------------
# Explicit isomorphisms used by the self-test.
# --------------------------------------------------------------------------

def mul_gaussian(left, right):
    a, b = left
    c, d = right
    return (a * c - b * d, a * d + b * c)


def mul_eisenstein(left, right):
    a, b = left
    c, d = right
    # w^2 = -1 - w
    return (a * c - b * d, a * d + b * c - b * d)


def mul_quaternion(left, right):
    w, x, y, z = left
    ww, xx, yy, zz = right
    return (
        w * ww - x * xx - y * yy - z * zz,
        w * xx + x * ww + y * zz - z * yy,
        w * yy - x * zz + y * ww + z * xx,
        w * zz + x * yy - y * xx + z * ww,
    )


def find_sqrt_minus_one(prime):
    for root in range(prime):
        if (root * root + 1) % prime == 0:
            return root
    return None


def find_sum_of_squares_minus_one(prime):
    for real in range(prime):
        target = (-1 - real * real) % prime
        for imag in range(prime):
            if (imag * imag) % prime == target:
                return real, imag
    return None


def find_cube_root(prime):
    for root in range(prime):
        if (root * root + root + 1) % prime == 0 and (2 * root + 1) % prime != 0:
            return root
    return None


def gaussian_forward(element, root, prime):
    real, imag = element
    return ((real + imag * root) % prime, (real - imag * root) % prime)


def gaussian_backward(image, root, prime):
    left, right = image
    inv2 = (prime + 1) // 2
    inv_root = pow(root, -1, prime)
    real = (left + right) * inv2 % prime
    imag = (left - right) * inv2 * inv_root % prime
    return (real, imag)


def eisenstein_forward(element, root, prime):
    real, imag = element
    other = (-1 - root) % prime
    return ((real + imag * root) % prime, (real + imag * other) % prime)


def eisenstein_backward(image, root, prime):
    left, right = image
    inv = pow((2 * root + 1) % prime, -1, prime)
    imag = (left - right) * inv % prime
    real = (left - imag * root) % prime
    return (real, imag)


def quaternion_forward(element, coeff_a, coeff_b, prime):
    scalar, ii, jj, kk = element
    return (
        (
            (scalar + coeff_a * ii + coeff_b * kk) % prime,
            (coeff_b * ii - jj - coeff_a * kk) % prime,
        ),
        (
            (coeff_b * ii + jj - coeff_a * kk) % prime,
            (scalar - coeff_a * ii - coeff_b * kk) % prime,
        ),
    )


def mat2_mul(left, right, prime):
    return (
        (
            (left[0][0] * right[0][0] + left[0][1] * right[1][0]) % prime,
            (left[0][0] * right[0][1] + left[0][1] * right[1][1]) % prime,
        ),
        (
            (left[1][0] * right[0][0] + left[1][1] * right[1][0]) % prime,
            (left[1][0] * right[0][1] + left[1][1] * right[1][1]) % prime,
        ),
    )


def quaternion_backward(image, coeff_a, coeff_b, prime):
    (top_l, top_r), (bot_l, bot_r) = image
    inv2 = (prime + 1) // 2
    scalar = (top_l + bot_r) * inv2 % prime
    jj = (bot_l - top_r) * inv2 % prime
    mixed = (top_r + bot_l) * inv2 % prime
    diff = (top_l - bot_r) * inv2 % prime
    ii = (-coeff_a * diff - coeff_b * mixed) % prime
    kk = (-coeff_b * diff + coeff_a * mixed) % prime
    return (scalar, ii, jj, kk)


def cl20_forward(element, prime):
    scalar, e1, e2, e12 = element
    return (
        ((scalar + e2) % prime, (e1 - e12) % prime),
        ((e1 + e12) % prime, (scalar - e2) % prime),
    )


def cl20_backward(image, prime):
    (top_l, top_r), (bot_l, bot_r) = image
    inv2 = (prime + 1) // 2
    scalar = (top_l + bot_r) * inv2 % prime
    e2 = (top_l - bot_r) * inv2 % prime
    e1 = (top_r + bot_l) * inv2 % prime
    e12 = (bot_l - top_r) * inv2 % prime
    return (scalar, e1, e2, e12)


def cl30_mul_masks(left_mask, right_mask):
    sign = 1
    mask = left_mask
    for bit in range(3):
        if ((right_mask >> bit) & 1) == 0:
            continue
        higher = mask >> (bit + 1)
        if bin(higher).count("1") % 2:
            sign = -sign
        if (mask >> bit) & 1:
            mask ^= 1 << bit
        else:
            mask |= 1 << bit
    return sign, mask


def cl30_mul(left, right, prime):
    out = [0] * 8
    for i, coeff in enumerate(left):
        if coeff % prime == 0:
            continue
        for j, other in enumerate(right):
            if other % prime == 0:
                continue
            sign, mask = cl30_mul_masks(i, j)
            out[mask] = (out[mask] + sign * coeff * other) % prime
    return tuple(out)


def mat_rank_mod(rows, prime):
    matrix = [list(row) for row in rows]
    size_r = len(matrix)
    size_c = len(matrix[0]) if size_r else 0
    rank = 0
    for col in range(size_c):
        pivot = None
        for row in range(rank, size_r):
            if matrix[row][col] % prime:
                pivot = row
                break
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        inv = pow(matrix[rank][col], -1, prime)
        for col2 in range(col, size_c):
            matrix[rank][col2] = matrix[rank][col2] * inv % prime
        for row in range(size_r):
            if row == rank or matrix[row][col] % prime == 0:
                continue
            factor = matrix[row][col]
            for col2 in range(col, size_c):
                matrix[row][col2] = (matrix[row][col2] - factor * matrix[rank][col2]) % prime
        rank += 1
    return rank


def hurwitz_double_mul(left, right):
    """Product of two doubled Hurwitz coordinates. Result is doubled again."""
    raw = mul_quaternion(left, right)
    require(all(coord % 2 == 0 for coord in raw), "hurwitz product not integral after /2")
    halved = tuple(coord // 2 for coord in raw)
    parity = halved[0] % 2
    require(all(coord % 2 == parity for coord in halved), "hurwitz parity")
    return halved


# --------------------------------------------------------------------------
# Clifford generator matrices for Cl(0,6) and Cl(0,8).
# --------------------------------------------------------------------------

def _eye(size):
    return [[1 if i == j else 0 for j in range(size)] for i in range(size)]


def _scale(matrix, scalar):
    return [[scalar * entry for entry in row] for row in matrix]


def _matmul(left, right):
    size = len(left)
    return [
        [sum(left[i][k] * right[k][j] for k in range(size)) for j in range(size)]
        for i in range(size)
    ]


def _block_diag(left, right):
    n_left = len(left)
    n_right = len(right)
    top = [left[i] + [0] * n_right for i in range(n_left)]
    bot = [[0] * n_left + right[i] for i in range(n_right)]
    return top + bot


def _block_off(top_l, top_r, bot_l, bot_r):
    n_row = len(top_l)
    return [top_l[i] + top_r[i] for i in range(n_row)] + [bot_l[i] + bot_r[i] for i in range(n_row)]


def _kron(left, right):
    n_left = len(left)
    n_right = len(right)
    size = n_left * n_right
    out = [[0] * size for _ in range(size)]
    for i in range(n_left):
        for j in range(n_left):
            coeff = left[i][j]
            if coeff == 0:
                continue
            for k in range(n_right):
                for ell in range(n_right):
                    if right[k][ell]:
                        out[i * n_right + k][j * n_right + ell] = coeff * right[k][ell]
    return out


def quaternion_left_right_matrices():
    left_i = [[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]]
    left_j = [[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]]
    left_k = [[0, 0, 0, -1], [0, 0, -1, 0], [0, 1, 0, 0], [1, 0, 0, 0]]
    right_i = [[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]]
    right_j = [[0, 0, -1, 0], [0, 0, 0, -1], [1, 0, 0, 0], [0, 1, 0, 0]]
    right_k = [[0, 0, 0, -1], [0, 0, 1, 0], [0, -1, 0, 0], [1, 0, 0, 0]]
    return (left_i, left_j, left_k), (right_i, right_j, right_k)


def cl06_generators():
    """Six integer 8x8 generators of Cl_{0,6} with squares -I and anticommutation.

    Left and right quaternion multiplications commute with each other. Doubling
    the left action by diag(L, -L) and placing the right action off-diagonal
    produces six negative Clifford generators.
    """
    lefts, rights = quaternion_left_right_matrices()
    zero = [[0] * 4 for _ in range(4)]
    generators = []
    for matrix in lefts:
        generators.append(_block_diag(matrix, _scale(matrix, -1)))
    for matrix in rights:
        generators.append(_block_off(zero, matrix, matrix, zero))
    return generators


def cl08_generators():
    """Eight integer 16x16 generators of Cl_{0,8}.

    The first seven come from Kronecker products of the Cl_{0,6} generators
    with a real complex structure. The eighth is the block matrix
    diag-block form [[0, I, 0, 0], [-I, 0, 0, 0], [0, 0, 0, -I], [0, 0, I, 0]]
    on 4x4 blocks, which was solved from the anticommutant and checked here.
    """
    sigma_z = [[1, 0], [0, -1]]
    sigma_y = [[0, -1], [1, 0]]
    generators = [_kron(sigma_z, matrix) for matrix in cl06_generators()]
    generators.append(_kron(sigma_y, _eye(8)))
    identity4 = _eye(4)
    minus4 = _scale(identity4, -1)
    zero4 = [[0] * 4 for _ in range(4)]
    top = _block_off(zero4, identity4, minus4, zero4)
    bot = _block_off(zero4, minus4, identity4, zero4)
    # [[top, 0], [0, bot]] but bot is [[0, -I], [I, 0]]
    generators.append(_block_diag(top, bot))
    return generators


def _monomial_products(generators):
    size = len(generators[0])
    count = 1 << len(generators)
    products = []
    for mask in range(count):
        matrix = _eye(size)
        for bit, generator in enumerate(generators):
            if (mask >> bit) & 1:
                matrix = _matmul(matrix, generator)
        products.append(matrix)
    return products


def monomial_determinant(generators):
    products = _monomial_products(generators)
    size = len(generators[0])
    columns = size * size
    matrix = [[0] * len(products) for _ in range(columns)]
    for col, prod in enumerate(products):
        for row in range(columns):
            matrix[row][col] = prod[row // size][row % size]
    return _det_fraction(matrix)


def _det_fraction(matrix):
    size = len(matrix)
    work = [[Fraction(entry) for entry in row] for row in matrix]
    determinant = Fraction(1)
    for col in range(size):
        pivot = None
        for row in range(col, size):
            if work[row][col] != 0:
                pivot = row
                break
        if pivot is None:
            return Fraction(0)
        if pivot != col:
            work[col], work[pivot] = work[pivot], work[col]
            determinant = -determinant
        pivot_value = work[col][col]
        determinant *= pivot_value
        for row in range(col + 1, size):
            if work[row][col] == 0:
                continue
            factor = work[row][col] / pivot_value
            for col2 in range(col, size):
                work[row][col2] -= factor * work[col][col2]
    return determinant


def monomial_rank_mod(generators, prime):
    products = _monomial_products(generators)
    size = len(generators[0])
    columns = size * size
    matrix = [[0] * len(products) for _ in range(columns)]
    for col, prod in enumerate(products):
        flat = 0
        for i in range(size):
            for j in range(size):
                matrix[flat][col] = prod[i][j] % prime
                flat += 1
    return mat_rank_mod(matrix, prime)


def check_clifford_relations(generators):
    size = len(generators[0])
    minus = _scale(_eye(size), -1)
    zero = _scale(_eye(size), 0)
    for generator in generators:
        require(_matmul(generator, generator) == minus, "generator square")
    for i, left in enumerate(generators):
        for right in generators[i + 1:]:
            total = _matmul(left, right)
            other = _matmul(right, left)
            summed = [
                [total[r][c] + other[r][c] for c in range(size)]
                for r in range(size)
            ]
            require(summed == zero, "generators do not anticommute")


def schur_numerator_bound(block_size, entry_bound):
    """Leibniz bound on |det(A) D - C adj(A) B| for scalar integer blocks.

    |det of an m x m matrix with entries <= H| <= m! H^m, so each entry of
    the cleared Schur numerator is at most (block_size + 1)! H^{block_size + 1}.
    """
    require(block_size >= 1 and entry_bound >= 0, "schur bound")
    factorial = 1
    for value in range(2, block_size + 2):
        factorial *= value
    return factorial * (entry_bound ** (block_size + 1))


def layer_coordinate_bound(rank, inner_k, entry_bound):
    """Safe coordinate bound for one algebra GEMM with +/-1 structure constants."""
    return inner_k * rank * rank * entry_bound * entry_bound


# --------------------------------------------------------------------------
# Composite pools, range law, conservation, witness-free frames, Zorn.
# --------------------------------------------------------------------------

def centi_decimal(centi):
    require(centi >= 0, "centi")
    return str(centi // 100) + "." + format(centi % 100, "02d")


def log2_centi(moduli):
    """Half-up rounding of 100 * log2(product), computed with integers."""
    product = 1
    for modulus in moduli:
        require(modulus >= 2, "log modulus")
        product *= modulus
    scaled = pow(product, 100)
    low = scaled.bit_length() - 1
    if scaled * scaled >= (1 << (2 * low + 1)):
        return low + 1
    return low


def ratio_centi(numerator, denominator):
    """Half-up rounding of 100 * numerator / denominator."""
    require(denominator > 0 and numerator >= 0, "ratio centi")
    quotient, remainder = divmod(100 * numerator, denominator)
    if 2 * remainder >= denominator:
        return quotient + 1
    return quotient


def has_square(modulus, target):
    want = target % modulus
    return any((root * root - want) % modulus == 0 for root in range(modulus))


def redundant_need(bits):
    return buckmaster_need(bits)


def minimize_split_inert(split, inert, need):
    best = None
    split_prefix = [1]
    for modulus in split:
        split_prefix.append(split_prefix[-1] * modulus)
    inert_prefix = [1]
    for modulus in inert:
        inert_prefix.append(inert_prefix[-1] * modulus)
    for split_count, split_product in enumerate(split_prefix):
        for inert_count, inert_product in enumerate(inert_prefix):
            if split_product * inert_product >= need:
                channels = 2 * split_count + 3 * inert_count
                candidate = (channels, split_count, inert_count)
                if best is None or candidate < best:
                    best = candidate
    return best


def minimal_block_count(moduli, need):
    product = 1
    for count, modulus in enumerate(moduli, start=1):
        product *= modulus
        if product >= need:
            return count
    return None


def gaussian_split_candidates():
    return [number for number in range(255, 2, -2) if has_root_of_minus_one(number)]


def eisenstein_split_candidates():
    found = []
    for number in range(255, 2, -2):
        if math.gcd(number, 3) != 1:
            continue
        if has_square(number, -3):
            found.append(number)
    return found


def production_pools():
    real, split, inert = buckmaster_tables()
    eisenstein = coprime_descending(eisenstein_split_candidates(), 23)
    eisenstein_inert = coprime_descending(range(256, 1, -1), 18, avoid=eisenstein)
    odd = coprime_descending(range(255, 1, -2), 40)
    return {
        "real": real,
        "gaussian_split": split,
        "gaussian_inert": inert,
        "eisenstein_split": eisenstein,
        "eisenstein_inert": eisenstein_inert,
        "odd": odd,
    }


def kmax_accumulator(block, entry_bound, acc_bits=32):
    """Largest algebraic K with block * K * entry_bound^2 <= 2^{acc_bits-1} - 1."""
    require(block >= 1 and entry_bound >= 1, "kmax")
    return (int32_limit(acc_bits) - 1) // (block * entry_bound * entry_bound)


def tile_count(algebraic_k, block, entry_bound=125, acc_bits=32):
    cap = kmax_accumulator(block, entry_bound, acc_bits)
    require(cap >= 1, "tile cap")
    return (algebraic_k + cap - 1) // cap


# Inner-dimension multiplier of one Wedderburn block. Field extension degree
# changes the number of blocks, not this multiplier.
_BLOCK = {
    "Z[i]": 1,
    "Z[w]": 1,
    "Z[zeta_8]": 1,
    "Z[zeta_12]": 1,
    "H_Hurw(Z)": 2,
    "Cl_{2,0}": 2,
    "Cl_{3,0}": 2,
    "Cl_{2,1}": 2,
    "Cl_{1,3}": 4,
    "Cl_{3,1}": 4,
    "Cl_{0,6}": 8,
    "Cl_{0,8}": 16,
    "O_E8": 4,
}


def _lagrange_pair(modulus):
    squares = {}
    for root in range(modulus):
        squares.setdefault((root * root) % modulus, root)
    for real in range(modulus):
        need = (-1 - real * real) % modulus
        if need in squares:
            return real, squares[need]
    return None


def _kron(left, right):
    n_left = len(left)
    n_right = len(right)
    size = n_left * n_right
    out = [[0] * size for _ in range(size)]
    for i in range(n_left):
        for j in range(n_left):
            coeff = left[i][j]
            if coeff == 0:
                continue
            for k in range(n_right):
                for ell in range(n_right):
                    if right[k][ell]:
                        out[i * n_right + k][j * n_right + ell] = coeff * right[k][ell]
    return out


def _cl13_generators(real, imag, prime):
    iab = [[real % prime, imag % prime], [imag % prime, (-real) % prime]]
    ex = [[0, 1], [1, 0]]
    jay = [[0, prime - 1], [1, 0]]
    zee = [[1, 0], [0, prime - 1]]
    eye = [[1, 0], [0, 1]]
    return (
        _kron(ex, eye),
        _kron(jay, eye),
        _kron(zee, jay),
        _kron(zee, iab),
    )


def _mat_mul_mod(left, right, prime):
    size = len(left)
    out = [[0] * size for _ in range(size)]
    for i in range(size):
        for k in range(size):
            scale = left[i][k] % prime
            if scale == 0:
                continue
            for j in range(size):
                out[i][j] = (out[i][j] + scale * right[k][j]) % prime
    return out


def _off_diag(upper, lower):
    size = len(upper)
    out = [[0] * (2 * size) for _ in range(2 * size)]
    for row in range(size):
        for col in range(size):
            out[row][size + col] = upper[row][col]
            out[size + row][col] = lower[row][col]
    return out


def _cl31_generators():
    ex = [[0, 1], [1, 0]]
    zee = [[1, 0], [0, -1]]
    eye = _eye(2)
    negative = _scale(eye, -1)
    return (
        _block_diag(ex, _scale(ex, -1)),
        _block_diag(zee, _scale(zee, -1)),
        _off_diag(eye, eye),
        _off_diag(negative, eye),
    )


_CL21_COLUMNS = (
    (1, 0, 0, 1, 1, 0, 0, 1),
    (0, 1, 1, 0, 0, 1, 1, 0),
    (1, 0, 0, -1, 1, 0, 0, -1),
    (0, -1, 1, 0, 0, 1, -1, 0),
    (0, -1, 1, 0, 0, -1, 1, 0),
    (1, 0, 0, -1, -1, 0, 0, 1),
    (0, -1, -1, 0, 0, 1, 1, 0),
    (-1, 0, 0, -1, 1, 0, 0, 1),
)


def _invert_fraction(matrix):
    size = len(matrix)
    work = [
        [Fraction(entry) for entry in row] + [Fraction(1 if row_index == col else 0) for col in range(size)]
        for row_index, row in enumerate(matrix)
    ]
    for col in range(size):
        pivot = None
        for row in range(col, size):
            if work[row][col] != 0:
                pivot = row
                break
        require(pivot is not None, "singular frame")
        work[col], work[pivot] = work[pivot], work[col]
        pivot_value = work[col][col]
        work[col] = [entry / pivot_value for entry in work[col]]
        for row in range(size):
            if row == col or work[row][col] == 0:
                continue
            factor = work[row][col]
            work[row] = [work[row][index] - factor * work[col][index] for index in range(2 * size)]
    return [row[size:] for row in work]


def _cl21_products():
    change = [[Fraction(_CL21_COLUMNS[col][row]) for col in range(8)] for row in range(8)]
    inverse = _invert_fraction(change)

    def image(vector):
        return [sum(change[row][col] * vector[col] for col in range(8)) for row in range(8)]

    def preimage(vector):
        return [sum(inverse[row][col] * vector[col] for col in range(8)) for row in range(8)]

    def block_mul(left, right):
        out = [Fraction(0)] * 8
        for block in range(2):
            base = 4 * block
            a = left[base:base + 4]
            b = right[base:base + 4]
            out[base] = a[0] * b[0] + a[1] * b[2]
            out[base + 1] = a[0] * b[1] + a[1] * b[3]
            out[base + 2] = a[2] * b[0] + a[3] * b[2]
            out[base + 3] = a[2] * b[1] + a[3] * b[3]
        return out

    products = []
    for left in range(8):
        row = []
        left_vec = [Fraction(1 if index == left else 0) for index in range(8)]
        for right in range(8):
            right_vec = [Fraction(1 if index == right else 0) for index in range(8)]
            row.append(preimage(block_mul(image(left_vec), image(right_vec))))
        products.append(row)
    return products


def _cross3(left, right):
    return (
        left[1] * right[2] - left[2] * right[1],
        left[2] * right[0] - left[0] * right[2],
        left[0] * right[1] - left[1] * right[0],
    )


def _dot3(left, right):
    return left[0] * right[0] + left[1] * right[1] + left[2] * right[2]


def zorn_mul(left, right):
    aa, ua, va, ba = left[0], left[1:4], left[4:7], left[7]
    cc, wb, zb, db = right[0], right[1:4], right[4:7], right[7]
    vx = _cross3(va, zb)
    ux = _cross3(ua, wb)
    out_a = aa * cc + _dot3(ua, zb)
    out_b = ba * db + _dot3(va, wb)
    out_u = tuple(aa * wb[i] + db * ua[i] - vx[i] for i in range(3))
    out_v = tuple(cc * va[i] + ba * zb[i] + ux[i] for i in range(3))
    return (out_a, out_u[0], out_u[1], out_u[2], out_v[0], out_v[1], out_v[2], out_b)


def zorn_norm(elem):
    return elem[0] * elem[7] - _dot3(elem[1:4], elem[4:7])


# 32 bilinear monomials, four per output coordinate.
_ZORN_TERMS = (
    (0, 1, 0, 0), (0, 1, 1, 4), (0, 1, 2, 5), (0, 1, 3, 6),
    (7, 1, 7, 7), (7, 1, 4, 1), (7, 1, 5, 2), (7, 1, 6, 3),
    (1, 1, 0, 1), (1, 1, 1, 7), (1, -1, 5, 6), (1, 1, 6, 5),
    (2, 1, 0, 2), (2, 1, 2, 7), (2, -1, 6, 4), (2, 1, 4, 6),
    (3, 1, 0, 3), (3, 1, 3, 7), (3, -1, 4, 5), (3, 1, 5, 4),
    (4, 1, 4, 0), (4, 1, 7, 4), (4, 1, 2, 3), (4, -1, 3, 2),
    (5, 1, 5, 0), (5, 1, 7, 5), (5, 1, 3, 1), (5, -1, 1, 3),
    (6, 1, 6, 0), (6, 1, 7, 6), (6, 1, 1, 2), (6, -1, 2, 1),
)


def zorn_mul_terms(left, right):
    out = [0] * 8
    for dest, sign, i, j in _ZORN_TERMS:
        out[dest] += sign * left[i] * right[j]
    return tuple(out)


def zorn_wrap(elem, modulus):
    mask = modulus - 1
    require(modulus > 0 and modulus & mask == 0, "power of two")
    return tuple(coord & mask for coord in elem)


def eisenstein_karatsuba(left, right):
    ar, ai = left
    br, bi = right
    p0 = ar * br
    p1 = ai * bi
    p2 = (ar + ai) * (br + bi)
    return (p0 - p1, p2 - p0 - 2 * p1)


def ozaki_chunks(value, chunk_bits=8):
    """Signed base-2^chunk_bits digits in [-2^{b-1}, 2^{b-1})."""
    require(chunk_bits >= 2, "chunk")
    base = 1 << chunk_bits
    half = 1 << (chunk_bits - 1)
    if value == 0:
        return (0,)
    digits = []
    rest = value
    while rest != 0:
        digit = rest % base
        if digit >= half:
            digit -= base
        digits.append(digit)
        rest = (rest - digit) // base
    return tuple(digits)


def _small_split_packings():
    """Every packing of the only six split primes that admit a partner <= 255."""
    primes = (5, 13, 17, 29, 37, 41)
    found = set()
    span = 7 ** 6
    for code in range(span):
        bins = [[] for _ in range(6)]
        cursor = code
        for prime in primes:
            slot = cursor % 7
            cursor //= 7
            if slot < 6:
                bins[slot].append(prime)
        moduli = []
        legal = True
        for group in bins:
            if not group:
                continue
            value = 1
            for prime in group:
                value *= prime
            if value > 255:
                legal = False
                break
            grew = True
            while grew:
                grew = False
                for prime in group:
                    if value * prime <= 255:
                        value *= prime
                        grew = True
                        break
            moduli.append(value)
        if legal:
            found.add(tuple(sorted(moduli, reverse=True)))
    return found


def _score_split_family(split_moduli, widths):
    ordered = tuple(sorted(split_moduli, reverse=True))
    inert = coprime_descending(range(256, 1, -1), 40, avoid=ordered)
    scored = {}
    for bits in widths:
        scored[bits] = minimize_split_inert(ordered, inert, redundant_need(bits))
    return scored


def verify_composite_and_range(odd_primes):
    pools = production_pools()
    real = pools["real"]
    split = pools["gaussian_split"]
    inert = pools["gaussian_inert"]
    eisenstein = pools["eisenstein_split"]
    eisenstein_inert = pools["eisenstein_inert"]
    odd = pools["odd"]
    require(len(real) == 40 and real[0] == 256, "real pool")
    require(len(split) == 22 and split[0] == 241, "gaussian split pool")
    require(len(inert) == 18 and inert[0] == 256, "gaussian inert pool")
    uncapped = coprime_descending(gaussian_split_candidates(), 80)
    require(uncapped == list(split), "gaussian split pool is already maximal")
    require(len(eisenstein) == 23 and eisenstein[0] == 247, "eisenstein split pool")
    require(len(odd) == 40 and odd[0] == 255, "odd composite pool")
    gaussian_lock = {
        90: (28, 11, 2),
        128: (39, 18, 1),
        180: (58, 20, 6),
        188: (61, 20, 7),
        204: (68, 19, 10),
        220: (74, 19, 12),
    }
    eisenstein_lock = {
        90: (27, 12, 1),
        128: (38, 19, 0),
        180: (57, 21, 5),
        204: (66, 21, 8),
    }
    odd_lock = {90: 13, 128: 18, 180: 25, 204: 29}
    for bits, expected in gaussian_lock.items():
        got = minimize_split_inert(split, inert, redundant_need(bits))
        require(got == expected, "gaussian production " + str(bits))
    for bits, expected in eisenstein_lock.items():
        got = minimize_split_inert(eisenstein, eisenstein_inert, redundant_need(bits))
        require(got == expected, "eisenstein production " + str(bits))
    for bits, expected in odd_lock.items():
        require(minimal_block_count(odd, redundant_need(bits)) == expected, "odd blocks " + str(bits))
    centi_real = log2_centi(real)
    centi_split = log2_centi(split)
    centi_inert = log2_centi(inert)
    centi_eisenstein = log2_centi(eisenstein)
    centi_odd = log2_centi(odd)
    centi_primes = log2_centi(odd_primes)
    zeta8 = [prime for prime in odd_primes if prime % 8 == 1]
    centi_zeta8 = log2_centi(zeta8)
    require(centi_real == 29186, "real centi")
    require(centi_split == 15208, "split centi")
    require(centi_inert == 13674, "inert centi")
    require(centi_eisenstein == 16088, "eisenstein centi")
    require(centi_eisenstein - centi_split == 880, "eisenstein gain")
    require(centi_odd == 28993, "odd centi")
    require(centi_primes == 33388, "prime centi")
    require(len(zeta8) == 10 and centi_zeta8 == 6600, "zeta8 centi")
    range_ratio = ratio_centi(centi_primes, centi_zeta8)
    require(range_ratio == 506, "range ratio")
    # Repack search. Primes >= 53 that are 1 mod 4 have no split partner <= 255.
    large = [prime for prime in odd_primes if prime % 4 == 1 and prime >= 53]
    require(len(large) == 18, "unpacked split primes")
    widths = (90, 128, 180, 188, 204, 220)
    baseline = _score_split_family(split, widths)
    beats = 0
    packings = _small_split_packings()
    require(len(packings) >= 2, "packings")
    for packing in packings:
        scored = _score_split_family(list(packing) + large, widths)
        for bits in widths:
            if scored[bits] is not None and baseline[bits] is not None and scored[bits][0] < baseline[bits][0]:
                beats += 1
    require(beats == 0, "a small-prime repack beat the greedy table")
    return {
        "centi_real": centi_real,
        "centi_split": centi_split,
        "centi_inert": centi_inert,
        "centi_eisenstein": centi_eisenstein,
        "centi_odd": centi_odd,
        "centi_primes": centi_primes,
        "centi_zeta8": centi_zeta8,
        "zeta8_primes": len(zeta8),
        "range_ratio": range_ratio,
        "packings": len(packings),
        "repack_beats": beats,
        "gaussian_lock": gaussian_lock,
        "eisenstein_lock": eisenstein_lock,
        "odd_lock": odd_lock,
    }


def verify_conservation():
    signed_bound = 125
    unsigned_bound = 250
    k1_signed = kmax_accumulator(1, signed_bound)
    k1_unsigned = kmax_accumulator(1, unsigned_bound)
    require(k1_signed == 137438 and k1_unsigned == 34359, "scalar Kmax")
    require(kmax_accumulator(2, signed_bound) == 68719, "block2")
    require(kmax_accumulator(4, signed_bound) == 34359, "block4")
    require(kmax_accumulator(8, signed_bound) == 17179, "block8")
    require(kmax_accumulator(16, signed_bound) == 8589, "block16")
    require(kmax_accumulator(8, unsigned_bound) == 4294, "unsigned block8")
    require(kmax_accumulator(16, unsigned_bound) == 2147, "unsigned block16")
    # The square of the entry-bound ratio is exactly 4. Flooring adds 2.
    require(Fraction(unsigned_bound, signed_bound) ** 2 == 4, "bound square")
    require(Fraction(k1_signed, k1_unsigned) == Fraction(137438, 34359), "floored headroom")
    require(k1_signed == 4 * k1_unsigned + 2, "headroom gap")
    # Law III: Cl(2,1) has g=2 blocks of size 2, speedup 4, and the product is g.
    block = _BLOCK["Cl_{2,1}"]
    speed = Fraction(algebra_rank("Cl_{2,1}") ** 2, per_prime_channel_cost("Cl_{2,1}", 5))
    require(speed == 4, "cl21 speed")
    require(speed * Fraction(kmax_accumulator(block, signed_bound), k1_signed) == 2, "law III")
    # Law II on a single matrix factor: speed * K(block) / K(1) is 1 before the floor gap.
    for name, block_size, speedup in (
        ("H_Hurw(Z)", 2, 2),
        ("Cl_{1,3}", 4, 4),
        ("Cl_{3,1}", 4, 4),
        ("Cl_{0,6}", 8, 8),
        ("Cl_{0,8}", 16, 16),
    ):
        got = Fraction(algebra_rank(name) ** 2, per_prime_channel_cost(name, 5))
        require(got == speedup, name + " speed")
        ratio = got * Fraction(kmax_accumulator(block_size, signed_bound), k1_signed)
        # Exact identity of the unfloored formula is 1. The floor drops a few units.
        require(ratio <= 1 and 1 - ratio < Fraction(1, 1000), name + " law II")
    # N=1024 sits inside the signed Cl(0,6) wall. K=2^17 does not.
    require(tile_count(1024, 8) == 1, "cl06 N=1024 one tile")
    require(tile_count(1 << 17, 8) > 1, "cl06 K=2^17 tiles")
    require(8 * 1024 * 120 * 120 < (1 << 31), "bench accumulator")
    require(((241 - 1) // 2) == 120, "half of 241")
    return {
        "k1_signed": k1_signed,
        "k1_unsigned": k1_unsigned,
    }


def verify_witness_free_frames(odd_primes):
    generators = _cl31_generators()
    # Signature (+,+,+,-): three generators square to +I and one squares to -I.
    require(_matmul(generators[0], generators[0]) == _eye(4), "cl31 g0")
    require(_matmul(generators[1], generators[1]) == _eye(4), "cl31 g1")
    require(_matmul(generators[2], generators[2]) == _eye(4), "cl31 positive square")
    require(_matmul(generators[3], generators[3]) == _scale(_eye(4), -1), "cl31 g3")
    for left_index, left in enumerate(generators):
        for right in generators[left_index + 1:]:
            total = _matmul(left, right)
            other = _matmul(right, left)
            require(
                all(total[r][c] + other[r][c] == 0 for r in range(4) for c in range(4)),
                "cl31 anticommutator",
            )
    products = _monomial_products(generators)
    change = []
    for prod in products:
        change.append([prod[row // 4][row % 4] for row in range(16)])
    # change is a list of columns stored as rows of the transpose. Rebuild.
    matrix = [[change[col][row] for col in range(16)] for row in range(16)]
    determinant = _det_fraction(matrix)
    require(determinant == 2 ** 16, "cl31 det")
    products21 = _cl21_products()
    integer_products = 0
    for row in products21:
        for prod in row:
            require(all(entry.denominator == 1 for entry in prod), "cl21 nonintegral")
            integer_products += 1
    require(integer_products == 64, "cl21 table")
    # Generators 1, 2, 3: squares +1, +1, -1, and they anticommute.
    squares = []
    for index in (1, 2, 3):
        prod = products21[index][index]
        squares.append(int(prod[0]))
        require(all(prod[coord] == (prod[0] if coord == 0 else 0) for coord in range(8)), "cl21 square shape")
    require(squares == [1, 1, -1], "cl21 signature")
    for left in (1, 2, 3):
        for right in (1, 2, 3):
            if left >= right:
                continue
            total = [products21[left][right][c] + products21[right][left][c] for c in range(8)]
            require(all(entry == 0 for entry in total), "cl21 anticommutator")
    cl21_matrix = [[_CL21_COLUMNS[col][row] for col in range(8)] for row in range(8)]
    require(_det_fraction(cl21_matrix) == -256, "cl21 det")
    witness_moduli = 0
    composites = 0
    for modulus in range(3, 256, 2):
        require(_lagrange_pair(modulus) is not None, "lagrange " + str(modulus))
        witness_moduli += 1
        if not all(modulus % divisor for divisor in range(3, int(modulus ** 0.5) + 1, 2)):
            composites += 1
    require(witness_moduli == 127 and composites == 74, "odd byte census")
    cl13_ranks = 0
    for prime in odd_primes:
        pair = _lagrange_pair(prime)
        require(pair is not None, "prime lagrange")
        generators13 = _cl13_generators(pair[0], pair[1], prime)
        eye4 = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
        minus = [[(prime - 1) if i == j else 0 for j in range(4)] for i in range(4)]
        squares13 = (
            _mat_mul_mod(generators13[0], generators13[0], prime),
            _mat_mul_mod(generators13[1], generators13[1], prime),
            _mat_mul_mod(generators13[2], generators13[2], prime),
            _mat_mul_mod(generators13[3], generators13[3], prime),
        )
        require(squares13[0] == eye4, "cl13 g0")
        require(squares13[1] == minus and squares13[2] == minus and squares13[3] == minus, "cl13 negative")
        blades = []
        for mask in range(16):
            matrix = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
            for bit in range(4):
                if (mask >> bit) & 1:
                    matrix = _mat_mul_mod(matrix, generators13[bit], prime)
            blades.append(matrix)
        rows = [[0] * 16 for _ in range(16)]
        for col, blade in enumerate(blades):
            flat = 0
            for i in range(4):
                for j in range(4):
                    rows[flat][col] = blade[i][j]
                    flat += 1
        require(mat_rank_mod(rows, prime) == 16, "cl13 rank")
        cl13_ranks += 1
    require(cl13_ranks == 53, "cl13 primes")
    return {
        "cl31_det": int(determinant),
        "cl21_det": -256,
        "witness_moduli": witness_moduli,
        "composites": composites,
        "cl13_ranks": cl13_ranks,
    }


def verify_zorn_and_karatsuba():
    require(len(_ZORN_TERMS) == 32, "zorn schedule")
    for i in range(8):
        left = tuple(1 if t == i else 0 for t in range(8))
        for j in range(8):
            right = tuple(1 if t == j else 0 for t in range(8))
            via_formula = zorn_mul(left, right)
            via_terms = zorn_mul_terms(left, right)
            require(via_formula == via_terms, "zorn basis")
            require(zorn_norm(via_formula) == zorn_norm(left) * zorn_norm(right), "zorn norm")
    left_assoc = zorn_mul(zorn_mul((1, 0, 0, 0, 0, 0, 0, 0), (0, 1, 0, 0, 0, 0, 0, 0)), (0, 0, 1, 0, 0, 0, 0, 0))
    right_assoc = zorn_mul((1, 0, 0, 0, 0, 0, 0, 0), zorn_mul((0, 1, 0, 0, 0, 0, 0, 0), (0, 0, 1, 0, 0, 0, 0, 0)))
    require(left_assoc != right_assoc, "zorn should not associate")
    # One trace-one idempotent lifts from mod 2 to mod 256 by e <- 3e^2 - 2e^3.
    seed = None
    for mask in range(256):
        candidate = tuple((mask >> bit) & 1 for bit in range(8))
        if zorn_wrap(zorn_mul(candidate, candidate), 2) == candidate and (candidate[0] + candidate[7]) & 1 == 1:
            seed = candidate
            break
    require(seed is not None, "mod-2 idempotent")
    current = seed
    step = 2
    while step < 256:
        square = zorn_mul(current, current)
        cube = zorn_mul(square, current)
        current = zorn_wrap(tuple(3 * square[t] - 2 * cube[t] for t in range(8)), step * 2)
        step *= 2
        require(zorn_wrap(zorn_mul(current, current), step) == current, "hensel")
    require(step == 256, "reached 256")
    # A 2x2 product mod 256 is the masked 32-monomial schedule. No division.
    samples = (
        ((3, 1, 4, 1, 5, 9, 2, 6), (8, 7, 1, 2, 3, 4, 5, 6)),
        ((255, 0, 1, 128, 64, 32, 16, 8), (9, 8, 7, 6, 5, 4, 3, 2)),
    )
    for left, right in samples:
        wrapped = zorn_wrap(zorn_mul(left, right), 256)
        other = zorn_wrap(zorn_mul_terms(left, right), 256)
        require(wrapped == other, "zorn wrap")
    samples_e = (
        ((1, 0), (0, 1)),
        ((4, -3), (2, 5)),
        ((8, 1), (-2, 7)),
        ((255, 10), (3, 243)),
    )
    karatsuba_hits = 0
    for modulus in (3, 9, 27, 243, 255, 256):
        for left, right in samples_e:
            school = mul_eisenstein(left, right)
            fast = eisenstein_karatsuba(left, right)
            require(
                tuple(coord % modulus for coord in school) == tuple(coord % modulus for coord in fast),
                "karatsuba " + str(modulus),
            )
            karatsuba_hits += 1
    value = (1 << 100) - 3
    digits = ozaki_chunks(value, 8)
    rebuilt = 0
    scale = 1
    for digit in digits:
        require(-128 <= digit < 128, "chunk range")
        rebuilt += digit * scale
        scale <<= 8
    require(rebuilt == value, "ozaki reconstruct")
    # Two length-3 integer dots, sliced, agree with the double sum of chunk dots.
    left_vec = ((1 << 20) + 5, -((1 << 12) + 9), 17)
    right_vec = (3, (1 << 16) - 4, -6)
    exact = left_vec[0] * right_vec[0] + left_vec[1] * right_vec[1] + left_vec[2] * right_vec[2]
    left_chunks = [ozaki_chunks(entry, 8) for entry in left_vec]
    right_chunks = [ozaki_chunks(entry, 8) for entry in right_vec]
    width_l = max(len(chunks) for chunks in left_chunks)
    width_r = max(len(chunks) for chunks in right_chunks)
    sliced = 0
    for i in range(width_l):
        for j in range(width_r):
            dot = 0
            for col in range(3):
                left_digit = left_chunks[col][i] if i < len(left_chunks[col]) else 0
                right_digit = right_chunks[col][j] if j < len(right_chunks[col]) else 0
                dot += left_digit * right_digit
            sliced += dot << (8 * (i + j))
    require(sliced == exact, "ozaki dot")
    return {
        "zorn_terms": 32,
        "hensel_modulus": 256,
        "karatsuba_hits": karatsuba_hits,
        "ozaki_chunks": len(digits),
    }


def verify_gamma_lock():
    """Collapse ratios shared with the tensor-core engine, as exact fractions."""
    expected = (
        ("Z[i]", 5, Fraction(1, 2), 2, 4),
        ("Z[w]", 7, Fraction(1, 2), 2, 4),
        ("Z[zeta_8]", 17, Fraction(1, 4), 4, 16),
        ("H_Hurw(Z)", 11, Fraction(1, 2), 8, 16),
        ("Cl_{2,0}", 11, Fraction(1, 2), 8, 16),
        ("Cl_{3,0}", 5, Fraction(1, 4), 16, 64),
        ("Cl_{2,1}", 11, Fraction(1, 4), 16, 64),
        ("Cl_{1,3}", 11, Fraction(1, 4), 64, 256),
        ("Cl_{3,1}", 11, Fraction(1, 4), 64, 256),
        ("Cl_{0,6}", 11, Fraction(1, 8), 512, 4096),
        ("Cl_{0,8}", 11, Fraction(1, 16), 4096, 65536),
        ("O_E8", 11, Fraction(1, 2), 32, 64),
    )
    for name, prime, gamma, split_cubic, naive_cubic in expected:
        cost = per_prime_channel_cost(name, prime)
        rank = algebra_rank(name)
        require(cost == split_cubic, name + " cubic")
        require(rank * rank == naive_cubic, name + " naive")
        require(Fraction(cost, naive_cubic) == gamma, name + " gamma lock")
        require(Fraction(naive_cubic, cost) == Fraction(1, gamma), name + " speed lock")


def format_frontier(range_info, conservation, frames, zorn_info):
    lines = []
    lines.append(
        "range_law odd_primes_le_251="
        + str(range_info["centi_primes"])
        + " ("
        + centi_decimal(range_info["centi_primes"])
        + "b) zeta8_f1="
        + str(range_info["zeta8_primes"])
        + " primes "
        + str(range_info["centi_zeta8"])
        + " ("
        + centi_decimal(range_info["centi_zeta8"])
        + "b) ratio_centi="
        + str(range_info["range_ratio"])
        + " decimal="
        + centi_decimal(range_info["range_ratio"])
    )
    lines.append(
        "composite_capacity real="
        + str(range_info["centi_real"])
        + " gaussian_split="
        + str(range_info["centi_split"])
        + " gaussian_inert="
        + str(range_info["centi_inert"])
        + " eisenstein_split="
        + str(range_info["centi_eisenstein"])
        + " gain_centi="
        + str(range_info["centi_eisenstein"] - range_info["centi_split"])
        + " odd40="
        + str(range_info["centi_odd"])
    )
    lines.append(
        "gaussian_production 90/128/180/204="
        + "/".join(str(range_info["gaussian_lock"][bits][0]) for bits in (90, 128, 180, 204))
        + " split_inert_180="
        + str(range_info["gaussian_lock"][180][1])
        + "+"
        + str(range_info["gaussian_lock"][180][2])
        + " repack_packings="
        + str(range_info["packings"])
        + " repack_beats=0"
    )
    lines.append(
        "eisenstein_production 90/128/180/204="
        + "/".join(str(range_info["eisenstein_lock"][bits][0]) for bits in (90, 128, 180, 204))
        + " split_inert_180="
        + str(range_info["eisenstein_lock"][180][1])
        + "+"
        + str(range_info["eisenstein_lock"][180][2])
        + " karatsuba_3_divides_m hits="
        + str(zorn_info["karatsuba_hits"])
    )
    lines.append(
        "odd_composite_blocks 90/128/180/204="
        + "/".join(str(range_info["odd_lock"][bits]) for bits in (90, 128, 180, 204))
        + " density=40/40"
    )
    lines.append(
        "conservation Kmax_s8 block1/2/4/8/16="
        + "/".join(str(kmax_accumulator(block, 125)) for block in (1, 2, 4, 8, 16))
        + " Kmax_u8="
        + "/".join(str(kmax_accumulator(block, 250)) for block in (1, 2, 4, 8, 16))
        + " headroom="
        + str(Fraction(conservation["k1_signed"], conservation["k1_unsigned"]))
        + " bound_square=4"
    )
    k1 = conservation["k1_signed"]
    for name, speed in (
        ("Z[i]", 2),
        ("Z[zeta_8]", 4),
        ("H_Hurw(Z)", 2),
        ("Cl_{2,1}", 4),
        ("Cl_{1,3}", 4),
        ("Cl_{3,1}", 4),
        ("Cl_{0,6}", 8),
        ("Cl_{0,8}", 16),
        ("O_E8", 2),
    ):
        block = _BLOCK[name]
        ratio = Fraction(speed * kmax_accumulator(block, 125), k1)
        lines.append(
            "conservation "
            + name
            + " S="
            + str(speed)
            + " block="
            + str(block)
            + " tiles_K1024="
            + str(tile_count(1024, block))
            + " tiles_K2^17="
            + str(tile_count(1 << 17, block))
            + " S*Kmax/K1="
            + str(ratio)
        )
    lines.append(
        "frames cl31_det=2^16 cl21_det=-2^8 cl21_integral_products=64 "
        "lagrange_odd_bytes="
        + str(frames["witness_moduli"])
        + "/127 composites="
        + str(frames["composites"])
        + " cl13_rank16_primes="
        + str(frames["cl13_ranks"])
    )
    lines.append(
        "zorn terms=32 naive=64 gamma=1/2 hensel_mod="
        + str(zorn_info["hensel_modulus"])
        + " nonassociative=1 ozaki_chunks="
        + str(zorn_info["ozaki_chunks"])
        + " acc_8192_x_120^2="
        + str(8192 * 120 * 120)
        + " below_2^31=1"
    )
    return lines


def fraction_trunc(value, digits):
    scaled = (value.numerator * (10 ** digits)) // value.denominator
    whole = scaled // (10 ** digits)
    frac = scaled % (10 ** digits)
    return str(whole) + "." + format(frac, "0" + str(digits) + "d")


# --------------------------------------------------------------------------
# Self-test.
# --------------------------------------------------------------------------

_SAMPLES_2 = ((0, 0), (1, 0), (0, 1), (3, 5), (8, 2), (4, -3))
_SAMPLES_4 = (
    (1, 0, 0, 0),
    (0, 1, 0, 0),
    (0, 0, 1, 0),
    (0, 0, 0, 1),
    (3, -5, 7, -11),
    (2, 5, 7, 9),
    (-4, 6, 1, -2),
)


def _mod_tuple(element, prime):
    return tuple(coord % prime for coord in element)


def verify_extension_arithmetic():
    require(c_ext(1) == 1, "c1")
    require(c_ext(2) == 3, "c2")
    require(c_ext(3) == 6, "c3")
    require(c_ext(4) == 9, "c4")
    require(c_ext(5) == 18, "c5")
    require(c_ext(6) == 18, "c6")
    require(c_ext(8) == 27, "c8")
    for width in (1, 2, 3, 4, 5, 6):
        left = [((i * 3 + 1) % 17) - 8 for i in range(width)]
        right = [((i * 5 + 4) % 19) - 9 for i in range(width)]
        counter = [0]
        got = certified_poly_mul(left, right, counter)
        require(got == schoolbook_poly(left, right), "poly mul " + str(width))
        require(counter[0] == c_ext(width), "poly count " + str(width))


def verify_buckmaster_180():
    plan = buckmaster_gaussian_plan(180)
    require(plan["real_count"] == 25, "real count")
    require(plan["naive4_channels"] == 100, "naive4")
    require(plan["karatsuba3_channels"] == 75, "karatsuba3")
    require(plan["split_count"] == 20, "split count")
    require(plan["inert_count"] == 6, "inert count")
    require(plan["channels"] == 58, "channels")
    require(plan["ratio_naive4_over_opt"] == Fraction(50, 29), "ratio")
    require(plan["product"] >= plan["need"], "product covers need")
    # 100/58 truncates to 1.72 at two decimals.
    require(fraction_trunc(plan["ratio_naive4_over_opt"], 2) == "1.72", "decimal")
    return plan


def verify_split_maps(odd_primes):
    gaussian_checks = 0
    eisenstein_checks = 0
    quaternion_checks = 0
    cl20_checks = 0
    for prime in odd_primes:
        if prime % 4 == 1:
            root = find_sqrt_minus_one(prime)
            require(root is not None, "sqrt -1")
            for left in _SAMPLES_2:
                for right in _SAMPLES_2:
                    product = _mod_tuple(mul_gaussian(left, right), prime)
                    image = gaussian_forward(product, root, prime)
                    factors = gaussian_forward(_mod_tuple(left, prime), root, prime)
                    other = gaussian_forward(_mod_tuple(right, prime), root, prime)
                    mul_image = ((factors[0] * other[0]) % prime, (factors[1] * other[1]) % prime)
                    require(image == mul_image, "gaussian mul")
                    gaussian_checks += 1
                require(
                    gaussian_backward(gaussian_forward(_mod_tuple(left, prime), root, prime), root, prime)
                    == _mod_tuple(left, prime),
                    "gaussian roundtrip",
                )
        if prime % 3 == 1:
            root = find_cube_root(prime)
            require(root is not None, "cube root")
            for left in _SAMPLES_2:
                for right in _SAMPLES_2:
                    product = _mod_tuple(mul_eisenstein(left, right), prime)
                    image = eisenstein_forward(product, root, prime)
                    factors = eisenstein_forward(_mod_tuple(left, prime), root, prime)
                    other = eisenstein_forward(_mod_tuple(right, prime), root, prime)
                    mul_image = ((factors[0] * other[0]) % prime, (factors[1] * other[1]) % prime)
                    require(image == mul_image, "eisenstein mul")
                    eisenstein_checks += 1
                require(
                    eisenstein_backward(
                        eisenstein_forward(_mod_tuple(left, prime), root, prime), root, prime
                    )
                    == _mod_tuple(left, prime),
                    "eisenstein roundtrip",
                )
        witness = find_sum_of_squares_minus_one(prime)
        require(witness is not None, "a^2+b^2=-1")
        coeff_a, coeff_b = witness
        for left in _SAMPLES_4:
            for right in _SAMPLES_4[:4]:
                product = _mod_tuple(mul_quaternion(left, right), prime)
                image = quaternion_forward(product, coeff_a, coeff_b, prime)
                other = mat2_mul(
                    quaternion_forward(_mod_tuple(left, prime), coeff_a, coeff_b, prime),
                    quaternion_forward(_mod_tuple(right, prime), coeff_a, coeff_b, prime),
                    prime,
                )
                require(image == other, "quaternion mul")
                quaternion_checks += 1
            require(
                quaternion_backward(
                    quaternion_forward(_mod_tuple(left, prime), coeff_a, coeff_b, prime),
                    coeff_a,
                    coeff_b,
                    prime,
                )
                == _mod_tuple(left, prime),
                "quaternion roundtrip",
            )
        for left in _SAMPLES_4:
            for right in _SAMPLES_4[:4]:
                # Componentwise product in the split-quaternion basis.
                def cl20_mul(u, v):
                    # (w,x,y,z) * (W,X,Y,Z) with e1^2=e2^2=1, e1 e2 = -e2 e1 = e12, e12^2=-1
                    w, x, y, z = u
                    ww, xx, yy, zz = v
                    return (
                        w * ww + x * xx + y * yy - z * zz,
                        w * xx + x * ww - y * zz + z * yy,
                        w * yy + x * zz + y * ww - z * xx,
                        w * zz + x * yy - y * xx + z * ww,
                    )
                product = _mod_tuple(cl20_mul(left, right), prime)
                image = cl20_forward(product, prime)
                other = mat2_mul(
                    cl20_forward(_mod_tuple(left, prime), prime),
                    cl20_forward(_mod_tuple(right, prime), prime),
                    prime,
                )
                require(image == other, "cl20 mul")
                cl20_checks += 1
            require(
                cl20_backward(cl20_forward(_mod_tuple(left, prime), prime), prime)
                == _mod_tuple(left, prime),
                "cl20 roundtrip",
            )
    require(gaussian_checks > 0 and eisenstein_checks > 0, "split coverage")
    return gaussian_checks, eisenstein_checks, quaternion_checks, cl20_checks


def verify_hurwitz_samples():
    units = ((1, 1, 1, 1), (1, -1, -1, -1), (1, 1, -1, 1), (-1, 1, 1, -1))
    integers = ((2, 0, 0, 0), (0, 2, 0, 0), (4, -2, 6, 0), (3, 1, 1, 1))
    checked = 0
    for left in units + integers:
        for right in units + integers:
            hurwitz_double_mul(left, right)
            checked += 1
    # Odd primes see Hurwitz inside the Lipschitz span.
    for prime in (3, 5, 17, 251):
        inv2 = pow(2, -1, prime)
        image = tuple((inv2 * coord) % prime for coord in (1, 1, 1, 1))
        doubled = tuple((2 * coord) % prime for coord in image)
        require(doubled == (1, 1, 1, 1), "hurwitz mod odd")
    return checked


def verify_cl30(odd_primes):
    # omega = e1 e2 e3 squares to -1 and is central.
    omega = 7
    sign, mask = cl30_mul_masks(omega, omega)
    require(sign == -1 and mask == 0, "omega^2")
    for basis in range(8):
        sign_l, mask_l = cl30_mul_masks(omega, basis)
        sign_r, mask_r = cl30_mul_masks(basis, omega)
        require(sign_l == sign_r and mask_l == mask_r, "omega central")
    split_checks = 0
    inert_checks = 0
    for prime in odd_primes:
        if prime % 4 == 1:
            root = find_sqrt_minus_one(prime)
            inv2 = pow(2, -1, prime)
            # e = (1 + root * omega) * inv2, an 8-vector.
            idem = [0] * 8
            idem[0] = inv2 % prime
            idem[7] = (root * inv2) % prime
            require(cl30_mul(idem, idem, prime) == tuple(idem), "idempotent")
            # Left image of e has dimension 4.
            rows = []
            for basis in range(8):
                rows.append(cl30_mul(idem, [1 if i == basis else 0 for i in range(8)], prime))
            require(mat_rank_mod(rows, prime) == 4, "corner rank")
            split_checks += 1
        elif prime % 4 == 3:
            # x^2+1 irreducible, so the center does not split over F_p.
            require(find_sqrt_minus_one(prime) is None, "inert sqrt")
            inert_checks += 1
    require(split_checks > 0 and inert_checks > 0, "cl30 coverage")
    return split_checks, inert_checks


def verify_gamma_ceilings():
    expectations = (
        ("Z[i]", 5, Fraction(1, 2)),
        ("Z[i]", 7, Fraction(3, 4)),
        ("Z[w]", 7, Fraction(1, 2)),
        ("Z[w]", 5, Fraction(3, 4)),
        ("Z[zeta_8]", 17, Fraction(1, 4)),
        ("Z[zeta_8]", 7, Fraction(3, 8)),
        ("Z[zeta_12]", 13, Fraction(1, 4)),
        ("Z[zeta_12]", 5, Fraction(3, 8)),
        ("H_Hurw(Z)", 11, Fraction(1, 2)),
        ("Cl_{2,0}", 11, Fraction(1, 2)),
        ("Cl_{3,0}", 5, Fraction(1, 4)),
        ("Cl_{3,0}", 7, Fraction(3, 8)),
        ("Cl_{2,1}", 11, Fraction(1, 4)),
        ("Cl_{1,3}", 11, Fraction(1, 4)),
        ("Cl_{3,1}", 11, Fraction(1, 4)),
        ("Cl_{0,6}", 11, Fraction(1, 8)),
        ("Cl_{0,8}", 11, Fraction(1, 16)),
        ("O_E8", 11, Fraction(1, 2)),
    )
    for name, prime, expected in expectations:
        if name == "O_E8":
            require(Fraction(per_prime_channel_cost(name, prime), algebra_rank(name) ** 2) == expected, "O_E8 gamma")
            continue
        factors = splitting_factors(name, prime)
        require(gamma_of(algebra_rank(name), factors) == expected, name + " gamma")


def verify_clifford_models():
    generators6 = cl06_generators()
    check_clifford_relations(generators6)
    determinant = monomial_determinant(generators6)
    require(determinant == 2 ** 96 or determinant == -(2 ** 96), "cl06 det")
    odd = abs(determinant.numerator)
    twos = 0
    while odd % 2 == 0:
        odd //= 2
        twos += 1
    require(odd == 1 and twos == 96, "cl06 odd part")
    generators8 = cl08_generators()
    check_clifford_relations(generators8)
    rank3 = monomial_rank_mod(generators8, 3)
    require(rank3 == 256, "cl08 rank mod 3")
    return twos, rank3


def verify_pool_locks(odd_primes):
    require(len(odd_primes) == 53, "53 odd primes")
    require(odd_primes[0] == 3 and odd_primes[-1] == 251, "prime ends")
    product = 1
    for prime in odd_primes:
        product *= prime
    require(floor_log2(product) == 333, "primorial bits")
    require(product >= (1 << 333) and product < (1 << 334), "primorial window")
    k_max = max_inner_for_prime(251, "INT8_TC", 32)
    require(k_max == 137438, "K max")
    require(signed_symmetric_holds(251, 1 << 17, 32), "K=2^17 signed")
    require(not unsigned_residue_holds(251, 1 << 17, 32), "K=2^17 unsigned 251")
    require(prime_fits_hardware(251, 1 << 17, "INT8_TC", 32), "251 fits signed")
    require(not prime_fits_hardware(251, 1 << 17, "INT8_TC_UNSIGNED", 32), "251 unsigned no")
    return product


def _exhaustive_speed_cover(items, rank, need):
    """Independent subset scan. Feasible only for tiny item lists."""
    require(len(items) <= 16, "exhaustive width")
    best = None
    width = len(items)
    for mask in range(1, 1 << width):
        prod = 1
        spent = 0
        count = 0
        chosen = []
        for index in range(width):
            if (mask >> index) & 1:
                cost, prime = items[index]
                prod *= prime
                spent += cost
                count += 1
                chosen.append(prime)
        if prod < need or spent <= 0:
            continue
        speed = Fraction(rank * rank * count, spent)
        # Max speed, then min channels, then max product.
        record = (speed, -spent, prod, tuple(sorted(chosen)))
        if best is None or record > best:
            best = record
    return best


def verify_speedup_selector():
    """The class-prefix cover matches an exhaustive subset scan."""
    pool = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
    catalog = []
    catalog.append((4, 250, [(2, 5), (2, 7), (2, 11), (5, 251)]))
    catalog.append((4, 400, [(2, 5), (2, 7), (2, 11), (5, 251)]))
    catalog.append((4, 100, [(2, 3), (2, 5), (3, 251)]))
    catalog.append((6, 1000, [(4, 11), (4, 13), (6, 17), (6, 19), (9, 101)]))
    seed = 7
    for width in range(1, 13):
        items = []
        for index in range(width):
            seed = (seed * 1103515245 + 12345) % (1 << 31)
            cost = 2 + (seed % 5)
            items.append((cost, pool[index]))
        seed = (seed * 1103515245 + 12345) % (1 << 31)
        need = 2 + (seed % 50000)
        catalog.append((8, need, items))
    for rank, need, items in catalog:
        found = _max_speedup_cover(items, rank, need, None)
        oracle = _exhaustive_speed_cover(items, rank, need)
        if oracle is None:
            require(found is None, "cover empty")
            continue
        require(found is not None, "cover missed")
        speed, neg_spent, prod, chosen = oracle
        require(found["primes"] == chosen, "cover primes")
        require(found["channels"] == -neg_spent, "cover channels")
        require(found["product"] == prod, "cover prod")
        require(found["count"] == len(chosen), "cover count")
        require(
            Fraction(rank * rank * found["count"], found["channels"]) == speed,
            "cover speed",
        )
        again = _max_speedup_cover(items, rank, need, speed)
        require(again is not None and again["primes"] == chosen, "equal floor kept")
        above = Fraction(speed.numerator * 1000 + 1, speed.denominator * 1000)
        require(_max_speedup_cover(items, rank, need, above) is None, "strict floor")
    # Conductor tie break: same speed, fewer channels, then smaller m.
    low = {
        "m": 8,
        "channels": 40,
        "speedup": Fraction(4, 1),
    }
    high_channels = {
        "m": 5,
        "channels": 48,
        "speedup": Fraction(4, 1),
    }
    smaller_m = {
        "m": 5,
        "channels": 40,
        "speedup": Fraction(4, 1),
    }
    weaker = {
        "m": 3,
        "channels": 4,
        "speedup": Fraction(2, 1),
    }
    require(_better_speedup(low, high_channels), "fewer channels wins")
    require(not _better_speedup(high_channels, low), "more channels loses")
    require(_better_speedup(smaller_m, low), "smaller m wins a channel tie")
    require(not _better_speedup(weaker, low), "smaller speed loses")
    # Real cyclotomic pool, bits small enough that a second subset scan fits.
    small_primes = [prime for prime in sieve_primes(47) if prime > 2]
    need = strict_need(16)
    best = None
    for conductor in range(1, 31):
        rank, items = cyclotomic_items(
            conductor, small_primes, 1 << 17, "INT8_TC", 32, False
        )
        if rank < 1 or not items:
            continue
        if len(items) > 16:
            found = _max_speedup_cover(items, rank, need, None)
        else:
            oracle = _exhaustive_speed_cover(items, rank, need)
            found = _max_speedup_cover(items, rank, need, None)
            if oracle is None:
                require(found is None, "cyclotomic cover empty")
                continue
            require(found is not None and found["primes"] == oracle[3], "cyclotomic cover")
        if found is None:
            continue
        record = {
            "m": conductor,
            "channels": found["channels"],
            "speedup": Fraction(rank * rank * found["count"], found["channels"]),
        }
        if _better_speedup(record, best):
            best = record
    reported = m_star(16, 1 << 17, "INT8_TC", 32, small_primes, False, list(range(1, 31)))
    require(reported is not None and best is not None, "mstar sample")
    require(reported["m"] == best["m"], "mstar conductor")
    require(reported["channels"] == best["channels"], "mstar channels")
    require(reported["speedup"] == best["speedup"], "mstar speed")


def verify_plan_consistency(plan):
    if plan["single"] is None:
        return
    single = plan["single"]
    rank = plan["rank"]
    require(single["product"] >= strict_need(plan["target_bits"]) or plan["mode"] != "strict", "cover")
    if plan["mode"] == "strict":
        require(single["floor_log2"] >= plan["target_bits"], "bits")
    cost = 0
    for prime in single["primes"]:
        cost += per_prime_channel_cost(plan["algebra"], prime)
    require(cost == single["channels"], "channel sum")
    require(single["naive_channels"] == rank * rank * len(single["primes"]), "naive")
    require(single["speedup"] == Fraction(single["naive_channels"], single["channels"]), "speed")


def run_self_test(odd_primes):
    verify_extension_arithmetic()
    buck = verify_buckmaster_180()
    counts = verify_split_maps(odd_primes)
    hurwitz_checks = verify_hurwitz_samples()
    cl30_counts = verify_cl30(odd_primes)
    verify_gamma_ceilings()
    verify_gamma_lock()
    clifford = verify_clifford_models()
    verify_pool_locks(odd_primes)
    verify_speedup_selector()
    frontier = {
        "range": verify_composite_and_range(odd_primes),
        "conservation": verify_conservation(),
        "frames": verify_witness_free_frames(odd_primes),
        "zorn": verify_zorn_and_karatsuba(),
    }
    # Small Schur / layer identities.
    require(schur_numerator_bound(1, 10) == 200, "schur n=1")
    require(layer_coordinate_bound(2, 4, 3) == 4 * 4 * 9, "layer bound")
    return {
        "buckmaster": buck,
        "maps": counts,
        "hurwitz": hurwitz_checks,
        "cl30": cl30_counts,
        "clifford": clifford,
        "frontier": frontier,
    }


# --------------------------------------------------------------------------
# Report.
# --------------------------------------------------------------------------

ALGEBRAS = (
    "Z[i]",
    "Z[w]",
    "Z[zeta_8]",
    "Z[zeta_12]",
    "H_Hurw(Z)",
    "Cl_{2,0}",
    "Cl_{3,0}",
    "Cl_{2,1}",
    "Cl_{1,3}",
    "Cl_{3,1}",
    "Cl_{0,6}",
    "Cl_{0,8}",
    "O_E8",
)

BIT_TARGETS = (64, 128, 180, 256, 512)


def format_speed(value):
    return str(value) + " (~" + fraction_trunc(value, 4) + ")"


def format_plan_line(plan):
    name = plan["algebra"]
    bits = plan["target_bits"]
    if plan["single"] is None:
        multi = plan["multi"]
        if multi is None:
            return (
                "plan "
                + name
                + " bits="
                + str(bits)
                + " single=INFEASIBLE pool_floor_log2="
                + str(plan["pool_floor_log2"])
            )
        return (
            "plan "
            + name
            + " bits="
            + str(bits)
            + " single=INFEASIBLE multi_digits="
            + str(multi["digits"])
            + " channels="
            + str(multi["channels"])
            + " per_digit_channels="
            + str(multi["per_digit_channels"])
            + " per_digit_floor_log2="
            + str(floor_log2(multi["product"]))
            + " primes="
            + str(len(multi["primes"]))
            + " pool_floor_log2="
            + str(plan["pool_floor_log2"])
        )
    single = plan["single"]
    return (
        "plan "
        + name
        + " bits="
        + str(bits)
        + " channels="
        + str(single["channels"])
        + " naive="
        + str(single["naive_channels"])
        + " speedup="
        + format_speed(single["speedup"])
        + " primes="
        + str(len(single["primes"]))
        + " floor_log2="
        + str(single["floor_log2"])
        + " prime_list="
        + ",".join(str(prime) for prime in single["primes"])
    )


def conductors_up_to(limit):
    return list(range(1, limit + 1))


def emit_report():
    odd_primes = [prime for prime in sieve_primes(251) if prime > 2]
    info = run_self_test(odd_primes)
    buck = info["buckmaster"]
    lines = []
    lines.append("silicon_nt_compiler exact Artin-Wedderburn RNS selector")
    lines.append(
        "buckmaster_180 channels=58 naive4=100 karatsuba3=75 split=20 inert=6 "
        "real=25 ratio=50/29 decimal=1.72 product_floor_log2="
        + str(floor_log2(buck["product"]))
        + " need_floor_compare="
        + str(buck["need"])
    )
    lines.append(
        "split_moduli=" + ",".join(str(n) for n in buck["split_moduli"])
    )
    lines.append(
        "inert_moduli=" + ",".join(str(n) for n in buck["inert_moduli"])
    )
    lines.append(
        "pool odd_primes_le_251="
        + str(len(odd_primes))
        + " floor_log2="
        + str(floor_log2(info and 1 or 1))
    )
    # recompute primorial floor for the printed line without a dummy
    primorial = 1
    for prime in odd_primes:
        primorial *= prime
    lines[-1] = (
        "pool odd_primes_le_251="
        + str(len(odd_primes))
        + " floor_log2="
        + str(floor_log2(primorial))
        + " kmax_signed_p251="
        + str(max_inner_for_prime(251, "INT8_TC", 32))
        + " single_crt_max_bits=333"
    )
    lines.append(
        "isomorphisms gaussian_muls="
        + str(info["maps"][0])
        + " eisenstein_muls="
        + str(info["maps"][1])
        + " quaternion_muls="
        + str(info["maps"][2])
        + " cl20_muls="
        + str(info["maps"][3])
        + " hurwitz_products="
        + str(info["hurwitz"])
        + " cl30_split="
        + str(info["cl30"][0])
        + " cl30_inert="
        + str(info["cl30"][1])
        + " cl06_det_2pow=96 cl08_rank_mod3=256"
    )
    inner_k = 1 << 17
    hardware = "INT8_TC"
    acc_bits = 32
    lines.append(
        "guard INT8_TC signed_symmetric K="
        + str(inner_k)
        + " acc_bits=32 p<=251 half<=125 K*half^2<2^31"
    )
    for name in ALGEBRAS:
        for bits in BIT_TARGETS:
            plan = plan_for(name, bits, inner_k, hardware, acc_bits, odd_primes, "strict")
            verify_plan_consistency(plan)
            lines.append(format_plan_line(plan))
    # Unsigned comparison at 180 for Z[i], and AMX equality at this K.
    unsigned = plan_for("Z[i]", 180, inner_k, "INT8_TC_UNSIGNED", acc_bits, odd_primes, "strict")
    verify_plan_consistency(unsigned)
    lines.append("unsigned_" + format_plan_line(unsigned))
    amx = plan_for("Z[i]", 180, inner_k, "AMX_INT8", acc_bits, odd_primes, "strict")
    signed = plan_for("Z[i]", 180, inner_k, "INT8_TC", acc_bits, odd_primes, "strict")
    require(amx["single"]["primes"] == signed["single"]["primes"], "amx matches int8")
    lines.append(
        "amx_matches_int8_Zi_180 tile_k_p251=" + str(amx_tile_k(251, 32))
    )
    # FP64 can use primes far above 251. Cap the sieve by the overflow wall.
    fp_limit = 1
    while fp64_integer_holds(fp_limit + 1, inner_k):
        fp_limit += 1
        if fp_limit > (1 << 18) + 2:
            break
    fp_primes = [prime for prime in sieve_primes(fp_limit) if prime > 2]
    lines.append(
        "fp64_prime_ceiling="
        + str(fp_limit)
        + " odd_primes="
        + str(len(fp_primes))
        + " K*(p-1)^2<=2^53"
    )
    for name in ("Z[i]", "H_Hurw(Z)", "Cl_{0,6}", "Cl_{0,8}"):
        plan = plan_for(name, 512, inner_k, "FP64_DGEMM", acc_bits, fp_primes, "strict")
        verify_plan_consistency(plan)
        # Do not print the whole prime list twice as long lines of large primes:
        # keep the summary fields by trimming prime_list in a short line.
        if plan["single"] is None:
            lines.append("fp64_" + format_plan_line(plan))
        else:
            single = plan["single"]
            lines.append(
                "fp64_plan "
                + name
                + " bits=512 channels="
                + str(single["channels"])
                + " naive="
                + str(single["naive_channels"])
                + " speedup="
                + format_speed(single["speedup"])
                + " primes="
                + str(len(single["primes"]))
                + " floor_log2="
                + str(single["floor_log2"])
                + " largest="
                + str(max(single["primes"]))
                + " smallest="
                + str(min(single["primes"]))
            )
    # m-star on the INT8 odd-prime pool. Conductors through 251.
    conductors = conductors_up_to(251)
    lines.append(
        "mstar objective=max realized speedup naive/channels on a feasible "
        "single CRT, then min channels, then smaller m"
    )
    for bits in (64, 128, 180, 256, 512):
        best = m_star(
            bits, inner_k, hardware, acc_bits, odd_primes, False, conductors
        )
        best_split = m_star(
            bits, inner_k, hardware, acc_bits, odd_primes, True, conductors
        )
        if best is None:
            any_line = "mstar_partial bits=" + str(bits) + " INFEASIBLE"
        else:
            any_line = (
                "mstar_partial bits="
                + str(bits)
                + " m="
                + str(best["m"])
                + " phi="
                + str(best["phi"])
                + " channels="
                + str(best["channels"])
                + " naive="
                + str(best["naive"])
                + " speedup="
                + format_speed(best["speedup"])
                + " primes="
                + str(len(best["primes"]))
                + " floor_log2="
                + str(best["floor_log2"])
            )
        if best_split is None:
            split_line = "mstar_totalsplit bits=" + str(bits) + " INFEASIBLE"
        else:
            split_line = (
                "mstar_totalsplit bits="
                + str(bits)
                + " m="
                + str(best_split["m"])
                + " phi="
                + str(best_split["phi"])
                + " channels="
                + str(best_split["channels"])
                + " naive="
                + str(best_split["naive"])
                + " speedup="
                + format_speed(best_split["speedup"])
                + " primes="
                + str(len(best_split["primes"]))
                + " floor_log2="
                + str(best_split["floor_log2"])
            )
        lines.append(any_line)
        lines.append(split_line)
    # Pareto staircases, compact: channels:bits pairs.
    lines.append("pareto INT8_TC K=131072 signed, pairs channels:floor_log2")
    for name in ALGEBRAS:
        items = admissible_items(name, odd_primes, inner_k, hardware, acc_bits)
        stair = pareto_staircase(items)
        body = " ".join(str(channels) + ":" + str(bits) for channels, bits, _prod in stair)
        lines.append("pareto " + name + " " + body)
    # Chebotarev counts inside the odd primes <= 251.
    lines.append("chebotarev counts among 53 odd primes <= 251")
    for conductor, label in ((4, "Z[i]"), (3, "Z[w]"), (8, "Z[zeta_8]"), (12, "Z[zeta_12]")):
        buckets = {}
        for prime in odd_primes:
            factors = cyclotomic_factors(conductor, prime)
            if factors is None:
                key = "ramified"
            else:
                degree = factors[0][1]
                key = "f" + str(degree)
            buckets[key] = buckets.get(key, 0) + 1
        parts = ",".join(key + "=" + str(buckets[key]) for key in sorted(buckets))
        lines.append(
            "chebotarev "
            + label
            + " m="
            + str(conductor)
            + " phi="
            + str(euler_phi(conductor))
            + " density_total_split=1/"
            + str(euler_phi(conductor))
            + " counts "
            + parts
        )
    lines.append(
        "chebotarev Cl_{0,2k}/H_Hurw/Cl_{2,0}/Cl_{2,1}/Cl_{1,3}/Cl_{3,1}/Cl_{0,6}/Cl_{0,8} "
        "odd_split=53 inert=0 density=1"
    )
    lines.extend(
        format_frontier(
            info["frontier"]["range"],
            info["frontier"]["conservation"],
            info["frontier"]["frames"],
            info["frontier"]["zorn"],
        )
    )
    lines.append("PASS")
    return "\n".join(lines) + "\n"


def main():
    text = emit_report()
    print(text, end="")


if __name__ == "__main__":
    main()
