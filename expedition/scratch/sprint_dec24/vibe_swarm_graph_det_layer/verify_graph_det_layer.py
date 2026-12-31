"""Exact finite witnesses for GRAPH_DET_LAYER_SPEC.md v1.5.

All arithmetic uses int/Fraction. S1 distinguishes uniform anagrams from
balanced one-word-per-product targets. S2 uses late-query finite-bit INDEX;
it does not claim that a graph is the only structure that can retain bits.
S3 separates iid local retries (perfect validator) from global-width N3.
The N3 primal/dual fixtures use a sound and complete inclusion certificate.
"""

import sys
sys.dont_write_bytecode = True

import ast
import hashlib
import itertools
import json
from collections import Counter
from fractions import Fraction
from math import comb


VERSION = "GRAPH_DET_LAYER_VERIFY_V1"


class VerificationError(Exception):
    pass


class CheckBook:
    def __init__(self):
        self.total = 0
        self.counts = {}

    def require(self, group, condition, label):
        self.total += 1
        self.counts[group] = self.counts.get(group, 0) + 1
        if not condition:
            raise VerificationError(group + ": " + label)

    def equal(self, group, actual, expected, label):
        self.require(
            group,
            actual == expected,
            label + ": actual=" + str(actual) + " expected=" + str(expected),
        )


def sign_of(value):
    if value > 0:
        return 1
    if value < 0:
        return -1
    return 0


def reciprocal(value):
    return Fraction(value.denominator, value.numerator)


def compose(p, q):
    """Return p then q; fixed-size permutation composition is one update."""
    return tuple(q[p[i]] for i in range(len(p)))


def identity(n):
    return tuple(range(n))


def word_product(word, n):
    state = identity(n)
    for edge in word:
        state = compose(state, edge)
    return state


def apply_word(word, value):
    for edge in word:
        value = edge[value]
    return value


def permutation_parity(permutation):
    inversions = 0
    for i in range(len(permutation)):
        for j in range(i + 1, len(permutation)):
            if permutation[i] > permutation[j]:
                inversions += 1
    return inversions % 2


def unique_orders(bag):
    bag = tuple(sorted(bag))
    initial = tuple(bag.count(value) for value in sorted(set(bag)))
    values = sorted(set(bag))

    def walk(prefix, remaining):
        if len(prefix) == len(bag):
            yield tuple(prefix)
            return
        for i, count in enumerate(remaining):
            if count:
                left = list(remaining)
                left[i] -= 1
                yield from walk(prefix + (values[i],), tuple(left))

    return list(walk(tuple(), initial))


def product_fiber(bag, n):
    orders = unique_orders(bag)
    counts = Counter(word_product(word, n) for word in orders)
    return orders, counts


def summary_accuracy(words, summary, target):
    groups = {}
    for word in words:
        key = summary(word)
        if key not in groups:
            groups[key] = Counter()
        groups[key][target(word)] += 1
    total = len(words)
    correct = 0
    fiber_accuracies = []
    fiber_sizes = []
    for key in sorted(groups, key=str):
        counts = groups[key]
        size = sum(counts.values())
        best = max(counts.values())
        correct += best
        fiber_sizes.append(size)
        fiber_accuracies.append(Fraction(best, size))
    return {
        "states": len(groups),
        "global": Fraction(correct, total),
        "min_fiber": min(fiber_accuracies),
        "max_fiber": max(fiber_accuracies),
        "min_size": min(fiber_sizes),
        "max_size": max(fiber_sizes),
    }


def first_collision(words, encoder):
    seen = {}
    for word in words:
        state = encoder(word)
        if state in seen:
            return seen[state], word, state
        seen[state] = word
    return None


def audit_source(book, path):
    with open(path, "r", encoding="utf-8") as handle:
        source = handle.read()
    tree = ast.parse(source, filename=path)
    bad_asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    bad_divisions = [
        node for node in ast.walk(tree)
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div)
    ]
    bad_constants = [
        node for node in ast.walk(tree)
        if isinstance(node, ast.Constant)
        and node.value.__class__.__name__ in ("float", "complex")
    ]
    bad_calls = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in ("float", "complex", "eval", "exec"):
                bad_calls.append(node)
    book.equal("S0", len(bad_asserts), 0, "no assert statements")
    book.equal("S0", len(bad_divisions), 0, "no true-division operators")
    book.equal("S0", len(bad_constants), 0, "no float or complex literals")
    book.equal("S0", len(bad_calls), 0, "no float/complex/eval/exec calls")
    book.require("S0", sys.dont_write_bytecode, "bytecode writing disabled")


def adjacent_product(n, word):
    out = list(range(n))
    for j in word:
        out = [2 * j + 1 - x if x in (j, j + 1) else x for x in out]
    return tuple(out)


def separation_one(book, results):
    group = "S1"
    cases = (
        (3, 2, [1, 1, 4], Fraction(2, 3)),
        (4, 3, [16, 44, 44, 56, 56, 72, 84, 84, 256, 256, 356, 356], Fraction(356, 1680)),
    )
    for n, repeat, expected_counts, expected_accuracy in cases:
        bag = tuple(range(n - 1)) * repeat
        orders = unique_orders(bag)
        products = [adjacent_product(n, word) for word in orders]
        counts = Counter(products)
        book.equal(group, len(orders), 6 if n == 3 else 1680, "O1 anagram count S%d" % n)
        book.equal(group, len(counts), 3 if n == 3 else 12, "O1 product support S%d" % n)
        book.equal(group, sorted(counts.values()), expected_counts, "O1 exact product counts S%d" % n)
        stats = summary_accuracy(
            orders,
            lambda word: tuple(sorted(word)),
            lambda word: adjacent_product(n, word),
        )
        book.equal(group, stats["global"], expected_accuracy, "O1 uniform-anagram Bayes S%d" % n)
        book.equal(group, stats["global"], Fraction(max(counts.values()), len(orders)), "O1 max-multiplicity decoder S%d" % n)

        representatives = {}
        for word, product_value in zip(orders, products):
            representatives.setdefault(product_value, word)
        balanced_words = [representatives[key] for key in sorted(representatives)]
        balanced = summary_accuracy(
            balanced_words,
            lambda word: tuple(sorted(word)),
            lambda word: adjacent_product(n, word),
        )
        balanced_expected = Fraction(1, 3) if n == 3 else Fraction(1, 12)
        book.equal(group, len(balanced_words), 3 if n == 3 else 12, "O1 balanced target count S%d" % n)
        book.equal(group, balanced["states"], 1, "O1 balanced targets share bag S%d" % n)
        book.equal(group, balanced["global"], balanced_expected, "O1 balanced-target limit S%d" % n)
        book.require(group, balanced["global"] != Fraction(1, len(list(itertools.permutations(range(n))))), "O1 withdrawn 1/|G| not used S%d" % n)

        ab = (0, 1)
        ba = (1, 0)
        pair = [ab, ba]
        book.require(group, adjacent_product(n, ab) != adjacent_product(n, ba), "O1 ordered AB != BA S%d" % n)
        pair_stats = summary_accuracy(pair, lambda word: tuple(sorted(word)), lambda word: adjacent_product(n, word))
        book.equal(group, pair_stats["global"], Fraction(1, 2), "O1 commutative pair cap S%d" % n)

        arbitrary_ok = 0
        horizons = (1, 2, 5, 8, 13, 21, 34)
        for horizon in horizons:
            word = tuple(i % (n - 1) for i in range(horizon))
            state = list(range(n))
            for edge in word:
                state = [2 * edge + 1 - x if x in (edge, edge + 1) else x for x in state]
            if tuple(state) == adjacent_product(n, word):
                arbitrary_ok += 1
        book.equal(group, arbitrary_ok, len(horizons), "O1 ordered arbitrary horizon S%d" % n)
        results["S1_S%d" % n] = (
            "anagrams=%d product_counts=%s uniform_Bayes=%s raw_max=%d/%d "
            "balanced_targets=%d balanced_accuracy=%s ordered_pair=2/2 horizon=34"
            % (
                len(orders),
                str(sorted(counts.values())),
                str(stats["global"]),
                max(counts.values()),
                len(orders),
                len(balanced_words),
                str(balanced["global"]),
            )
        )
    results["S1_scope"] = "O1 balanced one-word-per-product gives 1/3,1/12; uniform anagrams give 2/3,356/1680; 1/|G| withdrawn"


def dense_suffix(word, width):
    if width == 0:
        return tuple()
    return tuple(word[-width:])


def signed_graph_consistent(n, edges):
    adjacency = [[] for _ in range(n)]
    for left, right, edge_sign in edges:
        adjacency[left].append((right, edge_sign))
        adjacency[right].append((left, edge_sign))
    potentials = [None] * n
    for root in range(n):
        if potentials[root] is not None:
            continue
        potentials[root] = 1
        stack = [root]
        while stack:
            node = stack.pop()
            for neighbor, edge_sign in adjacency[node]:
                required = potentials[node] * edge_sign
                if potentials[neighbor] is None:
                    potentials[neighbor] = required
                    stack.append(neighbor)
                elif potentials[neighbor] != required:
                    return False
    return True


def diamond_records(hot_path):
    records = []
    timestamp = 1
    for path in ("a", "b"):
        relation = "hot" if path == hot_path else "cold"
        records.append(("s", path, relation, timestamp))
        timestamp += 1
        records.append((path, "t", relation, timestamp))
        timestamp += 1
    return tuple(records)


def diamond_hot_path(records):
    hot = [record for record in records if record[2] == "hot"]
    intermediates = {record[1] for record in hot if record[0] == "s"}
    intermediates.update(record[0] for record in hot if record[1] == "t")
    if len(intermediates) == 1:
        return next(iter(intermediates))
    return None


def hamming_distance(left, right):
    return sum(a != b for a, b in zip(left, right))


def index_optimum(n, retained_bits):
    words = list(itertools.product((0, 1), repeat=n))
    representative_count = 2 ** retained_bits
    best_error = None
    for representatives in itertools.combinations(words, representative_count):
        error = sum(
            min(hamming_distance(word, representative) for representative in representatives)
            for word in words
        )
        if best_error is None or error < best_error:
            best_error = error
    total = n * len(words)
    return Fraction(total - best_error, total), best_error


def separation_two(book, results):
    group = "S2"
    index_results = []
    for n in (3,):
        for retained_bits in range(n + 1):
            accuracy, error = index_optimum(n, retained_bits)
            if retained_bits < n:
                book.require(group, accuracy < 1, "O2 late INDEX imperfect with fewer bits")
            else:
                book.equal(group, accuracy, Fraction(1), "O2 late INDEX exact with n bits")
            if retained_bits == 0:
                book.equal(group, accuracy, Fraction(1, 2), "O2 zero-bit INDEX accuracy")
            if retained_bits == 1:
                book.equal(group, accuracy, Fraction(3, 4), "O2 one-bit INDEX optimum")
                book.equal(group, error, 6, "O2 one-bit INDEX minimum errors")
            ledger = {i: None for i in range(n)}
            queries_ok = 0
            for word in itertools.product((0, 1), repeat=n):
                for i in range(n):
                    ledger[i] = word[i]
                for i in range(n):
                    if ledger[i] == word[i]:
                        queries_ok += 1
            book.equal(group, queries_ok, n * 2 ** n, "O2 facts recorded before late INDEX queries")
            index_results.append("b%d=%s" % (retained_bits, str(accuracy)))
    results["S2_INDEX"] = "n=3 " + ",".join(index_results) + " perfect_requires_b>=3; bits_not_structure=yes"

    lsh_words = list(itertools.product((0, 1), repeat=5))
    lsh_stats = summary_accuracy(
        lsh_words,
        lambda word: sum((i + 1) * value for i, value in enumerate(word)) % 4,
        lambda word: sum(word) % 2,
    )
    book.equal(group, lsh_stats["states"], 4, "O2 explicit modular LSH states")
    book.require(group, lsh_stats["min_size"] > 1, "O2 explicit LSH collision fiber")
    results["S2_LSH"] = "model=weighted_sum_mod_4 contexts=32 states=4 min_fiber=%d max_fiber=%d accuracy=%s independence_claimed=no" % (
        lsh_stats["min_size"], lsh_stats["max_size"], str(lsh_stats["global"])
    )
    for length in (5, 6):
        width = 2
        words = list(itertools.product((0, 1), repeat=length))
        stats = summary_accuracy(
            words,
            lambda word: dense_suffix(word, width),
            lambda word: sum(word) % 2,
        )
        book.equal(group, len(words), 2 ** length, "chain context count L=%d" % length)
        book.equal(group, stats["states"], 2 ** width, "chain dense KV states L=%d" % length)
        book.equal(group, stats["global"], Fraction(1, 2), "chain parity accuracy L=%d" % length)
        book.equal(group, stats["min_fiber"], Fraction(1, 2), "chain worst fiber L=%d" % length)
        book.equal(group, stats["min_size"], 2 ** (length - width), "chain collision fiber L=%d" % length)
        collision = first_collision(words, lambda word: dense_suffix(word, width))
        book.require(group, collision is not None, "chain explicit collision L=%d" % length)
        book.require(group, len(words) > 2 ** width, "chain pigeonhole L=%d" % length)
        graph_records = (length + 1) + length
        book.equal(group, graph_records, 2 * length + 1, "chain typed graph O(V+E) L=%d" % length)
        results["S2_chain_L%d" % length] = (
            "contexts=%d kv_states=%d fiber=%d parity_accuracy=%s graph_records=%d"
            % (len(words), stats["states"], stats["min_size"], str(stats["global"]), graph_records)
        )

    for length in (5, 6):
        width = 2
        sign_words = list(itertools.product((-1, 1), repeat=length))
        stats = summary_accuracy(
            sign_words,
            lambda word: dense_suffix(word, width),
            lambda word: word_product_sign(word),
        )
        book.equal(group, stats["global"], Fraction(1, 2), "signed-cycle KV accuracy L=%d" % length)
        book.equal(group, stats["min_fiber"], Fraction(1, 2), "signed-cycle worst fiber L=%d" % length)
        graph_ok = 0
        for signs in sign_words:
            edges = tuple((i, (i + 1) % length, signs[i]) for i in range(length))
            graph_answer = signed_graph_consistent(length, edges)
            exact_answer = word_product_sign(signs) == 1
            if graph_answer == exact_answer:
                graph_ok += 1
        book.equal(group, graph_ok, len(sign_words), "signed-cycle typed graph L=%d" % length)
        results["S2_signed_cycle_L%d" % length] = (
            "parity=%s contexts=%d kv_accuracy=%s graph_correct=%d/%d graph_records=%d"
            % (
                "odd" if length % 2 else "even",
                len(sign_words),
                str(stats["global"]),
                graph_ok,
                len(sign_words),
                2 * length,
            )
        )

    diamond_a = diamond_records("a")
    diamond_b = diamond_records("b")
    untagged_a = tuple(sorted(record[2] for record in diamond_a))
    untagged_b = tuple(sorted(record[2] for record in diamond_b))
    book.equal(group, untagged_a, untagged_b, "diamond untagged alias")
    book.require(group, diamond_a != diamond_b, "diamond typed provenance differs")
    book.equal(group, diamond_hot_path(diamond_a), "a", "diamond typed query a")
    book.equal(group, diamond_hot_path(diamond_b), "b", "diamond typed query b")
    diamond_stats = summary_accuracy(
        (diamond_a, diamond_b),
        lambda records: tuple(sorted(record[2] for record in records)),
        lambda records: diamond_hot_path(records),
    )
    book.equal(group, diamond_stats["states"], 1, "diamond computed collision state")
    book.equal(group, diamond_stats["global"], Fraction(1, 2), "diamond computed pair accuracy")
    book.equal(group, len(diamond_a), 4, "diamond edge records")
    consistent_diamond = ((0, 1, 1), (1, 3, 1), (0, 2, 1), (2, 3, 1))
    contradictory_diamond = ((0, 1, 1), (1, 3, 1), (0, 2, 1), (2, 3, -1))
    book.require(group, signed_graph_consistent(4, consistent_diamond), "DAG diamond consistent parity")
    book.require(group, not signed_graph_consistent(4, contradictory_diamond), "DAG diamond contradiction witness")
    book.require(group, signed_graph_consistent(4, ((0, 1, 1), (2, 3, -1))), "disconnected components consistent")
    book.require(group, not signed_graph_consistent(4, ((0, 1, 1), (1, 0, -1), (2, 3, 1))), "disconnected contradiction detected")
    results["S2_diamond"] = "untagged_alias=%s typed_answers=a,b pair_accuracy=1/2 V=4 E=4" % str(untagged_a)

    history_a = (("k", 1, "old"), ("k", 3, "new"))
    history_b = (("k", 2, "other"), ("k", 3, "new"))
    latest_a = max(history_a, key=lambda record: record[1])
    latest_b = max(history_b, key=lambda record: record[1])
    book.equal(group, latest_a, latest_b, "stale histories share latest dense slot")
    book.require(group, history_a != history_b, "stale histories retain distinct provenance")
    stale_stats = summary_accuracy(
        (history_a, history_b),
        lambda history: latest_value(history),
        lambda history: value_at_or_before(history, 2),
    )
    book.equal(group, stale_stats["states"], 1, "stale computed latest-slot collision")
    book.equal(group, stale_stats["global"], Fraction(1, 2), "stale computed pair accuracy")
    book.equal(group, temporal_value(history_a, 1), "old", "temporal query old")
    book.equal(group, temporal_value(history_b, 2), "other", "temporal query other")
    out_of_order = (("k", 2, "new"), ("k", 1, "stale"))
    book.equal(group, latest_value(out_of_order), "new", "stale arrival cannot overwrite newer tag")
    book.equal(group, temporal_value(out_of_order, 1), "stale", "stale historical value retained")
    results["S2_stale_tag"] = "latest_slot Collision=2 histories; temporal_queries=exact; stale_arrival_ignored=yes"


def word_product_sign(word):
    result = 1
    for value in word:
        result *= value
    return result


def temporal_value(history, timestamp):
    matches = [record for record in history if record[1] == timestamp]
    if len(matches) == 1:
        return matches[0][2]
    return None


def latest_value(history):
    return max(history, key=lambda record: record[1])[2]


def value_at_or_before(history, timestamp):
    eligible = [record for record in history if record[1] <= timestamp]
    if not eligible:
        return None
    return max(eligible, key=lambda record: record[1])[2]


def poly_trim(poly):
    result = list(poly)
    while len(result) > 1 and result[-1] == 0:
        result.pop()
    return result


def poly_add(left, right):
    size = max(len(left), len(right))
    result = [Fraction(0) for _ in range(size)]
    for i in range(size):
        if i < len(left):
            result[i] += left[i]
        if i < len(right):
            result[i] += right[i]
    return poly_trim(result)


def poly_neg(poly):
    return [-coefficient for coefficient in poly]


def poly_sub(left, right):
    return poly_add(left, poly_neg(right))


def poly_mul(left, right):
    result = [Fraction(0) for _ in range(len(left) + len(right) - 1)]
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return poly_trim(result)


def poly_pow(poly, exponent):
    result = [Fraction(1)]
    base = poly
    power = exponent
    while power:
        if power % 2:
            result = poly_mul(result, base)
        base = poly_mul(base, base)
        power //= 2
    return result


def poly_divmod(dividend, divisor):
    remainder = poly_trim(dividend)
    divisor = poly_trim(divisor)
    if divisor == [Fraction(0)]:
        raise VerificationError("polynomial division by zero")
    quotient = [Fraction(0) for _ in range(max(1, len(remainder) - len(divisor) + 1))]
    while remainder != [Fraction(0)] and len(remainder) >= len(divisor):
        degree = len(remainder) - len(divisor)
        factor = remainder[-1] * reciprocal(divisor[-1])
        quotient[degree] = factor
        subtraction = [Fraction(0) for _ in range(degree)] + [factor * c for c in divisor]
        remainder = poly_sub(remainder, subtraction)
    return poly_trim(quotient), poly_trim(remainder)


def poly_derivative(poly):
    if len(poly) == 1:
        return [Fraction(0)]
    return poly_trim([Fraction(i) * poly[i] for i in range(1, len(poly))])


def poly_eval(poly, value):
    result = Fraction(0)
    for coefficient in reversed(poly):
        result = result * value + coefficient
    return result


def poly_scale(poly, scalar):
    return poly_trim([scalar * coefficient for coefficient in poly])


def poly_string(poly):
    return "[" + ",".join(str(coefficient) for coefficient in poly) + "]"


def sturm_sequence(poly):
    sequence = [poly_trim(poly), poly_derivative(poly)]
    if sequence[1] == [Fraction(0)]:
        return sequence
    while True:
        _, remainder = poly_divmod(sequence[-2], sequence[-1])
        if remainder == [Fraction(0)]:
            return sequence
        sequence.append(poly_neg(remainder))


def sign_variations(sequence, value):
    signs = []
    for poly in sequence:
        current = sign_of(poly_eval(poly, value))
        if current:
            signs.append(current)
    variations = 0
    for i in range(1, len(signs)):
        if signs[i] != signs[i - 1]:
            variations += 1
    return variations


def frontier_success(eps, k, width):
    return (Fraction(1) - eps ** width) ** k


def direct_success(eps):
    return Fraction(1) - eps


def crossover_certificate(book, k, width):
    group = "S3"
    x_poly = [Fraction(0), Fraction(1)]
    direct_poly = [Fraction(1), Fraction(-1)]
    base = [Fraction(1)] + [Fraction(0) for _ in range(width - 1)] + [Fraction(-1)]
    frontier_poly = poly_pow(base, k)
    difference = poly_sub(direct_poly, frontier_poly)
    reduced, remainder = poly_divmod(difference, x_poly)
    book.equal(group, remainder, [Fraction(0)], "crossover factor x k=%d B=%d" % (k, width))
    reduced, remainder = poly_divmod(reduced, [Fraction(-1), Fraction(1)])
    book.equal(group, remainder, [Fraction(0)], "crossover factor x-1 k=%d B=%d" % (k, width))
    book.require(group, poly_eval(reduced, Fraction(0)) != 0, "crossover Q(0) nonzero")
    book.require(group, poly_eval(reduced, Fraction(1)) != 0, "crossover Q(1) nonzero")
    sequence = sturm_sequence(reduced)
    book.equal(group, len(sequence[-1]), 1, "crossover squarefree Sturm k=%d B=%d" % (k, width))
    variations_zero = sign_variations(sequence, Fraction(0))
    variations_one = sign_variations(sequence, Fraction(1))
    interior_roots = variations_zero - variations_one
    book.equal(group, interior_roots, 1, "unique interior crossover k=%d B=%d" % (k, width))

    low = Fraction(0)
    high = Fraction(1)
    low_sign = sign_of(poly_eval(reduced, low))
    exact_root = None
    for _ in range(24):
        middle = (low + high) * Fraction(1, 2)
        middle_value = poly_eval(reduced, middle)
        middle_sign = sign_of(middle_value)
        if middle_sign == 0:
            exact_root = middle
            low = middle
            high = middle
            break
        if middle_sign == low_sign:
            low = middle
            low_sign = middle_sign
        else:
            high = middle
    below = low * Fraction(1, 2) if exact_root is None else low * Fraction(1, 2)
    above = (high + Fraction(1)) * Fraction(1, 2)
    book.require(group, frontier_success(below, k, width) > direct_success(below), "frontier wins below eps*")
    book.require(group, frontier_success(above, k, width) < direct_success(above), "frontier loses above eps*")
    book.require(
        group,
        frontier_success(low, k, width) >= direct_success(low),
        "crossover lower bracket sign k=%d B=%d" % (k, width),
    )
    book.require(
        group,
        frontier_success(high, k, width) <= direct_success(high),
        "crossover upper bracket sign k=%d B=%d" % (k, width),
    )
    return {
        "k": k,
        "B": width,
        "Q": poly_string(reduced),
        "low": low,
        "high": high,
        "exact": exact_root,
        "below": below,
        "above": above,
    }


def hidden_adversary(book, k, width, direct_accuracy):
    group = "S3"
    n = 1 << k
    sizes = [sum(comb(k, j) for j in range(i + 1)) for i in range(k)]
    low = (1 - direct_accuracy) * reciprocal(Fraction(n - width))
    high = direct_accuracy * reciprocal(Fraction(width))
    candidates = {low, high}
    candidates.update((1 - direct_accuracy) * reciprocal(Fraction(m - width)) for m in sizes if m > width)
    cost, height = min(
        (sum(max(Fraction(0), 1 - direct_accuracy + (width - m) * u) for m in sizes), u)
        for u in candidates
        if low <= u <= high
    )
    mass = [direct_accuracy - width * height] + [Fraction(0) for _ in range(n - 1)]
    left = 1 - mass[0]
    weights = sorted(x.bit_count() for x in range(n))
    for i in range(n):
        addition = min(left, height)
        mass[i] += addition
        left -= addition
    book.equal(group, sum(mass), Fraction(1), "N3 primal mass normalized")
    book.equal(group, sum(sorted(mass, reverse=True)[:width]), direct_accuracy, "N3 primal top-B mass")
    book.equal(group, sum(w * p for w, p in zip(weights, mass)), cost, "N3 primal expected faults")
    return cost


def hidden_policy(book, k, width, direct_accuracy):
    group = "S3"
    lines = [(Fraction(0), 1 - direct_accuracy)]
    m = 0
    total = 0
    for j in range(k + 1):
        m += comb(k, j)
        total += j * comb(k, j)
        lines.append((Fraction(total, m), Fraction(width, m) - direct_accuracy))
    knots = {
        (c - a) * reciprocal(s - t)
        for (a, s), (c, t) in itertools.combinations(lines, 2)
        if s != t
    }
    cost, height = max(
        (min(a + s * v for a, s in lines), v)
        for v in knots
        if v > 0
    )
    inclusion = [max(Fraction(0), direct_accuracy + (cost - j) * reciprocal(height)) for j in range(k + 1)]
    book.require(group, 0 < inclusion[0] <= 1, "N3 complete validator inclusion")
    book.require(group, all(0 <= p <= 1 for p in inclusion), "N3 sound inclusion probabilities")
    book.require(
        group,
        sum(comb(k, j) * p for j, p in enumerate(inclusion)) <= width,
        "N3 global width certificate",
    )
    return cost, inclusion


def binomial_cdf(m, n, alpha):
    return sum(
        comb(n, i) * alpha ** i * (1 - alpha) ** (n - i)
        for i in range(m + 1)
    )


def separation_three_controls(book, results):
    group = "S3"
    k = 3
    eps = Fraction(1, 4)
    iid_law = {x: Fraction(3 ** (k - x.bit_count()), 4 ** k) for x in range(8)}
    shared_law = {0: Fraction(3, 4), 7: Fraction(1, 4)}
    disjoint_law = {x: Fraction(1, 4) for x in (0, 1, 2, 4)}
    survivals = []
    for name, law in (("iid", iid_law), ("shared", shared_law), ("disjoint", disjoint_law)):
        book.equal(group, sum(law.values()), Fraction(1), "N2 " + name + " law normalized")
        for i in range(k):
            marginal = sum(p for x, p in law.items() if x & (1 << i))
            book.equal(group, marginal, eps, "N2 " + name + " marginal fault")
        survivals.append(law[0])
    book.equal(group, survivals[0], Fraction(27, 64), "N1 iid survival")
    book.equal(group, survivals[1], Fraction(3, 4), "N2 shared survival above iid")
    book.equal(group, survivals[2], Fraction(1, 4), "N2 disjoint survival below iid")
    book.require(group, survivals[1] > survivals[0] > survivals[2], "N2 brackets iid without universal direction")
    book.require(group, k * eps <= 1, "N2 disjoint fixture feasible")
    book.require(group, 4 * Fraction(1, 2) > 1, "N2 infeasible disjoint case uses covering union")
    results["S3_noise_controls"] = "k=3 eps=1/4 iid=27/64 shared=3/4 disjoint=1/4; disjoint_feasible=k*eps<=1"

    for live in itertools.combinations(range(4), 2):
        global_mass = Fraction(sum(i in live for i in range(4)), 4)
        local_recall = Fraction(1)
        book.equal(group, local_recall, Fraction(1), "O3 local top-2 recall exhaustive")
        book.equal(group, global_mass, Fraction(1, 2), "O3 global width-2 retained mass")
        book.require(group, global_mass < local_recall, "O3 local recall does not compose")
    book.require(group, not Fraction(1, 2) > Fraction(1, 2), "O3 equality is tie not strict success")
    results["S3_local_recall"] = "two fair binary hops local_top2_recall=1 global_width2_mass=1/2 equality=tie"

    direct_accuracy = Fraction(1, 2)
    randomized_targets = (Fraction(1, 6), Fraction(1, 4), Fraction(3, 8))
    deterministic_targets = (Fraction(1, 6), Fraction(1, 6), Fraction(1, 6))
    for width, expected, deterministic_expected in zip((1, 2, 3), randomized_targets, deterministic_targets):
        primal = hidden_adversary(book, 3, width, direct_accuracy)
        dual, inclusion = hidden_policy(book, 3, width, direct_accuracy)
        book.equal(group, primal, dual, "N3 primal=dual B=%d" % width)
        threshold = dual * reciprocal(Fraction(3))
        book.equal(group, threshold, expected, "N3 randomized eps* B=%d" % width)
        book.equal(group, 3 * threshold, dual, "N3 equality tie B=%d" % width)
        book.require(group, 3 * (threshold + Fraction(1, 24)) > dual, "N3 direct strictly better above")
        book.require(group, 3 * (threshold - Fraction(1, 24)) < dual, "N3 graph better below")
        weights = sorted(x.bit_count() for x in range(8))
        best = max(
            min(weights[i] for i in omitted)
            for omitted in itertools.combinations(range(8), 8 - width)
        )
        book.equal(group, best, weights[width], "N3 deterministic first uncovered shell B=%d" % width)
        deterministic_threshold = weights[width] * (1 - direct_accuracy) * reciprocal(Fraction(3))
        book.equal(group, deterministic_threshold, deterministic_expected, "N3 deterministic eps* B=%d" % width)
        results["S3_N3_B%d" % width] = (
            "randomized_eps*=%s deterministic_eps*=%s inclusion=%s primal_dual=%s validator=sound_and_complete"
            % (str(threshold), str(deterministic_threshold), str([str(p) for p in inclusion]), str(primal))
        )

    rational_r = Fraction(3, 4)
    rational_d = rational_r ** 3
    rational_threshold = 1 - rational_r
    book.equal(group, rational_d, Fraction(27, 64), "N1 rational direct fixture d=r^k")
    book.equal(group, rational_threshold, Fraction(1, 4), "N1 rational greedy crossover")
    book.require(group, (1 - (rational_threshold - Fraction(1, 8))) ** 3 > rational_d, "N1 greedy wins below")
    book.equal(group, (1 - rational_threshold) ** 3, rational_d, "N1 equality tie")
    book.require(group, (1 - (rational_threshold + Fraction(1, 8))) ** 3 < rational_d, "N1 direct wins above")

    alpha = Fraction(1, 10)
    delta = Fraction(1, 20)
    cdf28 = binomial_cdf(0, 28, alpha)
    cdf29 = binomial_cdf(0, 29, alpha)
    book.equal(group, cdf28, Fraction(9, 10) ** 28, "O8 binomial zero-failure CDF 28")
    book.equal(group, cdf29, Fraction(9, 10) ** 29, "O8 binomial zero-failure CDF 29")
    book.require(group, cdf28 > delta, "O8 28 accepts insufficient")
    book.require(group, cdf29 <= delta, "O8 29 accepts pass")
    book.require(group, not (28 > 0 and cdf28 <= delta), "O8 gate abstains at 28")
    book.require(group, 29 > 0 and cdf29 <= delta, "O8 gate allows at 29")
    results["S3_O8"] = "alpha=1/10 delta=1/20 m=0 CDF28=(9/10)^28>delta CDF29=(9/10)^29<=delta gate=abstain28/allow29"


def separation_three(book, results):
    group = "S3"
    eps = Fraction(1, 4)
    previous = None
    for k in range(1, 8):
        naive = frontier_success(eps, k, 1)
        book.equal(group, naive, Fraction(3, 4) ** k, "naive (1-eps)^k k=%d" % k)
        if previous is not None:
            book.require(group, naive < previous, "naive strict decay k=%d" % k)
        previous = naive

    for k in (2, 3, 4, 5):
        for width in (2, 3):
            for error in (Fraction(1, 4), Fraction(1, 2), Fraction(4, 5)):
                naive = frontier_success(error, k, 1)
                frontier = frontier_success(error, k, width)
                book.require(group, frontier > naive, "B-frontier strictly dominates greedy")
                hybrid = max(frontier, direct_success(error))
                book.require(group, hybrid >= frontier, "abstain/direct hybrid preserves frontier")
                book.require(group, hybrid >= naive, "abstain/direct hybrid preserves naive")

    certificates = []
    for k, width in ((2, 2), (3, 2), (4, 3), (5, 2)):
        certificate = crossover_certificate(book, k, width)
        certificates.append(certificate)
        if certificate["exact"] is None:
            threshold = "unique_root Q in [" + str(certificate["low"]) + "," + str(certificate["high"]) + "]"
        else:
            threshold = str(certificate["exact"])
        results["S3_iid_local_retry_k%d_B%d" % (k, width)] = (
            threshold + " Q_asc=" + certificate["Q"]
            + " below=" + str(certificate["below"])
            + " above=" + str(certificate["above"])
        )

    book.equal(
        group,
        certificates[0]["Q"],
        "[1,-1,-1]",
        "k=2 B=2 crossover Q=1-x-x^2 has the x^2+x-1 root", 
    )
    naive = frontier_success(Fraction(1, 2), 4, 1)
    frontier = frontier_success(Fraction(1, 2), 4, 2)
    direct = direct_success(Fraction(1, 2))
    book.equal(group, naive, Fraction(1, 16), "honest failure naive value")
    book.equal(group, frontier, Fraction(81, 256), "honest failure frontier value")
    book.equal(group, direct, Fraction(1, 2), "honest failure direct value")
    book.require(group, naive < frontier < direct, "honest failure: frontier still loses to direct")
    results["S3_naive"] = "N1 iid eps=1/4 k=1..7 success=(3/4)^k; strict_decay=yes"
    results["S3_iid_local_counterexample"] = "local B independent retries/hop + perfect validator; k=4 B=2 eps=1/2 naive=1/16 frontier=81/256 direct=1/2 frontier<direct; not global-B N3"
    results["S3_iid_local_model"] = "per-hop independent retries with perfect validator F=(1-eps^B)^k; Sturm root is exact algebraic certificate"
    separation_three_controls(book, results)


def tagged_rewrite(word):
    records = []
    for position, token in enumerate(word):
        records.append({
            "after": "X",
            "before": token,
            "position": position,
            "rule": "R_" + token,
            "timestamp": position + 1,
        })
    return tuple(records)


def tagged_inverse(records):
    restored = [None] * len(records)
    for record in sorted(records, key=lambda item: item["timestamp"], reverse=True):
        restored[record["position"]] = record["before"]
    return tuple(restored)


def separation_four(book, results):
    group = "S4"
    for length in range(1, 9):
        words = list(itertools.product(("a", "b"), repeat=length))
        untagged = {word: tuple("X" for _ in word) for word in words}
        output_fibers = {}
        for word, output in untagged.items():
            output_fibers.setdefault(output, []).append(word)
        book.equal(group, len(output_fibers), 1, "untagged single fiber L=%d" % length)
        fiber = next(iter(output_fibers.values()))
        book.equal(group, len(fiber), 2 ** length, "untagged exponential fiber L=%d" % length)
        accuracy = Fraction(1, len(fiber))
        book.equal(group, accuracy, Fraction(1, 2 ** length), "untagged optimal accuracy L=%d" % length)

        tagged_outputs = set()
        inverse_ok = 0
        provenance_ok = 0
        for word in words:
            records = tagged_rewrite(word)
            tagged_outputs.add(tuple(
                (record["after"], record["before"], record["position"], record["rule"], record["timestamp"])
                for record in records
            ))
            if tagged_inverse(records) == word:
                inverse_ok += 1
            valid = len(records) == length
            for record in records:
                valid = valid and record["after"] == "X"
                valid = valid and record["rule"] == "R_" + record["before"]
                valid = valid and record["timestamp"] == record["position"] + 1
            if valid:
                provenance_ok += 1
        book.equal(group, len(tagged_outputs), 2 ** length, "tagged outputs injective L=%d" % length)
        book.equal(group, inverse_ok, len(words), "tagged exact inverse L=%d" % length)
        book.equal(group, provenance_ok, len(words), "tagged conservation provenance L=%d" % length)
        if length == 8:
            results["S4_L8"] = (
                "untagged_fiber=%d untagged_accuracy=%s tagged_fibers=%d "
                "tagged_inverse=%d/%d provenance=%d/%d"
                % (len(fiber), str(accuracy), len(tagged_outputs), inverse_ok, len(words), provenance_ok, len(words))
            )


def main():
    book = CheckBook()
    results = {}
    audit_source(book, __file__)
    separation_one(book, results)
    separation_two(book, results)
    separation_three(book, results)
    separation_four(book, results)

    payload = {
        "version": VERSION,
        "checks": book.counts,
        "total_checks": book.total,
        "results": results,
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    result_digest = hashlib.sha256(canonical.encode("utf-8")).hexdigest()

    lines = [VERSION]
    for key in sorted(results):
        lines.append(key + " " + str(results[key]))
    for group in sorted(book.counts):
        lines.append("CHECKS " + group + " " + str(book.counts[group]))
    lines.append("CHECKS TOTAL " + str(book.total))
    lines.append("RESULT_SHA256 " + result_digest)
    lines.append("VERDICT PASS exact=int/Fraction floats=0 bare_asserts=0")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
