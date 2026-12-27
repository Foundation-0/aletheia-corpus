#!/usr/bin/env python3
"""Independent exact-integer Portal 830 witness in residue coordinates.

Residue 0 denotes the classical terminal entry. The partition relation
is reconstructed from Biane §9 and the PI description. See WHY_PEEL_830.md.
"""

import hashlib
import json
from itertools import product


class WitnessFailure(Exception):
    """A named finite obligation failed."""


def check(condition, obligation, *data):
    if not condition:
        raise WitnessFailure((obligation, *data))


def laver_table(width):
    size = 1 << width
    table = [list(range(size))] + [[-1] * size for _ in range(1, size)]
    for left in range(size - 1, 0, -1):
        successor = (left + 1) % size
        value = successor
        for column in range(1, size + 1):
            check(value == 0 or left < value < size, "descending row dependency", left, value)
            table[left][column % size] = value
            value = table[value][successor]
        check(value == successor, "row wrap", left, value)
    return table


def check_distributivity(table):
    size = len(table)
    for a, b, c in product(range(size), repeat=3):
        check(table[a][table[b][c]] == table[table[a][b]][table[a][c]],
              "left distributivity", a, b, c)
    return size ** 3


def check_projection(low, high):
    size = len(low)
    for a, b in product(range(len(high)), repeat=2):
        check(low[a % size][b % size] == high[a][b] % size,
              "reduction homomorphism", size, a, b)
    return len(high) ** 2


def translation_composition(table):
    """Represent function composition by its value at the generator."""
    size = len(table)
    return [[(table[a][table[b][1]] - 1) % size for b in range(size)]
            for a in range(size)]


def check_composition(table, composition):
    size = len(table)
    translations = {tuple(row): a for a, row in enumerate(table)}
    check(len(translations) == size, "distinct translations")
    check([a for a in range(size) if table[a] == list(range(size))] == [0],
          "unique left identity")
    for a, b in product(range(size), repeat=2):
        composite = tuple(table[a][table[b][x]] for x in range(size))
        check(translations.get(composite) == composition[a][b],
              "represented composition graph", a, b)
    return size ** 3


def code_chain(composition, width):
    size = len(composition)
    codes = [(-1 << k) % size for k in range(width + 1)]
    check({a for a in range(size) if composition[a][a] == a} == set(codes),
          "composition idempotents", width)
    check(codes[-1] == 0 and 0 not in codes[:-1], "finite endpoint", width)
    for i, j in product(range(width + 1), repeat=2):
        check(composition[codes[i]][codes[j]] == codes[min(i, j)],
              "code order", width, i, j)
    return codes


def decode_mask(composition, codes, element):
    return sum(1 << k for k, (lower, upper) in enumerate(zip(codes, codes[1:]))
               if composition[lower][element] != composition[upper][element])


def check_decoded_mask(decoded, expected, width, element):
    check(decoded == expected, "mask membership probe", width, element, decoded, expected)


def deposit(mask, word):
    result = 0
    while mask:
        bit = mask & -mask
        if word & 1:
            result |= bit
        mask ^= bit
        word >>= 1
    return result


def check_masks(table, composition, codes, width):
    size = len(table)
    full = size - 1
    ranks = []
    maximal = []
    for mask in range(size):
        a = full ^ mask
        check_decoded_mask(decode_mask(composition, codes, a), mask, width, a)
        image = {full ^ b for b in composition[a]}
        submasks = {b for b in range(size) if b & mask == b}
        check(image <= submasks, "submask containment", width, mask)
        stabilizers = [k for k, code in enumerate(codes) if composition[a][code] == a]
        rank = stabilizers[0]
        expected_period = 1 << rank
        check(stabilizers == list(range(rank, width + 1)),
              "stabilizer final segment", width, mask)
        check(len(image) == expected_period, "rank via row cardinality", width, mask)
        check(all(table[a][q] == table[a][q % expected_period] for q in range(size)),
              "period is a power of two", width, mask)
        is_maximal = image == submasks
        check(is_maximal == (rank == mask.bit_count()), "maximality criteria", width, mask)
        if is_maximal:
            for word in range(size):
                actual = full ^ composition[a][full ^ word]
                check(actual == deposit(mask, word), "maximal bit deposit", width, mask, word)
        ranks.append(rank)
        maximal.append(is_maximal)
    return ranks, maximal


def maximal_partition(left_count, right_count):
    """Place two singletons, then merge the binary blocks of the remaining counts."""
    if left_count == 0 or right_count == 0:
        return (1 << left_count) - 1, (1 << right_count) - 1
    masks = [2, 1]
    counts = [left_count - 1, right_count - 1]
    for exponent in range(max(counts).bit_length()):
        block_size = 1 << exponent
        for color, count in enumerate(counts):
            if count & block_size:
                masks = [mask << block_size for mask in masks]
                masks[color] |= (1 << block_size) - 1
    return tuple(masks)


def check_partition(x, y, target, maximal):
    check(x & y == 0 and x | y == target, "disjoint exact cover", x, y, target)
    check(maximal[x] and maximal[y], "both masks maximal", x, y, target)


def addition_graph(ranks, maximal, width, *, disjoint=True, require_maximal=True):
    graph = set()
    for x, y in product(range(len(ranks)), repeat=2):
        union = x | y
        level = union.bit_length()
        if union != (1 << level) - 1:
            continue
        if disjoint and x & y:
            continue
        if require_maximal and not (maximal[x] and maximal[y]):
            continue
        graph.add((ranks[x], ranks[y], level))
    return graph


def check_addition(ranks, maximal, width, **filters):
    expected = {(i, j, i + j) for i in range(width + 1) for j in range(width - i + 1)}
    actual = addition_graph(ranks, maximal, width, **filters)
    check(actual == expected, "exact addition graph",
          sorted(actual - expected), sorted(expected - actual))
    return sorted(actual)


def rejects(obligation, operation):
    try:
        operation()
    except WitnessFailure as exc:
        data = exc.args[0]
        check(data[0] == obligation, "mutation rejected at the intended obligation", data)
        return list(data)
    raise WitnessFailure(("mutation escaped", obligation))


def main():
    tables = [laver_table(width) for width in range(1, 6)]
    compositions = [translation_composition(table) for table in tables]
    levels = []
    previous = None
    for width, (table, composition) in enumerate(zip(tables, compositions), 1):
        size = len(table)
        check(all(table[a][1] == (a + 1) % size for a in range(size)), "successor column", width)
        codes = code_chain(composition, width)
        ranks, maximal = check_masks(table, composition, codes, width)
        graph = check_addition(ranks, maximal, width)
        partitions = []
        for i, j, k in graph:
            x, y = maximal_partition(i, j)
            check_partition(x, y, (1 << k) - 1, maximal)
            check((ranks[x], ranks[y]) == (i, j), "partition rank", i, j, x, y)
            partitions.append([i, j, x, y])
        order = {
            "width": width,
            "size": size,
            "ld_triples": check_distributivity(table),
            "translation_evaluations": check_composition(table, composition),
            "idempotents_including_endpoint": codes,
            "row_one_period": 1 << ranks[(size - 1) ^ 1],
            "mask_count": size,
            "maximal_masks": [mask for mask in range(size) if maximal[mask]],
            "addition_triples": len(graph),
            "partition_witnesses": partitions,
            "table_sha256": hashlib.sha256(json.dumps(table, separators=(",", ":")).encode()).hexdigest(),
        }
        if previous is not None:
            smaller_table, smaller_composition, smaller_codes = previous
            order["table_reduction_pairs"] = check_projection(smaller_table, table)
            order["composition_reduction_pairs"] = check_projection(smaller_composition, composition)
            for a in range(size):
                projected = decode_mask(smaller_composition, smaller_codes, a % (size >> 1))
                check(projected == decode_mask(composition, codes, a) % (size >> 1),
                      "mask coherence", width, a)
            check([a % (size >> 1) for a in codes] == [*smaller_codes, 0],
                  "code coherence", width)
            order["coherent_mask_projections"] = size
        previous = table, composition, codes
        levels.append(order)
    observed_periods = [level["row_one_period"] for level in levels]
    check(observed_periods == [1, 2, 4, 4, 8], "classical row-one periods", observed_periods)

    table, composition, codes = tables[3], compositions[3], levels[3]["idempotents_including_endpoint"]
    ranks, maximal = check_masks(table, composition, codes, 4)
    corrupted = [row[:] for row in table]
    corrupted[1][1] ^= 1
    reversed_composition = [list(row) for row in zip(*composition)]
    faults = {
        "preview_period_vector": rejects("classical row-one periods", lambda: check(
            observed_periods == [1, 2, 4, 8, 8], "classical row-one periods", observed_periods)),
        "bad_table_cell": rejects("left distributivity", lambda: check_distributivity(corrupted)),
        "reversed_composition": rejects("represented composition graph", lambda: check_composition(table, reversed_composition)),
        "drop_high_membership_bit": rejects("mask membership probe", lambda: check_decoded_mask(
            decode_mask(composition, codes[:-1], 7), 8, 4, 7)),
        "overlapping_parts": rejects("disjoint exact cover", lambda: check_partition(1, 1, 1, maximal)),
        "contiguous_split": rejects("both masks maximal", lambda: check_partition(1, 14, 15, maximal)),
        "omit_disjointness": rejects("exact addition graph", lambda: check_addition(ranks, maximal, 4, disjoint=False)),
        "omit_maximality": rejects("exact addition graph", lambda: check_addition(ranks, maximal, 4, require_maximal=False)),
    }
    print(json.dumps({"levels": levels, "negative_controls": faults,
                      "claim_scope": "finite arithmetic witness with a Biane-based reconstructed partition"},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
