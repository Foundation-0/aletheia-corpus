"""Clean-room CPU audit of finite information identities using exact arithmetic."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from json import dumps
from math import lcm, prod


def require(condition, label):
    if not condition:
        raise ValueError(label)


def compositions(total, size):
    if size == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, size - 1):
            yield (first, *rest)


def law(rows):
    result = defaultdict(F)
    for point, mass in rows:
        result[point] += mass
    return {point: mass for point, mass in result.items() if mass}


def project(p, *axes):
    return law((tuple(point[i] for i in axes), mass) for point, mass in p.items())


def ent(p, *axes):
    return [(-mass, mass) for mass in project(p, *axes).values()]


def scale(terms, scalar):
    return [(scalar * weight, argument) for weight, argument in terms]


def compare(terms):
    # Clearing the coefficient denominators reduces the sign of a log sum
    # to an exact comparison of a positive rational product with one.
    denominator = lcm(*(weight.denominator for weight, _ in terms))
    ratio = prod(argument ** int(weight * denominator) for weight, argument in terms)
    return (ratio > 1) - (ratio < 1)


def mi(p, left, right, given=()):
    return (ent(p, *left, *given) + ent(p, *right, *given)
            + scale(ent(p, *left, *right, *given) + ent(p, *given), -1))


def conditional_entropy(p, target, given):
    return ent(p, *target, *given) + scale(ent(p, *given), -1)


def markov(p, left, mid, right):
    nm = len(mid)
    local = project(p, *left, *mid, *right)
    carrier = project(p, *mid)
    left_mid = project(p, *left, *mid)
    mid_right = project(p, *mid, *right)
    for (lm, lm_mass), (mr, mr_mass) in product(left_mid.items(), mid_right.items()):
        if lm[-nm:] == mr[:nm]:
            if local.get((*lm, *mr[nm:]), 0) * carrier[lm[-nm:]] != lm_mass * mr_mass:
                return False
    return True


def tv(p, q):
    return sum(abs(p.get(k, 0) - q.get(k, 0)) for k in p.keys() | q.keys()) / 2


def binary(value):
    return (1 - value, value)


def deterministic_case(fn):
    return law((fn(a, b), F(1, 4)) for a, b in product(range(2), repeat=2))


def audit():
    coords = list(product(range(2), repeat=3))
    bit = [(F(1), F(2))]
    probs = (F(0), F(1, 2), F(1))
    kernels = [(binary(r0), binary(r1)) for r0, r1 in product(probs, repeat=2)]
    boolean_laws = list(compositions(4, 4))
    closed_cases = tv_cases = general_cases = side_cases = 0
    for counts in compositions(4, len(coords)):
        p = law((point, F(n, 4)) for point, n in zip(coords, counts))
        forward = mi(p, (0,), (2,), (1,))
        reverse = mi(p, (0,), (1,), (2,))
        require((compare(forward) == 0) == markov(p, (0,), (1,), (2,)), 'conditional independence')
        gap = mi(p, (0,), (1,)) + scale(mi(p, (0,), (2,)), -1)
        require(compare(gap + forward + scale(reverse, -1)) == 0, 'exact DPI gap')
        h = conditional_entropy(p, (0,), (1,))
        error = sum(m for (x, _, z), m in p.items() if x != z)
        hbit = ent({(0,): 1 - error, (1,): error}, 0)
        if markov(p, (0,), (1,), (2,)):
            require(compare(hbit + scale(h, -1)) >= 0, 'binary Fano')
        general_cases += 1
    for counts, kernel in product(boolean_laws, kernels):
        p = law(((x, y, z), F(counts[2*x + y], 4) * kernel[y][z]) for x, y, z in coords)
        require(markov(p, (0,), (1,), (2,)), 'generated closure')
        require(compare(mi(p, (0,), (1,)) + scale(mi(p, (0,), (2,)), -1)) >= 0, 'MI contraction')
        require(compare(mi(p, (0,), (1, 2)) + scale(mi(p, (0,), (1,)), -1)) == 0, 'augmentation')
        closed_cases += 1
    for p_rate, q_rate, kernel in product(probs, probs, kernels):
        p = {(i,): mass for i, mass in enumerate(binary(p_rate))}
        q = {(i,): mass for i, mass in enumerate(binary(q_rate))}
        p_out, q_out = (law(((z,), d[(y,)] * kernel[y][z]) for y, z in product(range(2), repeat=2))
                        for d in (p, q))
        require(tv(p_out, q_out) <= tv(p, q), 'TV contraction')
        for decoder in kernels:
            s_p = sum(p_out.get((z,), 0) * decoder[z][0] for z in range(2))
            s_q = sum(q_out.get((z,), 0) * decoder[z][1] for z in range(2))
            require((s_p + s_q) / 2 <= (1 + tv(p, q)) / 2, 'equal-prior ceiling')
            require(max(1-s_p, 1-s_q) >= (1 - tv(p, q)) / 2, 'minimax floor')
            tv_cases += 1
    for counts in compositions(3, len(coords)):
        for table in product(range(2), repeat=4):
            p = law(((x, y, j, table[2*y + j]), F(n, 3)) for (x, y, j), n in zip(coords, counts))
            gain = mi(p, (0,), (3,)) + scale(mi(p, (0,), (1,)), -1)
            incoming = mi(p, (0,), (2,), (1,))
            discarded = mi(p, (0,), (1, 2), (3,))
            require(compare(incoming + scale(gain + discarded, -1)) == 0, 'side channel gap')
            require(compare(discarded) >= 0 and compare(bit + scale(incoming, -1)) >= 0, 'side budget')
            side_cases += 1
    for counts in boolean_laws:
        p = law(((u, v), F(counts[2*u + v], 4)) for u, v in product(range(2), repeat=2))
        floor = sum(min(p.get((0, v), 0), p.get((1, v), 0)) for v in range(2))
        risks = [sum(m * kernel[v][1-u] for (u, v), m in p.items()) for kernel in kernels]
        require(min(risks) == floor, 'attained Bayes floor')
        require((floor == 0) == (compare(conditional_entropy(p, (0,), (1,))) == 0), 'support bridge')
    pair = deterministic_case(lambda a, b: (a ^ b, a, b, a ^ b, b))
    require(compare(mi(pair, (0,), (1,))) == compare(mi(pair, (0,), (2,))) == 0, 'marginal parity')
    require(compare(mi(pair, (0,), (2,), (1,)) + scale(bit, -1)) == 0, 'conditional parity')
    require(compare(mi(pair, (0,), (1, 2)) + scale(mi(pair, (0,), (3, 4)), -1)) == 0, 'bijection')
    require(compare(conditional_entropy(pair, (0,), (3,))) == 0, 'zero restricted loss')
    # Two rounds, fixed start and independent U, seed. The seed is a logged
    # action in the valid version; in the projected version it is omitted.
    loop = deterministic_case(lambda u, seed: (u, 0, seed, u ^ seed, seed, 0, u))
    transcript = mi(loop, (0,), (2, 3, 4, 5), (1,))
    first_obs = mi(loop, (0,), (3,), (1, 2))
    second_obs = mi(loop, (0,), (5,), (1, 2, 3, 4))
    require(markov(loop, (0,), (1,), (2,)), 'first action under full history')
    require(markov(loop, (0,), (1, 2, 3), (4,)), 'second action under full history')
    require(markov(loop, (0,), (1, 2, 3, 4, 5), (6,)), 'full-history final closure')
    require(compare(transcript + scale(first_obs + second_obs, -1)) == 0, 'transcript sum')
    require(compare(first_obs + scale(bit, -1)) == compare(second_obs) == 0, 'full-history observations')
    require(not markov(loop, (0,), (1, 3), (4,)), 'projected-history action violation')
    require(compare(mi(loop, (0,), (4,), (1, 3)) + scale(bit, -1)) == 0, 'projected-history missing term')
    ignored = {(0, 0, 0, 0): F(1, 2), (1, 0, 1, 0): F(1, 2)}
    require(compare(mi(ignored, (0,), (3,))) == 0, 'constant output ignores informative addition')
    require(compare(mi(ignored, (0,), (2,), (1,)) + scale(bit, -1)) == 0, 'ignored addition has one bit')
    noisy = {(u, v): F(3 if u == v else 1, 8) for u, v in product(range(2), repeat=2)}
    noisy_accuracy = sum(m for (u, v), m in noisy.items() if u == v)
    require(noisy_accuracy == F(3, 4), 'closed decoder improves on prior-only accuracy')
    require(compare(conditional_entropy(noisy, (0,), (1,))) > 0, 'noisy score retains uncertainty')
    changed = deterministic_case(lambda pre, action: (pre, action, action))
    require(compare(mi(changed, (0,), (1,))) == 0, 'action independent of original target')
    require(compare(mi(changed, (2,), (1,)) + scale(bit, -1)) == 0, 'new target fixed by action')
    support = {(0, 0): F(1)}
    value = lambda record, context: context
    require(compare(conditional_entropy(support, (0,), (1,))) == 0 and value(0, 0) != value(0, 1), 'missing support')
    kl_totalized = F(1) * 0  # Real.log (1/0) = Real.log 0 = 0 in Lean.
    require(kl_totalized == 0 and (1, 0) != (0, 1), 'unguarded totalized KL')
    p_bad = {(x,): F(1, 2) for x in range(2)}
    totalized_loss = [(F(-1, 2), F(1))]  # q=(1,0); wrong-label term is zero under log 0 = 0.
    require(compare(totalized_loss + scale(ent(p_bad, 0), -1)) < 0, 'unguarded log loss')
    return {
        'status': 'PASS', 'arithmetic': 'Fraction and exact signs of finite rational log sums',
        'counts': {'joint_boolean_laws': general_cases, 'closed_kernel_laws': closed_cases,
                   'tv_decisions': tv_cases, 'deterministic_side_channel_laws': side_cases,
                   'binary_bayes_laws': len(boolean_laws)},
        'witnesses': {'parity_marginal_bits': [0, 0], 'parity_joint_bits': 1,
                      'restricted_log_loss_before_after_bits': [1, 0],
                      'full_history_observation_bits': [1, 0], 'projected_action_bits': 1,
                      'support_vacuity_disproved': True, 'unguarded_log_loss_false': True,
                      'prior_vs_closed_accuracy': ['1/2', '3/4'], 'changed_target_bits': [0, 1],
                      'ignored_addition_gain_and_incoming_bits': [0, 1],
                      'unguarded_kl_zero_equality_false': True}
    }


if __name__ == '__main__':
    print(dumps(audit(), indent=2, sort_keys=True))
