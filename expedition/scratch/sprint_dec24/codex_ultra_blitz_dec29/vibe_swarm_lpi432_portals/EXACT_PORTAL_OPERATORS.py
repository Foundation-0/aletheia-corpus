"""Zero-float exact-Q adversarial oracles for swarm lpi432-portals.

All mathematical assertions use integers or fractions.Fraction.  Radicals are
handled only by exact square certificates and math.isqrt.  The J3(O) checks
are finite rational witness checks, not a proof of the global supremum.
"""

import ast
import hashlib
import json
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path


EXPECTED_RESULT_SHA256 = "ee16abb2cac98866b36359eb1e778279fcdcbeeeca471679b6e692e07466e832"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def dot(x, y):
    require(len(x) == len(y), "dot dimension")
    return sum((a * b for a, b in zip(x, y, strict=True)), Q(0))


def norm2(x):
    return dot(x, x)


def transpose(a):
    require(a and all(len(row) == len(a[0]) for row in a), "rectangular matrix")
    return tuple(tuple(a[i][j] for i in range(len(a))) for j in range(len(a[0])))


def matmul(a, b):
    require(a and b and all(len(row) == len(a[0]) for row in a), "left matrix shape")
    require(all(len(row) == len(b[0]) for row in b), "right matrix shape")
    require(len(a[0]) == len(b), "matmul dimension")
    columns = transpose(b)
    return tuple(tuple(dot(row, column) for column in columns) for row in a)


def sqrt_q(value):
    """Return the nonnegative rational square root, or None if irrational."""
    require(value >= 0, "negative radical")
    numerator = isqrt(value.numerator)
    denominator = isqrt(value.denominator)
    if numerator * numerator != value.numerator:
        return None
    if denominator * denominator != value.denominator:
        return None
    return Q(numerator, denominator)


def polar_vector(dim):
    if dim == 1:
        return (Q(1),)
    if dim == 2:
        return (Q(3, 5), Q(4, 5))
    if dim == 3:
        return (Q(2, 3), Q(2, 3), Q(1, 3))
    if dim == 4:
        return (Q(1, 2), Q(1, 2), Q(1, 2), Q(1, 2))
    raise ValueError("unsupported polar dimension")


def polar_extend(u, v, p):
    """[U 1] diag(V,P) = [UV 1P], with ||P||=1 and rank-one added block."""
    require(u and v and len(v) == len(u[0]), "factor dimensions")
    require(norm2(p) == 1, "polar row not isometric")
    old_width = len(v[0])
    added_width = len(p)
    up = tuple(row + (Q(1),) for row in u)
    vp = tuple(row + (Q(0),) * added_width for row in v)
    vp += ((Q(0),) * old_width + tuple(p),)
    extended = matmul(up, vp)
    old_block = tuple(row[:old_width] for row in extended)
    added_block = tuple(row[old_width:] for row in extended)
    require(old_block == matmul(u, v), "polar old-block shock")
    require(added_block == tuple(tuple(p) for _ in range(len(u))), "polar column not constant")
    return old_block, added_block


def extended_logits(hidden, weights, eps, outgoing):
    """Append one hidden unit of activation eps and its outgoing weights."""
    old = matmul(hidden, weights)
    hidden_prime = tuple(row + (eps,) for row in hidden)
    weights_prime = tuple(weights) + (tuple(outgoing),)
    new = matmul(hidden_prime, weights_prime)
    shock = tuple(tuple(new[i][j] - old[i][j] for j in range(len(old[0])))
                  for i in range(len(old)))
    expected = tuple(tuple(eps * outgoing[j] for j in range(len(outgoing)))
                     for _ in range(len(hidden)))
    require(shock == expected, "outgoing shock formula")
    return old, new, shock


def check_polar_zero_shock():
    polar_cases = 0
    for n, k, width, added in ((1, 1, 1, 1), (2, 1, 3, 2), (3, 2, 2, 3),
                               (2, 3, 4, 4), (4, 2, 3, 2)):
        u = tuple(tuple(Q((i + 2 * j) % 5 - 2, i + j + 1) for j in range(k))
                  for i in range(n))
        v = tuple(tuple(Q((2 * i + j) % 7 - 3, i + 2 * j + 1) for j in range(width))
                  for i in range(k))
        p = polar_vector(added)
        old, added_block = polar_extend(u, v, p)
        require(old == matmul(u, v), "arbitrary-dimension old logits")
        require(added_block == tuple(tuple(p) for _ in range(n)), "rank-one polar block")
        polar_cases += 1

    logit_cases = 0
    breakdown_ratios = set()
    for n, hidden_dim, vocab in ((1, 1, 1), (2, 3, 4), (3, 2, 5), (4, 5, 3)):
        hidden = tuple(tuple(Q((i + j) % 5 - 2, i + j + 1) for j in range(hidden_dim))
                       for i in range(n))
        weights = tuple(tuple(Q((2 * i - j) % 7 - 3, i + 2 * j + 1) for j in range(vocab))
                        for i in range(hidden_dim))
        zero = tuple(Q(0) for _ in range(vocab))
        for eps in (Q(1, 1000), Q(-2, 7), Q(0)):
            old, new, shock = extended_logits(hidden, weights, eps, zero)
            require(new == old and all(x == 0 for row in shock for x in row),
                    "zero-outgoing zero shock")
            logit_cases += 1
        outgoing = tuple(Q((j % 3) + 1, 2) * (-1 if j % 2 else 1) for j in range(vocab))
        shocks = []
        for eps in (Q(1, 1000), Q(1, 1001)):
            old, new, shock = extended_logits(hidden, weights, eps, outgoing)
            require(new != old, "missing breakdown witness")
            shock_squared = sum((norm2(row) for row in shock), Q(0))
            require(shock_squared == Q(n) * eps ** 2 * norm2(outgoing),
                    "O(eps) squared-shock law")
            require(shock_squared > 0, "zero breakdown shock")
            shocks.append(shock_squared / eps ** 2)
        require(shocks[0] == shocks[1] == Q(n) * norm2(outgoing), "eps independence")
        breakdown_ratios.add(str(shocks[0]))
        logit_cases += 2
    return {"polar_cases": polar_cases, "logit_cases": logit_cases,
            "breakdown_ratio_count": len(breakdown_ratios), "field": "Q"}


def moments(values):
    require(values, "empty channel set")
    return sum(values, Q(0)) / Q(len(values))


def check_seebeck_faraday():
    cases = 0
    rms_rational = 0
    last_counterexample = ""
    for old_count, new_count in ((2, 4), (2, 3), (3, 5), (4, 8), (16, 36)):
        tension = tuple(Q(i + 1, 7) for i in range(old_count))
        velocity2 = tuple(Q((i % 3) + 1, 11) for i in range(old_count))
        silent = new_count - old_count
        tension_prime = tension + (Q(0),) * silent
        velocity2_prime = velocity2 + (Q(0),) * silent
        ratio = Q(old_count, new_count)
        t0, v0 = moments(tension), moments(velocity2)
        t1, v1 = moments(tension_prime), moments(velocity2_prime)
        require((t1, v1) == (ratio * t0, ratio * v0), "channel dilution law")
        a, b, theta = Q(3, 5), Q(2, 5), Q(1, 10)
        old_gate = a * t0 + b * v0 - theta
        corrected = (a / ratio, b / ratio, theta)
        new_gate = corrected[0] * t1 + corrected[1] * v1 - corrected[2]
        require(new_gate == old_gate, "compensated preactivation shock")
        uncompensated = a * t1 + b * v1 - theta
        difference = uncompensated - old_gate
        require(difference == (ratio - 1) * (a * t0 + b * v0),
                "uncompensated difference formula")
        require(difference != 0, "missing no-compensation counterexample")
        last_counterexample = str(difference)
        root = sqrt_q(ratio)
        if root is None:
            require(sqrt_q(Q(1) / ratio) is None, "false rational RMS compensation")
        else:
            b_rms = b / root
            require(b_rms ** 2 * v1 == b ** 2 * v0, "rational RMS compensation")
            rms_rational += 1
        cases += 1
    return {"cases": cases, "rms_rational_cases": rms_rational,
            "last_uncompensated_difference": last_counterexample}


def ridge_response(eigenvalue, wd_q):
    require(eigenvalue >= 0 and wd_q >= 0 and eigenvalue + wd_q > 0, "ridge domain")
    return eigenvalue / (eigenvalue + wd_q)


def gated_drift(vectors, gates):
    require(len(vectors) == len(gates) and vectors, "gate dimensions")
    dim = len(vectors[0])
    return tuple(sum((gates[k] * vectors[k][j] for k in range(len(vectors))), Q(0))
                 for j in range(dim))


def check_wmem_drift_snr():
    # Exact scale theorem: K -> wK is invisible iff wd_q -> w*wd_q,
    # apart from the degenerate cases w=1, wd_q=0, or eigenvalue=0.
    response_cases = 0
    for w in (1, 2, 3):
        for eigenvalue in (Q(0), Q(1, 3), Q(1)):
            for wd_q in (Q(0), Q(1, 5)):
                if eigenvalue + wd_q == 0:
                    continue
                base = ridge_response(eigenvalue, wd_q)
                scaled = ridge_response(w * eigenvalue, w * wd_q) if w * (eigenvalue + wd_q) > 0 else base
                unscaled = ridge_response(w * eigenvalue, wd_q) if w * eigenvalue + wd_q > 0 else base
                require(scaled == base, "scaled wd_q response invariance")
                degenerate = w == 1 or wd_q == 0 or eigenvalue == 0
                if degenerate:
                    require(unscaled == base, "false minimal failure condition")
                else:
                    difference = unscaled - base
                    expected = eigenvalue * wd_q * Q(w - 1) / ((w * eigenvalue + wd_q) * (eigenvalue + wd_q))
                    require(difference == expected and difference > 0,
                            "unscaled wd_q minimal failure")
                response_cases += 1

    # Two channels cancel drift at s^(0); opening one gate leaves delta at s^(K).
    dimension, pairs, sigma2 = 2, 8, Q(1, 16)
    signal = (Q(2), Q(0))
    delta = (Q(0), Q(1, 2))
    drift_vectors = ((Q(0), Q(1, 2)), (Q(0), Q(-1, 2)))
    drift0 = gated_drift(drift_vectors, (Q(1), Q(1)))
    drift_k = gated_drift(drift_vectors, (Q(1), Q(0)))
    require(drift0 == (Q(0), Q(0)) and drift_k == delta, "channel drift gating")
    require(dot(signal, delta) == 0, "nonorthogonal SNR fixture")
    rho = ridge_response(Q(3, 5), Q(1, 5))
    require(rho == Q(3, 4), "base salience response")
    s0 = tuple(rho * (signal[i] + drift0[i]) for i in range(dimension))
    sk = tuple(rho * (signal[i] + drift_k[i]) for i in range(dimension))
    noise2 = Q(dimension) * sigma2 / Q(pairs)
    snr0 = norm2(s0) / noise2
    snrk = norm2(sk) / noise2
    require(noise2 == Q(1, 64), "exact noise norm")
    require((snr0, snrk) == (Q(144), Q(153)), "exact rational SNR values")
    require(snrk - snr0 == norm2(tuple(rho * x for x in delta)) / noise2 == Q(9),
            "drift SNR separation increment")
    require(snrk / snr0 == Q(17, 16), "drift SNR separation ratio")
    plus = tuple(s0[i] + sk[i] for i in range(dimension))
    minus = tuple(s0[i] - sk[i] for i in range(dimension))
    require(norm2(plus) + norm2(minus) == 2 * norm2(s0) + 2 * norm2(sk),
            "SNR parallelogram bound")

    scaled_rho = ridge_response(Q(6, 5), Q(2, 5))
    unscaled_rho = ridge_response(Q(6, 5), Q(1, 5))
    require(scaled_rho == rho and unscaled_rho == Q(6, 7), "width response witnesses")
    unscaled_s0 = tuple(unscaled_rho * x for x in signal)
    unscaled_snr = norm2(unscaled_s0) / noise2
    require(unscaled_snr / snr0 == Q(64, 49) != Q(1), "unscaled-width SNR failure")
    return {"response_cases": response_cases, "snr0": str(snr0), "snrK": str(snrk),
            "separation_ratio": str(snrk / snr0), "unscaled_width_ratio": str(unscaled_snr / snr0),
            "minimal_failure": "w!=1 and wd_q>0 and eigenvalue>0"}


def normalize(weights):
    total = sum(weights, Q(0))
    require(total > 0, "posterior normalization")
    return tuple(x / total for x in weights)


def argmax(values):
    require(values, "empty argmax")
    return max(range(len(values)), key=lambda i: (values[i], -i))


def check_chiasm_ascertainment():
    pi = (Q(1, 2), Q(1, 3), Q(1, 6))
    survival = (Q(1, 2), Q(1, 4), Q(1, 8))
    conditional = (Q(1, 4), Q(1), Q(1))
    z = sum((pi[y] * survival[y] for y in range(3)), Q(0))
    require(z == Q(17, 48), "survival normalizer")
    survivor_prior = tuple(pi[y] * survival[y] / z for y in range(3))
    joint_likelihood = tuple(survival[y] * conditional[y] for y in range(3))
    correct = tuple(pi[y] * joint_likelihood[y] for y in range(3))
    survivor_conditional = tuple(survivor_prior[y] * conditional[y] for y in range(3))
    require(normalize(correct) == normalize(survivor_conditional) == (Q(3, 8), Q(1, 2), Q(1, 8)),
            "ascertainment-adjusted posterior")
    # This is the form actually used in ARCH X2: it is only a constant rescaling.
    for y in range(3):
        require(survivor_conditional[y] / correct[y] == Q(1) / z,
                "X2 mixed-likelihood ratio is not s_y/Z")
    # Genuine double charging uses survivor prior times the Joint likelihood.
    double = tuple(survivor_prior[y] * joint_likelihood[y] for y in range(3))
    for y in range(3):
        require(double[y] / correct[y] == survival[y] / z, "double-charge ratio")
    require(argmax(correct) == 1 and argmax(double) == 0, "double-charge argmax witness")
    require(normalize(double) == (Q(4, 7), Q(8, 21), Q(1, 21)), "double posterior")
    return {"survivor_normalizer": str(z), "correct_argmax": 1, "double_argmax": 0,
            "correct_posterior": tuple(map(str, normalize(correct))),
            "double_posterior": tuple(map(str, normalize(double))),
            "X2_mixed_form_ratio": str(Q(1) / z)}


C3 = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
K4 = ((0, 0), (0, 1), (1, 0), (1, 1))


def cyclic(rows, fixed=False):
    maps = C3[:1] if fixed else C3
    require(len(rows) == len(maps) and all(len(row) == 3 for row in rows), "C3 dimensions")
    result = [Q(0), Q(0), Q(0)]
    for mapping, row in zip(maps, rows, strict=True):
        mean = sum(row, Q(0)) / Q(3)
        for c in range(3):
            result[c] += (row[mapping[c]] - mean) / Q(len(maps))
    return tuple(result)


def antisym(rows):
    require(len(rows) == 4 and all(len(row) == 2 for row in rows), "K4 dimensions")
    delta = Q(0)
    for (order, label), (left, right) in zip(K4, rows, strict=True):
        sign = -1 if order ^ label else 1
        delta += sign * (left - right) / Q(4)
    return delta


def fixed_scores(row):
    require(len(row) == 3, "fixed row dimensions")
    mean = sum(row, Q(0)) / Q(3)
    return tuple(x - mean for x in row)


def score_margin(scores):
    choice = argmax(scores)
    other = max(scores[j] for j in range(len(scores)) if j != choice)
    return choice, scores[choice] - other


def gated_classify(rows, tau):
    choice, margin = score_margin(fixed_scores(rows[0]))
    if margin > tau:
        return "fixed", choice, margin
    return "cyclic", argmax(cyclic(rows)), margin


def check_prov_graph():
    for i in range(3):
        for j in range(3):
            rows = [[Q((r, k) == (i, j)) for k in range(3)] for r in range(3)]
            expected = tuple(Q(2 if (c + i) % 3 == j else -1, 9) for c in range(3))
            require(cyclic(rows) == expected, "C3 basis oracle")
    for i in range(4):
        for j in range(2):
            rows = [[Q((r, k) == (i, j)) for k in range(2)] for r in range(4)]
            expected = (1, -1, -1, 1)[i] * (1 if j == 0 else -1)
            require(antisym(rows) == Q(expected, 4), "K4 basis oracle")
            require(antisym(rows[2:] + rows[:2]) == -antisym(rows), "K4 swap antisymmetry")
    for z in range(-2, 3):
        signal = [Q(z + 7, 13), Q(2 * z - 11, 5), Q(-z, 17)]
        letters = [Q(13 ** 3 * z, 37), Q(z - 4, 7), Q(3 * z + 2, 101)]
        rows = [[signal[(k - r) % 3] + letters[k] + Q(z - r, 23) for k in range(3)]
                for r in range(3)]
        expected = tuple(v - sum(signal, Q(0)) / Q(3) for v in signal)
        require(cyclic(rows) == expected, "C3 additive-bias cancellation")
        signal2 = [Q(z + 7, 13), Q(2 * z - 11, 5)]
        letters2 = [Q(z - 4, 7), Q(3 * z + 2, 101)]
        pos = [Q(z + 4, 3), Q(7 - z, 19)]
        rows2 = [[signal2[k ^ swap ^ order] + pos[k ^ swap] + letters2[k] + Q(order + swap, 11)
                  for k in range(2)] for order in range(2) for swap in range(2)]
        require(antisym(rows2) == signal2[0] - signal2[1], "K4 additive-bias cancellation")
    rows = ((Q(10), Q(0), Q(0)), (Q(0), Q(0), Q(20)), (Q(20), Q(0), Q(0)))
    require(score_margin(fixed_scores(rows[0])) == (0, Q(10)), "fixed margin fixture")
    require(argmax(cyclic(rows)) == 1, "cyclic tournament fixture")
    require(gated_classify(rows, Q(1))[:2] == ("fixed", 0), "high-margin gate")
    require(gated_classify(rows, Q(10))[:2] == ("cyclic", 1), "strict margin boundary")
    require(gated_classify(rows, Q(11))[:2] == ("cyclic", 1), "low-margin fallback")
    # A high FIXED margin is not a correctness certificate: gold is cyclic class 1.
    require(gated_classify(rows, Q(1))[1] != 1, "missing margin-gate counterexample")
    return {"C3_basis": 9, "K4_basis": 8, "bias_cases": 5,
            "margin_counterexample": "fixed=0 gold=1 margin=10"}


def lower_bound_exponent(d, beta):
    require(d >= 7 and Q(0) < beta <= Q(1), "lower-bound domain")
    return min(Q(d - 1, 3), (Q(1) + beta) / beta)


def check_arxiv_normalization():
    beta = Q(1)
    require(lower_bound_exponent(7, beta) == Q(2), "d7 beta1 exponent")
    require(lower_bound_exponent(7, Q(1, 10)) == Q(2), "geometric exponent minimum")
    require(lower_bound_exponent(20, Q(1, 10)) == Q(19, 3), "smoothness exponent minimum")
    eps, L, delta = Q(1, 10), Q(4), Q(9)
    root_l, root_delta = sqrt_q(L), sqrt_q(delta)
    require(root_l == Q(2) and root_delta == Q(3), "normalization radicals")
    normalized_eps = eps / (root_l * root_delta)
    require(normalized_eps == Q(1, 60), "Lemma 2 normalized accuracy")
    scale = root_delta / root_l
    require(scale == Q(3, 2), "Lemma 2 spatial scale")
    require(scale / delta == Q(1, 6), "gradient rescaling")
    require(scale ** (Q(1) + beta) / delta == Q(1) / L, "Holder rescaling")
    require(Q(1) / delta == Q(1, 9), "initial-gap rescaling")
    corollary_factor = (root_l * root_delta / eps) ** lower_bound_exponent(7, beta)
    require(corollary_factor == Q(3600), "Corollary 8 exact factor")
    return {"normalized_epsilon": str(normalized_eps), "spatial_scale": str(scale),
            "exponent_d7_beta1": "2", "corollary_factor": str(corollary_factor)}


Z8 = (Q(0),) * 8


def oct_from(pairs):
    values = [Q(0)] * 8
    for index, value in pairs:
        values[index] = Q(value)
    return tuple(values)


def oadd(x, y):
    return tuple(x[i] + y[i] for i in range(8))


def osub(x, y):
    return tuple(x[i] - y[i] for i in range(8))


def osmul(r, x):
    return tuple(r * x[i] for i in range(8))


def oconj(x):
    return (x[0],) + tuple(-x[i] for i in range(1, 8))


def odot(x, y):
    return dot(x, y)


def onorm2(x):
    return dot(x, x)


def omul(x, y):
    return (
        x[0] * y[0] - sum((x[i] * y[i] for i in range(1, 8)), Q(0)),
        x[0] * y[1] + x[1] * y[0] + x[2] * y[3] - x[3] * y[2] + x[4] * y[5] - x[5] * y[4] + x[7] * y[6] - x[6] * y[7],
        x[0] * y[2] + x[2] * y[0] + x[3] * y[1] - x[1] * y[3] + x[4] * y[6] - x[6] * y[4] + x[5] * y[7] - x[7] * y[5],
        x[0] * y[3] + x[3] * y[0] + x[1] * y[2] - x[2] * y[1] + x[4] * y[7] - x[7] * y[4] + x[6] * y[5] - x[5] * y[6],
        x[0] * y[4] + x[4] * y[0] + x[5] * y[1] - x[1] * y[5] + x[6] * y[2] - x[2] * y[6] + x[7] * y[3] - x[3] * y[7],
        x[0] * y[5] + x[5] * y[0] + x[1] * y[4] - x[4] * y[1] + x[7] * y[2] - x[2] * y[7] + x[3] * y[6] - x[6] * y[3],
        x[0] * y[6] + x[6] * y[0] + x[1] * y[7] - x[7] * y[1] + x[2] * y[4] - x[4] * y[2] + x[5] * y[3] - x[3] * y[5],
        x[0] * y[7] + x[7] * y[0] + x[6] * y[1] - x[1] * y[6] + x[2] * y[5] - x[5] * y[2] + x[3] * y[4] - x[4] * y[3],
    )


def obasis(index):
    return tuple(Q(i == index) for i in range(8))


def j3(d1, d2, d3, x1, x2, x3):
    return (Q(d1), Q(d2), Q(d3), tuple(x1), tuple(x2), tuple(x3))


def jadd(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2],
            oadd(x[3], y[3]), oadd(x[4], y[4]), oadd(x[5], y[5]))


def jsub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2],
            osub(x[3], y[3]), osub(x[4], y[4]), osub(x[5], y[5]))


def jsmul(r, x):
    return (r * x[0], r * x[1], r * x[2], osmul(r, x[3]), osmul(r, x[4]), osmul(r, x[5]))


def jmul(x, y):
    half = Q(1, 2)
    d1 = x[0] * y[0] + odot(x[5], y[5]) + odot(x[4], y[4])
    d2 = x[1] * y[1] + odot(x[5], y[5]) + odot(x[3], y[3])
    d3 = x[2] * y[2] + odot(x[4], y[4]) + odot(x[3], y[3])
    x1 = osmul(half, oadd(oadd(osmul(x[1] + x[2], y[3]), osmul(y[1] + y[2], x[3])),
                          oconj(oadd(omul(x[4], y[5]), omul(y[4], x[5])))))
    x2 = osmul(half, oadd(oadd(osmul(x[2] + x[0], y[4]), osmul(y[2] + y[0], x[4])),
                          oconj(oadd(omul(x[5], y[3]), omul(y[5], x[3])))))
    x3 = osmul(half, oadd(oadd(osmul(x[0] + x[1], y[5]), osmul(y[0] + y[1], x[5])),
                          oconj(oadd(omul(x[3], y[4]), omul(y[3], x[4])))))
    return (d1, d2, d3, x1, x2, x3)


def jsq(x):
    return jmul(x, x)


def jtr(x):
    return x[0] + x[1] + x[2]


def jip(x, y):
    return jtr(jmul(x, y))


def jquadrep(p, x):
    return jsub(jsmul(Q(2), jmul(p, jmul(p, x))), jmul(jsq(p), x))


def jqop(a, b, c):
    ucab = jquadrep(c, jmul(a, b))
    left = jquadrep(b, jquadrep(a, ucab))
    right = jquadrep(a, jquadrep(b, ucab))
    return jip(c, jsub(left, right))


def glennie_a():
    return j3(0, 0, 0, oct_from(((0, Q(4, 5)),)), Z8, oct_from(((1, Q(3, 5)),)))


def glennie_b():
    return j3(0, 0, 0, Z8, oct_from(((0, Q(4, 5)),)), oct_from(((2, Q(3, 5)),)))


def glennie_c(c, s):
    return j3(0, 0, 0,
              oct_from(((3, Q(2, 3) * c), (4, Q(2, 3) * s))),
              oct_from(((2, Q(2, 3)),)),
              oct_from(((0, Q(1, 3)),)))


def check_octonion_j3o():
    e1, e2, e4, e7 = (obasis(i) for i in (1, 2, 4, 7))
    associator = osub(omul(omul(e1, e4), e2), omul(e1, omul(e4, e2)))
    require(associator == osmul(Q(-2), e7), "octonion associator witness")
    x = oct_from(tuple((i, Q(i + 1, i + 2)) for i in range(8)))
    y = oct_from(tuple((i, Q((2 * i) % 5 - 2, i + 3)) for i in range(8)))
    require(onorm2(omul(x, y)) == onorm2(x) * onorm2(y), "eight-square identity")
    a, b = glennie_a(), glennie_b()
    expected_ab = j3(0, 0, 0, oct_from(((1, Q(-6, 25)),)),
                     oct_from(((2, Q(-6, 25)),)), oct_from(((0, Q(8, 25)),)))
    require(jmul(a, b) == expected_ab, "J3(O) Glennie AB product")
    require(jmul(a, jsq(a)) == a and jmul(b, jsq(b)) == b, "A/B spin-1")
    circle = ((Q(1), Q(0)), (Q(0), Q(1)), (Q(0), Q(-1)),
              (Q(3, 5), Q(4, 5)), (Q(3, 5), Q(-4, 5)),
              (Q(5, 13), Q(12, 13)), (Q(12, 13), Q(5, 13)))
    values = []
    for index, (c, s) in enumerate(circle):
        require(c * c + s * s == 1, "rational circle point")
        observable = glennie_c(c, s)
        require(jmul(observable, jsq(observable)) == observable, "C spin-1")
        value = jqop(a, b, observable)
        expected = Q(1408, 15625) * s ** 2
        require(value == expected, "J3(O) exact mixing law")
        require(abs(value) <= Q(4, 27), "small-case 4/27 bound")
        if index < 3:
            require(jqop(b, a, observable) == -value, "Glennie A/B antisymmetry")
        values.append(value)
    require(max(map(abs, values)) == Q(1408, 15625), "rational witness maximum")
    require(Q(1408, 15625) < Q(4, 27), "witness family does not attain 4/27")
    require(Q(4, 27) - Q(1408, 15625) == Q(24484, 421875), "attainment gap arithmetic")
    return {"rational_spin1_triples": len(circle), "antisymmetry_cases": 3,
            "max_abs_Q": str(max(map(abs, values))), "bound": "4/27",
            "global_J3O_supremum": "UNPROVED"}


def family_q(a1, a2, b1, b2, c1, c2, c3):
    return 2 * a1 ** 2 * a2 * b1 * b2 * c1 ** 2 * (b2 * c2 + b1 * c3)


def check_glennie_family_obstruction():
    a_points = ((Q(1), Q(0)), (Q(0), Q(1)), (Q(3, 5), Q(4, 5)), (Q(5, 13), Q(12, 13)))
    b_points = a_points
    c_points = ((Q(1), Q(0), Q(0)), (Q(0), Q(1), Q(0)), (Q(0), Q(0), Q(1)),
                (Q(2, 3), Q(2, 3), Q(1, 3)), (Q(1, 3), Q(2, 3), Q(2, 3)),
                (Q(2, 7), Q(3, 7), Q(6, 7)))
    cases = 0
    for a1, a2 in a_points:
        require(a1 ** 2 + a2 ** 2 == 1, "a unit sphere")
        x = a1 ** 2
        residual_a = Q(4, 27) - a1 ** 4 * a2 ** 2
        require(residual_a == (3 * x - 2) ** 2 * (3 * x + 1) / Q(27) >= 0,
                "A SOS certificate")
        for b1, b2 in b_points:
            require(b1 ** 2 + b2 ** 2 == 1, "b unit sphere")
            residual_b = Q(1, 4) - b1 ** 2 * b2 ** 2
            require(residual_b == (b1 ** 2 - Q(1, 2)) ** 2 >= 0, "B SOS certificate")
            for c1, c2, c3 in c_points:
                require(c1 ** 2 + c2 ** 2 + c3 ** 2 == 1, "c unit sphere")
                cross = b2 * c2 + b1 * c3
                other = b2 * c3 - b1 * c2
                require(cross ** 2 + other ** 2 == (b1 ** 2 + b2 ** 2) * (c2 ** 2 + c3 ** 2),
                        "Cauchy Lagrange identity")
                require(cross ** 2 <= 1 - c1 ** 2, "cross bound")
                y = c1 ** 2
                residual_c = Q(4, 27) - c1 ** 4 * (1 - c1 ** 2)
                require(residual_c == (3 * y - 2) ** 2 * (3 * y + 1) / Q(27) >= 0,
                        "C SOS certificate")
                afactor = a1 ** 4 * a2 ** 2
                bfactor = b1 ** 2 * b2 ** 2
                cfactor = c1 ** 4 * cross ** 2
                require(afactor <= Q(4, 27) and bfactor <= Q(1, 4) and cfactor <= Q(4, 27),
                        "family factor bounds")
                value = family_q(a1, a2, b1, b2, c1, c2, c3)
                require(value ** 2 == 4 * afactor * bfactor * cfactor, "family square factorization")
                require(value ** 2 <= Q(4, 27) ** 2, "family 4/27 obstruction")
                cases += 1
    # Exact radical attainment certificate: all roots are nonnegative; only squares enter Q^2.
    a1sq, a2sq = Q(2, 3), Q(1, 3)
    b1sq, b2sq = Q(1, 2), Q(1, 2)
    c1sq, c2sq, c3sq = Q(2, 3), Q(1, 6), Q(1, 6)
    require(a1sq + a2sq == 1 and b1sq + b2sq == 1 and c1sq + c2sq + c3sq == 1,
            "algebraic witness unit spheres")
    require(b2sq * c2sq == b1sq * c3sq == Q(1, 12), "equal positive cross terms")
    cross_sq = Q(1, 3)
    require(cross_sq == 4 * Q(1, 12), "cross radical square")
    attainment_squared = 4 * a1sq ** 2 * a2sq * b1sq * b2sq * c1sq ** 2 * cross_sq
    require(attainment_squared == Q(4, 27) ** 2, "algebraic attainment square")
    require(min(a1sq, a2sq, b1sq, b2sq, c1sq, c2sq, c3sq, cross_sq) > 0,
            "attainment sign certificate")
    return {"rational_family_cases": cases, "family_bound": "4/27",
            "algebraic_attainment": "4/27", "rational_mixing_max": "1408/15625",
            "scope": "family certificate; global J3(O) supremum unproved"}


def check_source_hygiene():
    source = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(source, filename=__file__)
    float_literals = [node for node in ast.walk(tree)
                      if isinstance(node, ast.Constant) and type(node.value) is float]
    bare_asserts = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
    require(not float_literals, "float literal in exact oracle")
    require(not bare_asserts, "bare assert in exact oracle")
    return {"float_literals": 0, "bare_asserts": 0, "registered_checks": len(EXPECTED_CHECKS)}


EXPECTED_CHECKS = (
    "Z_source_hygiene",
    "A_polar_rank1_zero_shock",
    "B_seebeck_faraday_compensation",
    "C_wmem_drift_snr",
    "D_chiasm_ascertainment",
    "D_prov_graph_c3_k4_margin",
    "D_arxiv_normalization",
    "E_octonion_j3o_rational_witnesses",
    "E_glennie_family_obstruction",
)

CHECKS = {
    "Z_source_hygiene": check_source_hygiene,
    "A_polar_rank1_zero_shock": check_polar_zero_shock,
    "B_seebeck_faraday_compensation": check_seebeck_faraday,
    "C_wmem_drift_snr": check_wmem_drift_snr,
    "D_chiasm_ascertainment": check_chiasm_ascertainment,
    "D_prov_graph_c3_k4_margin": check_prov_graph,
    "D_arxiv_normalization": check_arxiv_normalization,
    "E_octonion_j3o_rational_witnesses": check_octonion_j3o,
    "E_glennie_family_obstruction": check_glennie_family_obstruction,
}


def main():
    if tuple(CHECKS) != EXPECTED_CHECKS:
        raise ValueError("EXPECTED_CHECKS registry mismatch")
    results = []
    for name in EXPECTED_CHECKS:
        value = CHECKS[name]()
        results.append((name, value))
        print("PASS " + name + " " + canonical(value))
    digest = hashlib.sha256(canonical(results).encode("utf-8")).hexdigest()
    if EXPECTED_RESULT_SHA256:
        require(digest == EXPECTED_RESULT_SHA256, "exact result digest mismatch")
    print("PASS SUMMARY checks=" + str(len(results)) + " result_sha256=" + digest)


if __name__ == "__main__":
    main()
