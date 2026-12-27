"""Independent adversarial inputs and exact arithmetic checks for mutation_tests."""
import hashlib
import json
from fractions import Fraction as F
from itertools import permutations, product

SV, MB = "seismic_survival", "seismic_modal_blindness"
VC, BF = "vertical_collapse_bracket", "bridge_flutter"
BAD, FAIL, BIND = "SCHEMA_REJECT", "MATH_REJECT", "BINDING_MISMATCH"


def cases(files):
    """Yield (description, benchmark, bytes as text, shipped status, no-hash status)."""
    raw = files[SV]
    tau = '"tau":"' + json.loads(raw)["witness"]["tau"] + '"'
    for token in ("1e0", "-1E-9", "1e999999999", "-Infinity", "Inf", "-NaN",
                  "-0", "null", "false", "9" * 105):
        yield ("numeric token " + token[:16], SV, raw.replace(tau, '"tau":' + token), BAD, BAD)
    for z in ("1_1/2", "1/ 2", "1 /2", " 1", "1\n", "+1", "-0", "01", "1/1", "1/01",
              "1/-2", "1.0", "3.4e-3", "1e999999999", "NaN", "Inf", "\u0661/2",
              "8" * 81, "1/" + "9" * 81):
        yield ("rational " + ascii(z)[:20], SV, raw.replace(tau, '"tau":' + json.dumps(z)), BAD, BAD)
    for key, extra in [('"kb":', '"kb":[],'), ('"alpha":', '"\\u0061lpha":"0",'),
                       ('"P":', '"P":null,'), ('"tau":', '"t\\u0061u":true,')]:
        yield ("nested duplicate " + key, SV, raw.replace(key, extra + key, 1), BAD, BAD)
    for name, old, new in [(MB, '"amp":', '"amp":0,"amp":'), (BF, '"U_hi":', '"U_hi":0,"U_hi":'),
                           (VC, '"order":10', '"order":1e1'), (MB, '"exp10":50', '"exp10":50.0'),
                           (BF, '"nu":"1201/1000000"', '"nu":-1e999999999')]:
        yield ("nested token " + new, name, files[name].replace(old, new, 1), BAD, BAD)
    yield ("non-ASCII input", SV, raw.replace("tau", "ta\u00fa"), BAD, BAD)
    yield ("valid deeply nested value", SV, raw.replace(tau, '"tau":' + "[" * 20 + "1" + "]" * 20), BAD, BAD)

    def alter(name, label, path, value, status=FAIL):
        obj = json.loads(files[name])
        target = obj
        for key in path[:-1]:
            target = target[key]
        key = path[-1]
        target[key] = value(target[key]) if callable(value) else value
        if path[0] == "statement":
            encoded = json.dumps(obj["statement"], separators=(",", ":"), sort_keys=True).encode()
            obj["statement_sha256"] = hashlib.sha256(encoded).hexdigest()
        text = json.dumps(obj, separators=(",", ":"), sort_keys=True)
        if json.loads(text) == json.loads(files[name]):
            raise ValueError("unchanged mutation " + label)
        return label, name, text, BIND if path[0] == "statement" else status, status

    s, w = "statement", "witness"
    for key in ("cb", "kb", "cs", "ks"):
        yield alter(SV, "reverse " + key + " corners", [s, "params", key], lambda pair: pair[::-1])
    yield alter(SV, "swap damping ranges", [s, "params"], lambda p: dict(p, cs=p["cb"], cb=p["cs"]))
    yield alter(SV, "next acceleration thousandth", [s, "a_bar"], "757/1000")
    yield alter(SV, "weaker valid acceleration", [s, "a_bar"], "1/2", BIND)
    yield alter(SV, "drift equal to collapse", [s, "drift_cert"], "1/10")
    yield alter(SV, "zero multiplier", [w, "tau"], "0")
    yield alter(SV, "negative multiplier", [w, "tau"], "-11521/25000")
    yield alter(SV, "negative first pivot", [w, "P", 0, 0], "-1")
    yield alter(SV, "ragged matrix", [w, "P", 3], lambda row: row[:-1], BAD)
    yield alter(MB, "less than twice collapse", [s, "nonlinear_drift_exceeds"], "1/5")
    yield alter(MB, "reversed pulse polarity", [s, "pulse", 1, "amp"], "2")
    yield alter(MB, "lobe starts inside a step", [s, "pulse", 1, "t0"], "81/100")
    yield alter(MB, "overlapping lobes", [s, "pulse", 1, "t0"], "79/100")
    yield alter(MB, "empty pulse", [s, "pulse"], [], BAD)
    yield alter(MB, "inverted enclosure", [w, "nonlinear", "steps", 0, 0], 10**50)
    yield alter(MB, "zero step", [w, "nonlinear", "h"], "0")
    yield alter(MB, "huge scale", [w, "nonlinear", "exp10"], 999999999, BAD)
    yield alter(MB, "boolean order", [w, "nonlinear", "order"], False, BAD)
    yield alter(MB, "null interval endpoint", [w, "nonlinear", "steps", 1, 0], None, BAD)
    yield alter(MB, "tail fits 0.12 but exceeds reported peak", [w, "linear_first_order", "P_tail"],
                lambda m: [[str(F(x) / 2) for x in row] for row in m])
    yield alter(VC, "reverse resistance corners", [s, "params", "resistance"], lambda pair: pair[::-1])
    yield alter(VC, "collapse comparison cap", [s, "comparison_cap"], "1/10")
    yield alter(VC, "cosine hypothesis", [s, "params", "K"], "125")
    yield alter(VC, "unreachable lower fall", [s, "unsafe_max", "tau"], "1/2")
    yield alter(VC, "inverted unsafe rectangle", [s, "unsafe_max", "ecc"], "29/100")
    yield alter(VC, "larger valid gap", [s, "roof_clearance"], "4", BIND)
    yield alter(VC, "tilt threshold just above endpoint", [s, "theta_topple"], "1001/10000")
    yield alter(VC, "negative angular rate endpoint", [w, "unsafe", "fall", "steps", -1],
                lambda r: r[:10] + [-r[11], -r[10]] + r[12:])
    yield alter(VC, "empty held phase", [w, "unsafe", "held", "steps"], [], BAD)
    yield alter(BF, "swap speed cells", [w, "cover_bare"], lambda a: [a[1], a[0]] + a[2:])
    yield alter(BF, "overlap speed cells", [w, "cover_bare", 1, "U_lo"], "4")
    yield alter(BF, "zero wind cell width", [w, "cover_tmd", 0, "U_hi"], "0")
    yield alter(BF, "wrong initial box corner", [s, "initial_box", "alphadot"], "1/25")
    yield alter(BF, "weaker valid decay", [s, "decay_rate"], "1/4000", BIND)
    yield alter(BF, "zero growth", [w, "chetaev", "nu"], "0")
    yield alter(BF, "insufficient deadline growth", [w, "chetaev", "nu"], "1/1000000")
    yield alter(BF, "excess growth", [w, "chetaev", "nu"], "1/20")
    yield alter(BF, "gust level on rate boundary", [s, "gust", "alphadot_exceeds"], "1/25")
    yield alter(BF, "gust ends one step early", [w, "gust_tube", "steps"], lambda rows: rows[:-1])


def primitives(checker):
    """Independent finite oracles. These are controls, never mutation kills."""
    count = 0

    def require(ok):
        nonlocal count
        if not ok:
            raise ValueError("arithmetic control failed at index %d" % count)
        count += 1

    for digits in (24, 30, 36, 112):
        K = checker.Kernel(digits)
        for i in range(-16, 17):
            x = F(i, 16)
            for start, enclosure in enumerate(reversed(K.sin_cos(K.make(x)))):
                term = x if start else F(1)
                total = term
                for j in range(start + 2, 102, 2):
                    term *= -x * x / (j * (j - 1))
                    total += term
                require(enclosure[0] <= min(total, total - term) * K.S and
                        max(total, total - term) * K.S <= enclosure[1])
        sine, cosine = K.sin_cos(K.make(F(-3, 4), F(1, 2)))
        require(cosine[1] == K.S and sine[0] < 0 < sine[1])
    K = checker.Kernel(10)
    for a, b in product(range(-6, 7), range(1, 8)):
        x, y = F(a, 7), F(b, 9)
        for result, value in [(K.quotient(K.make(x), K.make(y)), x / y),
                              (K.times_q(K.make(y), x), x * y),
                              (K.dot([K.make(x)], [K.make(y)]), x * y)]:
            require(result[0] <= value * K.S <= result[1])
    for amp in (F(-3), F(3)):
        field = checker.quake_factory([(F(0), F(1), amp)])
        rng = field(K, F(1, 4), F(1, 2), True)
        for i in range(5, 16):
            t = F(i, 20)
            for interval, value in zip(rng, (4 * amp * t * (1 - t), 4 * amp * (1 - 2 * t), -4 * amp)):
                require(interval[0] <= K.S * value <= interval[1])

    def det(m, n):
        def term(perm):
            sign = (-1) ** sum(a > b for i, a in enumerate(perm) for b in perm[i + 1:])
            for j, col in enumerate(perm):
                sign *= m[j][col]
            return sign
        return sum(term(p) for p in permutations(range(n)))

    for a, b, d in product(range(-2, 4), repeat=3):
        m = [[F(a), F(b, 3), F(1, 2)], [F(b, 3), F(d), F(-1, 4)], [F(1, 2), F(-1, 4), F(2)]]
        require(checker.positive_definite(m) == all(det(m, j) > 0 for j in (1, 2, 3)))
    require(not checker.extent_below([[F(4)]], 0, F(1, 2)))
    require(not checker.positive_definite([]))
    require(not checker.positive_definite([[1, 0], [1, 1]]))
    return count


def replay_without_hashes():
    """Cross-check all leading minors by expanding permutations, with no digest."""
    import sys
    from math import lcm
    from pathlib import Path
    root = Path(__file__).resolve().parent
    sys.path.insert(0, str(root))
    import check_struct_certificate as verifier

    original = verifier.positive_definite
    matrices = minors = 0

    def cross_check(matrix):
        nonlocal matrices, minors
        # Clear each row independently. Accumulate signed products by the
        # set of occupied columns, extending each partial permutation once.
        partial = {0: 1}
        for i, row in enumerate(matrix):
            scale = lcm(*(x.denominator for x in row))
            entries = [int(x * scale) for x in row]
            more = {}
            for mask, weight in partial.items():
                for j, value in enumerate(entries):
                    bit = 1 << j
                    if not mask & bit:
                        inversions = bin(mask >> (j + 1)).count("1")
                        key = mask | bit
                        more[key] = more.get(key, 0) + (-1) ** inversions * weight * value
            if more[(1 << (i + 1)) - 1] <= 0:
                raise ValueError("nonpositive leading minor")
            partial = more
            minors += 1
        matrices += 1
        return original(matrix)

    verifier.positive_definite = cross_check
    try:
        for name in (SV, MB, VC, BF):
            text = (root / "certificates" / (name + ".json")).read_text(encoding="ascii")
            report = verifier.verify_text(text, name, check_hash=False)
            if report["status"] != "ACCEPT" or report["statement_sha256"] is not None:
                raise ValueError((name, report))
    finally:
        verifier.positive_definite = original
    if (matrices, minors) != (347, 1860):
        raise ValueError("unexpected matrix coverage")
    print("Hash-free replay 4/4, %d matrices, %d positive leading minors" % (matrices, minors))


if __name__ == "__main__":
    replay_without_hashes()
