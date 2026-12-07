#!/usr/bin/env python3
"""Reset algebra: a rational reference calculation and a paired float experiment."""

import argparse
from fractions import Fraction
import json
import math
import os
import random
import sys


# Rational reference. Coordinates are physical coordinates, not Walsh indices.
# The experiment below does not use this representation, data, or update code.
Q = Fraction


def _law(ok, code):
    if not ok:
        raise ValueError(code)


def _qmatrix(entry):
    return tuple(tuple(Q(entry(i, j)) for j in range(8)) for i in range(8))


def _qmap(op, left, right):
    return _qmatrix(lambda i, j: op(left[i][j], right[i][j]))


def _qscale(a, state):
    return _qmatrix(lambda i, j: a * state[i][j])


def _qdiff(left, right):
    return _qmap(lambda x, y: x - y, left, right)


def _qnorm_inf(state):
    return max(abs(x) for row in state for x in row)


def _qrun(state, doc):
    for a, beta, value, key in doc:
        state = _qmatrix(lambda i, j: a * state[i][j] + beta * value[i] * key[j])
    return state


def _qcorpus(lam, state, docs):
    for doc in docs:
        state = _qrun(_qscale(lam, state), doc)
    return state


def _qprod(doc):
    return math.prod((t[0] for t in doc), start=Q(1))


def _qdoc(index):
    return tuple(
        (Q(3, 2), Q(index + t + 1, t + 2),
         tuple(Q((i + 2 * index + t) % 7 - 3, 3) for i in range(8)),
         tuple(Q((2 * j - index + t) % 5 - 2, 5) for j in range(8)))
        for t in range(1 + index % 3)
    )


def exact_reset_probe(lam):
    zero = _qmatrix(lambda i, j: 0)
    docs = [_qdoc(i) for i in range(13)]
    observed = _qcorpus(lam, _qmatrix(lambda i, j: i - j + 2), docs)
    residual = _qnorm_inf(_qdiff(observed, _qrun(zero, docs[-1])))
    _law(residual == 0, "W6_NONZERO_LAMBDA_LEAK: last document retains prior state")
    return residual


def exact_chain_probe(claim_interhop_recovery=False):
    def edge(src, dst):
        return ((Q(1), Q(1), tuple(Q(i == dst) for i in range(8)),
                 tuple(Q(j == src) for j in range(8))),)

    def read_twice(state):
        # Physical two-hop read S(S e_0); inspect the output coordinate for C.
        return sum((state[2][j] * state[j][0] for j in range(8)), Q(0))

    first, altered, second = edge(0, 1), edge(0, 3), edge(1, 2)
    prior = _qdoc(3)
    init = _qmatrix(lambda i, j: i + j + 1)
    wiped = _qcorpus(Q(0), init, [prior, first, second])
    other = _qcorpus(Q(0), init, [altered, second])
    erased = _qnorm_inf(_qdiff(wiped, other))
    bundled = _qcorpus(Q(0), init, [prior, first + second])
    alt_bundle = _qcorpus(Q(0), init, [prior, altered + second])
    restored = read_twice(bundled) - read_twice(alt_bundle)
    _law(erased == 0 and read_twice(wiped) == 0 and restored == 1
         and claim_interhop_recovery == (erased != 0),
         "W6_CHAIN_ERASURE_UNFLAGGED: readout cannot distinguish erased histories")
    return erased, restored


def exact_oracle():
    zero = _qmatrix(lambda i, j: 0)
    init = _qmatrix(lambda i, j: Q(2 * i - j + 1, 7))
    docs = [_qdoc(i) for i in range(5)]
    doc = docs[0] + docs[1] + docs[2]
    gain = _qprod(doc)
    clean = _qrun(zero, doc)
    matrix_err = _qnorm_inf(_qdiff(_qdiff(_qrun(init, doc), clean), _qscale(gain, init)))

    def scalar(h):
        for a, b, v, k in doc:
            h = a * h + b * v[1] * k[6]
        return h

    h = Q(-13, 7)
    scalar_err = scalar(h) - (gain * h + scalar(Q(0)))
    _law(scalar_err == matrix_err == 0, "W6_ORACLE_AFFINE: decomposition mismatch")
    tail = {}
    for lam in (Q(1), Q(1, 2), Q(1, 10)):
        largest_error = Q(0)
        for j, old in enumerate(docs):
            replacement = tuple((a, b + Q(2, 7), v, k) for a, b, v, k in old)
            changed = docs[:j] + [replacement] + docs[j + 1:]
            observed = _qdiff(_qcorpus(lam, init, changed), _qcorpus(lam, init, docs))
            clean_delta = _qdiff(_qrun(zero, replacement), _qrun(zero, old))
            factor = lam ** (len(docs) - j - 1) * math.prod(map(_qprod, docs[j + 1:]), start=Q(1))
            predicted = _qscale(factor, clean_delta)
            _law(_qnorm_inf(predicted) > 0, "W6_ORACLE_VACUOUS: zero tail witness")
            largest_error = max(largest_error, _qnorm_inf(_qdiff(observed, predicted)))
        _law(largest_error == 0, "W6_ORACLE_TAIL: propagated delta mismatch")
        tail[str(lam)] = str(largest_error)

    # Single-term BM25: its positive IDF is common to every document. Removing
    # it leaves exactly this rational, order-equivalent saturation score.
    lex = [(4, ("q", "q")), (2, ("q", "q")), (1, ("x",)), (3, ("q", "x", "x"))]
    avg = Q(sum(len(text) for _, text in lex), len(lex))

    def permutations(seq):
        if not seq:
            yield ()
        for n, item in enumerate(seq):
            for rest in permutations(seq[:n] + seq[n + 1:]):
                yield (item,) + rest

    def rank_key(record):
        ident, text = record
        tf = Q(text.count("q"))
        k1, b = Q(6, 5), Q(3, 4)
        score = tf * (1 + k1) / (tf + k1 * (1 - b + b * len(text) / avg))
        return -score, ident

    expected = _qrun(zero, docs[2] + docs[4])
    drift = Q(0)
    for perm in permutations(lex):
        ids = [r[0] for r in sorted(perm, key=rank_key)[:2]]
        _law(ids == [2, 4], "W6_PERMUTATION_DRIFT: rational top-two mismatch")
        bundled = docs[ids[0]] + docs[ids[1]]
        result = _qcorpus(Q(0), init, [docs[i] for i, _ in perm] + [bundled])
        drift = max(drift, _qnorm_inf(_qdiff(expected, result)))
    _law(drift == 0, "W6_PERMUTATION_DRIFT: rational state mismatch")
    erasure, recovery = exact_chain_probe()
    return {"dimension": 8, "affine_matrix_residual": str(matrix_err),
            "affine_scalar_residual": str(scalar_err), "tail_max_residual_by_lambda": tail,
            "explosive_distractors": 12, "reset_residual": str(exact_reset_probe(Q(0))),
            "top_two_orders_checked": 24, "permutation_residual": str(drift),
            "chain_distinguishability": str(erasure), "bundle_readout_delta": str(recovery)}


# Float experiment. W has orthonormal Walsh columns. Store T = W^T S W:
# S <- a*S + beta*w_v*w_k^T becomes T <- a*T + beta*e_v*e_k^T.
# Frobenius norms, readout inner products, and cosine margins are unchanged.
D = 16
SEEDS = tuple(range(12))
EPISODES = 40
STEPS = 8


def walsh_code(index, dim=D):
    if dim <= 0 or dim & (dim - 1) or not 0 <= index < dim:
        raise ValueError("W6_DIM_MISMATCH: invalid Walsh code")
    return tuple((-1.0 if (index & j).bit_count() % 2 else 1.0) / math.sqrt(dim)
                 for j in range(dim))


def _finite(x):
    if not math.isfinite(x):
        raise ValueError("W6_STATE_OVERFLOW: non-finite coefficient")
    return x


class Note:
    """Compile token writes in the orthonormal basis into one affine map."""

    __slots__ = ("ident", "terms", "dim", "gain", "bias")

    def __init__(self, ident, terms, writes, decay, dim=D):
        if not writes or not terms or _finite(decay) <= 0:
            raise ValueError("W6_NEGATIVE_STEP_DECAY_OR_EMPTY: need positive decay and nonempty note")
        if dim <= 0 or dim & (dim - 1):
            raise ValueError("W6_DIM_MISMATCH: dimension must be a positive power of two")
        self.ident, self.terms, self.dim = ident, tuple(terms), dim
        factor, bias = 1.0, {}
        for key, value, beta in reversed(writes):
            if not (0 <= key < dim and 0 <= value < dim):
                raise ValueError("W6_DIM_MISMATCH: rank-one code out of bounds")
            idx = value * dim + key
            bias[idx] = _finite(bias.get(idx, 0.0) + factor * _finite(beta))
            factor = _finite(factor * decay)
        self.gain, self.bias = factor, tuple(bias.items())


def scan(notes, lam, initial=None, dim=D):
    """Compose affine notes right-to-left, with a boundary before *each* note."""
    factor = 1.0
    _finite(lam)
    if dim <= 0 or (initial is not None and len(initial) != dim * dim):
        raise ValueError("W6_DIM_MISMATCH: initial coefficient matrix has wrong size")
    state = [0.0] * (dim * dim)
    for note in reversed(notes):
        if note.dim != dim:
            raise ValueError("W6_DIM_MISMATCH: note and state dimensions differ")
        for idx, x in note.bias:
            state[idx] = _finite(state[idx] + factor * x)
        factor = _finite(factor * note.gain * lam)
    if initial is not None:
        for i, x in enumerate(initial):
            state[i] = _finite(state[i] + factor * _finite(x))
    return state


def bm25(notes, query):
    """Positive-IDF Okapi BM25; ties are resolved by immutable document ID."""
    if not notes or len({n.ident for n in notes}) != len(notes):
        raise ValueError("W6_RETRIEVAL_INPUT: need nonempty corpus with unique IDs")
    avg = sum(len(n.terms) for n in notes) / len(notes)
    n_docs, k1, b = len(notes), 1.2, 0.75
    idfs = {}
    for term in dict.fromkeys(query):
        df = sum(term in n.terms for n in notes)
        idfs[term] = math.log1p((n_docs - df + 0.5) / (df + 0.5))

    def rank(note):
        length_penalty = k1 * (1.0 - b + b * len(note.terms) / avg)
        score = 0.0
        for term, idf in idfs.items():
            tf = note.terms.count(term)
            score += idf * tf * (k1 + 1.0) / (tf + length_penalty)
        return -score, note.ident

    return sorted(notes, key=rank)


def _read(state, key):
    return state[key::D]


def _hop2(state, key):
    first = _read(state, key)
    if not any(first):
        return [0.0] * D
    return _read(state, max(range(D), key=first.__getitem__))


def _drift(left, right):
    return max(abs(x - y) for x, y in zip(left, right, strict=True))


class Meter:
    def __init__(self):
        self.n = self.correct = self.nulls = 0
        self.margin = self.norm = self.drift = 0.0

    def add(self, truth, state, logits, drift=0.0):
        self.n += 1
        self.correct += truth == max(range(D), key=logits.__getitem__)
        length = math.hypot(*logits)
        self.nulls += length == 0
        other = max(x for i, x in enumerate(logits) if i != truth)
        self.margin += _finite((logits[truth] - other) / length) if length else 0.0
        self.norm += _finite(math.hypot(*state))
        self.drift = max(self.drift, _finite(drift))

    def report(self):
        return {"trials": self.n, "correct": self.correct, "accuracy": self.correct / self.n,
                "mean_cosine_margin": self.margin / self.n, "mean_frobenius_norm": self.norm / self.n,
                "null_reads": self.nulls, "max_logit_drift": self.drift}


def _noise(rng):
    return [(rng.randrange(D), rng.randrange(D), 1.0) for _ in range(STEPS)]


def _edge(key, value):
    # Equate document lengths in state steps; seven zero-input transitions
    # followed by one informative write, not eight copies of the answer.
    return [(key, value, 0.0)] * (STEPS - 1) + [(key, value, 1.0)]


A_ARMS = ("unreset_lambda1", "random_retrieval_lambda0", "bm25_unreset_lambda1",
          "bm25_cleanstart_lambda0", "permuted_bm25_cleanstart_lambda0")
B_ARMS = ("single_doc_bm25_lambda0", "per_doc_reset_lambda0_oracle_docs",
          "unreset_lambda1_full", "summary_bridge_lambda0")


def _single_trial(rng, k, a, meters):
    key, truth, target = rng.randrange(D), rng.randrange(D), rng.randrange(k)
    cue = "entity:" + str(key)
    docs = [Note(i, (cue, "binding", "needle"), _edge(key, truth), a) if i == target
            else Note(i, ("binding", "other:" + str(rng.randrange(D))), _noise(rng), a)
            for i in range(k)]
    rng.shuffle(docs)
    rev = docs[::-1]
    top = bm25(docs, (cue, "binding"))[0]
    rtop = bm25(rev, (cue, "binding"))[0]
    if top.ident != rtop.ident:
        raise ValueError("W6_PERMUTATION_DRIFT: ranked identity changed")
    rand_doc = rng.choice(docs)
    full, rfull = scan(docs, 1.0), scan(rev, 1.0)
    for name, left, right in (
        (A_ARMS[0], full, rfull),
        (A_ARMS[1], scan([rand_doc], 0.0, full), scan([rand_doc], 0.0, rfull)),
        (A_ARMS[2], scan([top], 1.0, full), scan([rtop], 1.0, rfull)),
        (A_ARMS[3], scan([top], 0.0, full), scan([rtop], 0.0, rfull)),
    ):
        logits, reversed_logits = _read(left, key), _read(right, key)
        delta = _drift(logits, reversed_logits)
        meters[name].add(truth, left, logits, delta)
        if name == A_ARMS[3]:
            if delta != 0.0:
                raise ValueError("W6_PERMUTATION_DRIFT: clean replay changed logits")
            meters[A_ARMS[4]].add(truth, right, reversed_logits, delta)


def _chain_trial(rng, k, a, meters):
    key, mid = rng.sample(range(D), 2)
    truth = rng.randrange(D)
    cue, link = "key:" + str(key), "key:" + str(mid)
    # 'out:' is a separate lexical namespace: D2 never mentions the A cue.
    first = Note(k, (cue, link), _edge(key, mid), a)
    second = Note(k + 1, (link, "out:" + str(truth)), _edge(mid, truth), a)
    docs = [Note(i, ("distractor", "noise:" + str(i)), _noise(rng), a) for i in range(k)]
    docs.extend((first, second))
    rng.shuffle(docs)
    full = scan(docs, 1.0)
    top = bm25(docs, (cue,))[0]
    if top.ident != first.ident or cue in second.terms:
        raise ValueError("W6_CHAIN_FIXTURE: first-hop retrieval is not isolated")
    # All four arms use *the same* iterative two-read decoder. The bridge gets
    # the two oracle notes (not the label), just like the inter-note reset arm.
    clean_first = scan([first], 0.0, full)
    for name, state in (
        (B_ARMS[0], scan([top], 0.0, full)),
        (B_ARMS[1], scan([second], 0.0, clean_first)),
        (B_ARMS[2], full),
        (B_ARMS[3], scan([second], 1.0, clean_first)),
    ):
        meters[name].add(truth, state, _hop2(state, key))


def benchmark(seeds=SEEDS, episodes=EPISODES, lengths=(4, 16, 64)):
    out = {"single_doc": {}, "two_hop": {}}
    for k in lengths:
        for a in (0.985, 1.015):
            meters = {arm: Meter() for arm in A_ARMS}
            for seed in seeds:
                rng = random.Random(1000000 * seed + 1000 * k + 1)
                for _ in range(episodes):
                    _single_trial(rng, k, a, meters)
            out["single_doc"][f"K{k}_a{a}"] = {arm: m.report() for arm, m in meters.items()}
        if k in (16, 64):
            meters = {arm: Meter() for arm in B_ARMS}
            for seed in seeds:
                rng = random.Random(1000000 * seed + 1000 * k + 2)
                for _ in range(episodes):
                    _chain_trial(rng, k, 1.015, meters)
            reports = {arm: m.report() for arm, m in meters.items()}
            for metrics in reports.values():
                del metrics["max_logit_drift"]  # No order perturbation in B.
            out["two_hop"][f"K{k}_a1.015"] = reports
    return out


def _tie_probe(selector):
    docs = [Note(i, ("same",), [(0, i, 1.0)], 1.0) for i in (2, 1)]
    outputs = [selector(order, ("same",))[0] for order in (docs, docs[::-1])]
    left, right = (scan([n], 0.0) for n in outputs)
    if outputs[0].ident != 1 or outputs[1].ident != 1 or _drift(left, right):
        raise ValueError("W6_PERMUTATION_DRIFT: tied documents changed clean readout")


def negative_controls():
    probes = (
        ("W6_NONZERO_LAMBDA_LEAK", lambda: exact_reset_probe(Q(1, 10**6))),
        ("W6_PERMUTATION_DRIFT", lambda: _tie_probe(lambda notes, query: notes)),
        ("W6_STATE_OVERFLOW", lambda: scan([Note(0, ("x",), [(1, 2, 1e308)], 2.0)] * 2, 1.0)),
        ("W6_DIM_MISMATCH", lambda: scan([Note(0, ("x",), [(0, 1, 1.0)], 1.0, 8)], 0.0)),
        ("W6_CHAIN_ERASURE_UNFLAGGED", lambda: exact_chain_probe(True)),
        ("W6_NEGATIVE_STEP_DECAY_OR_EMPTY", lambda: Note(0, ("x",), [], 1.0)),
    )
    caught = []
    for code, probe in probes:
        try:
            probe()
        except ValueError as exc:
            if str(exc).partition(":")[0] != code:
                raise
            caught.append(code)
        else:
            raise ValueError("W6_CONTROL_ESCAPED: " + code)
    return caught


def check_results(results):
    n = len(SEEDS) * EPISODES
    for cell in results["single_doc"].values():
        clean, perm = cell[A_ARMS[3]], cell[A_ARMS[4]]
        _law(all(m["trials"] == n for m in cell.values()) and clean == perm
             and clean["correct"] == n and clean["max_logit_drift"] == 0.0
             and cell[A_ARMS[0]]["max_logit_drift"] > 0 and cell[A_ARMS[1]]["correct"] < n,
             "W6_SINGLE_DOC_CHECK: retrieval, pairing or drift control failed")
    for cell in results["two_hop"].values():
        _law(all(m["trials"] == n for m in cell.values())
             and cell[B_ARMS[0]]["null_reads"] == cell[B_ARMS[1]]["null_reads"] == n
             and cell[B_ARMS[0]]["correct"] == cell[B_ARMS[1]]["correct"]
             and cell[B_ARMS[2]]["correct"] < cell[B_ARMS[3]]["correct"] == n,
             "W6_CHAIN_ERASURE_UNFLAGGED: chain contrasts failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", required=True, action="store_true")
    parser.parse_args()
    oracle = exact_oracle()
    _tie_probe(bm25)
    controls = negative_controls()
    results = benchmark()
    check_results(results)
    data = {"oracle": oracle, "negative_controls": controls, "benchmark": results,
            "design": {"dimension": D, "seeds": list(SEEDS), "episodes_per_seed": EPISODES,
                       "steps_per_doc": STEPS, "K_single_doc": "total documents",
                       "K_two_hop": "distractors in addition to two oracle documents",
                       "basis": "orthonormal Walsh; exact change of coordinates",
                       "logit_drift": "max absolute raw readout change on corpus reversal",
                       "null_decoder": "all-zero logits; ties choose lowest index",
                       "chance": 1.0 / D, "bridge": "reset before oracle pair, not between"}}
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "w6_results.json")
    with open(path, "w", encoding="ascii") as stream:
        json.dump(data, stream, sort_keys=True, indent=2, allow_nan=False)
        stream.write("\n")
    print("W6 checks passed; wrote w6_results.json")


if __name__ == "__main__":
    sys.exit(main())
