"""Finite probability models for the watch and Notes II and III."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import log2
from typing import NamedTuple


def watch_entropies():
    """Bits about timely delivery and TARS's method, conditional on each view.

    All four runs are equiprobable. The two proofs of validity are in
    Watch.lean. The later record shown here discloses addition.
    """
    runs = list(product((True, False), ("addition", "parity")))
    delivered = [run for run in runs if run[0]]
    disclosed = [run for run in delivered if run[1] == "addition"]

    def entropy(values):
        counts = Counter(values)
        probabilities = [Fraction(n, len(values)) for n in counts.values()]
        return sum(p * log2(1 / p) for p in probabilities)

    result = {}
    for record, possible in (("Before", runs), ("Three citations", delivered),
                             ("Citations and log", disclosed)):
        result[record] = tuple(entropy(column) for column in zip(*possible))
    return result


class Trial(NamedTuple):
    bit: int
    instrument: str
    reading: int
    left_random: bool
    weight: Fraction


def instrument_trials():
    """Enumerate the hidden bit, instrument, two modes and one fresh noise bit."""
    modes = (False, True)  # random or copying
    prob = {True: Fraction(4, 5), False: Fraction(1, 5)}
    for bit, instrument, left, right, noise in product(
        range(2), "LR", modes, modes, range(2)
    ):
        copies = left if instrument == "L" else right
        # The three independent fair choices are bit, instrument and noise.
        weight = prob[left] * prob[right] / 8
        yield Trial(bit, instrument, bit if copies else noise, not left, weight)


def posteriors(trials, observe):
    """Group trials by their surviving records, then condition on each group."""
    mass = defaultdict(Fraction)
    positive = defaultdict(Fraction)
    for trial in trials:
        record = observe(trial)
        mass[record] += trial.weight
        positive[record] += trial.bit * trial.weight
    return {record: positive[record] / total for record, total in mass.items()}


def audit():
    """Compare instrument-specific records with retention of Q alone."""
    trials = list(instrument_trials())
    audited = [t for t in trials if t.left_random]

    def full(t):
        return t.instrument, t.reading

    before = posteriors(trials, full)

    def report(t):
        return before[full(t)]

    # The audit cannot alter the report that was actually sent.
    return (
        before,
        posteriors(audited, full),
        posteriors(trials, report),
        posteriors(audited, report),
    )


MESSAGE = b"P=NP. Proven. ZERO SORRY s."


def receiver_prefixes(payload):
    """Every possible receiver log up to a crash under the sole-writer model."""
    yield ()
    log = (("archive", payload),)
    yield log
    if payload != MESSAGE:
        return
    log += (("monitor", "ENTRY"),)
    yield log
    yield log + (("proven", True),)


def janitor():
    """Posterior that the machine checked a proof in this particular run."""
    prior = Fraction(1, 100)
    match = (Fraction(99, 100), Fraction(1, 100))  # given H, given not H

    def update(yes, no):
        return prior * yes / (prior * yes + (1 - prior) * no)

    def heard_yes(p_match):
        return p_match * Fraction(9, 10) + (1 - p_match) * Fraction(4, 10)

    # Conditional on a match the illustrative crash rates have ratio five.
    return {
        "prior": prior,
        "exact message": update(*match),
        "affirmative recognition": update(*(heard_yes(p) for p in match)),
        "entry with equal crash rates": update(match[0] / 10, match[1] / 10),
        "entry with fivefold crash ratio": update(match[0] / 2, match[1] / 10),
    }


def histories():
    """Stipulated histories before erasure of the source log.

    The sender outputs are fixtures. H labels an assumed event, not the
    result of a mathematical proof checker implemented here.
    """
    for sender, checked, payload in (
        ("genuine", True, MESSAGE),
        ("test", False, MESSAGE),
        ("other", False, b"Booting"),
    ):
        for log in receiver_prefixes(payload):
            yield sender, checked, log
