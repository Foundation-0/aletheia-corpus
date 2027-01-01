"""How many rules can a program have? (Section 10)

A random machine has a rule for every state and symbol. One of its states is
the halting state END, whose rules move to the left end. The rest is uniformly
random. A machine fits if the compiler accepts it, and then the finite check
must pass, too.
"""

import argparse
import os
import random
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from turingzip.gz.check import check
from turingzip.gz.compiler import GzCompiler
from turingzip.machine import Machine

SIZES = [
    (15, 2),
    (10, 3),
    (8, 4),
    (12, 3),
    (20, 2),
    (8, 5),
    (10, 4),
    (12, 4),
    (10, 5),
]


def random_machine(states, symbols, seed):
    rng = random.Random(f"{states} {symbols} {seed}")
    names = [f"q{i}" for i in range(states - 1)]
    letters = "_123456789"[:symbols]
    rules = {
        (name, letter): (
            rng.choice(letters),
            rng.choice("LR"),
            rng.choice([*names, "END"]),
        )
        for name in names
        for letter in letters
    }
    rules |= {("END", letter): (letter, "L", "END") for letter in letters}
    return Machine(rules, "q0", ["END"])


def fits(job):
    try:
        compiler = GzCompiler(random_machine(*job))
    except ValueError:
        return False
    check(compiler)
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--count",
        type=int,
        default=100,
        help="machines of each size (default: %(default)s)",
    )
    parser.add_argument(
        "--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2)
    )
    args = parser.parse_args()

    print("states x symbols   rules   fit")
    with ProcessPoolExecutor(args.jobs) as pool:
        for states, symbols in SIZES:
            jobs = [(states, symbols, seed) for seed in range(args.count)]
            fitting = sum(pool.map(fits, jobs))
            print(
                f"{states:6} x {symbols:<10} {states * symbols:5}   "
                f"{fitting} of {args.count}",
                flush=True,
            )


if __name__ == "__main__":
    main()
