"""Export a run of one.py as a smaller, standalone classifier.

    python one.py DATA > run.log
    python freeze.py run.log > fitted.py

No labels or scores are needed here. Keep the exact order of additions.
Pass --fast to minimize the number of vision fits first.
"""
import argparse
import itertools
from pathlib import Path


def freeze(source, transcript, fast=False):
    calls = {f"h+=H({s})": s for s in "x m+.5 x*m x*x x-m x/(m+.6)".split()}
    steps = [calls[line] for line in transcript.splitlines() if line.startswith("h+=")]
    if len(steps) != 9:
        raise ValueError("Expected nine lines from one.py")
    terms = list(dict.fromkeys(steps))
    prefix, body = source.split("\nh=0\n")
    tail = body[body.index("s=K(h,"):]

    def candidate(bindings):
        preamble, names, group = "", {}, {}
        for expr, bind, name in zip(terms, bindings, "abcdef"):
            if bind != "inline":
                names[expr] = name
            if bind == "assign":
                preamble += f"{name}=H({expr})\n"
            if bind == "group":
                group[name] = expr
        if group:
            keys = ",".join(group) + ("," if len(group) == 1 else "")
            rhs = ",".join(group.values())
            preamble += f"{keys}=map(H,[{rhs}])\n"
        result = "+".join(names.get(e, f"H({e})") for e in steps)
        output = prefix + "\n" + preamble + tail.replace("K(h,", f"K({result},", 1)
        fits = len(names) + sum(e not in names for e in steps)
        size = len(output.encode())
        return (fits, size, output) if fast else (size, fits, output)

    plans = itertools.product(("inline", "assign", "group"), repeat=len(terms))
    return min(map(candidate, plans))[-1]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("log", type=Path)
    parser.add_argument("--fast", action="store_true")
    args = parser.parse_args()
    text = Path(__file__).with_name("one.py").read_text()
    print(freeze(text, args.log.read_text(), args.fast), end="")
