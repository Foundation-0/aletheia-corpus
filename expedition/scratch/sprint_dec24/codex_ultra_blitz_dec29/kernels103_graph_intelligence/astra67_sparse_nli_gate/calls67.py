"""Reconstruct call positions, rendered inputs, BPE lengths and physical launch counts."""

from audit67 import *


def reconstruct(ss, vals):
    need(len(ss) == len(vals) <= 8192, "NLI window")
    positions = [j for j, value in enumerate(vals) if value[1][2]]
    prompts = []
    for j in positions:
        t = ss[j]
        x, rs, y, _ = vals[j][1]
        prompts.extend(q.format(x=x, r=REL[rs[0]], y=y, clause=t) for q in PROMPTS)
    if not positions:
        return None
    token_counts = [
        len(e.ids) for e in tokenizer().encode_batch(prompts, add_special_tokens=False)
    ]
    bins = Counter()
    for i, j in enumerate(positions):
        sizes = token_counts[i * 4 : i * 4 + 4]
        same(vals[j][2]["prompt_lengths"], sizes, "prompt BPE")
        bins[next(k for k in [96, 128, 192, 384] if k >= max(sizes))] += 1
    launches = padded = 0
    for width, cap in ((96, 6), (128, 4), (192, 3), (384, 1)):
        count = math.ceil(bins[width] / cap)
        padded += count * cap * 4 * width
        launches += count
    return dict(
        clauses=len(ss),
        proposed=len(positions),
        prompts=len(prompts),
        batches=launches,
        tokens=sum(token_counts),
        padded=padded,
        positions=pin(positions),
        inputs=pin(prompts),
    )


def validate_call(call, expected):
    need(type(call.get("ns")) is int and call["ns"] > 0, "call latency")
    same(
        {k: v for k, v in call.items() if k != "ns"}, expected, "NLI request or padding"
    )


class AuditCalls:
    def __init__(self):
        self.calls = read("NLI_CALLS.json")
        self.used = 0
        self.rows = []

    def record(self, phase, s, p, ss, vals, arm="shared", case=None, measured=None):
        wanted = reconstruct(ss, vals)
        if wanted is not None:
            need(self.used < len(self.calls), "missing NLI log")
            call = self.calls[self.used]
            self.used += 1
            validate_call(call, wanted)
            if measured is not None:
                same(measured, [call], "span NLI accounting")
            self.rows.append(
                dict(phase=phase, split=PARTS[p], seed=s, arm=arm, case=case, **call)
            )
        elif measured is not None:
            same(measured, [], "spurious calls")

    def offline(self, p, s, tape):
        self.record("corpus", s, p, list(tape), list(tape.values()))

    def controls(self, p, s, data, w):
        prefix = [r["text"] for r in pairs(s, p)[::2][:84]]
        for j, ending in enumerate(
            ("The next record was erased.", "The next record remains intact.")
        ):
            suffix = data["suffix"][j]
            same(len(suffix), len(prefix), "suffix shape")
            for v in suffix:
                schema(v, ending)
                check_predictions(v, w)
            ss = list(
                itertools.chain.from_iterable(
                    zip(prefix, [ending] * len(prefix), strict=True)
                )
            )
            vals = list(
                itertools.chain.from_iterable(
                    zip(data["prefix"][j], suffix, strict=True)
                )
            )
            self.record("suffix" + str(j), s, p, ss, vals)
        _, ss = renamed(s, p)
        for v in data["changes"]:
            check_predictions(v, w)
        self.record("scramble", s, p, ss, data["changes"])

    def timed(self, measurements):
        old = None
        for row in measurements:
            s, p = row["seed"], PARTS.index(row["split"])
            if (s, p) != old:
                tape = restore(tape_name(s, p))
                seqs = contexts(s, p, tape)[1]
                old = s, p
            arm = row["arm"]
            if arm in ("0a", "4"):
                same(row["calls"], [], "reference NLI calls")
            else:
                ss = seqs[row["ci"]]
                self.record(
                    "timed",
                    s,
                    p,
                    ss,
                    [tape[t] for t in ss],
                    arm,
                    row["ci"],
                    row["calls"],
                )
        same(self.used, len(self.calls), "unmatched NLI invocations")
