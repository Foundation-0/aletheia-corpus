#!/usr/bin/env python3
"""Mutation tests against our own math and disposable copies of measured data."""
import json
from fractions import Fraction as Q
from pathlib import Path
from types import ModuleType

SOURCE = Path(__file__).resolve().with_name("verify_smem_and_operators.py")
TEXT = SOURCE.read_text()


def load_verifier(source):
    module = ModuleType("independent_trial")
    module.__file__ = str(SOURCE)
    exec(compile(source, str(SOURCE), "exec"), module.__dict__)
    return module


# Target the computation. Neither the test labels nor the host probe are rewritten.
CODE = (
    ("one byte short", 'total=base + max(live.values())', 'total=base + max(live.values())-1', "layout.total"),
    ("forget state alignment", "base = sum(map(pad, fixed))", "base = sum(fixed)", "layout.prefix"),
    ("strip channel vector", "macro - macro_out, lane, 4 * s.channels", "macro - macro_out, lane, 0", "layout.prefix"),
    ("pad printed expression", "paper = sum(fixed[:-1])", "paper = base", "layout.equation"),
    ("single head group", "chunk = 4 if", "chunk = s.h if", "layout.total"),
    ("drop key statistics", "8 * n * chunk * int(loxo)", "0", "layout.total"),
    ("keep coarse state at 144", "macro if d >= 144", "macro if d > 144", "layout.prefix"),
    ("omit spill prefix", '"coarse": (macro_out,', '"coarse": (0,', "layout.coarse"),
    ("omit read prefix", '"read": (macro_out,', '"read": (0,', "layout.read"),
    ("omit anchor exception", "n >= 81 and d >= 96", "n > 81 and d >= 96", "layout.anchor"),
    ("wrong bank stride", "pad(s.ff) + 8", "pad(s.ff) + 4", "layout.total"),
    ("wrong cache profile", "32 * MIB, 72 * MIB", "72 * MIB, 72 * MIB", "cache.profile"),
    ("strict opt-in", "smem <= LIMIT", "smem < LIMIT", "cache.cta"),
    ("cache policy equality", "weights > 4 * cache", "weights >= 4 * cache", "cache.policy"),
    ("drop depth", "depth == 1 and smem", "depth >= 1 and smem", "cache.depth"),
    ("ignore batch", "2 * ticks * batch * n", "2 * ticks * n", "ai.flops"),
    ("two FFN matrices", "4*d + 3*ff", "4*d + 2*ff", "ai.weights"),
    ("no common traffic", "total_work, footprint + common)", "total_work, footprint + 0)", "ai.common"),
    ("reverse handedness", "Q(2, 1+a)", "Q(-2, 1+a)", "so3.solve"),
    ("truncated rotation", "Q(1, 1+a), u", "Q(1), u", "so3.gram"),
    ("improper isometry", "return combine(Q(1, 1+a), u, Q(2, 1+a), cross(w, x))",
     "return tuple(-z for z in combine(Q(1, 1+a), u, Q(2, 1+a), cross(w,x)))", "so3.det"),
    ("undercount sphere numerator", "Q(2*(gain+z), denom)", "Q(gain+z, denom)", "sphere.norm"),
    ("different boost", "gain = 1 + Q(sq(p), 4)", "gain = 1 + Q(sq(p), 3)", "sphere.false_bound"),
    ("ball cross sign", "1 + 2*c*dot(u, v)", "1 - 2*c*dot(u, v)", "ball.defect"),
    ("stronger damping", "u = r/(1+Q(3,20)*r*r)", "u = r/(1+Q(4,20)*r*r)", "ball.escape"),
    ("bridge reflection", "b*x+a*y", "-b*x-a*y", "bridge.det"),
    ("bridge shear", "a*x-b*y", "a*x+b*y", "bridge.gram"),
    ("missing softmax factor", "(1+z*z)*den*Q(1,2)", "(1+z*z)*Q(1,2)", "loxo.mass"),
    ("erase transverse term", "sec*transverse", "0*transverse", "loxo.content"),
    ("linear energy damping", "x*x for x in att", "x for x in att", "loxo.planes"),
)

# The path prefix selects an independent JSON object in each trial.
DELETE = object()
DATA = (
    ("outer disagreement", "trial.passed", False, "bench.wrapper"),
    ("accepted store", "ok.build.spill_stores_bytes", 1, "bench.spill_pass"),
    ("accepted load", "ok.build.spill_loads_bytes", 1, "bench.spill_pass"),
    ("accepted stack", "ok.build.stack_frame_bytes", 1, "bench.spill_pass"),
    ("missing store", "ok.build.spill_stores_bytes", DELETE, "bench.spill_fields"),
    ("negative stack", "ok.build.stack_frame_bytes", -1, "bench.spill_fields"),
    ("missing time", "ok.build.ptxas_compile_ms", DELETE, "bench.ptxas"),
    ("unknown base registers", "ok.build.registers", 0, "bench.regs"),
    ("wrong target", "ok.build.arch", "sm_90", "bench.arch"),
    ("unreported split", "winner.build.registers_split", 0, "bench.split"),
    ("fallback path", "winner.build.fallback", True, "bench.fallback"),
    ("single byte overflow", "winner.build.smem_bytes_split", 101377, "bench.smem"),
    ("nonexecution", "winner.dry_run", True, "bench.live"),
    ("tier disagreement", "winner.build.tier", 1, "bench.tier"),
    ("missing parity", "ok.parity", None, "bench.missing"),
    ("MAE overflow", "ok.parity.val_mae", Q(11,1000), "bench.mae"),
    ("top1 below gate", "ok.parity.top1_pct", Q("97.999"), "bench.top1"),
    ("ring disagreement", "ok.parity.ring_diff", Q(2,10**6), "bench.ring"),
    ("absent fp32", "ok.parity.vs_fp32_top1_pct", DELETE, "bench.parity_fields"),
    ("invalid fp32", "ok.parity.vs_fp32_top1_pct", 101, "bench.range"),
    ("false reject tag", "bad.reject_reasons", [], "bench.parity_label"),
    ("suppressed spill", "spill.reject_reasons", [], "bench.spill_label"),
    ("benchmarked spill", "spill.bench", {}, "bench.spill_run"),
    ("real data claim", "ok.bench.used_synthetic_val", False, "bench.synthetic"),
    ("hidden batch", "ok.bench.by_batch.256", DELETE, "bench.batches"),
    ("inflated rate", "ok.bench.by_batch.16.pipe_bps", 10**8, "bench.units"),
    ("inflated peak", "ok.bench.peak_bps", 10**8, "bench.peak"),
    ("latency substitution", "winner.bench.b32_us", 1, "bench.latency"),
    ("winner swap", "winner.id", "other", "bench.rank"),
)


def run():
    oracle = load_verifier(TEXT)
    original = oracle.verify()
    outcomes = []

    def trial(audit, label, assigned, evaluate):
        actual = "survived"
        try:
            evaluate()
        except audit.Finding as problem:
            actual = str(problem)
        except Exception as problem:
            actual = "crash." + type(problem).__name__
        outcomes.append(dict(fault=label, assigned=assigned, actual=actual))

    for label, before, after, assigned in CODE:
        oracle.require(TEXT.count(before) == 1 and before != after, "mutant.source." + label)
        audit = load_verifier(TEXT.replace(before, after))
        trial(audit, label, assigned, audit.verify)

    for label, path, value, assigned in DATA:
        p, b = oracle.fixtures()
        root = dict(winner=b["best_gpu"], bad=b["gpu_rejected"][0], trial=p["results"][1],
                    ok=p["results"][1]["result"], spill=p["results"][0]["result"])
        *parents, leaf = path.split(".")
        item = root
        for key in parents:
            item = item[key]
        if value is DELETE:
            del item[leaf]
        else:
            oracle.require(item.get(leaf) != value, "mutant.no_change." + label)
            item[leaf] = value
        trial(oracle, label, assigned, lambda: oracle.benchmark(p, b))

    oracle.require(original == oracle.verify(), "mutant.isolation")
    oracle.require(len(outcomes) == len({r["fault"] for r in outcomes}), "mutant.identity")
    killed = sum(x["actual"] == x["assigned"] for x in outcomes)
    survivors = sum(x["actual"] == "survived" for x in outcomes)
    return dict(killed=killed, survivors=survivors, misattributed=len(outcomes)-killed-survivors,
                code=len(CODE), records=len(DATA), cases=outcomes)


if __name__ == "__main__":
    report = run()
    print(json.dumps(report, sort_keys=True))
    if report["killed"] < 25 or report["survivors"] or report["misattributed"]:
        raise SystemExit(1)
