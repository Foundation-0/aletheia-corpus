"""Inject single faults into isolated copies at the verifier's semantic check boundaries."""

from pathlib import Path
import sys, copy

sys.path.insert(0, str(Path(__file__).resolve().parent))
from release55 import *


def suite():
    killed = []
    survivors = []
    crashes = []

    def inject(name, func, *args):
        try:
            func(*args)
        except ValueError:
            killed.append(name)
        except Exception as error:
            crashes.append([name, type(error).__name__])
        else:
            survivors.append(name)

    rows = list(validation(SEEDS[0]))
    verify_bank(rows)
    fault_stems = obj("STEM_FAULTS.json")
    combined = stem_table() | fault_stems
    for i, cue in enumerate(sorted(set.union(*CUES.values()))):
        for j, word in enumerate([cue, cue.upper()]):
            k = (i * 2 + j) % len(rows)
            bad = rows.copy()
            bad[k] = bad[k][:-1] + [bad[k][-1] + " (" + word + ")."]
            inject(f"leakage/exact-{i}-{j}", verify_bank, bad)
        for j, suffix in enumerate(["s", "ed", "ing"]):
            term = cue + suffix
            bad = rows.copy()
            bad[i] = bad[i][:-1] + [bad[i][-1] + " " + term]
            inject(f"leakage/stem-{i}-{j}", audit, bad, combined)
        # Isolate the English Snowball path without a literal or primary-root overlap.
        inject(f"leakage/snowball-{i}", audit, rows, combined | {"trusted": combined[cue]})
    for i in range(0, 384, 8):
        bad = rows.copy()
        bad[i] = bad[i + 1]
        inject("leakage/balance-" + str(i), verify_bank, bad)
    pr, lock, op = [obj(f + ".json") for f in ["PREREGISTRATION", "LOCK", "TEST_OPEN"]]
    verify_chain(pr, lock, op)
    for i in range(0, 64, 4):

        def flip(s):
            return s[:i] + ("1" if s[i] == "0" else "0") + s[i + 1 :]

        inject(f"seal/lock-{i}", verify_chain, pr, lock, dict(op, lock=flip(op["lock"])))
        inject(
            f"seal/plan-{i}",
            verify_chain,
            pr,
            dict(lock, preregistration=flip(lock["preregistration"])),
            op,
        )
        inject(
            f"seal/cues-{i}",
            verify_chain,
            dict(pr, quarantine=dict(pr["quarantine"], held_sha=flip(pr["quarantine"]["held_sha"]))),
            lock,
            op,
        )
    inject("seal/early", verify_chain, pr, lock, dict(op, opened_ns=lock["locked_ns"]))
    inject("seal/late", verify_chain, dict(pr, registered_ns=lock["locked_ns"] + 1), lock, op)
    for n in LENGTHS:
        inject(f"seal/ladder-{n}", verify_chain, dict(pr, lengths=[k for k in LENGTHS if k != n]), lock, op)
    expected, _ = selection()
    validate_choice(lock, expected)
    for key, arms in lock["choices"].items():
        for arm, c in arms.items():
            for k in c["w"]:
                bad = copy.deepcopy(lock)
                bad["choices"][key][arm]["w"][k] += 0.125
                inject("calibration/" + key + "-" + arm + "-" + k, validate_choice, bad, expected)
            for k in [
                "composite",
                "auc",
                "triplets",
                "false_A",
                "false_F",
                "denom",
                "correct",
                "feasible_count",
            ]:
                bad = copy.deepcopy(lock)
                bad["choices"][key][arm][k] += 1
                inject("calibration/" + key + "-" + arm + "-" + k, validate_choice, bad, expected)
    for a in ARMS:
        if a != lock["arm"]:
            inject("calibration/winner-" + a, validate_choice, dict(lock, arm=a), expected)
    for step in [-32, -1, 1, 32]:
        inject(
            "calibration/margin" + str(step),
            validate_choice,
            dict(lock, threshold=lock["threshold"] + step),
            expected,
        )
    for a in [NP, HYBRID, PURE]:
        for k in expected["choices"]:
            bad = copy.deepcopy(lock)
            c = bad["choices"][k][a]
            c["false_F"] = 3
            if a == NP:
                c["false_A"] = 3
            inject("calibration/NP-" + a + "-" + k, validate_choice, bad, bad)
            c.update(expected["choices"][k][a])
            c["w"] = dict(c["w"], a=-0.25)
            inject("calibration/negative-" + a + "-" + k, validate_choice, bad, bad)
    receipts = inventory()
    complete = [r["worker"] for r in receipts if r["status"] == "complete"]
    for part in DOMAINS:
        select(part)
        for m in MODELS:
            for seed in observed_seeds(m):
                record = one(root(m, seed) + ".ood.gz")
                choices = lock["choices"][m + str(seed)]
                check_rows(record, len(record["stage"]), lock["threshold"], choices)
                if m == "instruct":
                    w = choices[HYBRID]["w"]
                    seen = set()
                    for row, (_, l, h), prompt_row in zip(
                        samples(seed, part), record["stage"], record["prompts"], strict=True
                    ):
                        frame = row[2]
                        if frame in seen or prompt_row[1] is None:
                            continue
                        seen.add(frame)
                        act = dispatch(HYBRID, prompt_row, l, h, w)[0]
                        margin_record(h, prompt_row, w, act)
                        inject(
                            f"routing/{part}-{seed}-frame-{frame}-opposite",
                            margin_record,
                            h,
                            prompt_row,
                            w,
                            1 if act != 1 else 0,
                        )
                for a in [HYBRID, PURE]:
                    routed = set(record["routes"][a])
                    for i in sorted(routed)[:8]:
                        r = record["prompts"][i]
                        conditions = [True, True, True, i in record["routes"][HYBRID]]
                        validate_prompts(r, conditions)
                        inject(
                            f"routing/{part}-{m}-{seed}-{a}-{i}-missing",
                            validate_prompts,
                            r[:2] + [None, r[3]],
                            conditions,
                        )
                    both = set(record["routes"][HYBRID]) | set(record["routes"][PURE])
                    for i in [
                        i for i, r in enumerate(record["prompts"]) if r[0] is not None and i not in both
                    ][:8]:
                        r = record["prompts"][i]
                        validate_prompts(r, [True, True, False, False])
                        col = 2 if a == PURE else 3
                        faulty = r.copy()
                        faulty[col] = [-math.log(2)] * 2
                        inject(
                            f"routing/{part}-{m}-{seed}-{a}-{i}-bypass",
                            validate_prompts,
                            faulty,
                            [True, True, False, False],
                        )
    select("ood")
    for label in complete:
        tag = "raw/" + label
        run, fr = [obj(tag + "." + k + ".json") for k in ["run", "freeze"]]
        after = list(map(int, Path(tag + ".post_mib").read_text().split()))
        verify_freeze(label, run, fr, pr["models"], after)
        for k, v in [
            ("before", "f" * 64),
            ("after", "e" * 64),
            ("trainable", 1),
            ("parameters", fr["parameters"] - 1),
        ]:
            inject(f"frozen/{label}-{k}", verify_freeze, label, run, fr | {k: v}, pr["models"], after)
        for k, v in [
            ("offline", "0"),
            ("guard", "0"),
            ("cleanup_ok", False),
            ("cleanup_bytes", 4096),
            ("opening_sha256", "0" * 64),
            ("closing_sha256", "1" * 64),
        ]:
            inject(f"frozen/{label}-{k}", verify_freeze, label, run | {k: v}, fr, pr["models"], after)
        for j, post in enumerate([[after[0], 143, 2], [after[0], 0, 50]]):
            inject(f"frozen/{label}-post{j}", verify_freeze, label, run, fr, pr["models"], post)
    for mode, i, j, gpu, ref in expected_pressure():
        if j not in [0, 32, 35, 37, 511]:
            continue
        equal_action(gpu, ref)
        col = (j + i) % 2
        bad = list(gpu)
        bad[col] ^= 1
        inject(f"ledger/{mode}-{i}-{j}-{col}", equal_action, bad, ref)
    for label in [s for s in complete if s.startswith("serve_")]:
        tag = "raw/" + label
        power = power_trace(tag)
        trace = power["trace"]
        for name, span in power["meters"].items():
            integral(trace, span)
            for k in [
                "seconds",
                "joules",
                "energy_tok_per_j",
                "energy_wh_run",
                "energy_j_per_tok",
                "nvml_avg_power_w",
                "samples",
                "tokens",
            ]:
                inject(f"telemetry/{label}-{name}-{k}", integral, trace, span | {k: span[k] + 1})
            for side in range(2):
                bad = copy.deepcopy(span)
                bad["intervals"][0][side][1] += 1000
                inject(f"telemetry/{label}-{name}-power{side}", integral, trace, bad)
            a, b = span["intervals"][0]
            t = (a[0] + b[0]) // 2
            j = bisect_left([x[0] for x in trace], t)
            bad = list(trace)
            bad[j] = [trace[j][0], 0, trace[j][2]]
            inject(f"telemetry/{label}-{name}-dropout", integral, bad, span)
    for name in [
        "COVERAGE",
        "FRAME_FLOW",
        "FRAME_PAIRS",
        "GRID_FLOW",
        "FIRST_MISS",
        "FLOW",
        "ATTACKS",
        "OFF_TARGET",
        "BYTE_TOKENS",
        "VALIDATION",
        "POINTER_GRID",
        "EXTRACTOR",
        "POOLED",
        "EDITS",
        "E2E",
        "LIVE",
        "OVERHEAD",
        "SERVING",
        "CUTS",
        "WORKERS",
        "STREAM_PARITY",
        "PRIOR",
        "SPARSE",
        "PARITY",
        "PRESSURE",
    ]:
        f = name + ".csv"
        original = readcsv(f)
        verify_table(name, Path(f).read_bytes(), original)
        for j, k in enumerate(original[0]):
            idx = (j * 13) % len(original)
            bad = original.copy()
            bad[idx] = original[idx].copy()
            old = bad[idx][k]
            try:
                bad[idx][k] = str(float(old) + 1)
            except ValueError:
                bad[idx][k] = old + "x"
            inject("table/" + name + "-" + k, verify_table, name, csv_bytes(bad), original)
        inject(
            "table/" + name + "-duplicate", verify_table, name, csv_bytes(original + original[:1]), original
        )
    result = dict(
        killed=killed,
        count=len(killed),
        survivors=survivors,
        crashes=crashes,
        counts=dict(Counter(s.split("/")[0] for s in killed)),
    )
    check(not survivors and not crashes, ("unexpected mutations", survivors[:5], crashes[:5]))
    verify_mutations(result)
    return result


def main():
    check_environment()
    if sys.argv[1:] == ["--record"]:
        r = suite()
        dump("MUTATIONS.json", r)
    else:
        check(len(sys.argv) == 1, "arguments")
        validate_release()
        r = suite()
        check(r == obj("MUTATIONS.json"), "mutation replay")
    print(
        "ASTRA55 mutations",
        r["count"],
        "killed,",
        len(r["survivors"]),
        "survived,",
        len(r["crashes"]),
        "crashed",
    )


if __name__ == "__main__":
    main()
