"""Replay calibration, measured held-out comparisons, and the all-gates decision."""
import argparse
import math
from pathlib import Path
import statistics
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common_e import CFG, DET, DOMAINS, EVIDENCE, FREEZE, FULL, ROOT, SEEDS, SPEC, TEACHER, UNIFORM
from common_e import canonical, file_hash, load_witness, offline, read_json, require, seeded_arm, verify_operators
from search_e import Zoo, better, primary_arms, replay_calibration

GATES = CFG["gates"]
JOINT = "joint_lora"
MERGE = "uniform_merge"
GLOBAL = "global_3param"
SHUFFLE = "gain_shuffle_null"


def compare_rows(candidate, control):
    import numpy as np

    studies = {}
    gate = GATES["gate1"]
    for domain in DOMAINS:
        pair = np.asarray(control[domain], dtype=np.float64) - np.asarray(candidate[domain], dtype=np.float64)
        seed = CFG["eval"]["bootstrap_seeds"][domain]
        rng = np.random.Generator(np.random.PCG64(seed))
        samples = rng.integers(len(pair), size=(gate["bootstrap_reps"], len(pair)))
        studies[domain] = dict(gain=float(pair.mean()),
                               lower=float(np.sort(pair[samples].mean(axis=1))[gate["bootstrap_sorted_index"]]))
    return dict(studies=studies, macro=statistics.mean(item["gain"] for item in studies.values()))


def seed_mean(rows, family):
    series = [rows[seeded_arm(family, seed)] for seed in SEEDS]
    nll = {domain: [statistics.mean(group) for group in zip(*(row["nll"][domain] for row in series), strict=True)]
           for domain in DOMAINS}
    return dict(nll=nll, kl=statistics.mean(row["kl"] for row in series))


def verify_metrics(metrics, models, witness):
    require(set(metrics) == {TEACHER, *models} and len(metrics) == CFG["eval"]["arms"], "held-out arm schema drift")
    primary = set(primary_arms(models))
    out = {}
    for arm, item in metrics.items():
        expected = {"nll", "gen_nll", "kl_rows"} | ({"correct", "chat"} if arm in primary else set())
        require(set(item) == expected, f"{arm}: incomplete study receipt")
        require(set(item["nll"]) == set(DOMAINS), f"{arm}: domain keys drift")
        for domain in DOMAINS:
            count = len(witness["partitions"][f"test_{domain}"])
            verify_losses(item["nll"][domain], count, f"{arm}/{domain} NLL")
        count = len(witness["partitions"]["test_gen"])
        verify_losses(item["kl_rows"], count, f"{arm} generalization KL")
        verify_losses(item["gen_nll"], count, f"{arm} generalization NLL")
        summary = dict(nll=item["nll"], kl=statistics.mean(item["kl_rows"]),
                       gen_nll=statistics.mean(item["gen_nll"]))
        out[arm] = summary
        if arm not in primary:
            continue
        correct = item["correct"]
        require(set(correct) == set(DOMAINS)
                and all(len(correct[d]) == len(item["nll"][d]) and all(type(v) is bool for v in correct[d])
                        for d in DOMAINS), f"{arm}: invalid accuracy observations")
        chat = item["chat"]
        require(set(chat) == {key for key, _ in CFG["chat"]["prompts"]}
                and all(type(score) is int and 0 <= score <= 2 for score in chat.values()), f"{arm}: invalid chat")
        accuracy = {domain: 100 * statistics.mean(values) for domain, values in correct.items()}
        summary.update(chat=sum(chat.values()), accuracy=accuracy, macro_accuracy=statistics.mean(accuracy.values()))
    require(out[TEACHER]["kl"] == 0, "teacher self KL drift")
    out[FULL] = seed_mean(out, FULL)
    out[UNIFORM] = seed_mean(out, UNIFORM)
    return out


def verify_losses(values, count, label):
    require(len(values) == count > 0
            and all(type(value) in (float, int) and math.isfinite(value) and value >= 0 for value in values),
            f"{label}: invalid observations or held-out count")


def operational(evidence):
    cfg = GATES["gate5"]
    required = {"merge_abs", "cold_reload_abs", "prefill_ratio", "decode_ratio", "peak_gib",
                "exit_allocated_bytes", "weights_in_workspace", "parameters", "architecture",
                "trust_remote_code", "nvml", "attribution_verified"}
    require(set(evidence) == required, "operational evidence schema drift")
    nvml = evidence["nvml"]
    energy = [nvml[model][phase] for model in (TEACHER, DET) for phase in ("prefill_j_per_token", "decode_j_per_token")]
    return (0 <= evidence["merge_abs"] <= cfg["merge_abs_max"]
            and 0 <= evidence["cold_reload_abs"] <= cfg["cold_reload_abs_max"]
            and math.isfinite(evidence["prefill_ratio"]) and evidence["prefill_ratio"] >= cfg["prefill_ratio_min"]
            and math.isfinite(evidence["decode_ratio"]) and evidence["decode_ratio"] >= cfg["decode_ratio_min"]
            and 0 <= evidence["peak_gib"] <= cfg["peak_gib_max"]
            and evidence["exit_allocated_bytes"] == cfg["exit_allocated_bytes"]
            and evidence["weights_in_workspace"] == cfg["weights_in_workspace"]
            and evidence["parameters"] == cfg["parameters"]
            and evidence["architecture"] == cfg["architecture"]
            and evidence["trust_remote_code"] is cfg["trust_remote_code"]
            and evidence["attribution_verified"] is True
            and all(math.isfinite(value) and value > 0 for value in energy))


def decision(zoo, witness, frozen, measured, hardware):
    completed = replay_calibration(zoo, frozen)
    models = completed["models"]
    arms = verify_metrics(measured, models, witness)
    gate1 = GATES["gate1"]
    teacher, det, full = (arms[name] for name in (TEACHER, DET, FULL))
    means = {arm: {key: statistics.mean(values) for key, values in info["nll"].items()}
             for arm, info in arms.items()}
    teacher_zoo = {arm: zoo.compare("test", loss, means[TEACHER]) for arm, loss in means.items()}
    contrasts = {arm: compare_rows(arms[arm]["nll"], teacher["nll"]) for arm in (DET, FULL)}
    nll = all(effect["gain"] > 0 and effect["lower"] > gate1["bootstrap_strict_min"]
              for arm in contrasts.values() for effect in arm["studies"].values())
    delta_accuracy = {key: det["accuracy"][key] - teacher["accuracy"][key] for key in DOMAINS}
    acc = (det["macro_accuracy"] > teacher["macro_accuracy"]
           and statistics.mean(delta_accuracy.values()) >= gate1["macro_pp_min"]
           and min(delta_accuracy.values()) >= gate1["domain_pp_min"])
    g1 = nll and acc and det["chat"] >= teacher["chat"]
    g2 = max(det["kl"], full["kl"]) <= GATES["gate2"]["kl_max"]
    pairs = ((DET, MERGE), (FULL, UNIFORM), (DET, GLOBAL), (DET, JOINT), (DET, SHUFFLE))
    controls = {control: compare_rows(arms[arm]["nll"], arms[control]["nll"]) for arm, control in pairs}
    comparisons = {control: zoo.compare("test", means[arm], means[control]) for arm, control in pairs}
    seed_deltas = {}
    for seed in SEEDS:
        rsi, uni = seeded_arm(FULL, seed), seeded_arm(UNIFORM, seed)
        seed_deltas[seed] = statistics.mean(means[uni][d] - means[rsi][d] for d in DOMAINS)
    global_positive = sum(item["lower"] > 0 for item in controls[GLOBAL]["studies"].values())
    # Difference in macro NLL can independently satisfy the first global condition.
    global_better = teacher_zoo[DET]["score"] > teacher_zoo[GLOBAL]["score"] or controls[GLOBAL]["macro"] > 0
    g3 = {
        MERGE: controls[MERGE]["macro"] > 0 and comparisons[MERGE]["passed"],
        UNIFORM: controls[UNIFORM]["macro"] > 0 and comparisons[UNIFORM]["passed"]
                 and sum(value > 0 for value in seed_deltas.values()) >= GATES["gate3"]["paired_seed_wins_min"],
        GLOBAL: global_better and controls[GLOBAL]["macro"] > 0
                and global_positive >= GATES["gate3"]["global_bootstraps"],
        JOINT: (teacher_zoo[DET]["score"] > teacher_zoo[JOINT]["score"]
                or det["macro_accuracy"] > arms[JOINT]["macro_accuracy"]) and det["kl"] < arms[JOINT]["kl"],
        SHUFFLE: better(models[DET]["calibration"], models[SHUFFLE]["calibration"])
                 and controls[SHUFFLE]["macro"] > 0,
    }
    g5 = operational(hardware)
    gates = dict(gate1=g1, gate2=g2, gate3=all(g3.values()), gate4=True, gate5=g5)
    return dict(outcome="PROMOTE" if completed["endpoints_feasible"] and all(gates.values()) else "DO_NOT_PROMOTE",
                gates=gates, per_control=g3, teacher_contrasts=contrasts, control_contrasts=controls,
                teacher_post156=teacher_zoo, control_post156=comparisons, seed_deltas=seed_deltas,
                accuracy_pp=delta_accuracy, kl={arm: value["kl"] for arm, value in arms.items()},
                gen_nll={arm: value["gen_nll"] for arm, value in arms.items() if "gen_nll" in value},
                primary_arms=primary_arms(models),
                chat={arm: value["chat"] for arm, value in arms.items() if "chat" in value},
                nll=means, rotation_selected=models[DET]["mode"], operational=hardware)


def load_evidence(path, witness, frozen):
    freeze_path = path / FREEZE.name
    eval_receipt = read_json(path / EVIDENCE.name)
    require(eval_receipt["frozen_sha256"] == file_hash(freeze_path), "frozen calibration receipt drift")
    require(eval_receipt["witness_sha256"] == frozen["witness_sha256"] == CFG["data"]["witness"]
            and frozen["spec_sha256"] == file_hash(SPEC), "held-out contract drift")
    require(eval_receipt["evaluation_once"] is True, "single held-out evaluation receipt missing")
    primary = primary_arms(frozen["search"]["models"])
    transcripts = eval_receipt["transcripts"]
    require(tuple(eval_receipt["primary_arms"]) == primary and set(transcripts) == set(primary),
            "held-out primary generation arm mismatch")
    for arm, item in transcripts.items():
        require(set(item["generation"]) == set(DOMAINS)
                and all(len(item["generation"][d]) == len(witness["partitions"][f"test_{d}"])
                        and all(isinstance(text, str) for text in item["generation"][d]) for d in DOMAINS)
                and set(item["chat"]) == {key for key, _ in CFG["chat"]["prompts"]}
                and all(isinstance(text, str) for text in item["chat"].values()),
                f"{arm}: incomplete held-out generation evidence")
    return eval_receipt


def verify_run(path, witness, *, pending=False):
    frozen = read_json(path / FREEZE.name)
    eval_receipt = load_evidence(path, witness, frozen)
    expected = canonical(decision(Zoo(witness, ("cal", "test")), witness, frozen,
                                  eval_receipt["metrics"], eval_receipt["hardware"]))
    receipt = path / ("decision_e.pending.json" if pending else "decision_e.json")
    require(expected == receipt.read_bytes(), "decision_e.json byte replay failed")
    return file_hash(receipt)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--measured", action="store_true")
    mode.add_argument("--verify-pending", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    offline(cpu=True)
    verify_operators()
    if args.measured or args.verify_pending:
        witness = load_witness()
        require(witness["complete"], "measured replay requires a complete held-out partition lock")
        print(f"identical offline measured replay {verify_run(ROOT, witness, pending=args.verify_pending)}")
    else:
        from measured_replay_smoke_e import smoke

        print(canonical(smoke(replay_only=True)).decode(), end="")


if __name__ == "__main__":
    main()
