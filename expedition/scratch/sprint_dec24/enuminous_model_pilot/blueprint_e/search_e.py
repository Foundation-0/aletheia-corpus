"""Calibration-only discrete proposals and exact Post156 evidence adapter."""
from dataclasses import asdict
from itertools import product
import math
import random
import statistics

from common_e import CFG, DET, DOMAINS, FULL, SEEDS, TEACHER, UNIFORM, canonical, digest, load_lineage
from common_e import pinned_import, require, seeded_arm

GRID = tuple(CFG["search"]["grid"])
COORDS = CFG["search"]["coordinates"]
ZERO = (0.0,) * COORDS
GATE = CFG["gates"]["gate3"]


class Zoo:
    def __init__(self, witness, splits):
        self.evaluate = pinned_import("zoo", "research_engine.kernels").evaluate
        self.lineage = load_lineage()
        self.sources = {}
        for split in splits:
            for domain in DOMAINS:
                partition = f"{split}_{domain}"
                picks = witness["partitions"][partition]
                require(picks, f"missing Zoo lineage: {partition}")
                keys = {pick["source"] for pick in picks}
                roots = {CFG["data"]["sources"][key]["source"] for key in keys}
                require(len(roots) == 1, f"{partition}: multiple source repositories")
                shards = {key: witness["source_sha256"][key] for key in keys}
                pin = next(iter(shards.values())) if len(shards) == 1 else digest(canonical(shards))
                self.sources[partition] = (roots.pop(), pin, digest(canonical(picks)))

    def compare(self, split, candidate, control):
        cats, evidence, premises = {}, [], {}
        for domain in DOMAINS:
            name = f"{split}_{domain}"
            full, ablated = float(candidate[domain]), float(control[domain])
            require(math.isfinite(full) and math.isfinite(ablated), f"nonfinite {name} loss")
            cats[domain] = self.evaluate("CAT", dict(full=full, ablated=ablated))
            root, pin, premise = self.sources[name]
            source = self.lineage.Source(root, pin, CFG["eval"]["bootstrap_seeds"][domain],
                                         CFG["base"]["sha256"]["tokenizer.json"], name, domain)
            premises[premise] = "verified"
            evidence.append(self.lineage.Evidence(domain, source, str(cats[domain]["penalty"]),
                                                  True, ((premise,),)))
        lineage = self.lineage.assess(evidence, premises, scope="study")
        delta = {domain: record["penalty"] for domain, record in cats.items()}
        effects = [math.tanh(value / CFG["gates"]["calibration"]["turtle_scale_nats"])
                   for value in delta.values()]
        score = statistics.mean(effects) * (1 - min(1, statistics.pstdev(effects)))
        groups = []
        for group, members in lineage.groups:
            gain = min(delta[domain] for domain in members)
            groups.append(dict(id=group, applicable=True, veto_on_failure=True,
                               polarity="positive" if gain > 0 else "negative" if gain < 0 else "neutral"))
        turtle = self.evaluate("TURTLE", dict(evidence_groups=groups, invariant_score=score,
                                             minimum_groups=GATE["positive_groups"],
                                             support_threshold=GATE["turtle_min"]))
        passed = (score >= GATE["turtle_min"] and turtle["groups"] == GATE["positive_groups"]
                  and turtle["positive_groups"] == GATE["positive_groups"]
                  and turtle["negative_groups"] == GATE["vetoes"] and not turtle["veto"]
                  and turtle["label"] == GATE["label"] and lineage.status == GATE["lineage_status"]
                  and lineage.qualifying_lineages == GATE["positive_groups"] and not lineage.unresolved_splits)
        return dict(score=score, passed=passed, CAT=cats, TURTLE=turtle, lineage=asdict(lineage), delta=delta)


def cal_score(zoo, teacher, losses):
    kl = losses["kl"]
    require(math.isfinite(kl) and kl >= 0, "invalid calibration KL")
    result = zoo.compare("cal", losses["nll"], teacher)
    limits = CFG["gates"]["calibration"]
    allowed = kl <= limits["kl_max"] and min(result["delta"].values()) >= limits["domain_delta_min"]
    return dict(allowed=allowed, score=result["score"], kl=kl, delta=result["delta"])


def starts_for(seed):
    rng = random.Random(42000 + seed)
    return tuple(rng.choice(GRID[1:-1]) for _ in range(COORDS))


def schedule(seed):
    if seed is None:
        for stage in range(CFG["search"]["deterministic_passes"]):
            for coord in range(COORDS):
                yield stage, coord, (-1, 1)
        return
    rng = random.Random(43000 + seed)
    first_sign = [rng.choice((-1, 1)) for _ in range(COORDS)]
    for stage in range(CFG["search"]["seeded_passes"]):
        order = list(range(COORDS))
        rng.shuffle(order)
        for coord in order:
            yield stage, coord, (first_sign[coord] * (-1 if stage == 1 else 1),)


def better(result, previous):
    return result["allowed"] and (previous is None or not previous["allowed"]
                                  or result["score"] > previous["score"])


def primary_arms(models):
    full = [seeded_arm(FULL, seed) for seed in SEEDS]
    eligible = [arm for arm in full if models[arm]["calibration"]["allowed"]]
    require(eligible, "no feasible full-search seed for primary generation")
    best = max(eligible, key=lambda arm: models[arm]["calibration"]["score"])
    arms = (*CFG["eval"]["primary_arms"], best)
    require(len(arms) == len(set(arms)) == 7 and set(arms) <= {TEACHER, *models},
            "primary held-out arm schema drift")
    return arms


def search(evaluate, zoo, teacher):
    trace, models = [], {}

    def trial(arm, mode, gains, best, kind, coordinate=None):
        require(len(gains) == COORDS and all(math.isfinite(x) and 0 <= x <= GRID[-1] for x in gains),
                "invalid composition gains")
        losses = evaluate(mode, gains)
        value = cal_score(zoo, teacher, losses)
        accepted = better(value, best)
        trace.append(dict(arm=arm, mode=mode, gains=gains, inputs=losses, value=value,
                          accepted=accepted, kind=kind, coordinate=coordinate))
        return value, accepted

    def fixed(arm, mode, gains):
        score, _ = trial(arm, mode, gains, None, "fixed")
        return dict(mode=mode, gains=gains, calibration=score)

    def sweep(arm, mode, start, seed, shared=None, *, uniform=False):
        incumbent = start
        best = trial(arm, mode, start, None, "start")[0] if shared is None else shared
        rng = random.Random(44000 + seed) if uniform else None
        covered, count = set(), 0
        for stage, coord, signs in schedule(seed):
            index = GRID.index(incumbent[coord])
            anchor = max(1, min(len(GRID) - 2, index))
            for direction in signs:
                if uniform:
                    target = rng.choice(GRID[:index] + GRID[index + 1:])
                elif seed is None:
                    target = GRID[anchor + direction]
                else:
                    neighbor = index + direction
                    target = GRID[neighbor if 0 <= neighbor < len(GRID) else index - direction]
                proposal = (*incumbent[:coord], target, *incumbent[coord + 1:])
                step = (1 if target > incumbent[coord] else -1) if uniform else direction
                measured, accept = trial(arm, mode, proposal, best, "proposal", (stage, coord, step))
                covered.add((stage, coord, direction) if seed is None else (stage, coord))
                count += 1
                if accept:
                    incumbent, best = proposal, measured
        if seed is None:
            limit = CFG["search"]["deterministic_proposals_per_representation"]
            required = {(stage, coord, sign) for stage in range(CFG["search"]["deterministic_passes"])
                        for coord in range(COORDS) for sign in (-1, 1)}
        else:
            limit = CFG["search"]["seeded_proposals"]
            required = {(stage, coord) for stage in range(CFG["search"]["seeded_passes"]) for coord in range(COORDS)}
        require(required == covered and len(covered) == count == limit, f"{arm}: coverage or budget drift")
        return dict(mode=mode, gains=incumbent, calibration=best, proposals=count, coverage=len(covered))

    for mode in ("raw", "orth"):
        models[f"ablation_{mode}"] = sweep(f"ablation_{mode}", mode, (0.25,) * COORDS, None)
    raw, orth = (models[f"ablation_{mode}"] for mode in ("raw", "orth"))
    winner = "orth" if better(orth["calibration"], raw["calibration"]) else "raw"
    models[DET] = models.pop(f"ablation_{winner}")
    mode = models[DET]["mode"]
    models["uniform_merge"] = fixed("uniform_merge", mode, (1.0 / 3,) * COORDS)
    best_global, global_gains = None, None
    global_grid = CFG["search"]["global_grid"]
    require(len(global_grid) ** len(DOMAINS) == CFG["search"]["global_proposals"], "global grid budget drift")
    for weights in product(global_grid, repeat=len(DOMAINS)):
        gains = weights * (COORDS // len(DOMAINS))
        value, accept = trial("global_3param", mode, gains, best_global, "proposal")
        if accept:
            best_global, global_gains = value, gains
    require(global_gains is not None, "zero grid point must be feasible")
    models["global_3param"] = dict(mode=mode, gains=global_gains, calibration=best_global)

    starts = {seed: starts_for(seed) for seed in SEEDS}
    require(len(set(starts.values())) == len(SEEDS), "paired search starts must be distinct")
    for seed, start in starts.items():
        initial, _ = trial(f"paired_start_{seed}", mode, start, None, "start")
        arm = seeded_arm(FULL, seed)
        models[arm] = sweep(arm, mode, start, seed, initial)
        arm = seeded_arm(UNIFORM, seed)
        models[arm] = sweep(arm, mode, start, seed, initial, uniform=True)
    null = list(models[DET]["gains"])
    rng = random.Random(45000)
    for index in range(len(DOMAINS)):
        values = null[index::len(DOMAINS)]
        rng.shuffle(values)
        null[index::len(DOMAINS)] = values
    models["gain_shuffle_null"] = fixed("gain_shuffle_null", mode, tuple(null))
    models["joint_lora"] = fixed("joint_lora", "joint", ZERO)
    total = sum(row["kind"] == "proposal" for row in trace)
    require(total == CFG["search"]["total_proposals"], "total calibration budget drift")
    return dict(models=models, rotation_endpoints=dict(raw=raw, orth=orth), starts=starts, trace=trace, proposals=total,
                endpoints_feasible=all(models[arm]["calibration"]["allowed"]
                                       for arm in (DET, *(seeded_arm(FULL, seed) for seed in SEEDS))))


def replay_calibration(zoo, frozen):
    trace = iter(frozen["search"]["trace"])

    def measured(mode, gains):
        row = next(trace, None)
        require(row is not None and row["mode"] == mode and tuple(row["gains"]) == gains,
                "calibration proposal replay drift")
        return row["inputs"]

    actual = search(measured, zoo, frozen["teacher_calibration"])
    require(next(trace, None) is None and canonical(actual) == canonical(frozen["search"]), "calibration replay drift")
    return actual
