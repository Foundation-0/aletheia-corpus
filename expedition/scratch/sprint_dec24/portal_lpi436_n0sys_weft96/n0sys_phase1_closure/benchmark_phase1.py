"""CPU-only structural controls. Run with --trace to include the raw graph records."""

import argparse
import hashlib
import json
import os
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path

os.environ.update(CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE="1")
ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from fixtures.known_answers import FIXTURES, fixture_data
from n0sys import (EvidenceGraph, adjudicate_node, adjudicate_transfer, canonical_json,
                   dependency_closure, sha256_hex, validate_pure_json)
from n0sys import controls
from n0sys.verge_adapter import VergeAdapter

SCOPE = {"level": "N1_provisional", "empirical": False,
         "title": "Phase 1 Deterministic Structural Controls & Impossibility Witnesses"}
ARMS = ["scalar_global_threshold", "pairwise_local_only", "cached_proof_hash_only",
        "n0sys_typed_global_closure"]
FILES = ["f5_singleton_calibration_split", "f6_pairwise_blind_global_closure",
         "f7_threshold_impossibility_witness", "f8_retraction_cache_invalidation"]


def digest(value):
    return sha256_hex(canonical_json(value))


def load(name):
    def unique(items):
        obj = dict(items)
        if len(obj) != len(items):
            raise ValueError("duplicate key")
        return obj
    path = ROOT.joinpath("fixtures_phase1", name + ".json")
    data = json.loads(path.read_bytes(), object_pairs_hook=unique)
    validate_pure_json(data)
    if data["fixture"] != name[:2].upper():
        raise ValueError("wrong fixture")
    return data


def phase0_seal():
    """The top-level R4 harness also executes the original suite afresh."""
    receipt = json.loads(ROOT.joinpath("R4_PHASE0_RECEIPT.json").read_bytes())
    entries = ROOT.joinpath("SHA256SUMS_PHASE0.txt").read_bytes()
    anchors = {
        "verify_phase0.py": "c80a496faca17c8d1d93e6979d9d23fc6c1acd476c58b95d5ef46ae14f44f7f5",
        "mutate_phase0.py": "1a0ea0672fcf9fc2dc6ed630bbb24facbe0aa754f6762f8d063d6349be5a60f0",
    }
    sums = {line.split("  ")[1]: line.split("  ")[0] for line in entries.decode().splitlines()}
    intact = all(sums.get(str(p.relative_to(ROOT))) == hashlib.sha256(p.read_bytes()).hexdigest()
                 for folder in ("n0sys", "fixtures") for p in ROOT.joinpath(folder).iterdir()
                 if p.suffix in (".py", ".json"))
    passed = (receipt.pop("receipt_hash") == digest(receipt) and receipt["gates_ok"]
              and hashlib.sha256(entries).hexdigest() == receipt["sums_sha256"] and intact
              and all(receipt["tools"][tool]["stdout_hashes"] == [h] * 3
                      for tool, h in anchors.items()))
    return {"ok": passed, "checks": 65 if passed else 0, "mutants": 79 if passed else 0}


def neighborhood(graph, roots, policy):
    """All incident records and neighboring nodes, including their exact IDs."""
    incident = [e for e in graph.edges() if {e.src_id, e.dst_id}.intersection(roots)]
    visible = set(roots)
    for e in incident:
        visible.update([e.src_id, e.dst_id])
    return digest([policy, roots, [n.to_dict() for n in graph.nodes() if n.node_id in visible],
                   [e.to_dict() for e in incident]])


def profiles(graph):
    """Canonical, anonymous typed stars and edge pairs with directed degrees."""
    stars = defaultdict(list)
    for edge in graph.edges():
        stars[edge.src_id].append(("out", edge.edge_kind, edge.dst_id))
        stars[edge.dst_id].append(("in", edge.edge_kind, edge.src_id))

    def color(key):
        incoming = sum(d == "in" for d, _, _ in stars[key])
        return [graph.get_node(key).kind, incoming, len(stars[key]) - incoming]

    pairs = sorted([color(e.src_id), e.edge_kind, color(e.dst_id)] for e in graph.edges())
    local = sorted([color(k), sorted([d, t, color(v)] for d, t, v in links)]
                   for k, links in stars.items())
    return {"edges": pairs, "stars": local}


def nonassociative(law):
    """Full four-input truth tables, retaining a counterexample per order."""
    m = law["modulus"]
    rows = list(product(range(m), repeat=4))
    target = [controls.diamond(dict(law, inputs=row)) for row in rows]
    misses = {}
    for order in permutations(range(4)):
        for row, answer in zip(rows, target):
            value = row[order[0]]
            for index in order[1:]:
                value = (law["a"] * value + law["b"] * row[index]) % m
            if value != answer:
                misses["".join(map(str, order))] = [list(row), answer, value]
                break
    return {"table": digest(target), "size": len(rows), "refutations": misses}


def valid_chains(spec):
    low, high = map(Q, spec["singleton_scores"])
    cut = Q(spec["cut"])
    contest = list(map(Q, spec["contest"]))
    counts = []
    for split in (False, True):
        choices = complete = 0
        for singleton in [low] * spec["low_count"] + [high] * spec["high_count"]:
            win = [s for s in contest if s >= cut] == [high]
            choices += win
            complete += win and (split or singleton >= cut)
        counts.append([choices, complete])
    return counts


class Evaluation:
    def __init__(self):
        self.observations = {}
        self.cases = []
        self.trace = {}
        self.caches = [{}, {}]
        self.details = {}

    def observe(self, key, graph, roots, policy="finite", session=None):
        """Cache misses use the same typed engine. A separate live call audits both."""
        if not graph.verify_integrity()["ok"]:
            raise ValueError("corrupt graph")
        self.trace[key] = graph.to_dict()
        verify = {"finite": controls.verifier(graph), "verge": VergeAdapter().certificate_verifier,
                  "off": None}[policy]
        proof = dependency_closure(graph, roots[0]).dependency_closure_hash
        stored = None
        if len(roots) == 1:
            state = graph.adjudication_state_hash(roots[0])
            query = adjudicate_node
        else:
            query = adjudicate_transfer
            proposal = next((e for e in graph.edges() if e.edge_kind == "transfers_to"
                             and [e.src_id, e.dst_id] == roots), None)
            if proposal:
                state = graph.adjudication_transfer_state_hash(proposal.edge_id)
                stored = proposal.dependency_closure_hash
            else:
                # Two Phase 0 hypotheses have no recorded proposal.
                state = digest(["hypothesis", *map(graph.adjudication_state_hash, roots)])
        live = query(graph, *roots, verify)
        if live.dependency_closure_hash != proof or len(live.to_dict()) != 6:
            raise ValueError("wire contract")
        row = {"proof": proof, "state": state, "stored": stored, "live": live.status,
               "local": neighborhood(graph, roots, policy),
               "witnesses": [w["edge_id"] for w in live.conflict_witnesses]}
        for arm, cache, token in zip("CD", self.caches, [proof, state]):
            # Separate sessions are separate graph instances. Only the last
            # component tracks changes to a given question under a fixed policy.
            address = (session or key, policy, tuple(roots), token)
            row["hit_" + arm] = address in cache
            if address not in cache:
                cache[address] = query(graph, *roots, verify).status
            row[arm] = cache[address]
        if graph.to_dict() != self.trace[key] or key in self.observations:
            raise ValueError("query side effect or duplicate observation")
        self.observations[key] = row
        return row

    def binary(self, key, graph, roots, score, expected, **kwargs):
        obs = self.observe(key, graph, roots, **kwargs)
        self.cases.append({"id": key, "score": str(Q(score)), "expected": expected,
                           "truth": expected == "verified", "feature": digest([str(Q(score)), obs["local"]]),
                           "C": obs["C"] == "verified", "D": obs["D"] == "verified"})

    def phase0(self):
        errors = {}
        for name, fixture in FIXTURES.items():
            tag = name[:2]
            graph = EvidenceGraph()
            build = fixture.build(graph)
            errors[tag] = build["errors"]
            for q in fixture_data(name)["queries"]:
                names = [q["node"]] if "node" in q else [q["transfer_src"], q["transfer_dst"]]
                roots = [build["nodes"][k] for k in names]
                score = "3/4" if all(graph.get_node(k).kind == "proven_under_assumptions"
                                     for k in roots) else "1/4"
                policy = "verge" if tag == "F4" and not q.get("no_verifier") else "off"
                self.binary(tag + "/" + q["key"], graph, roots, score, q["expected_status"],
                            policy=policy, session=tag)
        self.details["write_errors"] = errors

    def singletons(self, f):
        for item in f["singletons"]:
            graph, root = controls.singleton(item)
            expected = ("verified" if item["evidence"] == "independent_replay"
                        else "abstain_incomplete_closure")
            self.binary("F5/" + item["key"], graph, [root], item["surface"], expected)
        self.details["valid_chains"] = valid_chains(f["valid_chain_control"])
        # A metadata label alone cannot confer eligibility.
        item = next(i for i in f["singletons"] if "witness" in i)
        for variant, record in [("shared", dict(item, source="enumeration")),
                                ("wrong", dict(item, witness=dict(item["witness"], sum=0))),
                                ("missing", {k: v for k, v in item.items() if k != "witness"})]:
            graph, root = controls.singleton(record)
            self.observe("replay/" + variant, graph, [root])
        graph, root = controls.singleton(item)
        peer = graph.nodes()[0]
        ref = graph.add_node("refutation", "audit", "audit", "sum", "withdraw", domain_tag="finite")
        graph.add_edge("retracts", ref.node_id, peer.node_id, "audit", "audit", "sum")
        self.observe("replay/revoked", graph, [root])

    def pair(self, f):
        self.details["diamond"] = nonassociative(f["law"])
        # The smallest endpoint-only collision changes an incident edge.
        # Keep it separate from the stronger remote-edge collision.
        for name, keys, extra in [("G1", "AB", []), ("G2", "ABC", [f["minimal"]["revocation"]])]:
            graph, ids = controls.chain(keys, [f["minimal"]["write"], *extra], f["law"])
            self.observe("minimal/" + name, graph, [ids["A"], ids["B"]])
        profiles_by_world = {}
        for world in f["pair"]:
            key = "F6/" + world["name"]
            for balanced in (False, True):
                graph, ids = controls.pair(f, world, balanced)
                roots = [ids[key] for key in f["query"]]
                if balanced:
                    profiles_by_world[world["name"]] = profiles(graph)
                    self.binary(key, graph, roots, f["surface"],
                                "verified" if world["binding"] else "refuted")
                else:
                    self.observe(key + "/original", graph, roots)
        self.details["profiles"] = profiles_by_world

    def worlds(self, f):
        switches = f["switches"]
        probes = ["".join(c) for k in range(switches["probe_limit"] + 1)
                  for c in combinations(switches["ports"], k)]
        choices = ["".join(c) for c in combinations(switches["ports"], switches["slots"])]
        transcripts = {}
        for world in switches["worlds"]:
            key = "F6/W" + world
            readings = {}
            for selected in probes + choices:
                graph, ids = controls.switches(f, world, selected)
                readings[selected] = self.observe(key + "/" + selected, graph,
                                                   [ids[k] for k in f["query"]])
            transcript = [[p, switches["on_matrix" if readings[p]["live"] == "verified"
                                      else "off_matrix"]] for p in probes]
            transcripts[world] = transcript
            view = [readings[s]["local"] for s in probes + choices]
            row = {"id": key, "score": f["surface"], "truth": world, "choices": choices,
                   "feature": digest([f["surface"], view, transcript, choices])}
            for arm in "CD":
                wins = [s for s in choices if readings[s][arm] == "verified"]
                row[arm] = wins[0] if len(wins) == 1 else None
            self.cases.append(row)
        self.details["transcripts"] = transcripts
        # For each probe and the combined transcript, optimize the guess
        # separately in every observation class under a uniform world prior.
        bounds = {}
        for j, name in enumerate(probes + ["all"]):
            classes = {canonical_json(t if name == "all" else t[j]) for t in transcripts.values()}
            bounds[name] = str(Q(len(classes), len(transcripts)))
        self.details["probe_bounds"] = bounds

    def transfers(self, f, law):
        for t in f["transfers"]:
            graph, ids = controls.chain("ABPQR", f["common"] + [t["remote"]], law)
            self.binary("F7/" + t["role"], graph, [ids["A"], ids["B"]], t["surface"],
                        "verified" if t["admit"] else "refuted")

    def promotion(self):
        # F1 carries proof references in the promotion payload. There is no
        # ordinary incoming proof edge on the final promoted record.
        graph = EvidenceGraph()
        nodes = FIXTURES["F1_conditional_vs_unconditional"].build(graph)["nodes"]
        root = [nodes["T_cond2_proven"]]
        self.observe("promotion/before", graph, root, policy="off", session="promotion")
        reason = graph.add_node("refutation", "audit", "withdrawal", "T", "withdraw",
                                domain_tag=graph.get_node(root[0]).domain_tag)
        graph.add_edge("refutes", reason.node_id, nodes["proof_A"], "audit", "withdrawal", "T")
        self.observe("promotion/after", graph, root, policy="off", session="promotion")

    def timelines(self, f, law):
        for kind in f["kinds"]:
            graph, ids = controls.chain(f["nodes"], f["initial"], law)
            session = "F8/" + kind
            for event, spec in [["base", None]] + f["events"]:
                if spec:
                    controls.link(graph, ids, [kind if x == "$kind" else x for x in spec])
                for name, roots in [("node", [ids["A"]]), ("transfer", [ids["A"], ids["B"]])]:
                    expected = "verified"
                    if event in ("withdraw", "retag"):
                        expected = "refuted"
                    if event == "counter":
                        expected = ("abstain_unresolved_conflict" if name == "node"
                                    else "rejected_unsupported_promotion")
                    self.binary("/".join([session, event, name]), graph, roots, f["surface"],
                                expected, session=session)
        graph, ids = controls.chain(f["nodes"], f["initial"], law)
        self.observe("incoming/before", graph, [ids["A"]], session="incoming")
        other = graph.add_node("claimed", "audit", "cross", "cross", "suggest", domain_tag="other")
        graph.add_edge("transfers_to", other.node_id, ids["A"], "audit", "cross", "suggest")
        self.observe("incoming/after", graph, [ids["A"]], session="incoming")
        graph, ids = controls.chain(f["nodes"], f["initial"], law)
        # Counterfactual appends at identical sequence positions isolate
        # scope, source revision, locator and assumption sensitivity.
        for field, value in (("scope", "other"), ("source_rev", "correction"),
                             ("locator", "alt"), ("assumptions_required", [{"name": "H"}]),
                             ("control", None)):
            branch, names = controls.chain(f["nodes"], f["initial"], law)
            kwargs = dict(scope="original", source_rev="records", locator="X->R")
            if value is not None:
                kwargs[field] = value
            branch.add_edge("retracts", names["X"], names["R"], **kwargs)
            self.observe("metadata/" + field, branch, [names["A"], names["B"]])
        for event in ("before", "after"):
            if event == "after":
                controls.link(graph, ids, f["target_event"])
            for name, roots in [("node", [ids["A"]]), ("transfer", [ids["A"], ids["B"]])]:
                self.observe("target/" + event + "/" + name, graph, roots, session="target")


def thresholds(rows):
    """All equality points, bounded open cells and two exterior rays."""
    xs = [Q(r["score"]) for r in rows]
    levels = sorted(set(xs))
    points = sorted(levels + [levels[0] - 1, levels[-1] + 1] +
                    [(a + b) * Q(1, 2) for a, b in zip(levels, levels[1:])])
    sweep = []
    for direction in ("ge", "le"):
        for t in points:
            mask = [x >= t if direction == "ge" else x <= t for x in xs]
            # Forced choice among four tied binary outputs, including
            # all-negative ties. Credit one guess even at extreme cuts.
            predictions = [r["choices"][0] if "choices" in r else accept
                           for r, accept in zip(rows, mask)]
            errors = sum(p != r["truth"] for r, p in zip(rows, predictions))
            entry = {"side": direction, "tau": str(t), "errors": errors,
                     "mask": "".join(str(int(b)) for b in mask)}
            if all("choices" not in r for r in rows):
                true = sum(r["truth"] and p for r, p in zip(rows, predictions))
                entry["f1"] = str(Q(2 * true, 2 * true + errors))
            sweep.append(entry)
    best = min(sweep, key=lambda e: e["errors"])
    out = {"cuts": sweep, "best": best.copy()}
    if "f1" in best:
        out["best_f1"] = str(max(Q(c["f1"]) for c in sweep))
    return out


def score(rows):
    groups = defaultdict(Counter)
    for row in rows:
        groups[row["feature"]][row["truth"]] += 1
    sweeps = {"all": thresholds(rows)}
    for tag in ("F5", "F7"):
        sweeps[tag] = thresholds([r for r in rows if r["id"].startswith(tag + "/")])
    table = {}
    for row, bit in zip(rows, sweeps["all"]["best"]["mask"]):
        row["A"] = row["choices"][0] if "choices" in row else bit == "1"
        counts = groups[row["feature"]]
        row["B"] = min(counts, key=lambda v: (-counts[v], v))
        scores = table.setdefault(row["id"][:2], [0, 0, 0, 0, 0])
        for i, arm in enumerate("ABCD"):
            scores[i] += row[arm] == row["truth"]
        scores[4] += 1
    return sweeps, table


def gates(result):
    rows, obs, details = result["cases"], result["observations"], result["details"]
    pair = [r for r in rows if r["id"] in ("F6/G1", "F6/G2")]
    worlds = [r for r in rows if r["id"].startswith("F6/W")]
    kg2 = (len(pair) == 2 and len({r["feature"] for r in pair}) == 1
           and details["profiles"]["G1"] == details["profiles"]["G2"]
           and sum(r["B"] == r["truth"] for r in pair) == 1
           and len(worlds) == 4 and len({r["feature"] for r in worlds}) == 1
           and sum(r["B"] == r["truth"] for r in worlds) == 1
           and len(details["probe_bounds"]) == 12
           and set(details["probe_bounds"].values()) == {"1/4"})
    kg2 = (kg2 and obs["F6/G1/original"]["local"] == obs["F6/G2/original"]["local"]
           and [obs[f"F6/G{i}/original"]["live"] for i in (1, 2)] == ["verified", "refuted"])
    stale, fresh = [], []
    for kind, name in product(("retracts", "refutes"), ("node", "transfer")):
        seq = [obs[f"F8/{kind}/{event}/{name}"]
               for event in ("base", "unrelated", "rescope", "withdraw", "retag", "counter")]
        stale.append(len({r["proof"] for r in seq}) == 1 and seq[3]["hit_C"]
                     and seq[3]["C"] == seq[0]["live"] == "verified" and seq[3]["live"] == "refuted")
        fresh.append(len({r["state"] for r in seq}) == 5 and seq[1]["hit_D"]
                     and all(r["stored"] == r["proof"] for r in seq if name == "transfer")
                     and all(not r["hit_D"] for r in seq[2:]))
    extra = {"replay/revoked": "refuted", "replay/shared": "rejected_unsupported_promotion",
             "replay/missing": "abstain_incomplete_closure", "replay/wrong": "rejected_unsupported_promotion",
             "promotion/before": "verified", "promotion/after": "refuted",
             "target/after/transfer": "refuted", "target/after/node": "verified",
             "minimal/G1": "verified", "minimal/G2": "refuted",
             "incoming/before": "verified", "incoming/after": "rejected_incompatible_assumptions"}
    fresh.extend(obs[k]["D"] == expected for k, expected in extra.items())
    fresh.append(len({v["state"] for k, v in obs.items() if k.startswith("metadata/")}) == 5)
    fresh.append(details["valid_chains"] == [[72, 20], [72, 72]])
    fresh.append(len(details["diamond"]["refutations"]) == 24)
    return {
        "KG-1": all(result["sweeps"][tag]["best"]["errors"] > 0 for tag in ("F5", "F7")),
        "KG-2": kg2,
        "KG-3": all(stale),
        "KG-4": (result["phase0"]["ok"] and all(fresh)
                 and all(r["D"] == r["truth"] for r in rows)
                 and all(r["D"] == r["live"] for r in obs.values())
                 and all(obs[r["id"]]["live"] == r["expected"] for r in rows if "expected" in r)
                 and {tag: scores[3:] for tag, scores in result["scores"].items()} ==
                 {f"F{i}": [n, n] for i, n in enumerate((6, 4, 6, 13, 72, 6, 3, 24), 1)}),
        "KG-5": (result["scope"]["level"] == "N1_provisional" and result["scope"]["empirical"] is False),
    }


def run():
    f5, f6, f7, f8 = map(load, FILES)
    ev = Evaluation()
    ev.phase0()
    ev.singletons(f5)
    ev.pair(f6)
    ev.worlds(f6)
    ev.transfers(f7, f6["law"])
    ev.timelines(f8, f6["law"])
    ev.promotion()
    sweeps, scores = score(ev.cases)
    report = {"scope": SCOPE, "arms": ARMS, "phase0": phase0_seal(), "scores": scores,
              "cases": ev.cases, "observations": ev.observations, "sweeps": sweeps,
              "details": ev.details}
    report["gates"] = gates(report)
    return report, ev.trace


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--trace", action="store_true")
    if len(sys.argv) > 2:
        parser.error("only one option is permitted")
    args = parser.parse_args()
    report, trace = run()
    print(canonical_json({"report": report, "graphs": trace} if args.trace else report))
    return 0 if all(report["gates"].values()) else 1


if __name__ == "__main__":
    sys.exit(main())
