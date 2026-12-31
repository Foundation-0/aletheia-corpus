"""Assigned in-memory faults in live operators, test inputs and receipt fields."""

import argparse
import os
import sys
from pathlib import Path
from unittest.mock import patch

os.environ.update(CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE="1")
sys.path.insert(0, str(Path(__file__).resolve().parent))

import benchmark_phase1 as bench
import n0sys.adjudicate as adjudicator
import n0sys.state as state
import verify_phase1 as oracle


def runtime_faults():
    """Execute the affected operation and submit its named observation for audit."""
    def observe(method, key, field, change):
        def execute():
            ev = bench.Evaluation()
            f5, f6, f7, f8 = map(bench.load, bench.FILES)
            args = {"phase0": (), "promotion": (), "singletons": (f5,), "pair": (f6,), "worlds": (f6,),
                    "transfers": (f7, f6["law"]), "timelines": (f8, f6["law"])}
            with change:
                getattr(ev, method)(*args[method])
            return ev.observations[key][field]
        return (("report", "observations", key, field), f"obs/{key}/{field}", execute)

    original = adjudicator._conflict_edges_touching

    def suppress(kind):
        def filtered(g, nodes):
            return [e for e in original(g, nodes) if e.edge_kind != kind]
        return patch.object(adjudicator, "_conflict_edges_touching", filtered)

    for name, method, key, kind in [
        ("minimal_withdrawal", "pair", "minimal/G2", "retracts"),
        ("lost_promotion_path", "promotion", "promotion/after", "refutes"),
        ("ignore_target", "timelines", "target/after/transfer", "refutes"),
        ("ignore_initial_refutation", "phase0", "F2/q_B", "retracts"),
        ("phase0_transitive", "phase0", "F2/q_D", "retracts"),
        ("accept_revoked_replay", "singletons", "replay/revoked", "retracts"),
        ("drop_remote_revocation", "pair", "F6/G2", "retracts"),
        ("ignore_disabled_switch", "worlds", "F6/W012/013", "refutes"),
        ("ignore_competitor_conflict", "transfers", "F7/competitor", "refutes"),
    ]:
        yield name, *observe(method, key, "live", suppress(kind))

    for kind in ("retracts", "refutes"):
        for query in ("node", "transfer"):
            key = f"F8/{kind}/withdraw/{query}"
            yield f"drop_{kind}_{query}", *observe("timelines", key, "live", suppress(kind))
            keep = tuple(k for k in state.CONFLICT_KINDS if k != kind)
            yield f"stale_{kind}_{query}", *observe(
                "timelines", key, "D", patch.object(state, "CONFLICT_KINDS", keep))

    def proof_key(graph, root):
        return bench.dependency_closure(graph, root).dependency_closure_hash

    def source_only(graph, edge):
        return graph.adjudication_state_hash(graph.get_edge(edge).src_id)

    for name, key, field, method, replacement in [
        ("cache_by_proof", "F8/retracts/withdraw/node", "hit_D", "adjudication_state_hash", proof_key),
        ("constant_state", "F8/refutes/base/node", "state", "adjudication_state_hash",
         lambda g, n: "0" * 64),
        ("omit_target", "target/after/transfer", "D", "adjudication_transfer_state_hash", source_only),
        ("bind_whole_graph", "F8/retracts/unrelated/node", "hit_D", "adjudication_state_hash",
         lambda g, n: bench.digest(g.to_dict())),
        ("forge_transfer", "metadata/locator", "state", "adjudication_transfer_state_hash",
         lambda g, e: "a" * 64),
    ]:
        yield name, *observe("timelines", key, field, patch.object(bench.EvidenceGraph, method, replacement))

    yield "cache_ignores_incoming", *observe(
        "timelines", "incoming/after", "D",
        patch.object(bench.EvidenceGraph, "adjudication_state_hash", proof_key))
    yield "cache_ignores_promotion", *observe(
        "promotion", "promotion/after", "D",
        patch.object(bench.EvidenceGraph, "adjudication_state_hash", proof_key))
    yield "collapse_parallel_supports", *observe(
        "timelines", "F8/refutes/rescope/node", "hit_D",
        patch.object(bench.EvidenceGraph, "adjudication_state_hash", proof_key))
    yield "invalid_diamond", *observe("pair", "F6/G1", "live",
                                     patch.object(bench.controls, "diamond", lambda law: 3))
    for variant in ("shared", "wrong"):
        yield "trust_" + variant, *observe("singletons", "replay/" + variant, "live",
                                          patch.object(bench.controls, "verifier", lambda g: lambda *_: True))
    for key in ("bad_ray", "threshold_19_4", "negative_pivot", "den_zero"):
        yield "trust_" + key, *observe(
            "phase0", "F4/q_N_b_forged_" + key, "live",
            patch.object(bench.VergeAdapter, "certificate_verifier", lambda *_: True))

    def local_leak(graph, roots, policy):
        return bench.digest(graph.to_dict())

    yield "leak_world", *observe("worlds", "F6/W123/012", "local",
                                 patch.object(bench, "neighborhood", local_leak))


def input_faults(clean):
    """Recompute decisions from corrupted inputs, including both equality boundaries."""
    for tag, index, field, bad in [
        ("F5", 0, "score", "0"), ("F5", 22, "truth", False), ("F5", 71, "score", "1"),
        ("F7", 0, "score", "1/2"), ("F7", 1, "truth", True), ("F7", 2, "score", "1/2"),
        ("all", 107, "score", "1"), ("all", 108, "truth", True),
    ]:
        def rerun(tag=tag, index=index, field=field, bad=bad):
            rows = [r.copy() for r in clean["report"]["cases"] if tag == "all" or r["id"][:2] == tag]
            rows[index][field] = bad
            return bench.thresholds(rows)
        # A change can split or merge score classes while leaving the best
        # cut intact. Compare the entire sweep and require a specific witness.
        witness = {("F5", 0): 2, ("F5", 71): 8, ("F7", 2): 4}.get((tag, index))
        target = f"cut/{tag}/{witness}" if witness is not None else "optimum/" + tag
        yield f"recompute_{tag}_{field}_{index}", ("report", "sweeps", tag), target, rerun

    def swapped():
        fixture = bench.load(bench.FILES[1])
        for world in fixture["pair"]:
            world["binding"] = not world["binding"]
        ev = bench.Evaluation()
        ev.pair(fixture)
        rows = clean["report"]["cases"].copy()
        for i, result in enumerate(ev.cases, 101):
            rows[i] = dict(rows[i], truth=result["truth"], expected=result["expected"])
        return rows
    yield "swap_both_labels", ("report", "cases"), "case/101", swapped


def receipt_faults():
    """Independent single-field corruptions. Any extra or unrelated kill fails attribution."""
    def fault(name, path, check, replacement):
        return name, ("report", *path), check, lambda: replacement

    for index, field, replacement in [
        (0, "expected", "refuted"), (8, "truth", True), (14, "D", True), (17, "D", True),
        (29, "truth", True), (100, "C", False), (101, "truth", False), (102, "truth", True),
        (103, "choices", ["012"]), (106, "B", "123"), (107, "A", True), (108, "D", True),
        (116, "C", False), (129, "D", True)
    ]:
        yield fault(f"case_{index}_{field}", ("cases", index, field), f"case/{index}", replacement)

    for tag, index, field, bad in [
        ("F5", 0, "errors", 0), ("F5", 5, "f1", "1"), ("F5", 7, "tau", "1"),
        ("F5", 8, "mask", "1" * 72), ("F5", 10, "side", "ge"),
        ("F7", 0, "tau", "1/4"), ("F7", 1, "mask", "011"), ("F7", 3, "mask", "001"),
        ("F7", 5, "mask", "000"), ("F7", 8, "mask", "000"), ("F7", 10, "mask", "100"),
        ("F7", 12, "mask", "110"), ("all", 2, "errors", 0)
    ]:
        yield fault(f"cut_{tag}_{index}", ("sweeps", tag, "cuts", index, field), f"cut/{tag}/{index}", bad)

    for name, key, field, bad in [
        ("counter_suppressed", "F8/refutes/counter/node", "live", "refuted"),
        ("lost_witness", "F8/retracts/withdraw/node", "witnesses", []),
        ("rewrite_history", "F8/refutes/retag/transfer", "stored", "0"*64),
        ("scope_hit", "F8/retracts/rescope/node", "hit_D", True),
        ("fake_miss", "F8/refutes/withdraw/transfer", "hit_C", False),
        ("forged_proof", "F8/refutes/withdraw/node", "proof", "1"*64),
        ("stale_injection", "F8/refutes/retag/node", "D", "verified"),
        ("target_stale", "target/after/transfer", "hit_D", True),
        ("omit_promotion", "F1/q_T_cond2_proven", "state", "2"*64),
    ]:
        yield fault(name, ("observations", key, field), f"obs/{key}/{field}", bad)
    for name, path, value in [
        ("erase_edge", ("profiles", "G1", "edges", 0, 1), "depends_on"),
        ("change_degree", ("profiles", "G2", "stars", 0, 0, 2), 2),
        ("alter_fold", ("diamond", "refutations", "0123", 1), 1),
        ("truncate_domain", ("diamond", "size"), 624),
        ("probe_pair", ("transcripts", "123", 5, 1), [[1, 0], [0, 1]]),
        ("probe_ceiling", ("probe_bounds", "all"), "1/2"),
        ("probe_single", ("probe_bounds", "1"), "1"),
        ("chain_swap", ("valid_chains", 0, 1), 72),
        ("missing_guard", ("write_errors", "F3"), {}),
    ]:
        yield fault(name, ("details", *path), "details/" + path[0], value)
    yield fault("empirical_overclaim", ("scope", "empirical"), "scope", True)
    yield fault("drop_mutant", ("phase0", "mutants"), "phase0", 78)
    yield fault("claim_perfect", ("scores", "F5", 0), "scores/F5", 72)
    yield fault("bool_as_int", ("gates", "KG-4"), "gates/KG-4", 1)


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    if len(sys.argv) > 2:
        parser.error("only one option is permitted")
    parser.parse_args()
    audit = oracle.Audit()
    clean = oracle.black_box()
    oracle.require(not audit.failures(clean), "failed unmutated positive control")
    outcomes = {}
    counts = {}
    for group, stream in [("runtime", runtime_faults()), ("input", input_faults(clean)),
                          ("receipt", receipt_faults())]:
        counts[group] = 0
        for name, path, target, produce in stream:
            counts[group] += 1
            oracle.require(name not in outcomes and target in audit.ledger, name)
            try:
                # Replace only the assigned operand of the independent check.
                # A crash, even in a deliberately corrupted operator, is no kill.
                value = produce()
                obj = clean
                for part in path[:-1]:
                    obj = obj[part]
                original = obj[path[-1]]
                try:
                    obj[path[-1]] = value
                    failures = audit.failures(clean)
                finally:
                    obj[path[-1]] = original
                assigned = failures == [target]
                if path[:2] == ("report", "sweeps") and group == "input":
                    allowed = ("cut/" + path[2] + "/", "optimum/" + path[2])
                    assigned = target in failures and all(f.startswith(allowed) for f in failures)
                if name == "swap_both_labels":
                    assigned = failures == ["case/101", "case/102"]
                status = ("killed" if assigned else "misattributed" if failures else "survivor")
            except Exception as exc:
                status = "crash"
                failures = [type(exc).__name__]
            outcomes[name] = {"status": status, "target": target, "failures": failures}
    total = len(outcomes)
    results = {kind: sum(o["status"] == kind for o in outcomes.values())
               for kind in ("killed", "survivor", "misattributed", "crash")}
    ok = total >= 40 and results["killed"] == total and not audit.failures(clean)
    print(oracle.encode(dict(total=total, killed=results["killed"], survivors=results["survivor"],
                             misattributed=results["misattributed"], crashes=results["crash"],
                             groups=counts, ok=ok, mutations=outcomes)).decode())
    return int(not ok)


if __name__ == "__main__":
    sys.exit(main())
