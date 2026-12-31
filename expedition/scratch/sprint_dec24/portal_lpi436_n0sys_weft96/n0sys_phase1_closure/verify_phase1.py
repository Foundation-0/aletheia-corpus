"""Independent finite oracle. The only interface to the implementation is JSON.

Construct the expected records from inert fixture data and the mathematical
specification. Use fixed-point reachability, principal matrix identities,
coefficient vectors, exhaustive observation classes and order statistics.
No imports of the benchmark, graph library, loader or Phase 0 checker.
"""

import argparse
import hashlib
import json
import os
import subprocess
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent
os.environ.update(CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE="1")
OK = "verified"
BAD = "refuted"
DENY = "rejected_unsupported_promotion"
SCOPE_ERROR = "rejected_incompatible_assumptions"
OPEN = "abstain_incomplete_closure"
COUNTER = "abstain_unresolved_conflict"
LAW = {"a": 2, "b": 1, "modulus": 5, "inputs": [1, 0, 0, 0], "output": 4}
TRIPLES = ["012", "013", "023", "123"]
PROBES = ["", "0", "1", "2", "3", "01", "02", "03", "12", "13", "23"]
BASE = [["A", "B", "transfers_to", "writes"], ["P", "A", "supports", "proof"],
        ["Q", "P", "supports", "proof"]]
IDENTITY = [[1, 0], [0, 1]]
ZERO = [[0, 0], [0, 0]]


def require(value, message):
    if not value:
        raise ValueError(message)


def encode(data):
    return json.dumps(data, ensure_ascii=True, sort_keys=True, separators=(",", ":")).encode()


def hash_of(data):
    return hashlib.sha256(encode(data)).hexdigest()


def parse(raw):
    def fail(value):
        raise ValueError("unexpected number " + value)

    def mapping(items):
        obj = {}
        for k, v in items:
            require(k not in obj, "duplicate key")
            obj[k] = v
        return obj
    return json.loads(raw, object_pairs_hook=mapping, parse_constant=fail, parse_float=fail)


def read_fixtures():
    files = sorted(ROOT.joinpath("fixtures").glob("*.json")) + sorted(ROOT.joinpath("fixtures_phase1").glob("*.json"))
    require(len(files) == 8, "fixture inventory")
    return [parse(p.read_bytes()) for p in files]


def black_box():
    flags = ["-I", "-B"]
    if sys.flags.optimize:
        flags.append("-O")
    if "error" in sys.warnoptions:
        flags += ["-W", "error"]
    run = subprocess.run([sys.executable, *flags, "benchmark_phase1.py", "--trace"],
                         cwd=ROOT, capture_output=True, check=True)
    require(not run.stderr, "benchmark stderr")
    return parse(run.stdout)


def schur(c):
    """Specialized known-answer check for the sealed pencil and forgeries."""
    def q(x):
        return F(x["num"], x["den"])

    def matrix(x):
        return [[q(a) for a in r] for r in x]

    try:
        a, b = matrix(c["A"]), matrix(c["C"])
        t = q(c["alpha_star"])
        v = list(map(q, c["ray"]))
        l, d = matrix(c["ldl"]["L"]), list(map(q, c["ldl"]["D"]))
        lo, hi = q(c["alpha_lo"]), q(c["alpha_hi"])
    except ZeroDivisionError:
        return DENY
    if a != [[1, 0, 0], [0, 0, 0], [0, 0, 0]] or b != [[0, -1, -1], [-1, 2, -2], [-1, -2, 3]]:
        return SCOPE_ERROR if b[1][0] == b[0][1] and b[2][0] == b[0][2] and b[2][1] == b[1][2] else DENY
    # The trailing block has positive leading minors 2 and 2.
    # det(t A + C) = 2t - 9. The null ray must be a multiple of (2,5,4).
    if 2 * t != 9 or not lo < t <= hi or not v[0] or 2*v[1] != 5*v[0] or v[2] != 2*v[0]:
        return DENY
    if min(d) < 0:
        return DENY
    for i, j in product(range(3), repeat=2):
        if j >= i and l[i][j] != int(i == j):
            return DENY
        if sum(l[i][k]*l[j][k]*d[k] for k in range(3)) != t*a[i][j] + b[i][j]:
            return DENY
    return OK


class Relation:
    """Tables indexed by record ID, plus fixture-local aliases for construction."""

    def __init__(self):
        self.nodes = {}
        self.edges = {}
        self.names = {}

    def put(self, alias, **data):
        node = "kind" in data
        data.update(seq=len(self.names) + 1, schema_version="0.1.0")
        ident = hash_of(data)
        data["node_id" if node else "edge_id"] = ident
        (self.nodes if node else self.edges)[ident] = data
        self.names[alias] = ident
        return ident

    def wire(self):
        return dict(nodes=list(self.nodes.values()), edges=list(self.edges.values()),
                    seq=len(self.names), schema_version="0.1.0")

    def upstream(self, root, promotions=True):
        seen = {root}
        while True:
            size = len(seen)
            for e in self.edges.values():
                u, v = e["src_id"], e["dst_id"]
                if e["edge_kind"] == "supports" and v in seen:
                    seen.add(u)
                if e["edge_kind"] == "depends_on" and u in seen:
                    seen.add(v)
            if promotions:
                for n in seen.copy():
                    annotation = self.nodes[n]["payload"].get("_promotion", {})
                    seen.update(annotation.get("promoted_from", []))
            if size == len(seen):
                return seen

    def connect(self, spec, alias=None, **tags):
        u, v, kind, scope = spec
        src, dst = self.names[u], self.names[v]
        props = dict(edge_kind=kind, src_id=src, dst_id=dst, source_rev="records",
                     locator=u + "->" + v, scope=scope, assumptions_required=[],
                     dependency_closure_hash=hash_of(sorted(self.upstream(src, False))))
        props.update(tags)
        self.put(alias if alias is not None else len(self.edges), **props)

    def finite(self, name, kind, content=None, cert=None, source="records"):
        body = dict(content or {})
        if cert is not None:
            body["_promotion"] = dict(promoted_from=[], proof=dict(
                kind="exact_certificate", verifier="finite", certificate=cert))
        self.put(name, kind=kind, subject=name, locator=name, source_rev=source,
                 statement="Replay " + name, assumptions=[], domain_tag="finite", payload=body)

    def state(self, root):
        proof = self.upstream(root)
        relevant = set()
        for k, e in self.edges.items():
            if e["edge_kind"] == "transfers_to":
                if e["dst_id"] == root:
                    relevant.add(k)
            elif {e["src_id"], e["dst_id"]} & proof:
                relevant.add(k)
        challenges = self.attacks(proof)
        relevant.update(e["edge_id"] for e in self.attacks({x["src_id"] for x in challenges}))
        boundary = set(proof)
        for key in relevant:
            boundary.update(self.edges[key][attr] for attr in ("src_id", "dst_id"))
        return hash_of(dict(format="adjudication-node-v1", root=root, proof=sorted(proof),
                            edges=[self.edges[i] for i in sorted(relevant)],
                            nodes=[self.nodes[i] for i in sorted(boundary)]))

    def attacks(self, targets):
        return [e for e in self.edges.values() if e["dst_id"] in targets
                and e["edge_kind"] in ("refutes", "retracts")]

    def compatible(self, u, v):
        a, b = self.nodes[u], self.nodes[v]
        return (a["domain_tag"] == b["domain_tag"] and
                all(p in b["assumptions"] for p in a["assumptions"]))

    def verdict(self, root, policy):
        n = self.nodes[root]
        upstream = self.upstream(root)
        attacks = self.attacks(upstream)
        if attacks:
            counter = self.attacks({e["src_id"] for e in attacks})
            return (COUNTER if counter else BAD), [e["edge_id"] for e in attacks + counter]
        for e in self.edges.values():
            if (e["edge_kind"] == "transfers_to" and e["dst_id"] == root
                    and not self.compatible(e["src_id"], root)):
                return SCOPE_ERROR, [e["edge_id"]]
        if n["kind"] != "proven_under_assumptions":
            return OPEN, []
        payload = n["payload"]
        proof = payload["_promotion"]["proof"]
        if proof["kind"] == "support_edges":
            for ref in proof["edge_ids"]:
                edge = self.edges[ref]
                require(edge["edge_kind"] == "supports" and self.compatible(edge["src_id"], root),
                        "invalid promotion")
            return OK, []
        c = proof["certificate"]
        if c.get("family") == "Q_Schur":
            if c["domain_tag"] != n["domain_tag"] or c["assumptions"] != n["assumptions"]:
                return SCOPE_ERROR, []
            return (OPEN if policy == "off" else schur(c)), []
        if "law" in c:
            law = c["law"]
            dot = sum(a*b for a, b in zip((4, 2, 2, 1), law["inputs"]))
            return (OK if law == LAW and dot % 5 == law["output"] else DENY), []
        witness = self.nodes[self.names["replay"]]
        total = sum(range(c["n"] + 1))
        eligible = (self.names["replay"] in upstream and witness["source_rev"] != n["source_rev"]
                    and witness["payload"]["sum"] == total == c["sum"] == payload["sum"]
                    and payload["evidence"] == "independent_replay")
        return (OK if eligible else DENY), []

    def inspect(self, names, policy):
        ids = [self.names[n] for n in names]
        incident = [e for e in self.edges.values() if e["src_id"] in ids or e["dst_id"] in ids]
        local = {x[f] for x in incident for f in ("src_id", "dst_id")} | set(ids)
        view = [policy, ids, [node for k, node in self.nodes.items() if k in local], incident]
        root = ids[0]
        status, witnesses = self.verdict(root, policy)
        state = self.state(root)
        stored = None
        if len(ids) > 1:
            target = ids[1]
            other, evidence = self.verdict(target, policy)
            if other == BAD:
                status, witnesses = BAD, evidence
            elif status != BAD:
                if status != OK:
                    status, witnesses = DENY, []
                elif not self.compatible(root, target):
                    status, witnesses = SCOPE_ERROR, []
                elif other != OK:
                    status = other if other in (DENY, SCOPE_ERROR) else OPEN
                    witnesses = evidence
            proposed = [e for e in incident if e["src_id"] == root and e["dst_id"] == target
                        and e["edge_kind"] == "transfers_to"]
            if proposed:
                stored = proposed[0]["dependency_closure_hash"]
                state = hash_of(dict(format="adjudication-transfer-v1", source=state,
                                     target=self.state(target), proposal=proposed[0]))
            else:
                state = hash_of(["hypothesis", state, self.state(target)])
        return dict(local=hash_of(view), proof=hash_of(sorted(self.upstream(root))),
                    stored=stored, state=state, live=status, witnesses=witnesses)


def legacy(data):
    g = Relation()
    errors = {}
    for step in data["steps"]:
        key = step["key"]
        if step["op"] == "add_edge":
            src, dst = step["src"], step["dst"]
            kind = step["edge_kind"]
            left, right = (g.nodes[g.names[k]]["assumptions"] for k in (src, dst))
            if kind == "supports" and any(a not in right for a in left):
                errors[key] = "incompatible_assumptions"
                continue
            g.connect([src, dst, kind, step["scope"]], key, source_rev=step["source_rev"],
                      locator=step["locator"], assumptions_required=[
                          data["predicates"][a] for a in step["assumptions_required"]])
        else:
            body = dict(step.get("payload", {}))
            if step["kind"] == "proven_under_assumptions":
                if "proof" not in step:
                    errors[key] = "unsupported_promotion"
                    continue
                proof = step["proof"].copy()
                if "edge_ids" in proof:
                    proof["edge_ids"] = [g.names[k] for k in proof["edge_ids"]]
                    refs = [g.edges[k]["dst_id"] for k in proof["edge_ids"]]
                else:
                    proof["certificate"] = data["certificates"][proof.pop("certificate_key")]
                    proof["claim_node_id"] = g.names[proof["claim_node_id"]]
                    refs = [proof["claim_node_id"]]
                body["_promotion"] = dict(proof=proof, promoted_from=refs)
            fields = {k: step[k] for k in ("kind", "source_rev", "locator", "subject",
                                           "statement", "domain_tag")}
            g.put(key, **fields, assumptions=[data["predicates"][a] for a in step["assumptions"]],
                  payload=body)
    require(errors == {s["key"]: s["expect_error"] for s in data["steps"] if "expect_error" in s},
            "write failures")
    return g, errors


def network(keys, edges, g=None):
    if g is None:
        g = Relation()
    for k in keys:
        if k.rstrip("'") in {"A", "B"}:
            g.finite(k, "proven_under_assumptions", {"law": LAW}, {"law": LAW})
        else:
            g.finite(k, "refutation" if k.startswith(("X", "Y", "Z")) else "claimed")
    for e in edges:
        g.connect(e)
    return g


def profiles_and_isomorphisms(first, second):
    """Enumerate bijections within equal directed degree and kind classes."""
    tables = []
    for g in (first, second):
        arcs = {(e["src_id"], e["edge_kind"], e["scope"], e["dst_id"]) for e in g.edges.values()}
        color = {n: (v["kind"], sum(t == n for _, _, _, t in arcs),
                     sum(s == n for s, _, _, _ in arcs)) for n, v in g.nodes.items()}
        profiles = {"stars": [], "edges": []}
        for n in color:
            adjacent = []
            for s, k, _, t in arcs:
                if s == n:
                    adjacent.append(["out", k, list(color[t])])
                    profiles["edges"].append([list(color[s]), k, list(color[t])])
                if t == n:
                    adjacent.append(["in", k, list(color[s])])
            profiles["stars"].append([list(color[n]), sorted(adjacent)])
        tables.append((arcs, color, {k: sorted(v) for k, v in profiles.items()}))
    (a, left, one), (b, right, two) = tables
    require(one == two and len(a) == len(b) == 8, "whole multiset")
    colors = sorted(set(left.values()))
    source = [n for c in colors for n in left if left[n] == c]
    candidates = [list(permutations(n for n in right if right[n] == c)) for c in colors]
    iso = []
    for blocks in product(*candidates):
        mapping = dict(zip(source, (n for block in blocks for n in block)))
        if {(mapping[u], r, tag, mapping[v]) for u, r, tag, v in a} == b:
            iso.append(mapping)
    require(iso and not any(m[first.names["A"]] == second.names["A"] for m in iso),
            "unrooted isomorphism but no query-preserving map")
    return {"G1": one, "G2": two}, len(iso)


def algebra():
    # Direct residue coefficients give an independent table for every fold.
    domain = list(product(range(5), repeat=4))
    table = [(4*x + 2*y + 2*z + w) % 5 for x, y, z, w in domain]
    misses = {}
    for i, j, k, l in permutations(range(4)):
        other = [(3*p[i] + 4*p[j] + 2*p[k] + p[l]) % 5 for p in domain]
        position = next(h for h, (a, b) in enumerate(zip(table, other)) if a != b)
        misses[f"{i}{j}{k}{l}"] = [list(domain[position]), table[position], other[position]]
    return {"table": hash_of(table), "size": 625, "refutations": misses}


def sweep(rows):
    """Generate cuts by rank. No classification by a numerical threshold."""
    scores = [F(r["score"]) for r in rows]
    distinct = sorted(set(scores))
    order = [distinct.index(q) for q in scores]
    cuts = []
    for side in ("ge", "le"):
        for index in range(2*len(distinct) + 1):
            rank = index // 2
            if index == 0:
                value = min(scores) - 1
            elif index == 2*len(distinct):
                value = max(scores) + 1
            elif index % 2:
                value = distinct[rank]
            else:
                value = F(distinct[rank] + distinct[rank - 1], 2)
            selected = (set(range(rank, len(distinct))) if side == "ge"
                        else set(range(rank + index % 2)))
            bits = [int(n in selected) for n in order]
            loss = hits = 0
            for bit, r in zip(bits, rows):
                if "choices" in r:
                    loss += r["truth"] != "012"
                else:
                    loss += bit ^ int(r["truth"])
                    hits += bit * r["truth"]
            record = dict(side=side, tau=str(value), mask="".join(map(str, bits)), errors=loss)
            if len(rows) in (72, 3):
                record["f1"] = str(F(2*hits, 2*hits + loss))
            cuts.append(record)
    best = min(cuts, key=lambda c: c["errors"])
    expected = dict(cuts=cuts, best=best)
    if "f1" in best:
        expected["best_f1"] = str(max(F(c["f1"]) for c in cuts))
    return expected


class Reference:
    def __init__(self):
        self.graphs = {}
        self.obs = {}
        self.rows = []
        self.details = {}
        self.cache = {}
        self.diagnostics = {}

    def record(self, g, key, names="AB", policy="finite", stream=None, score=None):
        obs = g.inspect(names, policy)
        self.graphs[key] = g.wire()
        for arm, field in (("C", "proof"), ("D", "state")):
            slot = (stream or key, tuple(names), policy, field, obs[field])
            obs["hit_" + arm] = slot in self.cache
            obs[arm] = self.cache.setdefault(slot, obs["live"])
        self.obs[key] = obs
        if score is not None:
            self.rows.append(dict(id=key, score=score, truth=obs["live"] == OK,
                                  expected=obs["live"], feature=hash_of([score, obs["local"]]),
                                  C=obs["C"] == OK, D=obs["D"] == OK))
        return obs

    def old(self, files):
        errors = {}
        for i, data in enumerate(files, 1):
            tag = "F" + str(i)
            g, errors[tag] = legacy(data)
            for q in data["queries"]:
                names = [q["node"]] if "node" in q else [q["transfer_src"], q["transfer_dst"]]
                policy = "verge" if i == 4 and not q.get("no_verifier") else "off"
                promoted = all("_promotion" in g.nodes[g.names[n]]["payload"] for n in names)
                obs = self.record(g, tag + "/" + q["key"], names, policy, tag,
                                  "3/4" if promoted else "1/4")
                require(obs["live"] == q["expected_status"], "independent phase 0 " + q["key"])
        self.details["write_errors"] = errors

    def singleton(self, f):
        rows = []
        for surface, size, replay in (("3/4", 24, 2), ("4/5", 20, 4), ("7/8", 16, 6), ("19/20", 12, 8)):
            for j in range(size):
                n = len(rows) + 1
                total = sum(range(n + 1))
                d = dict(key=f"s{n:02}", n=n, surface=surface, source="formula", sum=total,
                         evidence="single_source")
                if j >= size - replay:
                    d.update(evidence="independent_replay",
                             witness=dict(source="enumeration", sum=total))
                rows.append(d)
        require(encode(rows) == encode(f["singletons"]), "overlap schedule or replay")
        for i, item in enumerate(rows):
            self.sum_graph(item, "F5/" + item["key"], item["surface"])
        pos = rows[22]
        self.sum_graph(dict(pos, source="enumeration"), "replay/shared")
        self.sum_graph(dict(pos, witness={"source": "enumeration", "sum": 0}), "replay/wrong")
        self.sum_graph({k: v for k, v in pos.items() if k != "witness"}, "replay/missing")
        self.sum_graph(pos, "replay/revoked")
        control = f["valid_chain_control"]
        require(control == dict(low_count=52, high_count=20, singleton_scores=["1/4", "3/4"],
                                contest=["1/2", "3/4"], cut="3/4"), "chain control")
        outcomes = [F(1, 4)] * 52 + [F(3, 4)] * 20
        wins = len(outcomes) * int(F(1, 2) < F(control["cut"]) <= F(3, 4))
        self.details["valid_chains"] = [[wins, outcomes.count(F(control["cut"]))], [wins, wins]]

    def sum_graph(self, item, key, score=None):
        g = Relation()
        alias = item["key"]
        if "witness" not in item:
            g.finite(alias, "claimed", item, source=item["source"])
        else:
            g.finite("replay", "claimed", item["witness"], source="enumeration")
            g.finite(alias, "proven_under_assumptions", item,
                     {"n": item["n"], "sum": item["sum"]}, item["source"])
            g.connect(["replay", alias, "supports", "sum"])
        if key == "replay/revoked":
            g.put("audit", kind="refutation", source_rev="audit", locator="audit", subject="sum",
                  statement="withdraw", domain_tag="finite", assumptions=[], payload={})
            g.connect(["audit", "replay", "retracts", "sum"], source_rev="audit", locator="audit")
        self.record(g, key, [alias], score=score)

    def pair(self, f):
        require(f["query"] == ["A", "B"] and f["common"] == BASE and f["law"] == LAW
                and f["surface"] == "1/2" and len(f["pair"]) == 2, "G1/G2 inputs")
        tiny = [network("AB", BASE[:1]), network("ABC", BASE[:1] + [["C", "A", "retracts", "record"]])]
        inputs = []
        for i, g in enumerate(tiny, 1):
            obs = self.record(g, f"minimal/G{i}")
            inputs.append([g.nodes[g.names[k]] for k in "AB"] +
                          [[e["src_id"], e["dst_id"], e["scope"]] for e in g.edges.values()
                           if e["edge_kind"] == "transfers_to"])
            require(obs["live"] == [OK, BAD][i-1], "minimal pair")
        require(inputs[0] == inputs[1], "minimal endpoint collision")
        twins = []
        for i, kind in enumerate(("supports", "retracts")):
            name = "G" + str(i + 1)
            k = "F6/" + name
            edges = BASE + [["R", "Q", kind, "record"]]
            require(f["pair"][i] == dict(name=name, binding=i == 0, remote=edges[-1]), "G1/G2 truth")
            raw = self.record(network("ABPQR", edges), k + "/original")
            extra = [["A'", "B'", "transfers_to", "writes"], ["P'", "A'", "supports", "proof"],
                     ["Q'", "P'", "supports", "proof"],
                     ["R'", "Q'", ("retracts", "supports")[i], "record"]]
            g = network(["A'", "B'", "P'", "Q'", "R'"], extra, network("ABPQR", edges))
            twins.append(g)
            obs = self.record(g, k, score="1/2")
            require(obs["live"] == raw["live"] == [OK, BAD][i] and obs["local"] == raw["local"],
                    "padding changed query")
        require(self.obs["F6/G1"]["local"] == self.obs["F6/G2"]["local"], "endpoint view")
        self.details["profiles"], count = profiles_and_isomorphisms(*twins)
        self.diagnostics["unrooted_isomorphisms"] = count
        self.diagnostics["root_preserving_isomorphisms"] = 0
        self.details["diamond"] = algebra()

    def switches(self, f):
        require(f["switches"] == dict(ports="0123", slots=3, probe_limit=2, worlds=TRIPLES,
                                       required_edge="supports", off_edge="refutes", join="Q",
                                       on_matrix=IDENTITY, off_matrix=ZERO), "switch contract")
        transcripts = {}
        views = []
        for world in TRIPLES:
            key = "F6/W" + world
            answers = {}
            local = []
            for toggle in PROBES + TRIPLES:
                records = []
                for port in "0123":
                    if port in world:
                        records.append(["S" + port, "Q", "supports", "enable"])
                    if port not in toggle:
                        records.append(["X" + port, "S" + port, "refutes", "off"])
                g = network([*"ABPQ", "S0", "X0", "S1", "X1", "S2", "X2", "S3", "X3"], BASE + records)
                obs = self.record(g, key + "/" + toggle)
                active = all(port in toggle for port in world)
                require(obs["live"] == (OK if active else BAD), "triple transfer")
                answers[toggle] = IDENTITY if active else ZERO
                local.append(obs["local"])
            transcript = [[p, answers[p]] for p in PROBES]
            views.append(local)
            transcripts[world] = transcript
            row = dict(id=key, truth=world, score="1/2", choices=TRIPLES,
                       feature=hash_of(["1/2", local, transcript, TRIPLES]))
            for arm in "CD":
                wins = [s for s in TRIPLES if self.obs[key + "/" + s][arm] == OK]
                require(wins == [world], "nonunique transfer winner")
                row[arm] = wins[0]
            self.rows.append(row)
        require(len(set(map(encode, views))) == 1, "switch views")
        bounds = {}
        for index, name in enumerate(PROBES + ["all"]):
            signatures = [encode(t if name == "all" else t[index]) for t in transcripts.values()]
            # Exhaust the deterministic actions, one triple for each possible view.
            labels = list(dict.fromkeys(signatures))
            wins = [sum(guess[labels.index(sig)] == world for sig, world in zip(signatures, TRIPLES))
                    for guess in product(TRIPLES, repeat=len(labels))]
            require(wins == [1, 1, 1, 1], "probe ceiling")
            bounds[name] = str(F(max(wins), 4))
        self.details.update(transcripts=transcripts, probe_bounds=bounds)

    def threshold_witness(self, f):
        require(f["common"] == BASE and len(f["transfers"]) == 3, "threshold inputs")
        for i, role in enumerate(("singleton", "competitor", "winner")):
            score = str(F(i + 1, 4))
            link = ["R", "Q", "refutes" if i == 1 else "supports", "record"]
            require(f["transfers"][i] == dict(surface=score, role=role, remote=link, admit=i != 1),
                    "threshold truth")
            self.record(network("ABPQR", BASE + [link]), "F7/" + role, score=score)

    def invalidation(self, f):
        keys = "ABPQRXYUVZ"
        start = [BASE[1], ["P", "Q", "depends_on", "proof"], ["R", "Q", "supports", "original"], BASE[0]]
        edits = [["unrelated", ["U", "V", "supports", "separate"]],
                 ["rescope", ["R", "Q", "supports", "revised"]],
                 ["withdraw", ["X", "R", "$kind", "original"]],
                 ["retag", ["X", "R", "$kind", "revised"]],
                 ["counter", ["Y", "X", "retracts", "contested"]]]
        require(f["initial"] == start and f["nodes"] == list(keys) and f["events"] == edits
                and f["surface"] == "3/4" and f["kinds"] == ["retracts", "refutes"]
                and f["target_event"] == ["Z", "B", "refutes", "target"], "timeline")
        for kind in ("retracts", "refutes"):
            stream = "F8/" + kind
            for i, step in enumerate(["base", "unrelated", "rescope", "withdraw", "retag", "counter"]):
                history = [[s, t, kind if k == "$kind" else k, scope] for _, (s, t, k, scope) in edits[:i]]
                g = network(keys, start + history)
                for name, roots in (("node", "A"), ("transfer", "AB")):
                    obs = self.record(g, stream + "/" + step + "/" + name, roots,
                                      stream=stream, score="3/4")
                    expected = [OK, OK, OK, BAD, BAD, COUNTER if name == "node" else DENY]
                    require(obs["live"] == expected[i] and obs["D"] == expected[i] and obs["C"] == OK
                            and obs["hit_D"] == (i == 1) and obs["hit_C"] == (i > 0)
                            and (name == "node" or obs["proof"] == obs["stored"]), "timeline cache")
        g = network(keys, start)
        self.record(g, "incoming/before", "A", stream="incoming")
        g.put("cross", kind="claimed", subject="cross", source_rev="audit", locator="cross",
              statement="suggest", assumptions=[], payload={}, domain_tag="other")
        g.connect(["cross", "A", "transfers_to", "suggest"], source_rev="audit", locator="cross")
        after = self.record(g, "incoming/after", "A", stream="incoming")
        require(after["C"] == OK and after["D"] == SCOPE_ERROR, "recorded transfer sensitivity")
        for field, kwargs in (("control", {}), ("locator", {"locator": "alt"}),
                              ("source_rev", {"source_rev": "correction"}),
                              ("scope", {"scope": "other"}),
                              ("assumptions_required", {"assumptions_required": [{"name": "H"}]})):
            g = network(keys, start)
            g.connect(["X", "R", "retracts", "original"], **kwargs)
            self.record(g, "metadata/" + field)
        require(len({v["state"] for k, v in self.obs.items() if k.startswith("metadata/")}) == 5,
                "scope/provenance")
        for event, extra in [("before", []), ("after", [f["target_event"]])]:
            g = network(keys, start + extra)
            for name, roots in (("node", "A"), ("transfer", "AB")):
                obs = self.record(g, f"target/{event}/{name}", roots, stream="target")
                require(obs["hit_D"] == (name == "node" and event == "after"), "target sensitivity")

    def finish(self):
        sweeps = {tag: sweep([r for r in self.rows if tag == "all" or r["id"][:2] == tag])
                  for tag in ("all", "F5", "F7")}
        require(sweeps["F5"]["best"]["errors"] == 16 and sweeps["F5"]["best_f1"] == "7/12",
                "F5 envelope")
        require({c["mask"] for c in sweeps["F7"]["cuts"]} ==
                {"000", "100", "110", "111", "011", "001"}, "F7 cuts")
        table = {}
        best = sweeps["all"]["best"]
        for r in self.rows:
            if "choices" in r:
                r["A"] = min(TRIPLES)
            else:
                x, t = F(r["score"]), F(best["tau"])
                r["A"] = x <= t if best["side"] == "le" else x >= t
            group = [q["truth"] for q in self.rows if q["feature"] == r["feature"]]
            options = TRIPLES if "choices" in r else [False, True]
            r["B"] = max(options, key=group.count)
        for i in range(1, 9):
            tag = "F" + str(i)
            rows = [r for r in self.rows if r["id"].startswith(tag)]
            table[tag] = [sum(r[arm] == r["truth"] for r in rows) for arm in "ABCD"] + [len(rows)]
        require(table["F6"][1] == 2 and table["F8"][2] == 12 and
                all(s[3] == s[4] for s in table.values()), "oracle scorecard")
        require(len(self.rows) == 134 and len(self.obs) == len(self.graphs) == 211, "inventory")
        return {"graphs": self.graphs, "report": {
            "observations": self.obs, "cases": self.rows, "scores": table, "sweeps": sweeps,
            "phase0": {"checks": 65, "mutants": 79, "ok": True},
            "arms": ["scalar_global_threshold", "pairwise_local_only", "cached_proof_hash_only",
                     "n0sys_typed_global_closure"],
            "scope": {"level": "N1_provisional", "empirical": False,
                      "title": "Phase 1 Deterministic Structural Controls & Impossibility Witnesses"},
            "details": self.details, "gates": {"KG-" + str(i): True for i in range(1, 6)}}}

    def build(self):
        files = read_fixtures()
        self.old(files[:4])
        self.singleton(files[4])
        self.pair(files[5])
        self.switches(files[5])
        self.threshold_witness(files[6])
        self.invalidation(files[7])
        g, _ = legacy(files[0])
        names = ["T_cond2_proven"]
        before = self.record(g, "promotion/before", names, "off", "promotion")
        g.put("audit", kind="refutation", source_rev="audit", locator="withdrawal",
              subject="T", statement="withdraw", assumptions=[], payload={},
              domain_tag=g.nodes[g.names[names[0]]]["domain_tag"])
        g.connect(["audit", "proof_A", "refutes", "T"], source_rev="audit", locator="withdrawal")
        after = self.record(g, "promotion/after", names, "off", "promotion")
        require(before["D"] == after["C"] == OK and after["D"] == BAD, "promotion sensitivity")
        return self.finish()


def checks(data):
    """One named comparison per full graph, observation field, case and individual cut."""
    yield "inventory", [sorted(data), sorted(data["report"])]
    report = data["report"]
    for k, graph in data["graphs"].items():
        yield "graph/" + k, graph
    for k, fields in report["observations"].items():
        for field, value in fields.items():
            yield "obs/" + k + "/" + field, value
    for i, row in enumerate(report["cases"]):
        yield "case/" + str(i), row
    for tag, values in report["sweeps"].items():
        yield "optimum/" + tag, {k: v for k, v in values.items() if k != "cuts"}
        for i, cut in enumerate(values["cuts"]):
            yield f"cut/{tag}/{i}", cut
    for section in ("details", "scores", "gates"):
        for key, value in report[section].items():
            yield section + "/" + key, value
    for section in ("phase0", "arms", "scope"):
        yield section, report[section]


class Audit:
    """Compare typed JSON bytes, including key inventory, array order and multiplicity."""
    def __init__(self):
        model = Reference()
        self.expected = model.build()
        self.diagnostics = model.diagnostics
        self.ledger = {name: encode(value) for name, value in checks(self.expected)}

    def failures(self, candidate):
        observed = {name: encode(value) for name, value in checks(candidate)}
        failed = sorted(k for k in self.ledger.keys() | observed.keys()
                        if self.ledger.get(k) != observed.get(k))
        if not failed and encode(self.expected) != encode(candidate):
            failed.append("inventory")
        return failed


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    if len(sys.argv) > 2:
        parser.error("only one option is permitted")
    parser.parse_args()
    audit = Audit()
    supplied = black_box()
    failures = audit.failures(supplied)
    print(encode(dict(checks=len(audit.ledger), failed=failures, diagnostics=audit.diagnostics,
                      benchmark_sha256=hashlib.sha256(encode(supplied["report"]) + b"\n").hexdigest(),
                      graphs=len(audit.expected["graphs"]), ok=not failures)).decode())
    return int(bool(failures))


if __name__ == "__main__":
    sys.exit(main())
