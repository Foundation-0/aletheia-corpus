"""Finite, independently executable checks for the W9 ownership certificate."""

import argparse
from collections import Counter
from dataclasses import dataclass, replace
import hashlib
from itertools import combinations, permutations, product
import json
from pathlib import Path
import random
import re
import sys


ROOT = Path(__file__).resolve().parent
VALUES = (-1, 1)
SEEDS = tuple(range(901, 913))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def subsets(items):
    return tuple(frozenset(s) for n in range(len(items) + 1)
                 for s in combinations(items, n))


def apply_patch(state, patch):
    result = list(state)
    for key, value in patch:
        result[key] = value
    return tuple(result)


def overlaps(p, q):
    size = min(len(p), len(q))
    return p[:size] == q[:size]


def matches(p, x):
    return len(x) >= len(p) and all(a == b for a, b in zip(p, x))


def check_prefixes():
    paths = [s for n in range(4) for s in product(range(2), repeat=n)]
    cases = 0
    for p, q in product(paths, repeat=2):
        witnesses = [x for x in paths if matches(p, x) and matches(q, x)]
        require(overlaps(p, q) == bool(witnesses), "prefix/common extension")
        if witnesses:
            require(max((p, q), key=len) in witnesses, "missing least extension")
        cases += 1
    return {"binary_tree_depth": 3, "ordered_pairs": cases, "extensions_per_pair": len(paths)}


def check_ownership():
    keys = (0, 1)
    states = tuple(product(VALUES, repeat=2))
    owners = subsets(keys)
    patches = {o: [p for n in range(3) for p in product(
        tuple(product(sorted(o), VALUES)), repeat=n)] for o in owners}
    static = collisions = local = waves = 0
    for left, right in product(owners, repeat=2):
        for s in states:
            if left.isdisjoint(right):
                for a, b in product(patches[left], patches[right]):
                    ab = apply_patch(apply_patch(s, a), b)
                    ba = apply_patch(apply_patch(s, b), a)
                    require(ab == ba, "disjoint static patches")
                    static += 1
            for k in left & right:
                for v, w in permutations(VALUES):
                    a, b = ((k, v),), ((k, w),)
                    ab = apply_patch(apply_patch(s, a), b)
                    ba = apply_patch(apply_patch(s, b), a)
                    require(ab[k] == w and ba[k] == v and ab != ba, "shared-key collision")
                    collisions += 1

    # Each table enumerates ALL functions {-1,1} -> {-1,1}, not just increments.
    tables = tuple(product(VALUES, repeat=2))
    for s, f, g in product(states, tables, tables):
        def run(t, k):
            return apply_patch(t, ((k, (f, g)[k][int(t[k] == 1)]),))
        require(run(run(s, 0), 1) == run(run(s, 1), 0), "local worker commutation")
        local += 1
    for s in product(VALUES, repeat=4):
        expected = tuple((k + 2) * v + 1 for k, v in enumerate(s))
        for order in permutations(range(4)):
            t = s
            for k in order:
                t = apply_patch(t, ((k, (k + 2) * t[k] + 1),))
            require(t == expected, "wave differed from simultaneous local evaluation")
            waves += 1
    return {"ordered_static_cases": static, "max_patch_length": 2,
            "shared_key_collisions": collisions, "local_table_cases": local,
            "wave_orders_per_state": 24, "wave_executions": waves}


@dataclass(frozen=True)
class Node:
    id: int
    active: bool
    needs: tuple
    owned: tuple


def adjacent(nodes, edges):
    succ = {u: set() for u in nodes}
    for u, v in edges:
        succ[u].add(v)
    return succ


def kahn(nodes, edges):
    succ = adjacent(nodes, edges)
    degree = dict.fromkeys(nodes, 0)
    for children in succ.values():
        for v in children:
            degree[v] += 1
    ready = [u for u in nodes if not degree[u]]
    order = []
    while ready:
        u = ready.pop()
        order.append(u)
        for v in sorted(succ[u]):
            degree[v] -= 1
            if not degree[v]:
                ready.append(v)
    return tuple(order) if len(order) == len(nodes) else None


def dfs_cycle(nodes, edges):
    succ = adjacent(nodes, edges)
    color = dict.fromkeys(nodes, 0)

    def visit(u):
        color[u] = 1
        for v in succ[u]:
            if color[v] == 1 or (not color[v] and visit(v)):
                return True
        color[u] = 2
        return False

    return any(not color[u] and visit(u) for u in nodes)


def reachability(nodes, edges):
    # Non-reflexive closure: a diagonal pair actually witnesses a cycle.
    reachable = set(edges)
    for mid in nodes:
        reachable.update((a, b) for a in nodes for b in nodes
                         if (a, mid) in reachable and (mid, b) in reachable)
    return reachable


def reduce_dag(nodes, edges):
    require(kahn(nodes, edges) is not None, "reduction requires a DAG")
    kept = set(edges)
    for edge in sorted(edges):
        kept.remove(edge)
        if edge not in reachability(nodes, kept):
            kept.add(edge)
    return kept


def plan_checks(plan):
    edges = {(dep, n.id) for n in plan for dep in n.needs}
    nodes = sorted({n.id for n in plan} | {dep for dep, _ in edges})
    acyclic = kahn(nodes, edges) is not None
    separated = all(not overlaps(p, q) for a, b in combinations(plan, 2)
                    if a.active and b.active for p in a.owned for q in b.owned)
    unique = all(len(set(n.needs)) == len(n.needs) for n in plan)
    return acyclic, separated, unique


def check_plan():
    a = Node(0, True, (), ((0,),))
    b = Node(1, True, (0, 0), ((0,),))
    checks = plan_checks((a, b))
    require(checks == (True, False, False), "naive/guarded plan witness")
    require(plan_checks((a, replace(b, needs=(0,)))) == (True, False, True),
            "deduplicating alone must not fix the plan")
    require(plan_checks((a, replace(b, owned=((1,),)))) == (True, True, False),
            "separating alone must not fix the plan")
    # The pair of active claims conflicts; reversing it is not a topological
    # sort of its needs. This witness concerns the missing active-claim guard.
    ka, kb = a.owned[0][0], b.owned[0][0]
    p, q = ((ka, 1),), ((kb, 2),)
    s = (0,)
    ab, ba = apply_patch(apply_patch(s, p), q), apply_patch(apply_patch(s, q), p)
    require((ab, ba) == ((2,), (1,)), "plan active order collision")
    return {"naive_valid": checks[0], "guarded_valid": all(checks),
            "no_active_overlap": checks[1], "no_dup_needs": checks[2],
            "active_orders_at_zero": [ab[0], ba[0]]}


def order_respects(order, edges):
    rank = {u: i for i, u in enumerate(order)}
    return all(rank[u] < rank[v] for u, v in edges)


def trace_worker(u, owned, s):
    # Reads every key it claims. Comparable workers may share keys.
    keys = owned[u]
    value = 2 * sum(s[k] for k in keys) + u + 1
    return apply_patch(s, ((k, value + k) for k in keys))


def check_graphs():
    nodes = tuple(range(4))
    all_edges = tuple(permutations(nodes, 2))
    orders = tuple(permutations(nodes))
    dags = removed = executions = graphs = 0
    for bits in product((False, True), repeat=len(all_edges)):
        edges = {e for e, on in zip(all_edges, bits) if on}
        reach = reachability(nodes, edges)
        cyclic = any((u, u) in reach for u in nodes)
        first = kahn(nodes, edges)
        require((first is None) == dfs_cycle(nodes, edges) == cyclic, "cycle disagreement")
        graphs += 1
        if cyclic:
            continue
        dags += 1
        require(order_respects(first, edges), "invalid Kahn rank")
        reduced = reduce_dag(nodes, edges)
        require(reachability(nodes, reduced) == reach, "reduction changed reachability")
        require(all(e not in reachability(nodes, reduced - {e}) for e in reduced),
                "remaining redundant edge")
        removed += len(edges - reduced)
        owned = {u: [u] for u in nodes}
        for key, (u, v) in enumerate(sorted(reach), len(nodes)):
            owned[u].append(key)
            owned[v].append(key)
        start = (1,) * (len(nodes) + len(reach))
        expected = start
        for u in first:
            expected = trace_worker(u, owned, expected)
        for order in orders:
            if order_respects(order, edges):
                s = start
                for u in order:
                    s = trace_worker(u, owned, s)
                require(s == expected, "incomparable-swap confluence")
                executions += 1
    require(graphs == 4096 and dags == 543 and executions == 24 * 64, "DAG coverage")
    return {"loopless_labelled_graphs": graphs, "dags": dags, "cyclic": graphs - dags,
            "redundant_edges_removed": removed, "topological_executions": executions}


def no_skip(edges, phase):
    return all(phase[v] <= phase[u] + 1 for u, v in edges)


def check_phases():
    nodes = tuple(range(3))
    # One representative topological labelling suffices here; enumerate all
    # phase assignments independently, including decreases and repeated phases.
    trials = valid = walks = visits = 0
    for edges in subsets(tuple(combinations(nodes, 2))):
        paths = [p for n in range(1, 4) for p in combinations(nodes, n)
                 if all(e in edges for e in zip(p, p[1:]))]
        for phase in product(range(4), repeat=3):
            trials += 1
            if not no_skip(edges, phase):
                continue
            valid += 1
            for path in paths:
                seq = tuple(phase[u] for u in path)
                require(seq[-1] <= seq[0] + len(path) - 1, "k-step phase bound")
                for q in range(seq[0] + 1, seq[-1]):
                    require(q in seq, "skipped phase on actual path")
                    visits += 1
                walks += 1
    require(visits > 0 and valid < trials, "phase coverage")
    return {"assignments_and_graphs": trials, "accepted": valid,
            "walks_including_singletons": walks, "intermediate_visits": visits}


@dataclass(frozen=True)
class Log:
    state: tuple
    head: int = 0
    epoch: int = 0
    paused: bool = False


@dataclass(frozen=True)
class Claim:
    head: int
    epoch: int
    patch: tuple


def claim(log, key, delta):
    return Claim(log.head, log.epoch, ((key, log.state[key] + delta),))


def cas(log, c):
    if log.paused or (c.head, c.epoch) != (log.head, log.epoch):
        return None
    return replace(log, state=apply_patch(log.state, c.patch), head=log.head + 1)


def deliver(log, epoch, pause):
    if epoch < log.epoch:
        return log
    return replace(log, epoch=epoch, paused=pause or (epoch == log.epoch and log.paused))


def control_oracle(messages):
    e = max(epoch for epoch, _ in messages)
    return e, any(pause for epoch, pause in messages if epoch == e)


def check_messages():
    messages = ((2, True), (2, False), (1, True), (1, False), (0, True))
    prefixes = orders = 0
    for order in permutations(messages):
        l = Log(())
        seen = [(0, False)]
        for m in order:
            l = deliver(l, *m)
            seen.append(m)
            require((l.epoch, l.paused) == control_oracle(seen), "control reordering")
            prefixes += 1
        require(l.paused and not deliver(l, 3, False).paused, "strict epoch barrier")
        orders += 1
    return {"orders": orders, "prefixes": prefixes}


def rebase_pair(log, i, j, x, y):
    require(i != j and not log.paused, "disjoint running rebase precondition")

    def order(a, b, va, vb):
        pending = claim(log, b, vb)
        first = cas(log, claim(log, a, va))
        require(first is not None and cas(first, pending) is None, "stale second proposal")
        final = cas(first, claim(first, b, vb))
        require(final is not None, "rebased second proposal")
        return final

    ab = order(i, j, x, y)
    ba = order(j, i, y, x)
    require(ab == ba and ab.head == log.head + 2, "two commit rebase confluence")
    return ab


def simulate(rng, counts):
    initial = tuple(rng.randrange(-3, 4) for _ in range(3))
    base_head, base_epoch = rng.randrange(17), rng.randrange(9)
    log = Log(initial, base_head, base_epoch)
    history = [(base_epoch, False)]
    intents = [(rng.randrange(3), rng.randrange(1, 8)) for _ in range(6)]
    accepted = set()
    claims = [claim(log, *op) for op in intents]
    ledger = list(initial)

    def control(message):
        nonlocal log
        history.append(message)
        log = deliver(log, *message)
        require((log.epoch, log.paused) == control_oracle(history), "wrong epoch join")

    def attempt(i, proposal):
        nonlocal log
        expected_epoch, paused = control_oracle(history)
        stale = proposal.head != base_head + len(accepted)
        fenced = proposal.epoch != expected_epoch
        out = cas(log, proposal)
        require((out is None) == (paused or stale or fenced), "CAS iff")
        if out is None:
            counts["rejections"] += 1
            if stale and not paused and not fenced:
                counts["head_only_rejections"] += 1
            if fenced and not paused and not stale:
                counts["epoch_only_rejections"] += 1
            if paused and not stale and not fenced:
                counts["pause_only_rejections"] += 1
        else:
            require(i not in accepted, "duplicate accepted intent")
            accepted.add(i)
            k, delta = intents[i]
            ledger[k] += delta
            log = out
            counts["accepted"] += 1
        require(log.state == tuple(ledger) and log.head == base_head + len(accepted)
                and (log.epoch, log.paused) == (expected_epoch, paused), "serial ledger mismatch")

    # A delivery may beat a refresh; multiple claims can use the same snapshot.
    # Replays carry the old token and patch, even after a successful commit.
    events = [(op, i) for i in range(6) for op in ("refresh", "try", "try")]
    messages = [(base_epoch + e, pause) for e in (0, 1, 2) for pause in (False, True)]
    events += [("control", m) for m in messages]
    rng.shuffle(events)
    for kind, arg in events:
        if kind == "control":
            control(arg)
        elif kind == "refresh":
            if arg not in accepted:
                claims[arg] = claim(log, *intents[arg])
        else:
            attempt(arg, claims[arg])

    # Progress under an explicit quiescence assumption: a newer resume, then
    # every as-yet-uncommitted intent retries on the current state exactly once.
    control((base_epoch + 3, False))
    pending = sorted(set(range(6)) - accepted)
    rng.shuffle(pending)
    for i in pending:
        attempt(i, claim(log, *intents[i]))
    require(len(accepted) == len(intents), "lost update after drain")
    i, j = rng.sample(range(3), 2)
    rebase_pair(log, i, j, rng.randrange(1, 5), rng.randrange(1, 5))
    counts["rebase_pairs"] += 1


def check_concurrency():
    counts = Counter()
    for seed in SEEDS:
        rng = random.Random(seed)
        for _ in range(200):
            simulate(rng, counts)
    traces = len(SEEDS) * 200
    require(counts["accepted"] == traces * 6 and counts["rebase_pairs"] == traces
            and all(counts[k] for k in ("head_only_rejections", "epoch_only_rejections",
                                        "pause_only_rejections")), "CAS scenario coverage")
    return {"seeds": list(SEEDS), "traces": traces, "lost_updates": traces * 6 - counts["accepted"],
            **counts}


def retry_ok(b, init, esc):
    return 0 <= init <= b and 0 <= esc <= 8 * b and init + esc <= 9 * b


def work(a, b, n):
    require(n > 0 and n & (n - 1) == 0, "power of two size required")
    return a * n + b * n * (n.bit_length() - 1)


def check_scaling():
    retry_cases = linear = quadratic = log_cases = allowed = 0
    for b in range(13):
        for init, esc in product(range(b + 2), range(8 * b + 2)):
            require(retry_ok(b, init, esc) == (init <= b and esc <= 8 * b), "retry cap")
            retry_cases += 1
        require(b + 8 * b == 9 * b < b + 8 * b + 1, "sharp retry bound")
    for c, n in product(range(8), range(17)):
        before = c * n
        require(c * (8 * n) == 8 * before <= 9 * before, "linear gate")
        linear += 1
        if c and n:
            before = c * n ** 2
            require(c * (8 * n) ** 2 == 64 * before > 9 * before, "quadratic gate")
            quadratic += 1
    for a, b, k in product(range(50), range(5), range(28)):
        n = 1 << k
        ok = work(a, b, 8 * n) <= 9 * work(a, b, n)
        require(ok == (24 * b <= a + b * k), "n log n gate")
        allowed += int(ok)
        log_cases += 1
    return {"retry_cases": retry_cases, "linear_cases": linear, "linear_factor": 8,
            "positive_quadratic_rejections": quadratic, "quadratic_factor": 64,
            "nlogn_cases": log_cases, "nlogn_accepted": allowed}


def check_controls():
    results = {}

    def reject(name, mutant_passes, guard_rejects):
        require(mutant_passes and guard_rejects, "unexposed mutant: " + name)
        results[name] = "rejected"

    a, b = Node(0, True, (), ((1,),)), Node(1, True, (), ((1, 0),))
    reject("prefix_equality_bypass", set(a.owned).isdisjoint(b.owned),
           not all(plan_checks((a, b))))
    # Worker B copies A's key despite claiming only key 1.
    def leaked_patch(s):
        return ((1, s[0]),)
    def leak(s):
        return apply_patch(s, leaked_patch(s))
    start = (0, 0)
    first = ((0, 1),)
    changed = apply_patch(start, first)
    reject("unframed_read", {0}.isdisjoint({1}),
           start[1] == changed[1] and leaked_patch(start) != leaked_patch(changed)
           and leak(changed) != apply_patch(leak(start), first))
    cycle = {(0, 1), (1, 2), (2, 0)}
    reject("hidden_three_cycle", all((v, u) not in cycle for u, v in cycle),
           kahn(range(3), cycle) is None and dfs_cycle(range(3), cycle))
    l = Log((7,))
    replay = claim(l, 0, 0)
    newer = cas(l, replay)
    require(newer is not None, "replay setup")
    reject("identical_content_replay", newer.state == l.state, cas(newer, replay) is None)
    zombie = deliver(l, 1, False)
    reject("head_without_claim_epoch", zombie.head == replay.head, cas(zombie, replay) is None)
    paused = deliver(l, l.epoch, True)
    resume = (l.epoch, False)
    last_writer_wins = replace(paused, epoch=resume[0], paused=resume[1])
    raced = deliver(paused, *resume)
    reject("same_epoch_last_resume_wins", cas(last_writer_wins, replay) is not None,
           raced == paused and cas(raced, replay) is None)
    bgt = 5
    reject("one_extra_retry", bgt + 8 * bgt + 1 <= 9 * bgt + 1,
           not retry_ok(bgt, bgt, 8 * bgt + 1))
    skip = {(0, 2)}
    reject("acyclic_phase_skip", kahn(range(3), skip) is not None,
           not no_skip(skip, (0, 1, 2)))
    # Equal-level tests miss unordered workers 1 and 2 at different levels.
    owners = {0: [0], 1: [1], 2: [1]}
    def run(order):
        s = (0, 0)
        for u in order:
            s = trace_worker(u, owners, s)
        return s
    edges = {(0, 2)}
    x, y = (0, 1, 2), (0, 2, 1)
    reject("same_level_only", set(owners[0]).isdisjoint(owners[1]),
           order_respects(x, edges) and order_respects(y, edges) and run(x) != run(y))
    return results


IDENT = r"[A-Za-z_][A-Za-z_0-9']*"
BANNED = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|native_decide|partial|unsafe|implemented_by|extern)\b"
    r"|\b(?:Classical\s*\.\s*choice|Lean\s*\.\s*(?:ofReduceBool|trustCompiler))\b")
ALLOWED = {"propext", "Quot.sound"}


def lean_code(text):
    """Remove line and nested block comments, retaining token boundaries."""
    require(not BANNED.search(text), "banned Lean token")
    parts = []
    depth = i = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            parts.append(" ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif not depth and text.startswith("--", i):
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
        else:
            if not depth or text[i] == "\n":
                parts.append(text[i])
            i += 1
    require(not depth, "unclosed Lean comment")
    code = "".join(parts)
    require(not BANNED.search(code), "banned Lean token across comments")
    # The certificate does not use strings, identifier escapes, macros, or
    # source-generating commands. Do not guess how to parse a larger language.
    require(not re.search(r'["`#\u00ab\u00bb]|\b(?:macro|elab|syntax|notation)\b', code),
            "unsupported certificate syntax")
    return code


def unique_insert(mapping, key, value):
    require(key not in mapping, "duplicate audit entry: " + key)
    mapping[key] = value


def audit_text(source, directives, log):
    code = lean_code(source)
    require(not re.search(r"\b(?:import|private)\b", code), "non-public or imported certificate")
    names = {}
    ns = []
    for line in code.splitlines():
        line = line.strip()
        opened = re.fullmatch(r"namespace\s+(" + IDENT + ")", line)
        closed = re.fullmatch(r"end(?:\s+(" + IDENT + "))?", line)
        if opened:
            ns.append(opened[1])
        elif closed:
            require(ns and closed[1] in (None, ns[-1]), "unexpected namespace end")
            ns.pop()
        elif re.search(r"\b(?:theorem|lemma)\b", line):
            m = re.match(r"(?:theorem|lemma)\s+(" + IDENT + r")(?=[\s:({\[]|$)", line)
            require(m and ns == ["W9"], "unsupported theorem declaration")
            require(len(re.findall(r"\b(?:theorem|lemma)\b", line)) == 1, "ambiguous declaration")
            unique_insert(names, ".".join(ns + [m[1]]), True)
    require(names and not ns, "empty certificate or unbalanced namespace")

    lines = [line.strip() for line in directives.splitlines() if line.strip()]
    require(lines and lines.pop(0) == "import DAGGuardCert", "incorrect audit import")
    prints = {}
    for line in lines:
        m = re.fullmatch(r"#print\s+axioms\s+(W9\." + IDENT + ")", line)
        require(m, "unexpected audit directive: " + line)
        unique_insert(prints, m[1], True)
    records = {}
    for line in log.splitlines():
        m = re.fullmatch(r"'(W9\." + IDENT + r")' (?:does not depend on any axioms"
                         r"|depends on axioms: \[([^\]]*)\])", line)
        require(m, "unexpected Lean audit output: " + line)
        deps = tuple(s.strip() for s in m[2].split(",")) if m[2] else ()
        require(set(deps) <= ALLOWED, "disallowed dependency in " + m[1])
        unique_insert(records, m[1], deps)
    require(names.keys() == prints.keys() == records.keys(), "theorem coverage mismatch")
    breakdown = Counter(", ".join(sorted(deps)) or "[]" for deps in records.values())
    return {"public_theorems": len(names), "printed": len(prints), "logged": len(records),
            "axiom_sets": dict(breakdown), "private_theorems": 0,
            "certificate_sha256": hashlib.sha256(source.encode()).hexdigest()}


def read_local(name):
    path = ROOT / name
    require(path.is_file() and not path.is_symlink(), "missing or linked " + name)
    data = path.read_bytes()
    require(b"\r" not in data, "non-LF file " + name)
    return data.decode("utf-8")


def collect():
    audit = audit_text(*(read_local(f) for f in (
        "DAGGuardCert.lean", "VerifyAxioms.lean", "axioms.log")))
    require(60 <= audit["public_theorems"] <= 120, "certificate theorem count outside target")
    return {"schema": "w9.dag_guard.v1", "lean": audit, "ownership": check_ownership(),
            "prefixes": check_prefixes(), "plan": check_plan(), "graphs": check_graphs(),
            "phases": check_phases(), "messages": check_messages(), "cas": check_concurrency(),
            "scaling": check_scaling(), "adversarial": check_controls()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare without changing the snapshot")
    args = parser.parse_args()
    data = (json.dumps(collect(), sort_keys=True, indent=2, allow_nan=False) + "\n").encode()
    path = ROOT / "w9_results.json"
    require(not path.is_symlink(), "linked snapshot")
    if args.check:
        require(path.read_bytes() == data, "w9_results.json differs; not overwritten")
    else:
        path.write_bytes(data)
    sys.stdout.buffer.write(data)


if __name__ == "__main__":
    main()
