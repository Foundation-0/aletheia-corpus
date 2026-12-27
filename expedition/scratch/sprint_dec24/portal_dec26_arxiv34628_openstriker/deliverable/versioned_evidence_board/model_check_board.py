#!/usr/bin/env python3
"""Exhaustive interleaving check of evidence_board.py.

Events: for each claim C1, C2 and each judge J1, J2 an ordered read -> approve
pair; one commit per claim after its two approvals; and a writer performing one
event (edit, no-op, repair) or two ordered events (delete then recreate).

All legal orders are covered. Orders that reach the same abstract state are
merged and carried with their exact multiplicity. The merge is not assumed: on
every transition the real board's full state is compared with the state already
stored, and one full joint cell plus all single-claim cells are also enumerated
order by order without merging.

Expected outcomes come from a specification computed from event positions. It
uses no revision counters and shares no code with the board.
"""

import importlib.util
import json
import os
from itertools import combinations, product
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("evidence_board", os.path.join(HERE, "evidence_board.py"))
B = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(B)

FAILURES = []
JUDGES = ("J1", "J2")
CLAIMS = ("C1", "C2")
KEYS = ("e1", "e2", "es")
PRIVATE = {"C1": "e1", "C2": "e2"}
GOOD, OTHER_GOOD, BAD = 6, 8, 1
HASHES = {c: ("stmt-" + c, "wit-" + c, "ver-1") for c in CLAIMS}
POLICIES = (B.CACHED, B.FULL, B.SELECTIVE)

# name -> (initial value of the target, writer events). None deletes.
WRITERS = {
    "edit_breaks_claim": (GOOD, (BAD,)),
    "edit_keeps_claim": (GOOD, (OTHER_GOOD,)),
    "no_op_edit": (GOOD, (GOOD,)),
    "edit_repairs_claim": (BAD, (GOOD,)),
    "aba_delete_recreate_same": (GOOD, (None, GOOD)),
    "delete_recreate_changed": (GOOD, (None, BAD)),
}


def expect(condition, message):
    if not condition and message not in FAILURES:
        FAILURES.append(message)


def checker(claim, values):
    """The claim holds iff its private and the shared evidence sum to 10 or more."""
    a, b = values.get(PRIVATE[claim]), values.get("es")
    return a is not None and b is not None and a + b >= 10


def semantic_dependencies(claim):
    """Independent manifest oracle: keys that can change the verdict anywhere
    on the full finite value domain, absence included."""
    domain = (None, BAD, GOOD, OTHER_GOOD)
    found = set()
    for values in product(domain, repeat=len(KEYS)):
        here = checker(claim, dict(zip(KEYS, values)))
        for i, key in enumerate(KEYS):
            for v in domain:
                changed = values[:i] + (v,) + values[i + 1:]
                if checker(claim, dict(zip(KEYS, changed))) != here:
                    found.add(key)
    return frozenset(found)


TRUE_DEPS = {c: semantic_dependencies(c) for c in CLAIMS}


class Cell:
    """One writer program on one target key, with chosen manifests."""

    def __init__(self, writer, target, claims=CLAIMS, declared=None, oracle=None, board=B.EvidenceBoard):
        initial, self.events = WRITERS[writer]
        self.target, self.claims, self.board = target, claims, board
        self.declared = declared or TRUE_DEPS
        self.oracle = oracle or TRUE_DEPS
        world = {k: GOOD for k in KEYS}
        world[target] = initial
        self.worlds = [world]
        for value in self.events:
            self.worlds.append(dict(self.worlds[-1], **{target: value}))
        self.slots = [(c, j) for c in claims for j in JUDGES]

    def start(self):
        board = self.board()
        for key in KEYS:
            board.write(key, self.worlds[0][key])
        for c in self.claims:
            board.register(c, HASHES[c], self.declared[c], self.oracle[c])
        # writes done, per slot (writes seen at read, approved), per claim writes seen at commit
        return board, (0, ((None, False),) * len(self.slots), (None,) * len(self.claims))

    def moves(self, state):
        w, slots, commits = state
        out = []
        if w < len(self.events):
            out.append(("write", 0))
        for i, (seen, approved) in enumerate(slots):
            if seen is None:
                out.append(("read", i))
            elif not approved:
                out.append(("approve", i))
        for i, done in enumerate(commits):
            if done is None and all(slots[2 * i + k][1] for k in (0, 1)):
                out.append(("commit", i))
        return out

    def step(self, board, state, move, policy):
        w, slots, commits = state
        kind, i = move
        if kind == "write":
            value = self.events[w]
            if value is None:
                board.delete(self.target)
            else:
                board.write(self.target, value)
            return w + 1, slots, commits
        if kind == "commit":
            board.commit(self.claims[i], policy)
            return w, slots, commits[:i] + (w,) + commits[i + 1:]
        claim, judge = self.slots[i]
        if kind == "read":
            values = board.read(claim, judge)
            expect(values == {k: v for k, v in self.worlds[w].items() if v is not None}, "judge view")
            new = (w, False)
        else:
            seen = slots[i][0]
            board.approve(claim, judge, HASHES[claim], checker(claim, self.worlds[seen]))
            new = (seen, True)
        return w, slots[:i] + (new,) + slots[i + 1:], commits

    # --- specification, from event positions only ---

    def truth(self, claim, w):
        return checker(claim, self.worlds[w])

    def spec(self, claim, policy, state):
        i = self.claims.index(claim)
        seen = [state[1][2 * i + k][0] for k in (0, 1)]
        at = state[2][i]
        verdict = B.COMMITTED if all(self.truth(claim, s) for s in seen) else B.REFUTED
        if policy == B.CACHED:
            return verdict
        if policy == B.SELECTIVE and (self.oracle[claim] is None or self.oracle[claim] - self.declared[claim]):
            return B.INCOMPLETE_MANIFEST
        moved = min(seen) < at
        if moved and (policy == B.FULL or self.target in self.declared[claim]):
            return B.STALE
        if any(self.worlds[at][k] is None for k in self.declared[claim]):
            return B.MISSING_EVIDENCE
        return verdict

    def touched(self, claim, state):
        """Did a true dependency change between a read and the commit?"""
        i = self.claims.index(claim)
        seen = min(state[1][2 * i + k][0] for k in (0, 1))
        return self.target in TRUE_DEPS[claim] and seen < state[2][i]


def explore(cell, policy):
    """Layered search. Returns leaves [(board, state, multiplicity)], transitions."""
    board, state = cell.start()
    layer = {state: (board, 1, board.fingerprint())}
    leaves, transitions, states = [], 0, 1
    while layer:
        following = {}
        for state, (board, ways, _) in layer.items():
            moves = cell.moves(state)
            if not moves:
                leaves.append((board, state, ways))
                continue
            for move in moves:
                child = board.clone()
                new = cell.step(child, state, move, policy)
                mark = child.fingerprint()
                transitions += 1
                if new in following:
                    kept, count, seen = following[new]
                    expect(seen == mark, "orders merged into one state leave different boards")
                    following[new] = (kept, count + ways, seen)
                else:
                    following[new] = (child, ways, mark)
        states += len(following)
        layer = following
    return leaves, states, transitions


def enumerate_orders(cell, policy):
    """Every order separately, no merging. Yields (board, state)."""
    stack = [cell.start()]
    while stack:
        board, state = stack.pop()
        moves = cell.moves(state)
        if not moves:
            yield board, state
        for move in moves:
            child = board.clone()
            stack.append((child, cell.step(child, state, move, policy)))


FIELDS = ("orders", "orders_with_false_accept", "false_accepts", "stale_accepts",
          "final_wrong_accepts", "final_wrong_rejects", "checker_calls_initial",
          "checker_calls_recheck", "refused_incomplete")


def measure(cell, policy, leaves, check_spec=True):
    out = dict.fromkeys(FIELDS, 0)
    finals = {}
    last = len(cell.events)
    for board, state, ways in leaves:
        out["orders"] += ways
        out["checker_calls_initial"] += ways * len(cell.slots)
        false_here = 0
        decisions = []
        for i, claim in enumerate(cell.claims):
            got = board.outcome(claim)
            if check_spec:
                expect(got == cell.spec(claim, policy, state), "board differs from specification")
            accepted = got == B.COMMITTED
            false_here += accepted and not cell.truth(claim, state[2][i])
            out["stale_accepts"] += ways * (accepted and cell.touched(claim, state))
            out["refused_incomplete"] += ways * (got == B.INCOMPLETE_MANIFEST)
        out["false_accepts"] += ways * false_here
        out["orders_with_false_accept"] += ways * (false_here > 0)
        board = board.clone()
        for claim in cell.claims:
            got, calls = B.settle(board, claim, policy, JUDGES, checker)
            out["checker_calls_recheck"] += ways * calls
            truth = cell.truth(claim, last)
            out["final_wrong_accepts"] += ways * (got == B.COMMITTED and not truth)
            out["final_wrong_rejects"] += ways * (got != B.COMMITTED and truth)
            decisions.append(got)
        finals[state] = tuple(decisions)
    return out, finals


def add(total, part):
    for key, value in part.items():
        total[key] = total.get(key, 0) + value


def expected_orders(claims, events):
    """Closed form: 6 orders of two chains per claim, claims shuffled, writer inserted."""
    base = 6 if claims == 1 else 36 * comb(10, 5)
    return base * comb(5 * claims + events, events)


def main_model():
    per_policy = {p: {} for p in POLICIES}
    balanced = {p: {} for p in POLICIES}
    cells, states, transitions = {}, 0, 0
    mismatched_final = 0
    for writer, target in product(WRITERS, KEYS):
        finals = {}
        row = {}
        for policy in POLICIES:
            cell = Cell(writer, target)
            leaves, n_states, n_transitions = explore(cell, policy)
            states += n_states
            transitions += n_transitions
            got, finals[policy] = measure(cell, policy, leaves)
            expect(got["orders"] == expected_orders(2, len(cell.events)), "order count")
            add(per_policy[policy], got)
            if target != "es":
                add(balanced[policy], got)
            row[policy] = {k: v for k, v in got.items() if k in (
                "false_accepts", "stale_accepts", "final_wrong_accepts", "final_wrong_rejects", "checker_calls_recheck")}
            row["orders"] = got["orders"]
        # The abstract state records the order, so leaves match one to one.
        mismatched_final += sum(finals[B.SELECTIVE][s] != finals[B.FULL][s] for s in finals[B.FULL])
        cells[writer + "@" + target] = row
    for policy in (B.FULL, B.SELECTIVE):
        for field in ("false_accepts", "stale_accepts", "final_wrong_accepts", "final_wrong_rejects"):
            expect(per_policy[policy][field] == 0, policy + " " + field)
    expect(mismatched_final == 0, "selective and full replay end differently")
    return cells, per_policy, balanced, {"states": states, "transitions": transitions,
                                         "final_state_mismatches_selective_vs_full": mismatched_final}


def ratio(saved, whole):
    """Exact fraction plus a truncated percentage, integers only."""
    basis_points = saved * 10000 // whole
    return {"saved": saved, "of": whole, "percent_truncated": "%d.%02d" % divmod(basis_points, 100)}


def savings(tallies):
    full, sel = tallies[B.FULL], tallies[B.SELECTIVE]
    recheck = ratio(full["checker_calls_recheck"] - sel["checker_calls_recheck"], full["checker_calls_recheck"])
    whole = full["checker_calls_initial"] + full["checker_calls_recheck"]
    return {"recheck_calls": recheck, "all_calls_including_first_approval": ratio(recheck["saved"], whole)}


def trace_benchmark():
    """All 70 orders of 4 writes to e1 and 4 to e2, settling after each write.

    Each write is relevant to one claim and irrelevant to the other, so claim
    and write pairs are half relevant. First approvals are charged too.
    """
    calls = dict.fromkeys(POLICIES, 0)
    wrong = dict.fromkeys(POLICIES, 0)
    differ = 0
    for picks in combinations(range(8), 4):
        ends = {}
        for policy in POLICIES:
            board = B.EvidenceBoard()
            values = {k: GOOD for k in KEYS}
            for key in KEYS:
                board.write(key, GOOD)
            for c in CLAIMS:
                board.register(c, HASHES[c], TRUE_DEPS[c], TRUE_DEPS[c])
                for j in JUDGES:
                    board.approve(c, j, HASHES[c], checker(c, board.read(c, j)))
                    calls[policy] += 1
                board.commit(c, policy)
            log = []
            for n in range(8):
                key = "e1" if n in picks else "e2"
                values[key] = BAD if values[key] == GOOD else GOOD
                board.write(key, values[key])
                for c in CLAIMS:
                    got, spent = B.settle(board, c, policy, JUDGES, checker)
                    calls[policy] += spent
                    log.append(got)
                    wrong[policy] += (got == B.COMMITTED) != checker(c, values)
            ends[policy] = log
        differ += ends[B.FULL] != ends[B.SELECTIVE]
    result = ratio(calls[B.FULL] - calls[B.SELECTIVE], calls[B.FULL])
    expect(4 * result["saved"] >= result["of"], "savings gate of 25 percent")
    expect(wrong[B.FULL] == wrong[B.SELECTIVE] == differ == 0, "trace decisions")
    return {"traces": 70, "writes_per_trace": 8, "checker_calls": calls, "wrong_decisions": wrong,
            "selective_vs_full_decision_differences": differ, "savings_all_calls": result}


def unmerged_cross_check():
    """Re-run without merging: one joint cell, and every single-claim cell."""
    out = {}
    plan = [("joint", CLAIMS, [("edit_breaks_claim", "es")]),
            ("single_claim", ("C1",), list(product(WRITERS, KEYS)))]
    for label, claims, cells in plan:
        orders = 0
        for (writer, target), policy in product(cells, POLICIES):
            merged = measure(Cell(writer, target, claims), policy, explore(Cell(writer, target, claims), policy)[0])[0]
            tally = {}
            for board, state in enumerate_orders(Cell(writer, target, claims), policy):
                tally.setdefault(state, [board, 0])[1] += 1
            plain = measure(Cell(writer, target, claims), policy, [(b, s, n) for s, (b, n) in tally.items()])[0]
            expect(plain == merged, "merged and unmerged tallies differ")
            expect(plain["orders"] == expected_orders(len(claims), len(WRITERS[writer][1])), "order count")
            orders += plain["orders"]
        out[label] = {"cells": len(cells), "orders_times_policies": orders}
    return out


def manifests():
    """Hidden, unknown and excessive dependency declarations for C1."""
    short = {"C1": frozenset({"e1"}), "C2": TRUE_DEPS["C2"]}
    wide = {"C1": frozenset(KEYS), "C2": TRUE_DEPS["C2"]}
    plan = {
        "hidden_dependency_declaration_trusted": (short, short),
        "hidden_dependency_checked": (short, TRUE_DEPS),
        "no_independent_dependency_set": (TRUE_DEPS, {"C1": None, "C2": TRUE_DEPS["C2"]}),
        "excess_dependency": (wide, TRUE_DEPS),
    }
    out = {}
    for name, (declared, oracle) in plan.items():
        total, reference, differ = {}, {}, 0
        for writer, target in product(WRITERS, KEYS):
            cell = Cell(writer, target, declared=declared, oracle=oracle)
            got, ends = measure(cell, B.SELECTIVE, explore(cell, B.SELECTIVE)[0])
            add(total, got)
            got, full_ends = measure(cell, B.FULL, explore(cell, B.FULL)[0])
            add(reference, got)
            differ += sum(ends[s] != full_ends[s] for s in ends)
        bad = [total[k] for k in ("false_accepts", "stale_accepts", "final_wrong_accepts", "final_wrong_rejects")]
        if name == "hidden_dependency_declaration_trusted":
            expect(bad[0] > 0 and bad[2] > 0, "hidden dependency hazard not visible")
        else:
            expect(not any(bad) and differ == 0, name)
        if name in ("hidden_dependency_checked", "no_independent_dependency_set"):
            expect(total["refused_incomplete"] == total["orders"], name + ": every C1 commit is refused")
        out[name] = {k: total[k] for k in ("orders", "refused_incomplete", "false_accepts", "stale_accepts",
                                           "final_wrong_accepts", "final_wrong_rejects")}
        out[name]["recheck_savings"] = ratio(
            reference["checker_calls_recheck"] - total["checker_calls_recheck"], reference["checker_calls_recheck"])
    return out


# --- faulty boards the checker must catch ------------------------------------------

class ResetOnDelete(B.EvidenceBoard):
    def delete(self, key):
        super().delete(key)
        del self._revisions[key]


class CompareValues(B.EvidenceBoard):
    """Uses the value itself as the version, so restored values look unchanged."""

    def write(self, key, value):
        super().write(key, value)
        self._revisions[key] = value

    def delete(self, key):
        super().delete(key)
        del self._revisions[key]


class ForgetShared(B.EvidenceBoard):
    def _watched(self, claim, policy):
        return super()._watched(claim, policy) - {"es"}


class OneJudgeOnly(B.EvidenceBoard):
    def _evaluate(self, claim, policy):
        kept = dict(self._approvals)
        first, second = kept[claim, "J1"], kept[claim, "J2"]
        self._approvals[claim, "J2"] = (second[0], second[1], first[2])
        try:
            return super()._evaluate(claim, policy)
        finally:
            self._approvals = kept


class NoOpKeepsRevision(B.EvidenceBoard):
    """Not faulty by value, but it breaks the strict revision rule."""

    def write(self, key, value):
        if self._values.get(key) != value:
            super().write(key, value)


def faulty_boards():
    out = {}
    for board in (ResetOnDelete, CompareValues, ForgetShared, OneJudgeOnly, NoOpKeepsRevision):
        total = {}
        for writer, target in product(WRITERS, KEYS):
            cell = Cell(writer, target, board=board)
            add(total, measure(cell, B.SELECTIVE, explore(cell, B.SELECTIVE)[0], check_spec=False)[0])
        out[board.__name__] = {k: total[k] for k in ("false_accepts", "stale_accepts")}
        expect(total["stale_accepts"] > 0, board.__name__ + " not caught")
    # Check and commit as two steps: 6 approval orders, one write in any of 7 gaps.
    orders = false = 0
    for first in enumerate_approvals():
        for gap in range(7):
            board = B.EvidenceBoard()
            for key in KEYS:
                board.write(key, GOOD)
            board.register("C1", HASHES["C1"], TRUE_DEPS["C1"], TRUE_DEPS["C1"])
            views, valid, verdict = {}, True, None
            for n, step in enumerate(first + ["check", "finalize"]):
                if n == gap:
                    board.write("es", BAD)
                    valid = False
                if step == "check":
                    verdict = board.commit("C1", B.SELECTIVE)
                elif step == "finalize":
                    false += verdict == B.COMMITTED and not valid
                elif step[0] == "read":
                    views[step[1]] = board.read("C1", step[1])
                else:
                    board.approve("C1", step[1], HASHES["C1"], checker("C1", views[step[1]]))
            orders += 1
    out["CheckThenCommitInTwoSteps"] = {"orders": orders, "false_accepts": false}
    expect(orders == 42 and false == 6, "two step commit not caught")
    return out


def enumerate_approvals():
    for slots in combinations(range(4), 2):
        first, second = iter((("read", "J1"), ("approve", "J1"))), iter((("read", "J2"), ("approve", "J2")))
        yield [next(first) if n in slots else next(second) for n in range(4)]


def hash_gate():
    """Two approvals times three hashes, each right or wrong: 64 combinations."""
    accepted = 0
    outcomes = {}
    for flips in product((False, True), repeat=6):
        board = B.EvidenceBoard()
        for key in KEYS:
            board.write(key, GOOD)
        board.register("C1", HASHES["C1"], TRUE_DEPS["C1"], TRUE_DEPS["C1"])
        for judge, part in zip(JUDGES, (flips[:3], flips[3:])):
            board.read("C1", judge)
            board.approve("C1", judge, [h + "x" if f else h for h, f in zip(HASHES["C1"], part)], True)
        got = board.commit("C1")
        outcomes[got] = outcomes.get(got, 0) + 1
        accepted += got == B.COMMITTED
        expect((got == B.COMMITTED) == (not any(flips)), "hash gate")
    # The same judge approving twice is one approval.
    board = B.EvidenceBoard()
    for key in KEYS:
        board.write(key, GOOD)
    board.register("C1", HASHES["C1"], TRUE_DEPS["C1"], TRUE_DEPS["C1"])
    for _ in range(2):
        board.read("C1", "J1")
        board.approve("C1", "J1", HASHES["C1"], True)
    twice = board.commit("C1")
    expect(twice == B.NEED_TWO_JUDGES, "one judge twice")
    # A new verifier version after approval invalidates both approvals.
    board.read("C1", "J2")
    board.approve("C1", "J2", HASHES["C1"], True)
    expect(board.commit("C1") == B.COMMITTED, "two judges")
    board.register("C1", HASHES["C1"][:2] + ("ver-2",), TRUE_DEPS["C1"], TRUE_DEPS["C1"])
    changed = board.commit("C1")
    expect(changed == B.HASH_MISMATCH, "verifier changed")
    return {"combinations": 64, "outcomes": outcomes, "same_judge_twice": twice, "verifier_changed": changed}


def revision_rule():
    """Every write/delete/recreate sequence of length 8 on one key."""
    sequences = 0
    for ops in product((GOOD, BAD, None), repeat=8):
        board, live, seen = B.EvidenceBoard(), False, [0]
        for op in ops:
            if op is None and not live:
                continue
            seen.append(board.delete("e1") if op is None else board.write("e1", op))
            live = op is not None
        sequences += 1
        expect(all(p < q for p, q in zip(seen, seen[1:])), "revisions strictly increase")
    return {"sequences": sequences, "strictly_increasing": True}


def main():
    cells, per_policy, balanced, search = main_model()
    report = {
        "dependency_oracle": {c: sorted(d) for c, d in TRUE_DEPS.items()},
        "cells": cells,
        "totals_all_18_cells": per_policy,
        "search": search,
        "savings_balanced_cells_e1_e2": savings(balanced),
        "savings_all_cells": savings(per_policy),
        "savings_trace_benchmark": trace_benchmark(),
        "unmerged_cross_check": unmerged_cross_check(),
        "manifests": manifests(),
        "faulty_boards": faulty_boards(),
        "hash_gate": hash_gate(),
        "revision_rule": revision_rule(),
    }
    expect(all(TRUE_DEPS[c] == {PRIVATE[c], "es"} for c in CLAIMS), "dependency oracle")
    report["failures"] = FAILURES
    report["result"] = "FAIL" if FAILURES else "PASS"
    print(json.dumps(report, indent=1, sort_keys=True))
    return 1 if FAILURES else 0


if __name__ == "__main__":
    raise SystemExit(main())
