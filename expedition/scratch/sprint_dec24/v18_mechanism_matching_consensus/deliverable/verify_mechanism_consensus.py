"""Exact verification harness for the certificates on voting, payments, matching and consensus.

It builds genuine, tampered and malformed certificates, compares every verdict of the checker with the
expected one stored here, and tests the theorems by exhaustive search on small cases with separate code.
All numbers are integers or Fractions.

  python3 -I -B verify_mechanism_consensus.py            run and compare with the stored files
  python3 -I -B verify_mechanism_consensus.py --write    run and write certificates.json, Lean suite, receipt.json
  python3 -I -B verify_mechanism_consensus.py --mutants K   (K from 1 to 4) print a Lean file with
                                                         300 of 1200 randomly changed certificates
"""
import ast
import copy
import hashlib
import importlib.util
import itertools
import json
import random
import re
import subprocess
import sys
import textwrap
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE / "lean" / "MechanismConsensus"
CHECKER = HERE / "mechanism_consensus_cert_checker.py"
MODES = (("-I", "-B"), ("-I", "-O", "-B"), ("-I", "-B", "-W", "error"))
H = F(1, 2)
MUTANTS, SEED = 1200, 20


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def load_checker():
    spec = importlib.util.spec_from_file_location("mechanism_consensus_cert_checker", CHECKER)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


CK = load_checker()


# ------------------------------------------------------------------ encoding
def enc(x):
    """Fractions as integers or strings in lowest terms, recursively."""
    if isinstance(x, F):
        return x.numerator if x.denominator == 1 else f"{x.numerator}/{x.denominator}"
    if isinstance(x, (list, tuple)):
        return [enc(v) for v in x]
    if isinstance(x, dict):
        return {k: enc(v) for k, v in x.items()}
    return x


def cert(kind, **fields):
    return enc({"kind": kind, **fields})


def fr(text):
    return [F(t) for t in text.split()]


# ------------------------------------------------------------------ builders, separate from the checker
def vcg(values):
    """Outcome of largest total value and what each agent pays under the Clarke rule."""
    outcomes = range(len(values[0]))
    total = [sum(v[x] for v in values) for x in outcomes]
    pick = max(outcomes, key=lambda x: total[x])
    pays = []
    for i in range(len(values)):
        without = [sum(v[x] for j, v in enumerate(values) if j != i) for x in outcomes]
        pays.append(max(without) - without[pick])
    return pick, pays


def clarke(values):
    pick, pays = vcg(values)
    return cert("clarke", values=values, pick=pick, payments=pays, surplus=sum(pays))


def two_items(*bids):
    """Two items; a bid is (value of both, value of item one alone, value of item two alone)."""
    split = [(a, b) for b in range(len(bids)) for a in range(len(bids))]
    return [[both if (a, b) == (i, i) else one if a == i else two if b == i else F(0) for a, b in split]
            for i, (both, one, two) in enumerate(bids)]


def rebate(values, shares, agent, lie):
    reports = [lie if i == agent else v for i, v in enumerate(values)]

    def net(b):
        pick, pays = vcg(b)
        return pick, values[agent][pick] - pays[agent] + shares[agent] * sum(pays)
    (x, before), (y, after) = net(values), net(reports)
    return cert("rebate", values=values, shares=shares, agent=agent, lie=lie, honest=x, after=y,
                gain=after - before)


def collusion(values, reports):
    return cert("collusion", values=values, reports=reports, honest=vcg(values)[0], after=vcg(reports)[0])


def edges(first, second, join):
    """Truthfulness and participation as difference constraints: (from, to, bound, condition). A pair of types
    stands for its transfer, None for zero."""
    pick = [[max(range(len(u)), key=lambda z: u[z] + v[z]) for v in second] for u in first]
    rows, columns, out = range(len(first)), range(len(second)), []
    for x in rows:
        for y in columns:
            out += [((z, y), (x, y), first[x][pick[x][y]] - first[x][pick[z][y]], ("first", x, z, y))
                    for z in rows if z != x]
            out += [((x, y), (x, z), second[y][pick[x][y]] - second[y][pick[x][z]], ("second", x, y, z))
                    for z in columns if z != y]
            if join:
                out.append((None, (x, y), first[x][pick[x][y]], ("firstIn", x, y)))
                out.append(((x, y), None, second[y][pick[x][y]], ("secondIn", x, y)))
    return pick, out


def balance(first, second, join):
    """Balanced transfers, or a loop of conditions whose bounds add up to less than zero."""
    pick, arcs = edges(first, second, join)
    nodes = {a for a, _, _, _ in arcs} | {b for _, b, _, _ in arcs}
    far, last = {v: F(0) for v in nodes}, {}
    for _ in range(len(nodes)):
        changed = []
        for arc in arcs:
            if far[arc[0]] + arc[2] < far[arc[1]]:
                far[arc[1]], last[arc[1]], changed = far[arc[0]] + arc[2], arc, [arc[1]]
        if not changed:
            return pick, [[far[x, y] - far.get(None, 0) for y in range(len(second))] for x in range(len(first))], None
    at = changed[0]
    for _ in nodes:
        at = last[at][0]
    loop, start = [], at
    while not loop or at != start:
        loop.append(last[at][3])
        at = last[at][0]
    return pick, None, loop


def unbalanced(first, second, join):
    pick, _, loop = balance(first, second, join)
    return cert("unbalanced", first=first, second=second, pick=pick, weights=[(1, *step) for step in loop])


def settled(first, second):
    pick, transfers, _ = balance(first, second, True)
    return cert("settled", first=first, second=second, pick=pick, transfers=transfers)


def item(a, b):
    """One item for agent 0 or agent 1, with the possible values of each."""
    return [[F(v), F(0)] for v in a], [[F(0), F(v)] for v in b]


def propose(left, right):
    """Deferred acceptance one round at a time, with sets of rejections instead of positions."""
    refused, rounds = [set() for _ in left], 0
    while True:
        offers = [next((r for r in items if r not in no), None) for items, no in zip(left, refused)]
        news = []
        for r, items in enumerate(right):
            here = [p for p, o in enumerate(offers) if o == r]
            keep = next((p for p in items if p in here), None)
            news += [(p, r) for p in here if p != keep]
        if not news:
            return rounds, offers
        for p, r in news:
            refused[p].add(r)
        rounds += 1


def acceptance(left, right):
    rounds, offers = propose(left, right)
    return cert("acceptance", left=left, right=right, rounds=rounds, partners=offers)


def lattice(left, right, one, two):
    better = [min(pair, key=items.index) for items, *pair in zip(left, one, two)]
    worse = [max(pair, key=items.index) for items, *pair in zip(left, one, two)]
    return cert("lattice", left=left, right=right, one=one, two=two, join=better, meet=worse)


def receiver(left, right, r, lie):
    def holder(lists):
        found = propose(left, lists)[1]
        return found.index(r) if r in found else None
    return cert("receiver", left=left, right=right, receiver=r, lie=lie, honest=holder(right),
                gained=holder([lie if s == r else items for s, items in enumerate(right)]))


def quorum(n, f, q):
    return cert("quorum", nodes=n, faulty=f, quorum=q, shared=2 * q - n, honestShared=2 * q - n - f)


def crash_quorum(n, f, q):
    return cert("crashQuorum", nodes=n, faulty=f, quorum=q, shared=2 * q - n, survivesLies=2 * q - n - f >= 1)


def wall(n, f):
    return cert("wall", nodes=n, faulty=f, lies=n > 3 * f, sameToAll=n > 2 * f, crashes=n > 2 * f)


def say(t, node):
    return node[1] if t % 3 == 1 else node[0]


def listen(n, f, t, node, yes, no, king):
    """A node of the phase king protocol after hearing `yes` times true and `no` times false."""
    value, proposal, sure = node
    if t % 3 == 0:
        return value, True if yes >= n - f else False if no >= n - f else None, sure
    if t % 3 == 1:
        value = True if yes > f else False if no > f else value
        return value, proposal, (yes if value else no) >= n - f
    return (value if sure else king is True), proposal, sure


def split_brain(f, blocks, one, zero):
    """An attack read off from two copies of every node, wired crosswise between blocks 0 and 1. Block 2 lies:
    to block 0 it behaves like the copy with input true, to block 1 like the copy with input false."""
    n = len(blocks)

    def across(i, c, j):
        return (not c) if {blocks[i], blocks[j]} == {0, 1} else c
    nodes = {(i, c): (c, None, False) for i in range(n) for c in (False, True)}
    copies = [b == 0 for b in blocks]
    messages = []
    for t in range(3 * (f + 1)):
        messages.append([[say(t, nodes[j, across(i, copies[i], j)]) if blocks[j] == 2 and blocks[i] != 2 else None
                          for i in range(n)] for j in range(n)])
        heard = {(i, c): [say(t, nodes[j, across(i, c, j)]) for j in range(n)] for i, c in nodes}
        nodes = {(i, c): listen(n, f, t, node, heard[i, c].count(True), heard[i, c].count(False), heard[i, c][t // 3])
                 for (i, c), node in nodes.items()}
    return cert("attack", faulty=f, liars=[i for i in range(n) if blocks[i] == 2], inputs=copies,
                messages=messages, one=one, zero=zero)


# ------------------------------------------------------------------ genuine certificates
def genuine():
    out = {}
    round3 = [[0, 1, 2], [1, 2, 0], [2, 0, 1]]
    out["cycle_three"] = cert("cycle", alternatives=3, ballots=round3, cycle=[0, 1, 2])
    out["cycle_five"] = cert("cycle", alternatives=5, ballots=[[(i + k) % 5 for k in range(5)] for i in range(5)],
                             cycle=[0, 1, 2, 3, 4])
    out["cycle_below_winner"] = cert("cycle", alternatives=4, ballots=[[3] + b for b in round3], cycle=[0, 1, 2])
    out["peaked_three"] = cert("peaked", alternatives=3, ballots=[[0, 1, 2], [1, 2, 0], [2, 1, 0]],
                               peaks=[0, 1, 2], winner=1)
    out["peaked_five"] = cert("peaked", alternatives=5, ballots=[
        [0, 1, 2, 3, 4], [1, 0, 2, 3, 4], [3, 2, 4, 1, 0], [4, 3, 2, 1, 0], [3, 4, 2, 1, 0]],
        peaks=[0, 1, 3, 4, 3], winner=3)
    out["manipulation_plurality_pair"] = cert(
        "manipulation", rule="plurality", alternatives=3, ballots=[[0, 1, 2]] * 3 + [[1, 0, 2]] * 2 + [[2, 1, 0]] * 2,
        group=[5, 6], truth=[2, 1, 0], lie=[1, 2, 0], honest=0, gained=1)
    out["manipulation_borda_one"] = cert(
        "manipulation", rule="borda", alternatives=4, ballots=[[0, 1, 2, 3], [0, 1, 2, 3], [1, 0, 2, 3]],
        group=[2], truth=[1, 0, 2, 3], lie=[1, 2, 3, 0], honest=0, gained=1)
    out["manipulation_borda_pair"] = cert(
        "manipulation", rule="borda", alternatives=3, ballots=[[1, 2, 0], [1, 2, 0], [2, 0, 1], [2, 1, 0]],
        group=[0, 1], truth=[1, 2, 0], lie=[1, 0, 2], honest=2, gained=1)
    out["manipulation_runoff_one"] = cert(
        "manipulation", rule="runoff", alternatives=3, ballots=[[0, 2, 1], [1, 0, 2], [1, 0, 2], [2, 1, 0], [2, 1, 0]],
        group=[1], truth=[1, 0, 2], lie=[0, 1, 2], honest=2, gained=0)
    out["reversal_borda"] = cert("reversal", alternatives=3, before=[[0, 2, 1], [1, 0, 2]],
                                 after=[[0, 1, 2], [1, 2, 0]], a=0, b=1)
    out["tally_passes"] = cert("tally", votes=["favor", "abstain", "favor", "against"], favor=2, against=1,
                               result="favor")
    out["tally_fails"] = cert("tally", votes=["against", "abstain", "against"], favor=0, against=2, result="against")
    out["tally_tie"] = cert("tally", votes=["favor", "against", "abstain"], favor=1, against=1, result="abstain")

    out["clarke_one_item"] = clarke([fr("4 0"), fr("0 2")])
    out["clarke_project"] = clarke([fr("0 3"), fr("2 0"), fr("2 0")])
    out["clarke_two_items"] = clarke(two_items(fr("5 0 0"), fr("3 3 0"), fr("7/2 0 7/2")))
    # two items: outcome 0 sells both to agent 0, outcome 1 sells one to each of the others
    out["clarke_two_bidders"] = clarke([fr("5 0"), fr("0 6")])
    out["clarke_third_bidder"] = clarke([fr("5 0"), fr("0 6"), fr("0 6")])
    out["rebate_auction"] = rebate([fr("4 0"), fr("0 2")], [H, H], 1, fr("0 3"))
    out["rebate_project"] = rebate([fr("0 3"), fr("2 0"), fr("2 0")], [F(1, 3)] * 3, 0, fr("0 7/2"))
    out["collusion_two_items"] = collusion(two_items(fr("5 0 0"), fr("2 2 0"), fr("2 0 2")),
                                           two_items(fr("5 0 0"), fr("6 6 0"), fr("6 0 6")))
    out["collusion_project"] = collusion([fr("0 5"), fr("2 0"), fr("2 0")], [fr("0 5"), fr("6 0"), fr("6 0")])
    out["unbalanced_auction"] = unbalanced(*item((0, 2, 4), (1, 3, 5)), False)
    # a project that costs 4, shared equally, or nothing: outcome 0 leaves everybody 2
    out["unbalanced_project"] = unbalanced([fr("2 0"), fr("2 2"), fr("2 4")], [fr("2 1"), fr("2 3"), fr("2 5")], False)
    out["unbalanced_trade"] = unbalanced([fr("0 1"), fr("0 3")], [fr("0 0"), fr("0 -2")], True)
    out["settled_auction"] = settled(*item((1, 3), (2, 4)))
    out["settled_trade"] = settled([fr("0 2"), fr("0 3")], [fr("0 0"), fr("0 -1")])
    out["trade_whole"] = cert("trade", valueLow=1, valueHigh=3, costLow=0, costHigh=2, deficit=1)
    out["trade_fraction"] = cert("trade", valueLow=H, valueHigh=1, costLow=F(1, 4), costHigh=F(2, 3), deficit=F(1, 6))

    crossed = [[0, 1], [1, 0]], [[1, 0], [0, 1]]
    third = [[0, 1, 2], [0, 1, 2], [1, 0, 2]], [[2, 0, 1], [0, 2, 1], [0, 1, 2]]
    long4 = ([[0, 1, 3, 2], [1, 3, 0, 2], [3, 0, 1, 2], [0, 3, 1, 2]],
             [[1, 2, 0, 3], [3, 0, 2, 1], [0, 1, 2, 3], [0, 1, 3, 2]])
    pairs = [[0, 1], [1, 0], [2, 3], [3, 2]], [[1, 0], [0, 1], [3, 2], [2, 3]]
    short = [[0, 1], [0], [0, 2], [2]], [[2, 1, 0], [0], [3, 2]]
    out["acceptance_three"] = acceptance(*third)
    out["acceptance_four_rounds"] = acceptance([[0, 1, 2], [0, 1, 2], [1, 0, 2]], [[2, 0, 1], [0, 1, 2], [0, 1, 2]])
    out["acceptance_nine_rounds"] = acceptance(*long4)
    out["acceptance_unequal"] = acceptance(*short)
    out["blocked_crossed"] = cert("blocked", left=[[0, 1], [0, 1]], right=[[0, 1], [0, 1]], partners=[1, 0],
                                  proposer=0, receiver=0)
    out["blocked_unmatched"] = cert("blocked", left=short[0], right=short[1], partners=[None, None, 0, 2],
                                    proposer=0, receiver=1)
    out["lattice_crossed"] = lattice(*crossed, [0, 1], [1, 0])
    out["lattice_pairs"] = lattice(*pairs, [0, 1, 3, 2], [1, 0, 2, 3])
    out["receiver_shortened"] = receiver(*crossed, 0, [1])
    out["receiver_complete"] = receiver(*third, 0, [2, 1, 0])
    common = [[0, 1, 2]] * 3, [[2, 1, 0], [0, 1, 2], [1, 2, 0]]
    out["unique_common_taste"] = cert("unique", left=common[0], right=common[1], partners=propose(*common)[1])
    out["unique_unequal"] = cert("unique", left=short[0], right=short[1], partners=propose(*short)[1])

    out["quorum_four"] = quorum(4, 1, 3)
    out["quorum_five"] = quorum(5, 1, 4)
    out["quorum_seven"] = quorum(7, 2, 5)
    out["quorum_hundred"] = quorum(100, 33, 67)
    out["crash_quorum_three"] = crash_quorum(3, 1, 2)
    out["crash_quorum_four"] = crash_quorum(4, 1, 3)
    out["crash_quorum_five"] = crash_quorum(5, 2, 3)
    out["split_three"] = cert("split", nodes=3, faulty=1, quorum=2, first=[0, 2], second=[1, 2], liars=[2])
    out["split_six"] = cert("split", nodes=6, faulty=2, quorum=4, first=[0, 1, 4, 5], second=[2, 3, 4, 5], liars=[4, 5])
    out["split_five"] = cert("split", nodes=5, faulty=1, quorum=3, first=[0, 1, 4], second=[2, 3, 4], liars=[4])
    out["partition_three"] = cert("partition", faulty=1, blocks=[0, 1, 2])
    out["partition_five"] = cert("partition", faulty=2, blocks=[0, 0, 1, 1, 2])
    out["partition_six"] = cert("partition", faulty=2, blocks=[0, 0, 1, 1, 2, 2])
    out["attack_three"] = split_brain(1, [0, 1, 2], 0, 1)
    out["attack_six"] = split_brain(2, [0, 0, 1, 1, 2, 2], 0, 2)
    for n, f, name in ((2, 1, "two"), (3, 1, "three"), (4, 1, "four"), (5, 2, "five"), (6, 2, "six"), (7, 2, "seven")):
        out[f"wall_{name}"] = wall(n, f)
    return out


# ------------------------------------------------------------------ tampered certificates
def put(path, value):
    """A change that overwrites one entry, addressed by keys and positions."""
    def change(c):
        at = c
        for p in path[:-1]:
            at = at[p]
        at[path[-1]] = value
    return change


def shorten(field):
    def change(c):
        c[field].pop()
    return change


def extend(field, *items):
    def change(c):
        c[field].extend(items)
    return change


def tampered(good):
    """(name, base, changes, expected tags). The tags are written down here, not computed."""
    plan = [
        ("cycle_repeated_name", "cycle_three", [put(["ballots", 0], [0, 1, 1])], ["notBallot"]),
        ("cycle_empty", "cycle_three", [put(["cycle"], [])], ["cycleShort"]),
        ("cycle_backwards", "cycle_three", [put(["cycle"], [2, 1, 0])], ["notBeaten"]),
        ("cycle_with_the_winner", "cycle_below_winner", [put(["cycle"], [0, 1, 2, 3])], ["notBeaten"]),
        ("cycle_two_voters_turned", "cycle_five", [put(["ballots", 0], [4, 3, 2, 1, 0]),
                                                   put(["ballots", 1], [0, 4, 3, 2, 1])], ["notBeaten"]),
        ("peaked_missing_name", "peaked_three", [put(["ballots", 0], [0, 1])], ["notBallot"]),
        ("peaked_even", "peaked_three", [put(["ballots"], [[0, 1, 2], [2, 1, 0]]), put(["peaks"], [0, 2])],
         ["evenElectorate", "notMedian"]),
        ("peaked_even_agreed", "peaked_three", [put(["ballots"], [[1, 0, 2], [1, 2, 0]]), put(["peaks"], [1, 1])],
         ["evenElectorate"]),
        ("peaked_valley", "peaked_five", [put(["ballots", 0], [0, 4, 1, 2, 3])], ["notPeaked"]),
        ("peaked_wrong_peak", "peaked_three", [put(["peaks", 0], 1)], ["notPeaked"]),
        ("peaked_average", "peaked_five", [put(["winner"], 2)], ["notMedian"]),
        ("manipulation_bad_ballot", "manipulation_borda_pair", [put(["ballots", 3], [2, 2, 0])],
         ["notBallot", "gainedMismatch"]),
        ("manipulation_repeated_name", "manipulation_plurality_pair", [put(["ballots", 0], [0, 1, 1])], ["notBallot"]),
        ("manipulation_mixed_group", "manipulation_plurality_pair", [put(["group"], [4, 5, 6])], ["groupDiffers"]),
        ("manipulation_bad_lie", "manipulation_plurality_pair", [put(["lie"], [1, 1, 0])], ["lieNotBallot"]),
        ("manipulation_tie", "manipulation_plurality_pair", [put(["group"], [5])], ["gainedMismatch"]),
        ("manipulation_honest", "manipulation_borda_one", [put(["honest"], 2)], ["honestMismatch"]),
        ("manipulation_gained", "manipulation_runoff_one", [put(["gained"], 1)], ["gainedMismatch"]),
        ("manipulation_truth_told", "manipulation_runoff_one", [put(["lie"], [1, 0, 2]), put(["gained"], 2)],
         ["notProfitable"]),
        ("manipulation_other_rule", "manipulation_borda_one", [put(["rule"], "plurality")], ["gainedMismatch"]),
        ("reversal_bad_ballot", "reversal_borda", [put(["after", 1], [1, 2])], ["notBallot"]),
        ("reversal_turned", "reversal_borda", [put(["after", 0], [1, 0, 2])], ["pairChanged"]),
        ("reversal_before", "reversal_borda", [put(["before"], [[0, 1, 2], [1, 2, 0]])], ["scoreNotAbove"]),
        ("reversal_after", "reversal_borda", [put(["after"], [[0, 2, 1], [1, 0, 2]])], ["scoreNotBelow"]),
        ("tally_count", "tally_passes", [put(["against"], 2)], ["countMismatch"]),
        ("tally_result", "tally_tie", [put(["result"], "favor")], ["resultMismatch"]),
        ("clarke_negative", "clarke_one_item", [put(["values", 0, 1], -1), put(["payments", 1], 0)], ["valueNegative"]),
        ("clarke_wrong_winner", "clarke_one_item", [put(["pick"], 1), put(["payments"], [0, 4]), put(["surplus"], 4)],
         ["notEfficient"]),
        ("clarke_tie", "clarke_one_item", [put(["values", 1, 1], 4), put(["payments", 0], 4), put(["surplus"], 4)],
         ["notEfficient"]),
        ("clarke_first_price", "clarke_one_item", [put(["payments", 0], 4), put(["surplus"], 4)], ["paymentMismatch"]),
        ("clarke_no_surplus", "clarke_two_items", [put(["surplus"], 0)], ["surplusMismatch"]),
        ("rebate_negative", "rebate_auction", [put(["values", 0, 1], -1)], ["valueNegative"]),
        ("rebate_shares", "rebate_auction", [put(["shares", 0], "1/3")], ["shareSum"]),
        ("rebate_honest", "rebate_auction", [put(["honest"], 1), put(["gain"], "3/2")], ["notBest"]),
        ("rebate_after", "rebate_auction", [put(["after"], 1), put(["gain"], -1)],
         ["notBestAfter", "notProfitable"]),
        ("rebate_gain", "rebate_auction", [put(["gain"], 1)], ["gainMismatch"]),
        ("rebate_harmless", "rebate_auction", [put(["lie"], [0, 1]), put(["gain"], "-1/2")], ["notProfitable"]),
        ("collusion_negative", "collusion_project", [put(["values", 0, 0], -1), put(["reports", 0, 0], -1)],
         ["valueNegative"]),
        ("collusion_honest", "collusion_two_items", [put(["honest"], 8)], ["notBest"]),
        ("collusion_after", "collusion_project", [put(["after"], 1)], ["notBestAfter", "liarLoses"]),
        ("collusion_honest_group", "collusion_project", [put(["reports"], [[0, 5], [2, 0], [2, 0]]), put(["after"], 1)],
         ["nobodyLies"]),
        ("collusion_one_alone", "collusion_project", [put(["reports", 2], [2, 0])], ["liarLoses"]),
        ("unbalanced_pick", "unbalanced_trade", [put(["pick", 1, 1], 0), put(["weights"], [])],
         ["pickNotBest", "notNegative"]),
        ("unbalanced_weight", "unbalanced_auction", [put(["weights", 0, 0], -1)],
         ["weightNegative", "notCancelled"]),
        ("unbalanced_undone", "unbalanced_auction", [extend("weights", [1, "first", 1, 0, 0], [-1, "first", 1, 0, 0])],
         ["weightNegative"]),
        ("unbalanced_tie", "unbalanced_auction", [put(["first", 2, 0], 5)], ["pickNotBest"]),
        ("unbalanced_gap", "unbalanced_project", [put(["weights", 0, 0], 2)], ["notCancelled"]),
        ("unbalanced_nothing", "unbalanced_auction", [put(["weights"], [])], ["notNegative"]),
        ("unbalanced_harmless", "unbalanced_trade", [put(["weights"], [[1, "first", 0, 1, 0], [1, "first", 1, 0, 0]])],
         ["notNegative"]),
        ("settled_pick", "settled_trade", [put(["pick", 0, 0], 0)],
         ["pickNotBest", "lyingPays", "staysAway"]),
        ("settled_tie", "settled_trade", [put(["second", 1, 1], -2), put(["transfers"], [[2, 2], [2, 2]])],
         ["pickNotBest"]),
        ("settled_lie", "settled_trade", [put(["transfers", 0, 0], 2)], ["lyingPays"]),
        ("settled_leave", "settled_trade", [put(["transfers"], [[3, 3], [3, 3]])], ["staysAway"]),
        ("trade_no_overlap", "trade_whole", [put(["costHigh"], 1), put(["deficit"], 0)], ["orderWrong"]),
        ("trade_deficit", "trade_fraction", [put(["deficit"], "1/12")], ["deficitMismatch"]),

        ("acceptance_twice", "acceptance_unequal", [put(["left", 0], [0, 1, 1])], ["duplicateEntry"]),
        ("acceptance_asks_again", "acceptance_unequal", [put(["left", 1], [0, 0])],
         ["duplicateEntry", "roundsMismatch", "partnerMismatch"]),
        ("acceptance_rounds", "acceptance_four_rounds", [put(["rounds"], 5)], ["roundsMismatch"]),
        ("acceptance_early", "acceptance_three", [put(["rounds"], 1)], ["roundsMismatch", "partnerMismatch"]),
        ("acceptance_partner", "acceptance_unequal", [put(["partners", 1], 1)], ["partnerMismatch"]),
        ("blocked_twice", "blocked_crossed", [put(["right", 0], [0, 1, 1])], ["duplicateEntry"]),
        ("blocked_shared", "blocked_crossed", [put(["partners"], [0, 0])], ["notMatching", "notBlocking"]),
        ("blocked_content", "blocked_crossed", [put(["receiver"], 1)], ["notBlocking"]),
        ("blocked_unlisted", "blocked_unmatched", [put(["proposer"], 1)], ["notBlocking"]),
        ("lattice_twice", "lattice_pairs", [put(["left", 0], [0, 1, 1])], ["duplicateEntry"]),
        ("lattice_shared", "lattice_crossed", [put(["one"], [1, 1]), put(["join"], [1, 0]), put(["meet"], [1, 1])],
         ["notMatching", "notStable", "joinMismatch", "meetMismatch"]),
        ("lattice_unstable", "lattice_pairs", [put(["one"], [0, 1, None, None]), put(["join"], [0, 1, 2, 3]),
                                               put(["meet"], [1, 0, None, None])], ["notStable"]),
        ("lattice_join", "lattice_pairs", [put(["join"], [0, 1, 3, 2])], ["joinMismatch"]),
        ("lattice_meet", "lattice_pairs", [put(["meet"], [0, 1, 3, 2])], ["meetMismatch"]),
        ("receiver_twice", "receiver_shortened", [put(["left", 1], [1, 0, 0])], ["duplicateEntry"]),
        ("receiver_lie_twice", "receiver_shortened", [put(["lie"], [1, 1])], ["lieDuplicate"]),
        ("receiver_honest", "receiver_complete", [put(["honest"], 1)], ["honestMismatch"]),
        ("receiver_gained", "receiver_complete", [put(["gained"], None)], ["gainedMismatch", "notProfitable"]),
        ("receiver_truth_told", "receiver_complete", [put(["lie"], [2, 0, 1])], ["gainedMismatch"]),
        ("receiver_complete_pair", "receiver_shortened", [put(["lie"], [0, 1]), put(["gained"], 0)], ["notProfitable"]),
        ("receiver_greedy", "receiver_shortened", [put(["lie"], []), put(["gained"], None)], ["notProfitable"]),
        ("unique_twice", "unique_common_taste", [put(["right", 2], [1, 2, 1])], ["duplicateEntry"]),
        ("unique_partner", "unique_common_taste", [put(["partners"], [0, 1, 2])], ["partnerMismatch"]),
        ("unique_two", "unique_unequal", [put(["left"], [[0, 1], [1, 0]]), put(["right"], [[1, 0], [0, 1]]),
                                          put(["partners"], [0, 1])], ["notUnique"]),

        ("quorum_all_nodes", "quorum_four", [put(["quorum"], 4), put(["shared"], 4), put(["honestShared"], 3)],
         ["notLive"]),
        ("quorum_majority", "quorum_five", [put(["quorum"], 3), put(["shared"], 1), put(["honestShared"], 0)],
         ["notSafe"]),
        ("quorum_three_nodes", "quorum_four", [put(["nodes"], 3), put(["shared"], 3), put(["honestShared"], 2)],
         ["notLive"]),
        ("quorum_six_nodes", "quorum_seven", [put(["nodes"], 6), put(["quorum"], 4), put(["shared"], 2),
                                              put(["honestShared"], 0)], ["notSafe"]),
        ("quorum_overlap", "quorum_seven", [put(["honestShared"], 2)], ["overlapMismatch"]),
        ("crash_quorum_all", "crash_quorum_three", [put(["quorum"], 3), put(["shared"], 3), put(["survivesLies"], True)],
         ["notLive"]),
        ("crash_quorum_half", "crash_quorum_four", [put(["quorum"], 2), put(["shared"], 0), put(["survivesLies"], False)],
         ["notSafe"]),
        ("crash_quorum_overlap", "crash_quorum_five", [put(["shared"], 2)], ["overlapMismatch"]),
        ("crash_quorum_lies", "crash_quorum_five", [put(["survivesLies"], True)], ["verdictMismatch"]),
        ("split_small", "split_three", [put(["first"], [0])], ["notQuorum"]),
        ("split_repeated", "split_three", [put(["first"], [2, 2])], ["notQuorum"]),
        ("split_many_liars", "split_six", [put(["faulty"], 1)], ["tooManyFaulty"]),
        ("split_witness", "split_six", [put(["liars"], [4])], ["honestShared"]),
        ("split_seventh_node", "split_six", [put(["nodes"], 7), put(["quorum"], 5), put(["first"], [0, 1, 4, 5, 6]),
                                             put(["second"], [2, 3, 4, 5, 6])], ["honestShared"]),
        ("partition_fourth_node", "partition_three", [put(["blocks"], [0, 1, 2, 2])], ["blockTooLarge"]),
        ("partition_empty", "partition_five", [put(["blocks"], [0, 0, 2, 2])], ["blockEmpty"]),
        ("attack_many", "attack_six", [put(["liars"], [4, 5, 3])], ["tooManyFaulty", "noViolation"]),
        ("attack_short", "attack_three", [shorten("messages")], ["roundsMismatch"]),
        ("attack_faulty_witness", "attack_three", [put(["zero"], 2)], ["faultyWitness"]),
        ("attack_none", "attack_three", [put(["zero"], 0)], ["noViolation"]),
        ("attack_no_liar", "attack_six", [put(["liars"], [])], ["noViolation"]),
        ("wall_one", "wall_two", [put(["nodes"], 1)], ["nodesTooFew"]),
        ("wall_lies", "wall_three", [put(["lies"], True)], ["verdictMismatch"]),
        ("wall_crash", "wall_five", [put(["crashes"], False)], ["verdictMismatch"]),
    ]
    out = []
    for name, base, changes, expected in plan:
        c = copy.deepcopy(good[base])
        for change in changes:
            change(c)
        out.append({"name": name, "base": base, "expected": expected, "certificate": c})
    return out


# ------------------------------------------------------------------ malformed inputs
def malformed(good):
    def edit(name, *changes):
        c = copy.deepcopy(good[name])
        for change in changes:
            change(c)
        return json.dumps(c)

    def without(name, field):
        return json.dumps({k: v for k, v in good[name].items() if k != field})

    text = json.dumps(good["trade_fraction"])
    rows = [
        ("not_json", "trade", "notJson", text[:-1]),
        ("empty_text", "trade", "notJson", ""),
        ("deep_nesting", "trade", "notJson", "[" * 100000),
        ("top_level_list", "trade", "notObject", "[" + text + "]"),
        ("top_level_null", "trade", "notObject", "null"),
        ("duplicate_key", "trade", "duplicateKey", text[:-1] + ', "deficit": "1/6"}'),
        ("duplicate_inside", "trade", "duplicateKey", text[:-1] + ', "note": {"a": 1, "a": 1}}'),
        ("kind_missing", "trade", "unknownKind", without("trade_fraction", "kind")),
        ("kind_unknown", "trade", "unknownKind", edit("trade_fraction", put(["kind"], "barter"))),
        ("kind_number", "trade", "unknownKind", edit("trade_fraction", put(["kind"], 3))),
        ("kind_fraction", "trade", "unknownKind", edit("trade_fraction", put(["kind"], "1/2"))),
        ("field_missing", "trade", "missingField", without("trade_fraction", "deficit")),
        ("field_extra", "trade", "unknownField", edit("trade_fraction", put(["note"], 1))),
        ("decimal", "trade", "floatNumber", text.replace('"1/2"', "0.5")),
        ("not_a_number", "trade", "floatNumber", text.replace('"1/2"', "NaN")),
        ("infinite", "trade", "floatNumber", text.replace('"1/2"', "-Infinity")),
        ("exponent", "trade", "floatNumber", text.replace('"1/2"', "1e0")),
        ("decimal_string", "trade", "badRational", edit("trade_fraction", put(["valueLow"], "0.5"))),
        ("zero_denominator", "trade", "badRational", edit("trade_fraction", put(["valueLow"], "1/0"))),
        ("spaces", "trade", "badRational", edit("trade_fraction", put(["valueLow"], " 1/2"))),
        ("other_digits", "trade", "badRational", edit("trade_fraction", put(["valueLow"], "\u0661/2"))),
        ("truth_as_fraction", "trade", "badRational", edit("trade_fraction", put(["valueLow"], True))),
        ("null_as_fraction", "trade", "badRational", edit("trade_fraction", put(["valueLow"], None))),
        ("not_reduced", "trade", "notReduced", edit("trade_fraction", put(["valueLow"], "2/4"))),
        ("whole_as_fraction", "trade", "notReduced", edit("trade_fraction", put(["valueHigh"], "1/1"))),
        ("huge_integer", "trade", "tooLarge", text.replace('"1/2"', "1" + "0" * 1000)),
        ("huge_fraction", "trade", "tooLarge", edit("trade_fraction", put(["valueLow"], "1" + "0" * 2000 + "/3"))),
        ("ballot_name_out_of_range", "cycle", "badIndex", edit("cycle_three", put(["ballots", 0, 0], 3))),
        ("ballot_name_negative", "cycle", "badNatural", edit("cycle_three", put(["ballots", 0, 0], -1))),
        ("ballot_name_text", "cycle", "badNatural", edit("cycle_three", put(["ballots", 0, 0], "a"))),
        ("ballot_not_a_list", "cycle", "badShape", edit("cycle_three", put(["ballots", 0], 7))),
        ("many_voters", "cycle", "tooLarge", edit("cycle_three", put(["ballots"], [[0, 1, 2]] * 65))),
        ("peak_missing", "peaked", "badShape", edit("peaked_three", put(["peaks"], [0, 1]))),
        ("rule_unknown", "manipulation", "unknownWord", edit("manipulation_borda_one", put(["rule"], "approval"))),
        ("voter_unknown", "manipulation", "badIndex", edit("manipulation_borda_one", put(["group"], [3]))),
        ("profile_lengths", "reversal", "badShape", edit("reversal_borda", put(["after"], [[0, 1, 2]]))),
        ("vote_unknown", "tally", "unknownWord", edit("tally_tie", put(["votes", 2], "maybe"))),
        ("no_agents", "clarke", "badShape", edit("clarke_one_item", put(["values"], []), put(["payments"], []))),
        ("no_outcomes", "clarke", "badShape", edit("clarke_one_item", put(["values"], [[], []]))),
        ("values_uneven", "clarke", "badShape", edit("clarke_one_item", put(["values", 1], [0]))),
        ("payment_missing", "clarke", "badShape", edit("clarke_one_item", put(["payments"], [2]))),
        ("outcome_unknown", "clarke", "badIndex", edit("clarke_one_item", put(["pick"], 2))),
        ("agent_unknown", "rebate", "badIndex", edit("rebate_auction", put(["agent"], 2))),
        ("report_missing", "collusion", "badShape", edit("collusion_project", put(["reports"], [[0, 5], [6, 0]]))),
        ("condition_unknown", "unbalanced", "unknownWord", edit("unbalanced_trade", put(["weights", 0, 1], "third"))),
        ("condition_length", "unbalanced", "badShape", edit("unbalanced_trade", put(["weights", 0], [1, "first", 0]))),
        ("type_unknown", "unbalanced", "badIndex",
         edit("unbalanced_trade", put(["weights", 0], [1, "first", 0, 2, 0]))),
        ("transfer_missing", "settled", "badShape", edit("settled_auction", put(["transfers", 0], [0]))),
        ("partner_missing", "acceptance", "badShape", edit("acceptance_three", put(["partners"], [0, 1]))),
        ("partner_unknown", "acceptance", "badIndex", edit("acceptance_three", put(["partners", 0], 3))),
        ("listed_unknown", "blocked", "badIndex", edit("blocked_crossed", put(["left", 0], [0, 2]))),
        ("holder_unknown", "receiver", "badIndex", edit("receiver_shortened", put(["honest"], 2))),
        ("join_short", "lattice", "badShape", edit("lattice_crossed", put(["join"], [0]))),
        ("rounds_huge", "acceptance", "tooLarge", edit("acceptance_three", put(["rounds"], 1000001))),
        ("partners_as_object", "unique", "badShape", edit("unique_unequal", put(["partners"], {"0": 1}))),
        ("nodes_fraction", "quorum", "badNatural", edit("quorum_four", put(["nodes"], "7/2"))),
        ("number_as_truth", "crashQuorum", "badBoolean", edit("crash_quorum_three", put(["survivesLies"], 0))),
        ("node_unknown", "split", "badIndex", edit("split_three", put(["liars"], [3]))),
        ("block_unknown", "partition", "badIndex", edit("partition_three", put(["blocks", 2], 3))),
        ("message_shape", "attack", "badShape", edit("attack_three", put(["messages", 0, 0], [None, None]))),
        ("message_number", "attack", "badBoolean", edit("attack_three", put(["messages", 0, 0, 0], 1))),
        ("too_many_liars", "attack", "tooLarge", edit("attack_three", put(["faulty"], 9))),
        ("wall_text", "wall", "badBoolean", edit("wall_three", put(["lies"], "false"))),
    ]
    return [{"name": n, "kind": k, "expected": [e], "text": t} for n, k, e, t in rows]


# ------------------------------------------------------------------ Lean suite
PILLARS = {
    "Voting": ("cycle", "peaked", "manipulation", "reversal", "tally"),
    "Payments": ("clarke", "rebate", "collusion", "unbalanced", "settled", "trade"),
    "Matching": ("acceptance", "blocked", "lattice", "receiver", "unique"),
    "Consensus": ("quorum", "crashQuorum", "split", "partition", "attack", "wall"),
}
FRACTION = re.compile(r"(-?(?:0|[1-9][0-9]*))/([1-9][0-9]*)")


class Pairs(list):
    """The entries of a JSON object in the order of the text, repeated keys included."""


class Decimal:
    """A JSON number that is not an integer."""


def raw_value(text):
    return json.loads(text, object_pairs_hook=Pairs, parse_float=lambda _: Decimal, parse_constant=lambda _: Decimal)


def lean_int(x):
    return str(x) if x >= 0 else f"({x})"


def lean_raw(x):
    """A JSON value as a term of the Lean type Raw."""
    if x is None:
        return ".null"
    if x is Decimal:
        return ".decimal"
    if type(x) is bool:
        return f".bool {str(x).lower()}"
    if type(x) is int:
        return f".int {lean_int(x)}"
    if type(x) is str:
        match = FRACTION.fullmatch(x)
        if match and x.isascii():
            return f".frac {lean_int(int(match[1]))} {match[2]}"
        return ".text " + json.dumps(x, ensure_ascii=False).replace(" ", "\0")
    if isinstance(x, Pairs):
        return ".obj [" + ", ".join(f"({json.dumps(k)}, {lean_raw(v)})" for k, v in x) + "]"
    if x and all(type(v) is int for v in x):
        return "ints [" + ", ".join(lean_int(v) for v in x) + "]"
    return ".list [" + ", ".join(lean_raw(v) for v in x) + "]"


def lean_verdict(result, detail):
    if result == "rejected":
        return ".rejected [" + ", ".join("." + t for t in detail) + "]"
    return ".accepted" if result == "accepted" else f".refused .{detail[0]}"


def lean_case(name, text, result, detail):
    term = textwrap.fill(lean_raw(raw_value(text)), 116, initial_indent="  ", subsequent_indent="    ",
                         break_long_words=False, break_on_hyphens=False).replace("\0", " ")
    return (f"def {name} : Raw :=\n{term}\n"
            f"theorem {name}_verdict : {name}.verdict = {lean_verdict(result, detail)} := by decide +kernel\n")


def lean_suite(good, bad, broken):
    files = {}
    for pillar, kinds in PILLARS.items():
        part = [f"import MechanismConsensus.Reader\n/- Written by {Path(__file__).name} from certificates.json. "
                "The kernel recomputes every verdict from the raw data. -/\nnamespace MechanismConsensus.Suite\nopen Raw\n",
                "/-! ### Genuine certificates -/\n"]
        part += [lean_case(n, json.dumps(c), "accepted", []) for n, c in good.items() if c["kind"] in kinds]
        part.append("/-! ### Tampered certificates -/\n")
        part += [lean_case(b["name"], json.dumps(b["certificate"]), "rejected", b["expected"]) for b in bad
                 if b["certificate"]["kind"] in kinds]
        part.append("/-! ### Malformed inputs. A text that is not JSON has no counterpart here. -/\n")
        part += [lean_case(m["name"], m["text"], "refused", m["expected"]) for m in broken
                 if m["kind"] in kinds and m["expected"] != ["notJson"]]
        files[pillar] = "\n".join(part) + "\nend MechanismConsensus.Suite\n"
    return files


# ------------------------------------------------------------------ random changes, for the comparison with Lean
def spots(x, path=()):
    """All positions inside a JSON value."""
    inner = x.items() if isinstance(x, dict) else enumerate(x) if isinstance(x, list) else ()
    for key, value in inner:
        yield (*path, key)
        yield from spots(value, (*path, key))


def mutants(count, seed):
    """Genuine certificates with one to three random changes, as texts."""
    rng = random.Random(seed)
    good = list(genuine().values())
    fresh = [0, 0, 1, 1, 2, 2, 3, 4, 5, -1, 1000001, "1/2", "3/2", "-1/3", "2/4", "x", "favor", "borda", True, False,
             None, [], [0], [1, 0], [0, 1, 2]]
    out = []
    while len(out) < count:
        c = copy.deepcopy(rng.choice(good))
        for _ in range(rng.choice([1, 1, 2, 3])):
            path = rng.choice([p for p in spots(c) if p != ("kind",)] or [("kind",)])
            at = c
            for p in path[:-1]:
                at = at[p]
            action = rng.randrange(8)
            if action < 5:
                old = at[path[-1]]
                at[path[-1]] = old + rng.choice([-1, 1]) if type(old) is int and action < 3 else rng.choice(fresh)
            elif action == 5:
                del at[path[-1]]
            elif isinstance(at, list):
                other = rng.randrange(len(at))
                if action == 6:
                    at[path[-1]], at[other] = at[other], at[path[-1]]
                else:
                    at.append(copy.deepcopy(at[other]))
        out.append(json.dumps(c))
    return out


def lean_mutants(part, size=20):
    """A Lean file in which the kernel confirms the Python verdict on a quarter of the random changes."""
    texts = mutants(MUTANTS, SEED)[part - 1::4]
    lines = ["import MechanismConsensus.Reader", "namespace MechanismConsensus.Mutants", "open Raw"]
    tally = {}
    for start in range(0, len(texts), size):
        rows = []
        for text in texts[start:start + size]:
            result, detail = CK.verdict(text)
            tally[result] = tally.get(result, 0) + 1
            rows.append(f"  ({lean_raw(raw_value(text))},\n    {lean_verdict(result, detail)})")
        lines.append(f"def part{start} : List (Raw × Verdict) := [\n" + ",\n".join(rows).replace("\0", " ") + "]")
        lines.append(f"theorem part{start}_agrees : ∀ c ∈ part{start}, c.1.verdict = c.2 := by decide +kernel")
        lines.append(f"#print axioms part{start}_agrees")
    lines.append("end MechanismConsensus.Mutants")
    lines.append("-- " + ", ".join(f"{v} {k}" for k, v in sorted(tally.items())))
    return "\n".join(lines) + "\n"


# ------------------------------------------------------------------ exhaustive checks with separate code
def verdict(c):
    return CK.verdict(json.dumps(enc(c)))


def accepted(c):
    return verdict(c)[0] == "accepted"


def majority(profile, a, b):
    return 2 * sum(p.index(a) < p.index(b) for p in profile) > len(profile)


def scan_voting():
    orders = [list(p) for p in itertools.permutations(range(3))]
    checks, cycles = 0, 0
    for profile in itertools.product(orders, repeat=3):
        found = [ring for ring in ([0, 1, 2], [0, 2, 1])
                 if all(majority(profile, a, b) for a, b in zip(ring, ring[1:] + ring[:1]))]
        cycles += bool(found)
        for ring in ([0, 1, 2], [0, 2, 1]):
            require(accepted(cert("cycle", alternatives=3, ballots=list(profile), cycle=ring)) == (ring in found), "cycle")
            checks += 1
    require(cycles == 12, "cycles among three voters")

    # every rule that ranks each pair by that pair alone, as three tables of votes; does it always give an order?
    pairs = ((0, 1), (1, 2), (0, 2))
    survivors = {}
    for n in (2, 3):
        votes = [tuple(sum((p.index(a) < p.index(b)) << i for i, p in enumerate(profile)) for a, b in pairs)
                 for profile in itertools.product(orders, repeat=n)]
        size, full = 1 << n, (1 << n) - 1
        tables = range(1 << size)
        for unanimous in ((False, True) if n == 2 else (True,)):
            free = [t for t in tables if not unanimous or (t >> full & 1 and not t & 1)]
            alive = 0
            for ab, bc in itertools.product(free, repeat=2):
                need = {}
                for x, y, z in votes:
                    if (ab >> x & 1) == (bc >> y & 1) and need.setdefault(z, ab >> x & 1) != ab >> x & 1:
                        need = None
                        break
                checks += 1
                if need is not None:
                    alive += sum(all((t >> z & 1) == v for z, v in need.items()) for t in free)
            survivors[n, unanimous] = alive
    require(survivors[2, True] == 2 and survivors[3, True] == 3, "only dictators satisfy both conditions")

    # all strategy-proof rules for two voters and three alternatives, by backtracking over the 36 profiles
    cells = list(itertools.product(range(6), repeat=2))
    place = [[p.index(x) for x in range(3)] for p in orders]

    def fits(chosen, i, j, x):
        for (a, b), y in chosen.items():
            if b == j and (place[i][y] < place[i][x] or place[a][x] < place[a][y]):
                return False
            if a == i and (place[j][y] < place[j][x] or place[b][x] < place[b][y]):
                return False
        return True

    def extend_rule(chosen):
        if len(chosen) == len(cells):
            yield set(chosen.values()), dict(chosen)
            return
        i, j = cells[len(chosen)]
        for x in range(3):
            if fits(chosen, i, j, x):
                chosen[i, j] = x
                yield from extend_rule(chosen)
                del chosen[i, j]
    rules = list(extend_rule({}))
    onto = [rule for image, rule in rules if len(image) == 3]
    require(len(onto) == 2 and all(any(all(orders[c[v]][0] == x for c, x in rule.items()) for v in (0, 1))
                                   for rule in onto), "onto strategy-proof rules are dictated")
    checks += len(rules)

    # May: rules for up to three voters as tables over (favor, against)
    fair = {}
    for n in (1, 2, 3):
        counts = [(p, q) for p in range(n + 1) for q in range(n + 1 - p)]
        half = [c for c in counts if c[0] > c[1]]
        alive = 0
        for values in itertools.product((-1, 0, 1), repeat=len(half)):
            rule = {c: v for c, v in zip(half, values)}
            rule.update({(q, p): -v for (p, q), v in list(rule.items())})
            rule.update({c: 0 for c in counts if c[0] == c[1]})
            steps = [((p, q), (p + a, q - b)) for p, q in counts for a, b in ((1, 0), (0, 1), (1, 1))
                     if (p + a, q - b) in rule]
            alive += all(rule[new] == 1 for old, new in steps if rule[old] >= 0)
            checks += 1
        fair[n] = alive
    require(set(fair.values()) == {1}, "majority is the only fair rule")

    # single-peaked orders on a line of four, three voters: the median peak wins
    peaked = [(p, list(o)) for o in itertools.permutations(range(4)) for p in (o[0],)
              if all((o.index(b) < o.index(a) or o.index(b) < o.index(c))
                     for a, b, c in itertools.combinations(range(4), 3))]
    require(len(peaked) == 8, "single-peaked orders")
    for voters in itertools.product(peaked, repeat=3):
        middle = sorted(p for p, _ in voters)[1]
        profile = [o for _, o in voters]
        require(all(majority(profile, middle, x) for x in range(4) if x != middle), "median wins")
        require(accepted(cert("peaked", alternatives=4, ballots=profile, peaks=[p for p, _ in voters], winner=middle)),
                "peaked certificate")
        checks += 1
    return {"checks": checks, "cycles_in_216_profiles": cycles, "strategy_proof_rules": len(rules),
            "independent_rules_two_voters": survivors[2, False], "arrow_rules": [survivors[2, True], survivors[3, True]]}


def scan_payments():
    checks, idle = 0, 0
    for n, k, top in ((2, 2, 4), (2, 3, 3), (3, 2, 3)):
        kinds = list(itertools.product(range(top), repeat=k))
        for values in itertools.product(kinds, repeat=n):
            pick, pays = vcg(values)
            idle += sum(pays) == 0
            require(all(0 <= t <= v[pick] for t, v in zip(pays, values)), "no deficit, nobody worse off")
            for i, lie in itertools.product(range(n), kinds):
                other, pay = vcg([lie if j == i else v for j, v in enumerate(values)])
                require(values[i][other] - pay[i] <= values[i][pick] - pays[i], "truth is dominant")
                checks += 1

    # one item, two agents with a few possible values each: is a balanced truthful efficient rule possible?
    auctions = {}
    for p, q in ((2, 2), (2, 3), (2, 4), (3, 3)):
        cases = broken = 0
        for a in itertools.combinations(range(7), p):
            for b in itertools.combinations([v for v in range(7) if v not in a], q):
                first, second = item(a, b)
                free, tied = balance(first, second, False), balance(first, second, True)
                if free[2] is None:
                    if tied[1]:
                        require(accepted(cert("settled", first=first, second=second, pick=tied[0], transfers=tied[1])),
                                "balanced transfers")
                else:
                    require(accepted(unbalanced(first, second, False)), "contradiction")
                require((free[2] is None) or tied[2] is not None, "participation only adds conditions")
                cases, broken = cases + 1, broken + (free[2] is not None)
        checks += cases
        auctions[f"{p}x{q}"] = [broken, cases]
    require(auctions["2x2"][0] == 0 and auctions["2x3"][0] == 0, "two values against two or three are harmless")
    require(auctions["2x4"][0] > 0 and auctions["3x3"][0] > 0, "more values are not")

    # trade between two values and two costs
    trades = 0
    for low, high in itertools.combinations(range(7), 2):
        for cheap, dear in itertools.combinations([v for v in range(7) if v not in (low, high)], 2):
            _, _, loop = balance([[F(0), F(low)], [F(0), F(high)]], [[F(0), F(-cheap)], [F(0), F(-dear)]], True)
            overlap = cheap < low < dear < high
            require((loop is not None) == overlap, "balanced trade fails iff values and costs overlap")
            require(accepted(cert("trade", valueLow=low, valueHigh=high, costLow=cheap, costHigh=dear,
                                  deficit=dear - low)) == overlap, "trade certificate")
            trades += 1
    return {"checks": checks + trades, "auctions_without_balance": auctions, "clarke_tables_without_surplus": idle}


def all_matchings(left, right):
    """Every matching of acceptable pairs."""
    def grow(p, used):
        if p == len(left):
            yield []
            return
        for r in [None] + [r for r in left[p] if p in right[r] and r not in used]:
            for tail in grow(p + 1, used | {r} if r is not None else used):
                yield [r] + tail
    return grow(0, frozenset())


def stable_matchings(left, right):
    out = []
    for found in all_matchings(left, right):
        holder = {r: p for p, r in enumerate(found) if r is not None}
        blocked = any((found[p] is None or items.index(r) < items.index(found[p]))
                      and (r not in holder or right[r].index(p) < right[r].index(holder[r]))
                      for p, items in enumerate(left) for r in items if p in right[r])
        if not blocked:
            out.append(found)
    return out


def rank(items, x):
    return items.index(x) if x is not None else len(items)


def lists(n):
    return [list(p) for k in range(n + 1) for p in itertools.permutations(range(n), k)]


def scan_market(left, right):
    """Best for proposers, same people matched, and the checker finds the same matching."""
    stable = stable_matchings(left, right)
    rounds, found = propose(left, right)
    require(found in stable, "deferred acceptance is stable")
    require(all(rank(items, found[p]) <= rank(items, s[p]) for s in stable for p, items in enumerate(left)), "best")
    require(all([x is None for x in s] == [x is None for x in found] and set(s) == set(found) for s in stable), "same people")
    require(rounds <= len(left) * len(right), "rounds")
    require(CK.partners(left, right) == found, "same result as the checker")
    return stable, rounds, found


def scan_matching():
    checks, most, sizes = 0, {}, {}
    # two by two with all lists, and every false list of every agent
    markets = {}
    for two in itertools.product(lists(2), repeat=4):
        left, right = list(two[:2]), list(two[2:])
        markets[repr((left, right))] = (left, right, *scan_market(left, right))
        most["2x2"] = max(most.get("2x2", 0), markets[repr((left, right))][3])
        checks += 1
    gains = {"shortened": 0, "complete": 0}
    for left, right, stable, _, found in markets.values():
        for i, lie in itertools.product((0, 1), lists(2)):
            other = markets[repr(([lie if p == i else x for p, x in enumerate(left)], right))][4][i]
            other = other if other in left[i] else None
            require(rank(left[i], found[i]) <= rank(left[i], other), "proposers cannot gain")
            checks += 1
        for r in (0, 1):
            def holder(match, items):
                p = match.index(r) if r in match else None
                return rank(items, p if p in items else None)
            better = [lie for lie in lists(2)
                      if holder(markets[repr((left, [lie if s == r else x for s, x in enumerate(right)]))][4], right[r])
                      < holder(found, right[r])]
            require(bool(better) == (len({s.index(r) if r in s else None for s in stable}) > 1), "who can gain")
            gains["shortened"] += any(len(lie) < 2 for lie in better)
            gains["complete"] += any(len(lie) == 2 for lie in better) and all(len(x) == 2 for x in left + right)
            checks += 1
    require(gains["complete"] == 0 and gains["shortened"] > 0, "complete lists of two are safe")
    # three by three with complete lists; the names of the receivers are chosen so that proposer 0 lists them in order
    orders = [list(p) for p in itertools.permutations(range(3))]
    for rest in itertools.product(orders, repeat=5):
        stable, rounds, _ = scan_market([[0, 1, 2], *rest[:2]], list(rest[2:]))
        most["3x3"] = max(most.get("3x3", 0), rounds)
        sizes[len(stable)] = sizes.get(len(stable), 0) + 1
        checks += 1
    # three proposers and two receivers with all lists
    for left in itertools.combinations_with_replacement(lists(2), 3):
        for right in itertools.product(lists(3), repeat=2):
            most["3x2"] = max(most.get("3x2", 0), scan_market(list(left), list(right))[1])
            checks += 1
    return {"checks": checks, "most_rounds": most, "stable_matchings_3x3": sizes, "receiver_gains_2x2": gains}


def scan_quorums():
    checks = 0
    for n in range(1, 8):
        for q in range(1, n + 1):
            groups = [sum(1 << i for i in g) for g in itertools.combinations(range(n), q)]
            shared = min((groups[0] & g).bit_count() for g in groups)  # all pairs look alike up to renaming
            require(shared == max(0, 2 * q - n), "least overlap")
            for f in range(n + 1):
                honest = max(0, shared - f)
                good = honest >= 1 and q <= n - f
                require(accepted(quorum(n, f, q)) == good if 2 * q - n - f >= 0 else not good, "quorum certificate")
                crash = shared >= 1 and q <= n - f
                require(accepted(crash_quorum(n, f, q)) == crash if 2 * q >= n else not crash, "crash certificate")
                checks += 2
    return checks


def king_ends(n, f, crowned, kings, others):
    """What the honest nodes can end with, over every behavior of f liars. `crowned` says for each of the f + 1
    kings whether it lies, `kings` are the inputs of the honest kings, `others` those of the other honest nodes.
    Honest nodes that are not going to be king are interchangeable, so their states are kept sorted, and parts
    of a state that are overwritten before they are read again are forgotten."""
    def key(node):
        return tuple((None, False, True).index(x) for x in node)

    def live(node):
        value, proposal, sure = node
        return (value, proposal, False) if t % 3 == 0 else (value, None, sure and t % 3 == 1)
    heard = [(a, b) for a in range(f + 1) for b in range(f + 1 - a)]
    states = {(tuple((v, None, False) for v in kings), tuple((v, None, False) for v in others))}
    steps = 0
    for t in range(3 * (f + 1)):
        phase, new = t // 3, set()
        for crown, rest in states:
            said = [say(t, node) for node in crown + rest]
            yes, no = said.count(True), said.count(False)
            told = (True, False, None) if crowned[phase] else (said[0],)

            def options(node):
                return sorted({live(listen(n, f, t, node, yes + a, no + b, k)) for a, b in heard for k in told}, key=key)
            groups = [list(itertools.combinations_with_replacement(options(node), len(list(g))))
                      for node, g in itertools.groupby(rest)]
            for front in itertools.product(*map(options, crown)):
                for back in itertools.product(*groups):
                    done = t % 3 == 2 and not crowned[phase]  # the king of this phase joins the others
                    tail = [node for g in back for node in g] + ([front[0]] if done else [])
                    new.add((front[1:] if done else front, tuple(sorted(tail, key=key))))
            steps += 1
        states = new
    return {tuple(node[0] for node in crown + rest) for crown, rest in states}, steps


def scan_consensus():
    checks, broken = scan_quorums(), {}
    for n, f in ((3, 1), (4, 1), (5, 1), (6, 2), (7, 2)):
        failures = runs = 0
        seen = {}
        for liars in itertools.combinations(range(n), f):
            for values in itertools.product((False, True), repeat=n - f):
                honest = [i for i in range(n) if i not in liars]
                kings = tuple(v for i, v in zip(honest, values) if i <= f)
                others = tuple(sorted(v for i, v in zip(honest, values) if i > f))
                case = (tuple(k in liars for k in range(f + 1)), kings, others)
                if case not in seen:
                    ends, steps = king_ends(n, f, *case)
                    seen[case] = any(len(set(e)) > 1 or len(set(values)) == 1 and e[0] != values[0] for e in ends)
                    checks += steps
                failures, runs = failures + seen[case], runs + 1
        broken[f"{n}/{f}"] = [failures, runs]
        require((failures > 0) == (n <= 3 * f), "phase king works iff n > 3f")

    # flooding: every crash round, every set of nodes that still hear from the crashing node
    crash = {}
    for n, f in ((2, 1), (3, 1), (4, 1), (4, 2)):
        failures = runs = 0
        for down in itertools.combinations(range(n), f):
            plans = [(t, heard) for t in range(f + 1) for heard in itertools.product((False, True), repeat=n)]
            for plan in itertools.product([(f + 1, ())] + plans, repeat=f):
                when = dict(zip(down, plan))
                for inputs in itertools.product((False, True), repeat=n):
                    known = [{i} for i in range(n)]
                    for t in range(f + 1):
                        known = [set().union(known[i], *(known[j] for j in range(n) if j not in when or t < when[j][0]
                                                         or t == when[j][0] and when[j][1][i])) for i in range(n)]
                    honest = [i for i in range(n) if i not in down]
                    votes = [sum(1 if inputs[x] else -1 for x in known[i]) > 0 for i in honest]
                    start = {inputs[i] for i in honest}
                    require(len(set(votes)) == 1, "agreement needs no bound on n")
                    failures += len(start) == 1 and votes[0] not in start
                    runs += 1
        crash[f"{n}/{f}"] = [failures, runs]
        require((failures > 0) == (n <= 2 * f), "flooding works iff n > 2f")
        checks += runs
    return {"checks": checks, "phase_king_failures": broken, "flooding_failures": crash}


# ------------------------------------------------------------------ run
def digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def declared_tags(kind):
    """The fault tags of a kind, read from the Lean source in order."""
    source = (LEAN / "Checker.lean").read_text(encoding="utf-8")
    name = kind[0].upper() + kind[1:] + "Cert"
    body = source.split(f"namespace {name}\n")[1].split("structure Claim")[0].split("def faults")[1]
    return re.findall(r"\.([a-zA-Z]+)(?: \+\+)?\n", body)


def outputs():
    good, bad = genuine(), tampered(genuine())
    broken = malformed(good)
    names = [*good, *(b["name"] for b in bad), *(m["name"] for m in broken)]
    require(len(names) == len(set(names)), "names are unique")
    suite = {"genuine": [{"name": n, "certificate": c} for n, c in good.items()], "tampered": bad, "malformed": broken}
    files = {"certificates.json": json.dumps(suite, indent=1) + "\n"}
    for pillar, text in lean_suite(good, bad, broken).items():
        files[f"lean/MechanismConsensus/Suite/{pillar}.lean"] = text
    return good, bad, broken, files


SCANS = {"voting": scan_voting, "payments": scan_payments, "matching": scan_matching, "consensus": scan_consensus}


def run():
    for path in (CHECKER, Path(__file__)):
        tree = ast.parse(path.read_text(encoding="utf-8"))
        require(not any(isinstance(node, ast.Assert) for node in ast.walk(tree)), "no assert statement")
        used = {a.name.split(".")[0] for node in ast.walk(tree) if isinstance(node, ast.Import) for a in node.names}
        used |= {node.module.split(".")[0] for node in ast.walk(tree) if isinstance(node, ast.ImportFrom)}
        require(used <= sys.stdlib_module_names, "standard library only")
    good, bad, broken, files = outputs()
    pairs, alone = set(), set()
    for name, c in good.items():
        require(CK.verdict(json.dumps(c)) == ("accepted", []), f"{name} is accepted")
    for b in bad:
        got = CK.verdict(json.dumps(b["certificate"]))
        require(got == ("rejected", b["expected"]), f"{b['name']}: {got}")
        kind = b["certificate"]["kind"]
        pairs |= {(kind, t) for t in got[1]}
        alone |= {(kind, t) for t in got[1] if len(got[1]) == 1}
    for m in broken:
        got = CK.verdict(m["text"])
        require(got == ("refused", m["expected"]), f"{m['name']}: {got}")
    declared = {(k, t) for k in CK.KINDS for t in declared_tags(k)}
    require(pairs == declared, f"every fault of every kind occurs: {declared ^ pairs}")
    reasons = {m["expected"][0] for m in broken}
    require(reasons == set(re.findall(r'"(\w+)"', "".join(
        line for line in CHECKER.read_text(encoding="utf-8").splitlines() if "Refused(" in line))), "every reason occurs")
    scans = {name: scan() for name, scan in SCANS.items()}
    texts = mutants(MUTANTS, SEED)
    spread = {}
    for text in texts:
        result = CK.verdict(text)[0]
        spread[result] = spread.get(result, 0) + 1
    return {
        "genuine_accepted": len(good), "tampered_rejected": len(bad), "malformed_refused": len(broken),
        "malformed_in_lean": sum(m["expected"] != ["notJson"] for m in broken),
        "kinds": len(CK.KINDS), "fault_tags": len({t for _, t in pairs}), "kind_tag_pairs": len(pairs),
        "pairs_seen_alone": len(alone), "refusal_reasons": len(reasons),
        "random_changes": {"count": len(texts), **spread, "sha256": digest("\n".join(texts))},
        "scans": scans, "scan_checks": sum(s["checks"] for s in scans.values()),
        "files_sha256": {name: digest(text) for name, text in files.items()},
    }


def in_all_modes(*arguments):
    """Run a command in the three modes side by side and compare every byte."""
    started = [(mode, subprocess.Popen([sys.executable, *mode, *map(str, arguments)], stdout=subprocess.PIPE,
                                       stderr=subprocess.PIPE)) for mode in MODES]
    record, texts = {}, set()
    for mode, process in started:
        out, err = process.communicate()
        texts.add(out)
        record["python3 " + " ".join(mode)] = {"exit": process.returncode, "stderr_bytes": len(err),
                                               "stdout_sha256": hashlib.sha256(out).hexdigest()}
        if process.returncode or err:
            sys.stdout.write(err.decode("utf-8", "replace"))
    require(all(r["exit"] == 0 and r["stderr_bytes"] == 0 for r in record.values()), "a mode failed")
    require(len(texts) == 1, "the modes differ")
    return texts.pop().decode("utf-8"), record


def main(argv):
    if argv == ["--run"]:
        print(json.dumps(run(), indent=1, sort_keys=True))
        return 0
    if len(argv) == 2 and argv[0] == "--mutants" and argv[1] in ("1", "2", "3", "4"):
        sys.stdout.reconfigure(encoding="utf-8")
        sys.stdout.write(lean_mutants(int(argv[1])))
        return 0
    if argv not in ([], ["--write"]):
        print(__doc__)
        return 2
    files = outputs()[3]
    if argv:
        for name, text in files.items():
            (HERE / name).parent.mkdir(exist_ok=True)
            (HERE / name).write_text(text, encoding="utf-8")
    text, modes = in_all_modes(Path(__file__), "--run")
    listing, checker_modes = in_all_modes(CHECKER, HERE / "certificates.json")
    require(listing.endswith("\n0 unexpected verdicts\n"), "the checker disagrees with the stored suite")
    summary = json.loads(text)
    files["receipt.json"] = json.dumps({"summary": summary, "harness_modes": modes, "checker_modes": checker_modes,
                                        "modes_identical": True}, indent=1, sort_keys=True) + "\n"
    if argv:
        (HERE / "receipt.json").write_text(files["receipt.json"], encoding="utf-8")
    different = [n for n, t in files.items() if not (HERE / n).is_file() or (HERE / n).read_text(encoding="utf-8") != t]
    print(text, end="")
    print(f"stored files that differ: {', '.join(different) or 'none'}")
    return 1 if different else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
