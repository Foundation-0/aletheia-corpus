#!/usr/bin/env python3
"""Versioned evidence board with an atomic check-and-commit gate.

Python 3.9+, stdlib only, in memory, one process. A lock makes every public
operation indivisible within that process; nothing here covers crashes, disk
persistence or several hosts.

Rules
  * Every write or delete of a key takes the next revision of that key. The
    counter outlives deletion, so a recreated key never reuses a revision,
    even when its old value returns. A write of an unchanged value counts.
  * A claim declares the evidence keys it depends on. The declaration is
    compared with a dependency set obtained independently. If that set is
    missing or not covered, selective approval is refused and the claim
    is handled by full replay.
  * A commit needs approvals by two different judges of the exact
    (statement, witness, verifier) hashes, and unchanged revisions between
    each judge's read and the commit.
"""

import threading

# Policies
CACHED = "cached"          # trust recorded verdicts, never look at revisions
FULL = "full_replay"       # any board change since the read forces a recheck
SELECTIVE = "selective"    # only a change to a declared dependency does

# Commit outcomes
COMMITTED = "COMMITTED"
REFUTED = "REFUTED"                          # current evidence, negative verdict
STALE = "STALE"                              # evidence moved, recheck needed
MISSING_EVIDENCE = "MISSING_EVIDENCE"
NEED_TWO_JUDGES = "NEED_TWO_JUDGES"
HASH_MISMATCH = "HASH_MISMATCH"
INCOMPLETE_MANIFEST = "INCOMPLETE_MANIFEST"


class EvidenceBoard:
    def __init__(self):
        self._lock = threading.RLock()
        self._values = {}      # live keys only
        self._revisions = {}   # every key ever seen, survives deletion
        self._claims = {}      # id -> (hashes, declared, oracle)
        self._reads = {}       # (claim, judge) -> snapshot
        self._approvals = {}   # (claim, judge) -> (hashes, verdict, snapshot)
        self._commits = {}     # claim -> (outcome, revisions at commit)

    # --- evidence ---

    def _bump(self, key):
        self._revisions[key] = self._revisions.get(key, 0) + 1

    def write(self, key, value):
        if value is None:
            raise ValueError("use delete() to remove evidence")
        with self._lock:
            self._bump(key)
            self._values[key] = value
            return self._revisions[key]

    def delete(self, key):
        with self._lock:
            if key not in self._values:
                raise KeyError(key)
            self._bump(key)
            del self._values[key]
            return self._revisions[key]

    # --- claims ---

    def register(self, claim, hashes, declared, oracle):
        """hashes = (statement, witness, verifier). oracle=None means unknown."""
        if len(hashes) != 3 or not all(isinstance(h, str) and h for h in hashes):
            raise ValueError("need three non-empty hashes")
        with self._lock:
            self._claims[claim] = (tuple(hashes), frozenset(declared),
                                   None if oracle is None else frozenset(oracle))

    def hashes(self, claim):
        return self._claims[claim][0]

    def missing_dependencies(self, claim):
        """Undeclared keys, or None when no independent set is available."""
        _, declared, oracle = self._claims[claim]
        return None if oracle is None else oracle - declared

    # --- judges ---

    def read(self, claim, judge):
        """Atomic snapshot of the board; returns the values the judge sees."""
        with self._lock:
            if claim not in self._claims:
                raise KeyError(claim)
            self._reads[claim, judge] = dict(self._revisions)
            self._approvals.pop((claim, judge), None)
            return dict(self._values)

    def approve(self, claim, judge, hashes, verdict):
        """Record a verdict about the snapshot this judge read last."""
        if type(verdict) is not bool:
            raise ValueError("verdict must be a bool")
        with self._lock:
            snapshot = self._reads.pop((claim, judge))
            self._approvals[claim, judge] = (tuple(hashes), verdict, snapshot)

    # --- gate ---

    def _watched(self, claim, policy):
        """Keys whose revisions must be unchanged, or None if refused."""
        if policy == FULL:
            return set(self._revisions)
        if policy != SELECTIVE:
            raise ValueError("unknown policy")
        if self.missing_dependencies(claim) != frozenset():
            return None
        return self._claims[claim][1]

    def _evaluate(self, claim, policy):
        hashes, declared, _ = self._claims[claim]
        votes = [vote for (c, _), vote in self._approvals.items() if c == claim]
        if len(votes) < 2:
            return NEED_TWO_JUDGES
        if any(vote[0] != hashes for vote in votes):
            return HASH_MISMATCH
        if policy != CACHED:
            watched = self._watched(claim, policy)
            if watched is None:
                return INCOMPLETE_MANIFEST
            for _, _, snapshot in votes:
                if any(snapshot.get(k, 0) != self._revisions.get(k, 0) for k in watched):
                    return STALE
            if any(k not in self._values for k in declared):
                return MISSING_EVIDENCE
        return COMMITTED if all(vote[1] for vote in votes) else REFUTED

    def commit(self, claim, policy=SELECTIVE):
        """Compare revisions and record the outcome as one indivisible step."""
        with self._lock:
            outcome = self._evaluate(claim, policy)
            self._commits[claim] = (outcome, dict(self._revisions))
            return outcome

    def outcome(self, claim):
        return self._commits[claim][0]

    def needs_recheck(self, claim, policy):
        """Would this policy still stand behind the approvals right now?"""
        with self._lock:
            return self._evaluate(claim, policy) not in (COMMITTED, REFUTED)

    # --- support for the model checker ---

    def clone(self):
        other = type(self)()
        with self._lock:
            for name in ("_values", "_revisions", "_claims", "_reads", "_approvals", "_commits"):
                setattr(other, name, dict(getattr(self, name)))
        return other

    def fingerprint(self):
        def flat(d):
            return tuple(sorted(d.items()))
        with self._lock:
            return (flat(self._values), flat(self._revisions),
                    tuple(sorted((k, flat(v)) for k, v in self._reads.items())),
                    tuple(sorted((k, v[0], v[1], flat(v[2])) for k, v in self._approvals.items())),
                    tuple(sorted((k, v[0], flat(v[1])) for k, v in self._commits.items())))


def settle(board, claim, policy, judges, checker):
    """One quiescent retry. Returns (outcome, checker calls spent).

    INCOMPLETE_MANIFEST never commits selectively: the claim switches to FULL.
    """
    if policy == SELECTIVE and board.missing_dependencies(claim) != frozenset():
        policy = FULL
    if policy == CACHED or not board.needs_recheck(claim, policy):
        return board.commit(claim, policy), 0
    calls = 0
    for judge in judges:
        values = board.read(claim, judge)
        board.approve(claim, judge, board.hashes(claim), checker(claim, values))
        calls += 1
    return board.commit(claim, policy), calls
