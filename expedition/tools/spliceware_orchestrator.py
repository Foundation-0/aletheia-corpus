#!/usr/bin/env python3
"""Spliceware orchestrator (Plane A) for the Synbios x Spliceware x Aletheia hub.

Stdlib only. All scoring is exact rational arithmetic (fractions.Fraction);
no float is ever constructed. Fractions are serialized as "p/q" strings.

Provides:
  * fail-closed CLI policy guards (GROK_DISABLED, HARD_NO_CLAUDE_ON_ML_OR_INFERENCE,
    MONOCULTURE_REJECTED)
  * Triangular-Sum rank credit, composite reward, anti-monoculture prior update
  * deterministic lineage seed + K-distinct-family sampling
  * Honeybee waggle EV, STOP_SIGNAL validation, >=2-family quorum crystallization
  * Ant pheromone reinforcement, 7/8 evaporation, mirage quarantine
  * content-addressed, hash-chained SQLite store (synbios_hub.sqlite, WAL mode)
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sqlite3
import sys
import threading
import time
from fractions import Fraction
from pathlib import Path

SCHEMA_VERSION = "synbios.hub.v1"

# --------------------------------------------------------------------------- policy

CLI_PROFILES = {
    "muse": "muse",
    "vibe": "mistral",
    "vibe-glm": "glm",
    "qwen": "qwen",
    "opencode-ds": "deepseek",
    "opencode-kimi": "kimi",
    "commandcode": "cmdcode",
    "hermes": "hermes",
    "claude": "claude",
}
TASK_CLASSES = ("lean_algebra", "lean_tactic", "python_oracle", "r5_harden",
                "blinded_audit", "c11_rust")
ASSIGNMENT_KINDS = ("PI_NOTE", "NEON_INSIGHT_POD", "CLI_PEER", "MITOSIS_TOURNAMENT")
ML_KEYWORDS = ("siliquant", "silqing", "siligemma", "siliqwen", "holosphere",
               "silikernels", "silisense", "quant", "lora", "inference", "llm",
               "cuda", "rl", "weights", "training")
RESTRICTED_ORGS = ("moissanite-labs/", "siliconcordat/")
_ML_RE = re.compile(r"(?<![a-z0-9])(" + "|".join(ML_KEYWORDS) + r")(?![a-z0-9])")
# substring-style match for compound product names (silqing-2-1 etc.)
_ML_SUBSTR = tuple(k for k in ML_KEYWORDS if len(k) >= 5)


class PolicyError(Exception):
    """Fail-closed policy refusal. `code` is a stable machine string."""

    def __init__(self, code: str, detail: str = "") -> None:
        super().__init__(f"{code}: {detail}" if detail else code)
        self.code = code
        self.detail = detail


def _is_grok(name: str) -> bool:
    return "grok" in (name or "").lower()


def ml_sensitive(*texts: str) -> bool:
    """True if any text touches restricted orgs or ML/RL/inference keywords."""
    for t in texts:
        low = (t or "").lower()
        if any(org in low for org in RESTRICTED_ORGS):
            return True
        if _ML_RE.search(low):
            return True
        if any(k in low for k in _ML_SUBSTR):
            return True
    return False


def slice_policy_texts(slice_row: dict) -> list:
    return [str(slice_row.get(k) or "") for k in ("repo_scope", "tags", "title", "vector")]


def family_of(cli_profile: str, underlying_model: str = "") -> str:
    """Resolve a CLI profile to its model family, fail-closed."""
    if _is_grok(cli_profile) or _is_grok(underlying_model):
        raise PolicyError("GROK_DISABLED", "grok is permanently refused")
    if cli_profile not in CLI_PROFILES:
        raise PolicyError("UNKNOWN_CLI_PROFILE", str(cli_profile))
    fam = CLI_PROFILES[cli_profile]
    if cli_profile in ("commandcode", "hermes"):
        um = (underlying_model or "").lower()
        if "claude" in um:
            return "claude"
        return f"{fam}:{um}" if um else fam
    return fam


def check_cli_allowed(cli_profile: str, slice_row: dict, prompt: str = "",
                      underlying_model: str = "") -> str:
    """Return the family if allowed; raise PolicyError otherwise (fail closed)."""
    fam = family_of(cli_profile, underlying_model)
    if fam == "claude" and ml_sensitive(prompt, *slice_policy_texts(slice_row)):
        raise PolicyError("HARD_NO_CLAUDE_ON_ML_OR_INFERENCE",
                          "claude is restricted to pure math / formal verification")
    return fam


def eligible_profiles(slice_row: dict, prompt: str = "") -> dict:
    """Map profile -> family for every profile allowed on this slice."""
    out = {}
    for prof in CLI_PROFILES:
        try:
            out[prof] = check_cli_allowed(prof, slice_row, prompt)
        except PolicyError:
            continue
    return out


def eligible_families(slice_row: dict, prompt: str = "") -> list:
    return sorted(set(eligible_profiles(slice_row, prompt).values()))


# --------------------------------------------------------------------------- exact-Q

def q(x) -> Fraction:
    """Parse an exact rational. Floats are refused (fail closed)."""
    if isinstance(x, bool):
        raise TypeError("bool is not a rational")
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    if isinstance(x, str):
        s = x.strip()
        if not re.fullmatch(r"-?\d+(/\d+)?", s):
            raise ValueError(f"not an exact rational string: {x!r}")
        return Fraction(s)
    if isinstance(x, (list, tuple)) and len(x) == 2 and all(
            isinstance(v, int) and not isinstance(v, bool) for v in x):
        return Fraction(x[0], x[1])
    raise TypeError(f"refusing non-exact value of type {type(x).__name__}")


def qs(x: Fraction) -> str:
    x = Fraction(x)
    return f"{x.numerator}/{x.denominator}"


def triangular_credit(ranks: list) -> list:
    """Delta_i = (K+1-r_i)/T_K with tied ranks sharing their exact average rank.

    `ranks` are raw survival-depth ranks (1 = best); equal values are ties.
    """
    k = len(ranks)
    if k < 1:
        raise ValueError("empty tournament")
    t_k = Fraction(k * (k + 1), 2)
    order = sorted(range(k), key=lambda i: ranks[i])
    avg = [Fraction(0)] * k
    pos = 0
    while pos < k:
        end = pos
        while end + 1 < k and ranks[order[end + 1]] == ranks[order[pos]]:
            end += 1
        shared = Fraction((pos + 1) + (end + 1), 2)
        for j in range(pos, end + 1):
            avg[order[j]] = shared
        pos = end + 1
    return [(k + 1 - r) / t_k for r in avg]


def fuel_penalty(used_sec: int, cap_sec: int) -> Fraction:
    if cap_sec <= 0 or used_sec >= cap_sec:
        return Fraction(1)
    frac = Fraction(used_sec, cap_sec)
    if frac <= Fraction(1, 2):
        return Fraction(0)
    if frac <= Fraction(9, 10):
        return Fraction(1, 2)
    return Fraction(1)


def composite_reward(delta, killed: int, total: int, audit_clean: bool,
                     fuel_pen) -> Fraction:
    """R = 1/2 Delta + 1/4 k/max(1,m) + 1/4 A - 1/8 L."""
    return (Fraction(1, 2) * q(delta)
            + Fraction(1, 4) * Fraction(killed, max(1, total))
            + Fraction(1, 4) * (1 if audit_clean else 0)
            - Fraction(1, 8) * q(fuel_pen))


def uniform_priors(families: list) -> dict:
    fams = sorted(set(families))
    if not fams:
        raise PolicyError("NO_ELIGIBLE_FAMILY", "policy left zero families")
    return {f: Fraction(1, len(fams)) for f in fams}


def _project_clamped(w: dict, lo: Fraction, hi: Fraction) -> dict:
    """Exact water-filling projection: clamp to [lo,hi] and rescale free mass to sum 1."""
    fixed: dict = {}
    for _ in range(len(w) + 2):
        free = {f: v for f, v in w.items() if f not in fixed}
        mass = 1 - sum(fixed.values(), Fraction(0))
        tot = sum(free.values(), Fraction(0))
        if not free:
            break
        scaled = {f: (v * mass / tot if tot > 0 else mass / len(free)) for f, v in free.items()}
        changed = False
        for f, v in scaled.items():
            if v < lo:
                fixed[f] = lo
                changed = True
            elif v > hi:
                fixed[f] = hi
                changed = True
        if not changed:
            return {**fixed, **scaled}
    out = {f: fixed.get(f, Fraction(0)) for f in w}
    return out


def prior_bounds(m: int) -> tuple:
    if m < 1:
        raise ValueError("no families")
    lo = Fraction(1, 2 * m)
    hi = Fraction(1, 2) if m >= 3 else Fraction(1)
    return lo, hi


def update_priors(weights: dict, rewards: dict, max_den: int = 4096) -> dict:
    """Anti-monoculture multiplicative update (eta = 1/8), exact, sum == 1.

    weights: family -> Fraction over ALL eligible families (M = len(weights)).
    rewards: family -> Fraction for families that took part in the fork.
    """
    w = {f: q(v) for f, v in weights.items()}
    if not rewards:
        return dict(w)
    for f in rewards:
        if f not in w:
            raise PolicyError("FAMILY_NOT_ELIGIBLE", f)
    m = len(w)
    lo, hi = prior_bounds(m)
    r_bar = sum((q(v) for v in rewards.values()), Fraction(0)) / len(rewards)
    cand = dict(w)
    for f, r in rewards.items():
        cand[f] = w[f] * (1 + Fraction(1, 8) * (q(r) - r_bar))
    proj = _project_clamped(cand, lo, hi)
    quant = {f: min(hi, max(lo, v.limit_denominator(max_den))) for f, v in proj.items()}
    residual = 1 - sum(quant.values(), Fraction(0))
    if residual != 0:
        # absorb exact residual on the highest weight that has slack in that direction
        order = sorted(quant, key=lambda f: (quant[f], f), reverse=True)
        for f in order:
            nv = quant[f] + residual
            if lo <= nv <= hi:
                quant[f] = nv
                residual = Fraction(0)
                break
        if residual != 0:
            # spread across families respecting bounds
            for f in order:
                room = (hi - quant[f]) if residual > 0 else (lo - quant[f])
                take = min(residual, room) if residual > 0 else max(residual, room)
                quant[f] += take
                residual -= take
                if residual == 0:
                    break
    if sum(quant.values(), Fraction(0)) != 1:
        raise ArithmeticError("prior normalization failed")
    return quant


def check_prior_invariants(w: dict) -> None:
    lo, hi = prior_bounds(len(w))
    if sum(w.values(), Fraction(0)) != 1:
        raise ArithmeticError("priors do not sum to 1")
    for f, v in w.items():
        if not isinstance(v, Fraction):
            raise TypeError(f"non-Fraction prior for {f}")
        if v < lo or v > hi:
            raise ArithmeticError(f"prior out of bounds for {f}: {v}")


def lineage_seed(parent_a: str, parent_b: str, ring0: str, t: int) -> bytes:
    h = hashlib.sha256()
    for part in (parent_a, parent_b, ring0):
        h.update(part.encode())
    h.update(int(t).to_bytes(8, "big"))
    return h.digest()


def sample_k_distinct(weights: dict, k: int, seed: bytes) -> list:
    """Sample k distinct families without replacement via exact integer CDF."""
    if k < 2:
        raise PolicyError("MONOCULTURE_REJECTED", "mitosis requires K >= 2 families")
    pool = {f: q(v) for f, v in weights.items() if q(v) > 0}
    if len(pool) < k:
        raise PolicyError("MONOCULTURE_REJECTED",
                          f"only {len(pool)} eligible families for K={k}")
    picked = []
    step = 0
    while len(picked) < k:
        fams = sorted(pool)
        den = 1
        for f in fams:
            den = den * pool[f].denominator // _gcd(den, pool[f].denominator)
        ints = [pool[f].numerator * (den // pool[f].denominator) for f in fams]
        total = sum(ints)
        r = int.from_bytes(hashlib.sha256(seed + step.to_bytes(8, "big")).digest(), "big") % total
        acc = 0
        for f, wi in zip(fams, ints):
            acc += wi
            if r < acc:
                picked.append(f)
                del pool[f]
                break
        step += 1
    return picked


def _gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a


# --------------------------------------------------------------------------- honeybee

def waggle_ev(novelty: int, p_done: int, p_tot: int, c_rem: int,
              open_stops: int, hard_kill: bool) -> Fraction:
    if hard_kill:
        return Fraction(0)
    if novelty not in (0, 1, 2, 3):
        raise ValueError("novelty must be in {0,1,2,3}")
    if c_rem < 1 or p_done < 0 or p_tot < 0 or open_stops < 0:
        raise ValueError("invalid EV inputs")
    return (Fraction(1, 2) ** open_stops) * Fraction((novelty + 1) * (p_done + 1),
                                                    (p_tot + 1) * c_rem)


STOP_SEVERITIES = ("HARD_KILL", "REPAIRABLE_DEFECT")
STOP_CODES = ("COUNTEREXAMPLE_FOUND", "MIRAGE_PRIOR_ART", "R5_SURVIVOR", "AXIOM_LEAK",
              "AUDIT_CHM", "NO_EXACT_BRIDGE", "LICENSE_WALL")
_SHA_RE = re.compile(r"sha256:[0-9a-f]{64}")


def validate_stop_signal(pkt: dict) -> dict:
    """A STOP_SIGNAL must bind a reproducible witness hash. Returns normalized packet."""
    if not isinstance(pkt, dict):
        raise PolicyError("STOP_SIGNAL_INVALID", "not an object")
    sev = pkt.get("severity")
    code = pkt.get("defect_code")
    wit = str(pkt.get("witness_sha256") or "")
    if sev not in STOP_SEVERITIES:
        raise PolicyError("STOP_SIGNAL_INVALID", "severity")
    if code not in STOP_CODES:
        raise PolicyError("STOP_SIGNAL_INVALID", "defect_code")
    if not _SHA_RE.fullmatch(wit):
        raise PolicyError("STOP_SIGNAL_NO_WITNESS", "witness_sha256 must be sha256:<64 hex>")
    if not str(pkt.get("repro_cmd") or "").strip():
        raise PolicyError("STOP_SIGNAL_NO_WITNESS", "repro_cmd required")
    fam = str(pkt.get("emitter_family") or "")
    if _is_grok(fam):
        raise PolicyError("GROK_DISABLED", "grok cannot emit signals")
    return {
        "schema": "spliceware.stop_signal.v1",
        "target_slice_id": str(pkt.get("target_slice_id") or ""),
        "emitter_family": fam,
        "severity": sev,
        "defect_code": code,
        "witness_sha256": wit,
        "repro_cmd": str(pkt["repro_cmd"]),
        "cross_inhibit_factor": [0, 1] if sev == "HARD_KILL" else [1, 2],
    }


def check_quorum_crystallize(h_flags: dict, author_family: str, reviews: list,
                             open_stops: int) -> dict:
    """Crystallized iff H1..H5 all pass, >=2 distinct non-author families passed
    a blinded review, and zero open STOP_SIGNALs."""
    h_ok = all(bool(h_flags.get(f"H{i}")) for i in range(1, 6))
    fams = sorted({r["family"] for r in reviews
                   if r.get("blinded") and r.get("passed")
                   and r.get("family") and r["family"] != author_family
                   and not _is_grok(r["family"])})
    ok = h_ok and len(fams) >= 2 and open_stops == 0
    reason = "CRYSTALLIZED" if ok else (
        "H1_H5_INCOMPLETE" if not h_ok else
        "OPEN_STOP_SIGNAL" if open_stops else "QUORUM_NOT_MET")
    return {"crystallized": ok, "reason": reason, "quorum_families": fams,
            "quorum": f"{min(len(fams), 2)}/2"}


# --------------------------------------------------------------------------- ants

TAU_MIN = Fraction(1, 64)
EVAPORATION = Fraction(7, 8)


def evaporate(tau: Fraction, quarantined: bool = False) -> Fraction:
    tau = q(tau)
    if quarantined or tau == 0:
        return Fraction(0)
    return max(TAU_MIN, EVAPORATION * tau)


def reinforce(tau: Fraction, rank, k: int) -> Fraction:
    return q(tau) + (k + 1 - q(rank)) / Fraction(k * (k + 1), 2)


def quarantine(tau: Fraction, severity: str) -> Fraction:
    if severity == "HARD_KILL":
        return Fraction(0)
    if severity == "REPAIRABLE_DEFECT":
        return Fraction(1, 4) * q(tau)
    raise PolicyError("STOP_SIGNAL_INVALID", "severity")


# --------------------------------------------------------------------------- store

def default_db_path() -> Path:
    env = os.environ.get("SYNBIOS_HUB_DB")
    if env:
        return Path(env)
    return Path(os.path.expanduser("~")) / ".cache" / "synbios-hub" / "synbios_hub.sqlite"


def canon(obj) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


PENDING_STATES = ("READY_FOR_MITOSIS", "TIER2_SPLICE_DONOR", "READY_FOR_BLINDED_AUDIT",
                  "REPAIR_QUEUE")
EXPLORING_STATES = ("RING0_PINNED", "MIRAGE_CLEARED")
ALL_STATES = EXPLORING_STATES + PENDING_STATES + ("QUORUM_CRYSTALLIZED", "KILLED")

DDL = """
CREATE TABLE IF NOT EXISTS meta (k TEXT PRIMARY KEY, v TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS events (
  seq INTEGER PRIMARY KEY AUTOINCREMENT, ts INTEGER NOT NULL, kind TEXT NOT NULL,
  slice_id TEXT, body TEXT NOT NULL, prev_hash TEXT NOT NULL, hash TEXT NOT NULL UNIQUE);
CREATE TABLE IF NOT EXISTS blobs (sha256 TEXT PRIMARY KEY, kind TEXT NOT NULL, body TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS slices (
  slice_id TEXT PRIMARY KEY, title TEXT NOT NULL, vector TEXT NOT NULL, state TEXT NOT NULL,
  axiom_tier TEXT NOT NULL DEFAULT 'Tier-0', novelty INTEGER NOT NULL DEFAULT 1,
  p_done INTEGER NOT NULL DEFAULT 0, p_tot INTEGER NOT NULL DEFAULT 0,
  c_rem INTEGER NOT NULL DEFAULT 10, h_flags TEXT NOT NULL DEFAULT '{}',
  r5_killed INTEGER NOT NULL DEFAULT 0, r5_total INTEGER NOT NULL DEFAULT 0,
  oracle_3x_i INTEGER NOT NULL DEFAULT 0, author_family TEXT NOT NULL DEFAULT '',
  repo_scope TEXT NOT NULL DEFAULT '', tags TEXT NOT NULL DEFAULT '',
  takeaway TEXT NOT NULL DEFAULT '', evidence TEXT NOT NULL DEFAULT '',
  cell_sha256 TEXT NOT NULL DEFAULT '', updated_seq INTEGER NOT NULL DEFAULT 0);
CREATE TABLE IF NOT EXISTS reviews (
  id INTEGER PRIMARY KEY AUTOINCREMENT, slice_id TEXT NOT NULL, family TEXT NOT NULL,
  blinded INTEGER NOT NULL, passed INTEGER NOT NULL, verdict TEXT NOT NULL, source TEXT NOT NULL,
  UNIQUE(slice_id, family, source));
CREATE TABLE IF NOT EXISTS stop_signals (
  sha256 TEXT PRIMARY KEY, slice_id TEXT NOT NULL, severity TEXT NOT NULL,
  defect_code TEXT NOT NULL, body TEXT NOT NULL, open INTEGER NOT NULL DEFAULT 1);
CREATE TABLE IF NOT EXISTS assignments (
  id INTEGER PRIMARY KEY AUTOINCREMENT, slice_id TEXT NOT NULL, kind TEXT NOT NULL,
  body TEXT NOT NULL, blob_sha256 TEXT NOT NULL, seq INTEGER NOT NULL);
CREATE TABLE IF NOT EXISTS priors (
  task_class TEXT NOT NULL, family TEXT NOT NULL, weight TEXT NOT NULL,
  PRIMARY KEY(task_class, family));
CREATE TABLE IF NOT EXISTS pheromones (
  edge TEXT PRIMARY KEY, tau TEXT NOT NULL);
"""

SLICE_FIELDS = ("title", "vector", "state", "axiom_tier", "novelty", "p_done", "p_tot",
                "c_rem", "h_flags", "r5_killed", "r5_total", "oracle_3x_i", "author_family",
                "repo_scope", "tags", "takeaway", "evidence")


SLICE_DEFAULTS = {"state": "RING0_PINNED", "axiom_tier": "Tier-0", "novelty": 1, "p_done": 0,
                  "p_tot": 0, "c_rem": 10, "h_flags": "{}", "r5_killed": 0, "r5_total": 0,
                  "oracle_3x_i": 0, "author_family": "", "repo_scope": "", "tags": "",
                  "takeaway": "", "evidence": ""}


class Store:
    """Content-addressed, hash-chained Synbios hub store (WAL SQLite)."""

    def __init__(self, path) -> None:
        self.path = Path(path)
        self.path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
        self._lock = threading.RLock()
        self.conn = sqlite3.connect(str(self.path), check_same_thread=False,
                                    isolation_level=None, timeout=10)
        self.conn.row_factory = sqlite3.Row
        self.conn.execute("PRAGMA journal_mode=WAL")
        self.conn.execute("PRAGMA synchronous=NORMAL")
        self.conn.execute("PRAGMA foreign_keys=ON")
        self.conn.executescript(DDL)
        self.conn.execute("INSERT OR IGNORE INTO meta VALUES ('schema', ?)", (SCHEMA_VERSION,))

    def close(self) -> None:
        with self._lock:
            self.conn.close()

    # -- low level
    def _tx(self):
        return _Tx(self)

    def _append_event(self, kind: str, slice_id, body: dict) -> int:
        row = self.conn.execute("SELECT hash FROM events ORDER BY seq DESC LIMIT 1").fetchone()
        prev = row["hash"] if row else "0" * 64
        ts = int(time.time())
        h = sha256_hex(prev.encode() + canon({"kind": kind, "slice_id": slice_id,
                                               "body": body, "ts": ts}))
        cur = self.conn.execute(
            "INSERT INTO events(ts,kind,slice_id,body,prev_hash,hash) VALUES (?,?,?,?,?,?)",
            (ts, kind, slice_id, canon(body).decode(), prev, h))
        return int(cur.lastrowid)

    def put_blob(self, kind: str, body: dict) -> str:
        data = canon(body)
        digest = sha256_hex(data)
        self.conn.execute("INSERT OR IGNORE INTO blobs VALUES (?,?,?)",
                          (digest, kind, data.decode()))
        return digest

    def verify_chain(self) -> bool:
        prev = "0" * 64
        for r in self.conn.execute("SELECT * FROM events ORDER BY seq"):
            body = json.loads(r["body"])
            h = sha256_hex(prev.encode() + canon({"kind": r["kind"], "slice_id": r["slice_id"],
                                                   "body": body, "ts": r["ts"]}))
            if r["prev_hash"] != prev or r["hash"] != h:
                return False
            prev = h
        return True

    def last_seq(self) -> int:
        row = self.conn.execute("SELECT MAX(seq) AS s FROM events").fetchone()
        return int(row["s"] or 0)

    # -- slices
    def upsert_slice(self, slice_id: str, **fields) -> dict:
        bad = set(fields) - set(SLICE_FIELDS)
        if bad:
            raise ValueError(f"unknown slice fields: {sorted(bad)}")
        if "state" in fields and fields["state"] not in ALL_STATES:
            raise ValueError(f"unknown state {fields['state']}")
        if isinstance(fields.get("h_flags"), dict):
            fields["h_flags"] = canon(fields["h_flags"]).decode()
        with self._tx():
            cur = self.conn.execute("SELECT * FROM slices WHERE slice_id=?", (slice_id,)).fetchone()
            data = dict(cur) if cur else {"slice_id": slice_id, "title": slice_id,
                                          "vector": "unassigned", **SLICE_DEFAULTS}
            data.update(fields)
            data.pop("cell_sha256", None)
            data.pop("updated_seq", None)
            cell = sha256_hex(canon({k: data.get(k) for k in ("slice_id",) + SLICE_FIELDS}))
            seq = self._append_event("slice.upsert", slice_id, {"cell_sha256": cell, **fields})
            data["cell_sha256"] = cell
            data["updated_seq"] = seq
            cols = list(data)
            self.conn.execute(
                f"INSERT OR REPLACE INTO slices({','.join(cols)}) VALUES ({','.join('?' * len(cols))})",
                [data[c] for c in cols])
        return self.get_slice(slice_id)

    def get_slice(self, slice_id: str):
        r = self.conn.execute("SELECT * FROM slices WHERE slice_id=?", (slice_id,)).fetchone()
        return dict(r) if r else None

    def list_slices(self) -> list:
        return [dict(r) for r in self.conn.execute("SELECT * FROM slices ORDER BY slice_id")]

    # -- reviews / stops
    def add_review(self, slice_id, family, blinded, passed, verdict, source) -> None:
        if _is_grok(family):
            raise PolicyError("GROK_DISABLED", "grok reviews refused")
        with self._tx():
            self.conn.execute(
                "INSERT OR REPLACE INTO reviews(slice_id,family,blinded,passed,verdict,source) "
                "VALUES (?,?,?,?,?,?)",
                (slice_id, family, int(bool(blinded)), int(bool(passed)), verdict, source))
            self._append_event("review.add", slice_id, {"family": family, "passed": bool(passed),
                                                         "blinded": bool(blinded), "verdict": verdict})

    def reviews(self, slice_id) -> list:
        return [{"family": r["family"], "blinded": bool(r["blinded"]), "passed": bool(r["passed"]),
                 "verdict": r["verdict"], "source": r["source"]}
                for r in self.conn.execute("SELECT * FROM reviews WHERE slice_id=? ORDER BY id",
                                           (slice_id,))]

    def add_stop_signal(self, pkt: dict) -> str:
        norm = validate_stop_signal(pkt)
        if not self.get_slice(norm["target_slice_id"]):
            raise PolicyError("UNKNOWN_SLICE", norm["target_slice_id"])
        with self._tx():
            digest = sha256_hex(canon(norm))
            if self.conn.execute("SELECT 1 FROM stop_signals WHERE sha256=?", (digest,)).fetchone():
                return digest  # idempotent: content-addressed, already recorded
            self.put_blob("stop_signal", norm)
            self.conn.execute("INSERT OR IGNORE INTO stop_signals VALUES (?,?,?,?,?,1)",
                              (digest, norm["target_slice_id"], norm["severity"],
                               norm["defect_code"], canon(norm).decode()))
            self._append_event("stop_signal", norm["target_slice_id"], {"sha256": digest, **norm})
            edge = f"slice:{norm['target_slice_id']}"
            self._set_tau(edge, quarantine(self.get_tau(edge), norm["severity"]))
        return digest

    def resolve_stop(self, digest: str) -> None:
        with self._tx():
            row = self.conn.execute("SELECT slice_id FROM stop_signals WHERE sha256=?",
                                    (digest,)).fetchone()
            if not row:
                raise PolicyError("UNKNOWN_STOP_SIGNAL", digest)
            self.conn.execute("UPDATE stop_signals SET open=0 WHERE sha256=?", (digest,))
            self._append_event("stop_resolved", row["slice_id"], {"sha256": digest})

    def stops(self, slice_id, open_only=True) -> list:
        sql = "SELECT * FROM stop_signals WHERE slice_id=?" + (" AND open=1" if open_only else "")
        return [json.loads(r["body"]) | {"sha256": r["sha256"], "open": bool(r["open"])}
                for r in self.conn.execute(sql, (slice_id,))]

    # -- pheromones
    def get_tau(self, edge: str) -> Fraction:
        r = self.conn.execute("SELECT tau FROM pheromones WHERE edge=?", (edge,)).fetchone()
        return q(r["tau"]) if r else Fraction(1)

    def _set_tau(self, edge: str, tau: Fraction) -> None:
        self.conn.execute("INSERT OR REPLACE INTO pheromones VALUES (?,?)", (edge, qs(tau)))

    def tick_evaporation(self) -> int:
        with self._tx():
            rows = list(self.conn.execute("SELECT edge, tau FROM pheromones"))
            for r in rows:
                self._set_tau(r["edge"], evaporate(q(r["tau"])))
            self._append_event("pheromone.tick", None, {"edges": len(rows)})
        return len(rows)

    # -- priors
    def get_priors(self, task_class: str, families: list) -> dict:
        if task_class not in TASK_CLASSES:
            raise PolicyError("UNKNOWN_TASK_CLASS", task_class)
        fams = sorted(set(families))
        stored = {r["family"]: q(r["weight"]) for r in self.conn.execute(
            "SELECT family, weight FROM priors WHERE task_class=?", (task_class,))}
        if not fams:
            raise PolicyError("NO_ELIGIBLE_FAMILY", "policy left zero families")
        if stored and set(fams) <= set(stored):
            sub = {f: stored[f] for f in fams}
            tot = sum(sub.values(), Fraction(0))
            lo, hi = prior_bounds(len(fams))
            proj = _project_clamped({f: v / tot for f, v in sub.items()}, lo, hi)
            return proj
        return uniform_priors(fams)

    def record_tournament(self, task_class: str, results: list) -> dict:
        """results: [{family, rank, killed, total, audit_clean, used_sec, cap_sec}]"""
        fams = [r["family"] for r in results]
        if len(set(fams)) != len(fams) or len(fams) < 2:
            raise PolicyError("MONOCULTURE_REJECTED", "tournament needs >=2 distinct families")
        all_fams = sorted(set(CLI_PROFILES.values()) | set(fams))
        weights = self.get_priors(task_class, all_fams)
        deltas = triangular_credit([r["rank"] for r in results])
        rewards = {}
        for r, d in zip(results, deltas):
            rewards[r["family"]] = composite_reward(
                d, r["killed"], r["total"], r["audit_clean"],
                fuel_penalty(r["used_sec"], r["cap_sec"]))
        new = update_priors(weights, rewards)
        check_prior_invariants(new)
        with self._tx():
            for f, v in new.items():
                self.conn.execute("INSERT OR REPLACE INTO priors VALUES (?,?,?)",
                                  (task_class, f, qs(v)))
            k = len(results)
            for r in results:
                edge = f"cli:{r['family']}:{task_class}"
                self._set_tau(edge, reinforce(self.get_tau(edge), r["rank"], k))
            self._append_event("priors.update", None, {
                "task_class": task_class,
                "rewards": {f: qs(v) for f, v in rewards.items()},
                "weights": {f: qs(v) for f, v in new.items()}})
        return new

    # -- assignments
    def assign(self, req: dict) -> dict:
        """Validate and persist a slice assignment. Fail-closed on any policy issue."""
        if not isinstance(req, dict):
            raise PolicyError("BAD_REQUEST", "body must be an object")
        sid = str(req.get("slice_id") or "")
        sl = self.get_slice(sid)
        if not sl:
            raise PolicyError("UNKNOWN_SLICE", sid)
        kind = req.get("assignment_kind")
        if kind not in ASSIGNMENT_KINDS:
            raise PolicyError("BAD_ASSIGNMENT_KIND", str(kind))
        target = req.get("target") or {}
        if not isinstance(target, dict):
            raise PolicyError("BAD_REQUEST", "target must be an object")
        # scan every string for grok, fail closed
        for v in list(target.values()) + [req.get("task_class")]:
            if isinstance(v, str) and _is_grok(v):
                raise PolicyError("GROK_DISABLED", "grok is permanently refused")
        task_class = req.get("task_class") or "lean_algebra"
        if task_class not in TASK_CLASSES:
            raise PolicyError("UNKNOWN_TASK_CLASS", str(task_class))
        fuel = req.get("fuel_cap") or {}
        max_turns = fuel.get("max_turns", 20)
        max_wall = fuel.get("max_wall_sec", 480)
        for v in (max_turns, max_wall):
            if not isinstance(v, int) or isinstance(v, bool) or not 1 <= v <= 100000:
                raise PolicyError("BAD_FUEL_CAP", "fuel caps must be positive ints")
        note = str(target.get("pi_note_markdown") or "")
        record = {"slice_id": sid, "assignment_kind": kind, "task_class": task_class,
                  "fuel_cap": {"max_turns": max_turns, "max_wall_sec": max_wall},
                  "slice_cell_sha256": sl["cell_sha256"]}
        if kind == "PI_NOTE":
            if not note.strip():
                raise PolicyError("EMPTY_PI_NOTE", "pi_note_markdown required")
            if len(note) > 20000:
                raise PolicyError("BAD_REQUEST", "note too long")
            record["pi_note_markdown"] = note
        elif kind == "NEON_INSIGHT_POD":
            record["pod"] = "neon"
            if note:
                record["pi_note_markdown"] = note
        elif kind == "CLI_PEER":
            prof = str(target.get("cli_profile") or "")
            fam = check_cli_allowed(prof, sl, note, str(target.get("underlying_model") or ""))
            record.update({"cli_profile": prof, "family": fam})
        else:
            k = target.get("mitosis_k", 2)
            if not isinstance(k, int) or isinstance(k, bool):
                raise PolicyError("MONOCULTURE_REJECTED", "mitosis_k must be an int")
            fams = eligible_families(sl, note)
            weights = self.get_priors(task_class, fams)
            seq = self.last_seq() + 1
            seed = lineage_seed(sl["cell_sha256"], sl["cell_sha256"], sl["cell_sha256"], seq)
            picked = sample_k_distinct(weights, k, seed)
            record.update({"mitosis_k": k, "families": picked, "lineage_seed": seed.hex(),
                           "use_triangular_priors": bool(target.get("use_triangular_priors", True)),
                           "priors": {f: qs(v) for f, v in weights.items()}})
        with self._tx():
            digest = self.put_blob(kind.lower(), record)
            seq = self._append_event("slice.assign", sid, {"blob_sha256": digest, **record})
            self.conn.execute("INSERT INTO assignments(slice_id,kind,body,blob_sha256,seq) "
                              "VALUES (?,?,?,?,?)", (sid, kind, canon(record).decode(), digest, seq))
        return {"ok": True, "blob_sha256": digest, "seq": seq, **record}

    def assignments(self, slice_id) -> list:
        return [json.loads(r["body"]) | {"blob_sha256": r["blob_sha256"], "seq": r["seq"]}
                for r in self.conn.execute(
                    "SELECT * FROM assignments WHERE slice_id=? ORDER BY id", (slice_id,))]

    # -- derived views
    def slice_view(self, sl: dict) -> dict:
        h = json.loads(sl["h_flags"] or "{}")
        stops = self.stops(sl["slice_id"])
        hard = [s for s in stops if s["severity"] == "HARD_KILL"]
        reviews = self.reviews(sl["slice_id"])
        quorum = check_quorum_crystallize(h, sl["author_family"], reviews, len(stops))
        if hard or sl["state"] == "KILLED":
            lane = "KILLED"
        elif quorum["crystallized"]:
            lane = "PROVEN"
        elif sl["state"] in PENDING_STATES or sl["state"] == "QUORUM_CRYSTALLIZED":
            lane = "PENDING"  # self-claimed crystallization without quorum is demoted
        else:
            lane = "EXPLORING"
        ev = waggle_ev(sl["novelty"], sl["p_done"], sl["p_tot"], sl["c_rem"], len(stops),
                       bool(hard) or sl["state"] == "KILLED")
        all_stops = self.stops(sl["slice_id"], open_only=False)
        return {
            **{k: sl[k] for k in sl if k != "h_flags"},
            "h_flags": h, "lane": lane, "waggle_ev": qs(ev),
            "r5_kill": qs(Fraction(sl["r5_killed"], max(1, sl["r5_total"]))),
            "r5_pct": (100 * sl["r5_killed"]) // max(1, sl["r5_total"]),
            "quorum": quorum, "reviews": reviews, "open_stops": len(stops),
            "stop_signals": all_stops, "assignments": self.assignments(sl["slice_id"])[-5:],
            "tau": qs(Fraction(0)) if lane == "KILLED" else qs(self.get_tau(f"slice:{sl['slice_id']}")),
        }

    def recent_events(self, limit=30) -> list:
        return [{"seq": r["seq"], "ts": r["ts"], "kind": r["kind"], "slice_id": r["slice_id"],
                 "hash": r["hash"][:12]}
                for r in self.conn.execute("SELECT * FROM events ORDER BY seq DESC LIMIT ?",
                                           (limit,))]


class _Tx:
    def __init__(self, store: Store) -> None:
        self.s = store
        self.outer = False

    def __enter__(self):
        self.s._lock.acquire()
        if not self.s.conn.in_transaction:
            self.s.conn.execute("BEGIN IMMEDIATE")
            self.outer = True
        return self

    def __exit__(self, et, ev, tb):
        try:
            if self.outer:
                self.s.conn.execute("ROLLBACK" if et else "COMMIT")
        finally:
            self.s._lock.release()
        return False


# --------------------------------------------------------------------------- CLI

def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--db", default=None, help="hub SQLite path (default: $SYNBIOS_HUB_DB or ~/.cache/synbios-hub)")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("status")
    sub.add_parser("verify-chain")
    sub.add_parser("tick")
    pc = sub.add_parser("policy-check")
    pc.add_argument("cli_profile")
    pc.add_argument("--repo", default="")
    pc.add_argument("--prompt", default="")
    a = ap.parse_args(argv)
    if a.cmd == "policy-check":
        try:
            fam = check_cli_allowed(a.cli_profile, {"repo_scope": a.repo}, a.prompt)
        except PolicyError as e:
            print(json.dumps({"allowed": False, "code": e.code}))
            return 3
        print(json.dumps({"allowed": True, "family": fam}))
        return 0
    st = Store(a.db or default_db_path())
    try:
        if a.cmd == "status":
            views = [st.slice_view(s) for s in st.list_slices()]
            print(json.dumps({"slices": len(views), "last_seq": st.last_seq(),
                              "lanes": {ln: sum(1 for v in views if v["lane"] == ln)
                                        for ln in ("EXPLORING", "PENDING", "PROVEN", "KILLED")}},
                             indent=2))
        elif a.cmd == "verify-chain":
            ok = st.verify_chain()
            print("CHAIN_OK" if ok else "CHAIN_BROKEN")
            return 0 if ok else 2
        elif a.cmd == "tick":
            print(json.dumps({"evaporated_edges": st.tick_evaporation()}))
    finally:
        st.close()
    return 0


if __name__ == "__main__":
    sys.exit(main())
