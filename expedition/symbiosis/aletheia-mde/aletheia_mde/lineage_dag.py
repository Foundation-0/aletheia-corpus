"""
Plane 1 Causal Audit Lineage DAG (`aletheia-mde` + `mep/revisions.py` + `synmerit/koinos/0.1`).

Enforces mechanically (zero bare asserts, fail-closed):
  1. Every audit/repair transition is an immutable content-addressed `zone-canon-v0` record.
  2. Independent Tomography (`author != verifier`, adapted from `synmerit/koinos/0.1` §2 & Law 3).
  3. Permanent Miss Logging (Gate 8): `FALSIFIED` and `PARTIAL/FRAGILE` records remain immutable
     ancestors; recovery requires an explicit `STEELMAN_REPAIR` child citing exact `parent_ids`,
     followed by a fresh independent `VERIFIED` re-audit.
  4. Honest Novelty Bar (Gate 9): `VERIFIED` with `N2` or `N1/N2` requires `prior_art_checked=True`,
     non-empty `prior_art_refs`, and `r4_parity=True`.
  5. Hard Veto #2 / Visible Disagreement (`mep/revisions` + `synmerit` + `abios` P3-P5):
     concurrent conflicting verdicts on the same `target_sha256` enter `CONTESTED` state rather
     than silently overwriting via last-write-wins, and require explicit human/steward adjudication
     citing ALL current competing head IDs!
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import hmac
import re
from typing import Any, Mapping, Sequence

from .zone_canon import ZoneCanonError, encode_zone_canon_bytes

LINEAGE_SCHEMA = "aletheia-lineage-record/v0.1"
VALID_KINDS = ("PROPOSAL", "AUDIT_VERDICT", "STEELMAN_REPAIR", "DISPUTE", "ADJUDICATION")
VALID_VERDICTS = ("VERIFIED", "PARTIAL/FRAGILE", "FALSIFIED", "NOT_SHOWN", "EXPOSED")
VALID_NOVELTIES = ("N0", "N1", "N2", "N0/N1", "N1/N2")
VALID_ORACLE_TOKENS = frozenset({"exact", "sampled", "anchor"})

_SHA256_RE = re.compile(r"\Asha256:[0-9a-f]{64}\Z", re.ASCII)
_ID_RE = re.compile(r"\A[A-Za-z0-9][A-Za-z0-9_.:/-]{0,63}\Z", re.ASCII)


class LineageError(ValueError):
    """Fail-closed Plane 1 lineage violation."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


def _req(cond: bool, code: str, msg: str) -> None:
    if not cond:
        raise LineageError(code, msg)


def compute_record_id(body: Mapping[str, Any]) -> str:
    """Content-addressed `sha256:<hex>` record ID via strict float-free `zone-canon-v0`."""
    clean = {k: v for k, v in body.items() if k != "record_id"}
    try:
        raw = encode_zone_canon_bytes(clean)
    except ZoneCanonError as exc:
        raise LineageError("CANON_ENCODE_FAILED", str(exc)) from exc
    return "sha256:" + hashlib.sha256(raw).hexdigest()


def _check_oracle_class(oc: Any) -> None:
    _req(isinstance(oc, str) and bool(oc.strip()), "INVALID_ORACLE_CLASS", "oracle_class must be non-empty str")
    parts = [p.strip() for p in oc.split("+")]
    _req(bool(parts) and all(p in VALID_ORACLE_TOKENS for p in parts), "INVALID_ORACLE_CLASS", f"invalid oracle_class {oc!r}")


@dataclass(frozen=True)
class LineageState:
    manifest_id: str
    record_count: int
    heads: tuple[str, ...]
    contested_targets: dict[str, tuple[str, ...]]
    verified_audits: tuple[str, ...]
    falsified_audits_preserved: tuple[str, ...]
    dispute_count: int


class Plane1LineageDAG:
    """Append-only Plane 1 causal DAG verifying every Aletheia transition."""

    def __init__(self, manifest_id: str) -> None:
        _req(
            isinstance(manifest_id, str) and _SHA256_RE.match(manifest_id) is not None,
            "INVALID_MANIFEST_ID",
            f"manifest_id must match sha256:<64-hex>, got {manifest_id!r}",
        )
        self.manifest_id = manifest_id
        self._records: list[dict[str, Any]] = []
        self._by_id: dict[str, dict[str, Any]] = {}
        self._superseded: set[str] = set()
        self._audit_ids_seen: set[str] = set()

    @property
    def records(self) -> tuple[dict[str, Any], ...]:
        return tuple(self._records)

    def _validate_and_index(self, rec: Mapping[str, Any]) -> dict[str, Any]:
        _req(isinstance(rec, Mapping), "INVALID_RECORD", "record must be a mapping")
        _req(rec.get("schema") == LINEAGE_SCHEMA, "INVALID_SCHEMA", f"expected {LINEAGE_SCHEMA}")
        _req(
            isinstance(rec.get("manifest_id"), str) and hmac.compare_digest(rec["manifest_id"], self.manifest_id),
            "MANIFEST_PIN_MISMATCH",
            "record manifest_id does not match DAG pinned zone-canon-v0 manifest_id",
        )

        seq = rec.get("seq")
        _req(type(seq) is int and seq == len(self._records), "INVALID_SEQUENCE", f"expected seq={len(self._records)}, got {seq!r}")

        kind = rec.get("kind")
        _req(kind in VALID_KINDS, "INVALID_KIND", f"unknown kind {kind!r}")

        actor = rec.get("actor")
        _req(isinstance(actor, str) and _ID_RE.match(actor) is not None, "INVALID_ACTOR", f"invalid actor {actor!r}")

        target_id = rec.get("target_id")
        _req(isinstance(target_id, str) and _ID_RE.match(target_id) is not None, "INVALID_TARGET_ID", f"invalid target_id {target_id!r}")

        target_sha = rec.get("target_sha256")
        _req(isinstance(target_sha, str) and _SHA256_RE.match(target_sha) is not None, "INVALID_TARGET_SHA", "invalid target_sha256")

        parents = rec.get("parent_ids")
        _req(isinstance(parents, list), "INVALID_PARENTS", "parent_ids must be list[str]")
        _req(len(parents) == len(set(parents)), "DUPLICATE_PARENTS", "parent_ids contains duplicates")
        for pid in parents:
            _req(isinstance(pid, str) and pid in self._by_id, "UNKNOWN_PARENT", f"unresolved parent_id {pid!r}")

        stored_rid = rec.get("record_id")
        _req(isinstance(stored_rid, str) and _SHA256_RE.match(stored_rid) is not None, "INVALID_RECORD_ID", "invalid record_id")
        computed_rid = compute_record_id(rec)
        _req(hmac.compare_digest(stored_rid, computed_rid), "RECORD_ID_MISMATCH", f"forged record_id: {stored_rid} != {computed_rid}")
        _req(stored_rid not in self._by_id, "DUPLICATE_RECORD_ID", f"duplicate record_id {stored_rid}")

        # Kind-specific invariants
        if kind == "PROPOSAL":
            _req(isinstance(rec.get("hypothesis"), str) and bool(rec["hypothesis"].strip()), "MISSING_HYPOTHESIS", "PROPOSAL requires non-empty hypothesis")
            _check_oracle_class(rec.get("oracle_class"))

        elif kind == "AUDIT_VERDICT":
            _req(len(parents) >= 1, "AUDIT_REQUIRES_PARENT", "AUDIT_VERDICT must cite the PROPOSAL or STEELMAN_REPAIR parent")
            aid = rec.get("audit_id")
            _req(isinstance(aid, str) and re.fullmatch(r"AUDIT-[0-9]{3}[A-Z]?", aid) is not None, "INVALID_AUDIT_ID", f"bad audit_id {aid!r}")
            _req(aid not in self._audit_ids_seen, "DUPLICATE_AUDIT_ID", f"duplicate audit_id {aid!r} (Gate 8: never overwrite)")

            # Independent Tomography Law 3 + synmerit/koinos §2: verifier != author of cited submission!
            for pid in parents:
                p_rec = self._by_id[pid]
                if p_rec["kind"] in ("PROPOSAL", "STEELMAN_REPAIR"):
                    _req(
                        p_rec["actor"] != actor,
                        "SELF_AUDIT_FORBIDDEN",
                        f"actor {actor!r} cannot independently audit own {p_rec['kind']} {pid}",
                    )
                    _req(
                        p_rec["target_sha256"] == target_sha,
                        "TARGET_SHA_MISMATCH",
                        "AUDIT_VERDICT target_sha256 must match cited submission's target_sha256",
                    )

            verdict = rec.get("verdict")
            _req(verdict in VALID_VERDICTS, "INVALID_VERDICT", f"invalid verdict {verdict!r}")
            novelty = rec.get("novelty")
            _req(novelty in VALID_NOVELTIES, "INVALID_NOVELTY", f"invalid novelty {novelty!r}")
            _check_oracle_class(rec.get("oracle_class"))

            r4 = rec.get("r4_parity")
            _req(type(r4) is bool, "INVALID_R4_FLAG", "r4_parity must be bool")
            if verdict == "VERIFIED":
                _req(r4 is True, "VERIFIED_REQUIRES_R4", "VERIFIED audit requires r4_parity == true")

            pa = rec.get("prior_art_checked")
            _req(type(pa) is bool, "INVALID_PRIOR_ART_FLAG", "prior_art_checked must be bool")
            pa_refs = rec.get("prior_art_refs")
            _req(isinstance(pa_refs, list) and all(isinstance(x, str) and x.strip() for x in pa_refs), "INVALID_PRIOR_ART_REFS", "prior_art_refs must be list[str]")
            if verdict == "VERIFIED" and "N2" in novelty:
                _req(pa is True and len(pa_refs) >= 1, "N2_REQUIRES_PRIOR_ART", "VERIFIED N2 requires prior_art_checked=true and >=1 prior_art_refs")

            ev = rec.get("evidence")
            _req(isinstance(ev, str) and bool(ev.strip()), "MISSING_EVIDENCE", "AUDIT_VERDICT requires non-empty evidence")

        elif kind == "STEELMAN_REPAIR":
            _req(len(parents) >= 1, "REPAIR_REQUIRES_FAILURE_PARENT", "STEELMAN_REPAIR must reference prior FALSIFIED or PARTIAL/FRAGILE audit")
            has_neg_parent = any(
                self._by_id[pid]["kind"] == "AUDIT_VERDICT"
                and self._by_id[pid]["verdict"] in ("FALSIFIED", "PARTIAL/FRAGILE")
                for pid in parents
            )
            _req(has_neg_parent, "REPAIR_PARENT_NOT_FAILURE", "STEELMAN_REPAIR must cite at least one FALSIFIED or PARTIAL/FRAGILE parent")
            # Must advance target_sha256 (repairing code/proof produces a new artifact digest!)
            for pid in parents:
                if self._by_id[pid]["kind"] == "AUDIT_VERDICT":
                    _req(
                        self._by_id[pid]["target_sha256"] != target_sha,
                        "REPAIR_IDENTICAL_ARTIFACT",
                        "STEELMAN_REPAIR must produce a new artifact target_sha256",
                    )
            _req(isinstance(rec.get("repair_summary"), str) and bool(rec["repair_summary"].strip()), "MISSING_REPAIR_SUMMARY", "missing repair_summary")

        elif kind == "DISPUTE":
            _req(len(parents) >= 1, "DISPUTE_REQUIRES_PARENT", "DISPUTE must cite at least one parent record")
            _req(isinstance(rec.get("reason"), str) and bool(rec["reason"].strip()), "MISSING_DISPUTE_REASON", "DISPUTE requires non-empty reason")
            pos = rec.get("positions")
            _req(isinstance(pos, list) and len(pos) >= 2, "DISPUTE_NEEDS_POSITIONS", "DISPUTE must preserve >= 2 positions (abios P3-P5)")

        elif kind == "ADJUDICATION":
            # Hard Veto #2: adjudication MUST name ALL current contested/competing heads for target_id!
            active_heads = self._current_heads_for_target(target_id)
            _req(len(active_heads) >= 2, "ADJUDICATION_NOT_CONTESTED", f"target {target_id!r} has < 2 competing heads")
            _req(
                set(parents) >= set(active_heads),
                "ADJUDICATION_OMITS_HEADS",
                f"Hard Veto #2: adjudication must cite ALL competing heads {sorted(active_heads)}",
            )
            _req(isinstance(rec.get("steward_approval_ref"), str) and rec["steward_approval_ref"].startswith("approval:"),
                 "MISSING_APPROVAL_REF", "ADJUDICATION requires 'approval:...' human steward ref")
            _req(isinstance(rec.get("preserved_positions"), list) and len(rec["preserved_positions"]) >= 2,
                 "DISSENT_NOT_PRESERVED", "ADJUDICATION must preserve all prior competing positions")

        # Commit cleanly
        out = dict(rec)
        self._records.append(out)
        self._by_id[stored_rid] = out
        if kind == "AUDIT_VERDICT":
            self._audit_ids_seen.add(out["audit_id"])
        # Note: DISPUTE does NOT supersede the disputed record; it creates a competing head until ADJUDICATION!
        if kind != "DISPUTE":
            for pid in parents:
                self._superseded.add(pid)
        return out

    def append(self, **fields: Any) -> dict[str, Any]:
        """Construct, content-address, validate, and append a new Plane 1 lineage record."""
        body: dict[str, Any] = {
            "schema": LINEAGE_SCHEMA,
            "manifest_id": self.manifest_id,
            "seq": len(self._records),
            **fields,
        }
        body["record_id"] = compute_record_id(body)
        return self._validate_and_index(body)

    def append_signed_record(self, rec: Mapping[str, Any]) -> dict[str, Any]:
        """Validate and ingest an externally serialized lineage record (fail-closed)."""
        return self._validate_and_index(rec)

    def _current_heads_for_target(self, target_id: str) -> list[str]:
        return [
            r["record_id"]
            for r in self._records
            if r["target_id"] == target_id and r["record_id"] not in self._superseded
        ]

    def summary(self) -> LineageState:
        heads = tuple(r["record_id"] for r in self._records if r["record_id"] not in self._superseded)
        by_target: dict[str, list[str]] = {}
        for hid in heads:
            tid = self._by_id[hid]["target_id"]
            by_target.setdefault(tid, []).append(hid)
        contested = {tid: tuple(hids) for tid, hids in sorted(by_target.items()) if len(hids) > 1}
        verified = tuple(
            r["audit_id"]
            for r in self._records
            if r["kind"] == "AUDIT_VERDICT" and r["verdict"] == "VERIFIED"
        )
        falsified = tuple(
            r["audit_id"]
            for r in self._records
            if r["kind"] == "AUDIT_VERDICT" and r["verdict"] in ("FALSIFIED", "PARTIAL/FRAGILE")
        )
        disputes = sum(1 for r in self._records if r["kind"] == "DISPUTE")
        return LineageState(
            manifest_id=self.manifest_id,
            record_count=len(self._records),
            heads=heads,
            contested_targets=contested,
            verified_audits=verified,
            falsified_audits_preserved=falsified,
            dispute_count=disputes,
        )
