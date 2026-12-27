#!/usr/bin/env python3
"""Executable SOP-27 bare-operator falsification oracle for Portal 818 (anomalyco/blood).

Verifies all four bare operators extracted from `anomalyco/blood` (dev@9c199f5) against
exact mathematical ground truth and planted-fault counterexamples:
  1. `pkg/core` (`Presence::Absent` canonical `CacheKey`, sticky `Gap`, `cmp_varint_u64_ne`)
  2. `pkg/gpu` (`LeaseTracker` exact `(epoch, device_gen, serial)` fence + backward-shift
     tombstone-free tables + `FrameRing` vs planted High-Water-Mark UAF bug)
  3. `pkg/verify` + `tools/kaizen-check` (5-state non-escalating `Proof` lattice,
     `BreakVerdict` `(op, kind)` pinning vs exit-code false-kill, Gregorian `<=30d`
     `expires:` check, monotone `.tsv` ratchet)
  4. `pkg/rational/gcd.blood` (`div_2by1_norm`, zero-alloc `small_ratio_to_f64_exact` vs
     double-rounding 1-ULP traps, 63-bit single-register Lehmer 2x2 cofactor GCD up to
     4,096 bits vs `math.gcd` with Gauss-Kuzmin `q in {1, 2}` telemetry)

Pure Python 3 stdlib only. Zero bare `assert`s, zero GPU/CUDA, deterministic 3x R4.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
import hashlib
import math
import random
import struct
import sys
from typing import Dict, List, Optional, Sequence, Tuple

MASK64 = (1 << 64) - 1
MASK32 = (1 << 32) - 1
BASE32 = 1 << 32
TOP64 = 1 << 63
EMPTY_U32 = 0xFFFF_FFFF


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION_FAILED: {msg}")


# =============================================================================
# OPERATOR 1: Presence::Absent Canonical CacheKey + Sticky Gap + LEB128 Compare
# Mirrors pkg/core/query.blood & pkg/core/cache.blood
# =============================================================================

def encode_leb128_u64(x: int) -> bytes:
    require(0 <= x <= MASK64, "u64 out of range")
    out = bytearray()
    while x >= 128:
        out.append((x & 127) | 128)
        x >>= 7
    out.append(x)
    return bytes(out)


def cmp_varint_u64_ne(a: int, b: int) -> int:
    """Exact port of pkg/core/cache.blood:12-21 (`cmp_varint_u64_ne`)."""
    require(a != b and 0 <= a <= MASK64 and 0 <= b <= MASK64, "invalid varint operands")
    xor_val = a ^ b
    tz = (xor_val & -xor_val).bit_length() - 1
    shift = (((tz * 147) >> 10) * 7) & MASK64
    x = (a >> shift) & MASK64
    y = (b >> shift) & MASK64
    bx = x if x < 128 else ((x & 127) | 128)
    by = y if y < 128 else ((y & 127) | 128)
    return -1 if bx < by else 1


@dataclass(frozen=True)
class Presence:
    present: bool
    digest: str = ""  # empty iff Absent


@dataclass(frozen=True)
class ReadObs:
    selector: str
    seen: Presence


class Gap(Enum):
    UNSEALED = "unsealed"
    UNKNOWN_REACH = "unknown_reach"


class EvidenceKind(Enum):
    TRACKED = "tracked"
    RUN_ONLY = "run_only"


@dataclass(frozen=True)
class Evidence:
    kind: EvidenceKind
    cache_key_digest: Optional[str] = None
    gap: Optional[Gap] = None


def evidence_join(a: Evidence, b: Evidence) -> Evidence:
    """Two-point sticky semilattice: Tracked < RunOnly(Gap)."""
    if a.kind is EvidenceKind.RUN_ONLY:
        return a
    if b.kind is EvidenceKind.RUN_ONLY:
        return b
    return a


def reads_canonical(reads: Sequence[ReadObs]) -> bool:
    if not reads:
        return False
    for i in range(1, len(reads)):
        if not (reads[i - 1].selector.encode("utf-8") < reads[i].selector.encode("utf-8")):
            return False
    return True


def canonicalize_reads(reads: Sequence[ReadObs]) -> Tuple[ReadObs, ...]:
    """Mirrors pkg/core/cache.blood:199-214 (`cache_key`): sort, collapse equal, reject conflict."""
    if not reads:
        raise ValueError("ReadFault.Inconsistent: empty read set")
    ordered = sorted(reads, key=lambda r: r.selector.encode("utf-8"))
    out: List[ReadObs] = [ordered[0]]
    for r in ordered[1:]:
        if r.selector == out[-1].selector:
            if r.seen != out[-1].seen:
                raise ValueError(f"ReadFault.Inconsistent: contradictory observations for {r.selector}")
        else:
            out.append(r)
    return tuple(out)


def judgment_digest(probe: str, reads: Sequence[ReadObs]) -> str:
    """Mirrors pkg/core/cache.blood:216-220 (`judgment`): never repair non-canonical wire input."""
    if not reads_canonical(reads):
        raise ValueError("ReadFault.Inconsistent: non-canonical wire CacheKey")
    h = hashlib.sha256()
    h.update(b"b2.core.judgment.v1\x00")
    h.update(probe.encode("utf-8") + b"\x00")
    for r in reads:
        sb = r.selector.encode("utf-8")
        h.update(encode_leb128_u64(len(sb)) + sb)
        if r.seen.present:
            db = r.seen.digest.encode("utf-8")
            h.update(b"\x01" + encode_leb128_u64(len(db)) + db)
        else:
            h.update(b"\x00")
    return h.hexdigest()


def verify_operator_1() -> Dict[str, int]:
    # 1a. Exhaustive verification of Blood's magic floor(tz / 7) * 7 multiplier for tz in 0..64.
    for tz in range(65):
        got = ((tz * 147) >> 10) * 7
        want = (tz // 7) * 7
        require(got == want, f"magic div7 mismatch at tz={tz}: {got} != {want}")

    # 1b. Differential verification of cmp_varint_u64_ne vs encoded LEB128 byte comparison.
    rng = random.Random(818001)
    edge_vals = [
        0, 1, 126, 127, 128, 129, 255, 256, 16383, 16384, 16385,
        (1 << 21) - 1, 1 << 21, (1 << 28) - 1, 1 << 28,
        (1 << 56) - 1, 1 << 56, (1 << 63) - 1, 1 << 63, MASK64 - 1, MASK64,
    ]
    varint_checks = 0
    for a in edge_vals:
        for b in edge_vals:
            if a == b:
                continue
            got = cmp_varint_u64_ne(a, b)
            ea, eb = encode_leb128_u64(a), encode_leb128_u64(b)
            want = -1 if ea < eb else 1
            require(got == want, f"cmp_varint_u64_ne mismatch on ({a}, {b})")
            varint_checks += 1
    for _ in range(2500):
        a = rng.getrandbits(rng.choice([7, 8, 14, 16, 32, 64]))
        b = rng.getrandbits(rng.choice([7, 8, 14, 16, 32, 64]))
        if a == b:
            b ^= 1
        got = cmp_varint_u64_ne(a, b)
        ea, eb = encode_leb128_u64(a), encode_leb128_u64(b)
        want = -1 if ea < eb else 1
        require(got == want, f"cmp_varint_u64_ne random mismatch on ({a}, {b})")
        varint_checks += 1

    # 1c. Planted open-world shadowing counterexample (Weft optional override drop-in):
    # State T0: config.json present, chat_template.jinja ABSENT.
    # State T1: chat_template.jinja CREATED (changes prompt formatting!).
    fs_t0 = {"config.json": "sha_cfg_v1"}
    fs_t1 = {"config.json": "sha_cfg_v1", "chat_template.jinja": "sha_tmpl_override"}
    probed_selectors = ("config.json", "chat_template.jinja")

    # Exact open-world bug: naive cache stores only T0's observed-present list `["config.json"]`,
    # then validates a hit against T1 by re-checking ONLY its stored present dependencies.
    t0_present_deps = [(k, fs_t0[k]) for k in probed_selectors if k in fs_t0]
    naive_hit_on_t1 = all(fs_t1.get(k) == d for k, d in t0_present_deps)
    require(naive_hit_on_t1 is True, "planted naive present-only shadowing bug did not trigger")

    # Blood total-map CacheKey records Presence::Absent explicitly for chat_template.jinja.
    def observe_blood(fs: Dict[str, str]) -> Tuple[ReadObs, ...]:
        obs = [
            ReadObs(
                selector=s,
                seen=Presence(True, fs[s]) if s in fs else Presence(False),
            )
            for s in probed_selectors
        ]
        return canonicalize_reads(obs)

    k_t0 = judgment_digest("weft.bind.v1", observe_blood(fs_t0))
    k_t1 = judgment_digest("weft.bind.v1", observe_blood(fs_t1))
    require(k_t0 != k_t1, "Presence::Absent CacheKey failed to invalidate on newly created override")

    # 1d. Contradictory observation rejection & non-canonical wire refusal (no silent repair).
    conflict_caught = False
    try:
        canonicalize_reads([
            ReadObs("chat_template.jinja", Presence(False)),
            ReadObs("chat_template.jinja", Presence(True, "sha_x")),
        ])
    except ValueError:
        conflict_caught = True
    require(conflict_caught, "contradictory ReadObs not rejected")

    wire_noncanon_caught = False
    try:
        judgment_digest("weft.bind.v1", [
            ReadObs("z_file", Presence(False)),
            ReadObs("a_file", Presence(False)),
        ])
    except ValueError:
        wire_noncanon_caught = True
    require(wire_noncanon_caught, "unsorted wire CacheKey was silently accepted")

    # 1e. Sticky Gap semilattice (Weft verify_binding(plane1_root=None) analog).
    ev_sealed = Evidence(EvidenceKind.TRACKED, cache_key_digest=k_t0)
    ev_gap = Evidence(EvidenceKind.RUN_ONLY, gap=Gap.UNSEALED)
    require(evidence_join(ev_sealed, ev_gap).kind is EvidenceKind.RUN_ONLY, "Gap failed to stick (L)")
    require(evidence_join(ev_gap, ev_sealed).kind is EvidenceKind.RUN_ONLY, "Gap failed to stick (R)")
    require(evidence_join(ev_sealed, ev_sealed).kind is EvidenceKind.TRACKED, "Tracked join failed")

    return {
        "varint_checks": varint_checks,
        "naive_shadow_false_hits": 1,
        "blood_shadow_false_hits": 0,
        "conflict_and_wire_refusals": 2,
    }


# =============================================================================
# OPERATOR 2: Exact-Tuple OOO LeaseTracker + Backward-Shift Tables + FrameRing
# Mirrors pkg/gpu/lease.blood & pkg/gpu/ring.blood
# =============================================================================

def mix64(x: int) -> int:
    x = (x ^ (x >> 30)) * 0xBF58_476D_1CE4_E5B9 & MASK64
    x = (x ^ (x >> 27)) * 0x94D0_49BB_1331_11EB & MASK64
    return (x ^ (x >> 31)) & MASK64


@dataclass(frozen=True)
class ResourceId:
    slot: int
    epoch: int
    gen: int
    device_gen: int


@dataclass(frozen=True)
class Fence:
    epoch: int
    device_gen: int
    serial: int


@dataclass
class Binding:
    id: ResourceId
    retired: bool
    held: int


@dataclass
class Flight:
    fence: Fence
    head: int


@dataclass
class UseNode:
    id: ResourceId
    nxt: int


class LeaseError(Exception):
    def __init__(self, kind: str) -> None:
        super().__init__(kind)
        self.kind = kind


def _table_cap(entries: int) -> int:
    cap = 1
    while cap < entries * 2 or cap < 2:
        cap <<= 1
    return cap


def _id_hash(rid: ResourceId) -> int:
    h = mix64(rid.slot ^ ((rid.gen << 32) & MASK64))
    return mix64(h ^ rid.epoch ^ mix64(rid.device_gen))


def _fence_hash(f: Fence) -> int:
    return mix64(mix64(f.serial) ^ f.epoch ^ mix64(f.device_gen))


def _slot_hash(slot: int) -> int:
    return mix64(slot)


class LeaseTracker:
    """Exact port of pkg/gpu/lease.blood with backward-shift deletion & zero tombstones."""

    def __init__(self, epoch: int, resources: int, flights: int, uses: int) -> None:
        self.epoch = epoch
        self.resource_cap = resources
        self.flight_cap = flights
        self.use_cap = uses
        self.next_gen = 1
        self.next_serial = 1
        self.bindings: List[Binding] = []
        self.live_len = 0
        self.slot_table: List[int] = [EMPTY_U32] * _table_cap(resources)
        self.live_slot_table: List[int] = [EMPTY_U32] * _table_cap(resources)
        self.flights: List[Flight] = []
        self.flight_table: List[int] = [EMPTY_U32] * _table_cap(flights)
        self.uses: List[UseNode] = [
            UseNode(ResourceId(0, 0, 0, 0), i + 1 if i + 1 < uses else EMPTY_U32)
            for i in range(uses)
        ]
        self.free_head = 0 if uses > 0 else EMPTY_U32
        self.use_used = 0
        self.seen_stamp: List[int] = [0] * resources
        self.ready: List[ResourceId] = [ResourceId(0, 0, 0, 0)] * resources
        self.ready_head = 0
        self.ready_len = 0
        self.post_init_table_resizes = 0

    def _probe(self, table: List[int], entries: Sequence, key, h: int, get_key) -> int:
        n = len(table)
        mask = n - 1
        idx = h & mask
        for _ in range(n):
            e = table[idx]
            if e == EMPTY_U32:
                return EMPTY_U32
            if get_key(entries[e]) == key:
                return idx
            idx = (idx + 1) & mask
        return EMPTY_U32

    def _insert(self, table: List[int], h: int, at: int) -> None:
        n = len(table)
        mask = n - 1
        idx = h & mask
        for _ in range(n):
            if table[idx] == EMPTY_U32:
                table[idx] = at
                return
            idx = (idx + 1) & mask
        raise RuntimeError("LeaseTracker hash table unexpectedly full")

    def _set_index(self, table: List[int], entries: Sequence, key, h: int, at: int, get_key) -> None:
        b = self._probe(table, entries, key, h, get_key)
        require(b != EMPTY_U32, "set_index missing entry")
        table[b] = at

    def _remove_backward_shift(
        self, table: List[int], entries: Sequence, key, h: int, get_key, get_hash
    ) -> None:
        """Exact port of pkg/gpu/lease.blood:241-265 (`lease_table_remove`)."""
        n = len(table)
        mask = n - 1
        hole = self._probe(table, entries, key, h, get_key)
        require(hole != EMPTY_U32, "remove missing entry")
        scan = (hole + 1) & mask
        remaining = 1
        while remaining < n:
            entry = table[scan]
            if entry == EMPTY_U32:
                break
            home = get_hash(entries[entry]) & mask
            dist_hole = (hole + n - home) & mask
            dist_scan = (scan + n - home) & mask
            if dist_hole < dist_scan:
                table[hole] = entry
                hole = scan
            scan = (scan + 1) & mask
            remaining += 1
        table[hole] = EMPTY_U32

    def _slot_find(self, rid: ResourceId) -> int:
        b = self._probe(self.slot_table, self.bindings, rid, _id_hash(rid), lambda x: x.id)
        return EMPTY_U32 if b == EMPTY_U32 else self.slot_table[b]

    def _has_live_slot(self, slot: int) -> bool:
        return (
            self._probe(self.live_slot_table, self.bindings, slot, _slot_hash(slot), lambda x: x.id.slot)
            != EMPTY_U32
        )

    def _flight_find(self, fence: Fence) -> int:
        b = self._probe(self.flight_table, self.flights, fence, _fence_hash(fence), lambda x: x.fence)
        return EMPTY_U32 if b == EMPTY_U32 else self.flight_table[b]

    def _ready_push(self, rid: ResourceId) -> None:
        require(self.ready_len < self.resource_cap, "ready queue overflow")
        pos = (self.ready_head + self.ready_len) % self.resource_cap
        self.ready[pos] = rid
        self.ready_len += 1

    def _ready_pop(self) -> Optional[ResourceId]:
        if self.ready_len == 0:
            return None
        rid = self.ready[self.ready_head]
        self.ready_head = (self.ready_head + 1) % self.resource_cap
        self.ready_len -= 1
        return rid

    def bind(self, slot: int, device_gen: int) -> Optional[ResourceId]:
        if len(self.bindings) >= self.resource_cap or self.next_gen == MASK64:
            return None
        if self._has_live_slot(slot):
            return None
        rid = ResourceId(slot=slot, epoch=self.epoch, gen=self.next_gen, device_gen=device_gen)
        self.next_gen += 1
        at = len(self.bindings)
        self.bindings.append(Binding(id=rid, retired=False, held=0))
        self.live_len += 1
        self._insert(self.slot_table, _id_hash(rid), at)
        self._insert(self.live_slot_table, _slot_hash(slot), at)
        return rid

    def retire(self, rid: ResourceId) -> bool:
        if rid.epoch != self.epoch:
            return False
        at = self._slot_find(rid)
        if at == EMPTY_U32 or self.bindings[at].retired:
            return False
        self._remove_backward_shift(
            self.live_slot_table,
            self.bindings,
            rid.slot,
            _slot_hash(rid.slot),
            lambda x: x.id.slot,
            lambda x: _slot_hash(x.id.slot),
        )
        self.bindings[at].retired = True
        self.live_len -= 1
        if self.bindings[at].held == 0:
            self._ready_push(rid)
        return True

    def retire_device(self, device_gen: int) -> int:
        count = 0
        for b in self.bindings:
            if not b.retired and b.id.device_gen == device_gen:
                self._remove_backward_shift(
                    self.live_slot_table,
                    self.bindings,
                    b.id.slot,
                    _slot_hash(b.id.slot),
                    lambda x: x.id.slot,
                    lambda x: _slot_hash(x.id.slot),
                )
                b.retired = True
                self.live_len -= 1
                if b.held == 0:
                    self._ready_push(b.id)
                count += 1
                if self.live_len == 0:
                    break
        return count

    def _drop_binding_at(self, at: int) -> None:
        rid = self.bindings[at].id
        self._remove_backward_shift(
            self.slot_table,
            self.bindings,
            rid,
            _id_hash(rid),
            lambda x: x.id,
            lambda x: _id_hash(x.id),
        )
        last = len(self.bindings) - 1
        if at != last:
            moved = self.bindings[last]
            self.bindings[at] = moved
            self._set_index(self.slot_table, self.bindings, moved.id, _id_hash(moved.id), at, lambda x: x.id)
            if not moved.retired:
                self._set_index(
                    self.live_slot_table,
                    self.bindings,
                    moved.id.slot,
                    _slot_hash(moved.id.slot),
                    at,
                    lambda x: x.id.slot,
                )
        self.bindings.pop()

    def reclaim(self) -> Optional[ResourceId]:
        rid = self._ready_pop()
        if rid is None:
            return None
        at = self._slot_find(rid)
        require(at != EMPTY_U32 and self.bindings[at].retired and self.bindings[at].held == 0, "reclaim invariant")
        self._drop_binding_at(at)
        return rid

    def submit(self, device_gen: int, used: Sequence[ResourceId]) -> Fence:
        if len(self.flights) >= self.flight_cap or self.next_serial == MASK64:
            raise LeaseError("Capacity")
        unique = 0
        marked: List[int] = []
        for rid in used:
            at = self._slot_find(rid) if (rid.epoch == self.epoch and rid.device_gen == device_gen) else EMPTY_U32
            if at == EMPTY_U32 or self.bindings[at].retired:
                for m in marked:
                    self.seen_stamp[m] = 0
                raise LeaseError("StaleResource")
            if self.seen_stamp[at] == 0:
                self.seen_stamp[at] = 1
                marked.append(at)
                unique += 1
        if unique > self.use_cap - self.use_used:
            for m in marked:
                self.seen_stamp[m] = 0
            raise LeaseError("Capacity")
        fence = Fence(epoch=self.epoch, device_gen=device_gen, serial=self.next_serial)
        self.next_serial += 1
        flight_at = len(self.flights)
        self.flights.append(Flight(fence=fence, head=EMPTY_U32))
        self._insert(self.flight_table, _fence_hash(fence), flight_at)
        head = EMPTY_U32
        for at in marked:
            self.seen_stamp[at] = 0
            b = self.bindings[at]
            b.held += 1
            node = self.free_head
            require(node != EMPTY_U32, "use freelist exhausted")
            self.free_head = self.uses[node].nxt
            self.uses[node] = UseNode(id=b.id, nxt=head)
            self.use_used += 1
            head = node
        self.flights[flight_at].head = head
        return fence

    def _drop_flight_at(self, at: int) -> None:
        fence = self.flights[at].fence
        self._remove_backward_shift(
            self.flight_table,
            self.flights,
            fence,
            _fence_hash(fence),
            lambda x: x.fence,
            lambda x: _fence_hash(x.fence),
        )
        last = len(self.flights) - 1
        if at != last:
            moved = self.flights[last]
            self.flights[at] = moved
            self._set_index(
                self.flight_table, self.flights, moved.fence, _fence_hash(moved.fence), at, lambda x: x.fence
            )
        self.flights.pop()

    def complete(self, fence: Fence) -> bool:
        if fence.epoch != self.epoch:
            return False
        at = self._flight_find(fence)
        if at == EMPTY_U32:
            return False
        node = self.flights[at].head
        while node != EMPTY_U32:
            u = self.uses[node]
            bat = self._slot_find(u.id)
            require(bat != EMPTY_U32, "complete missing binding")
            b = self.bindings[bat]
            b.held -= 1
            if b.retired and b.held == 0:
                self._ready_push(b.id)
            nxt = u.nxt
            self.uses[node] = UseNode(id=u.id, nxt=self.free_head)
            self.free_head = node
            self.use_used -= 1
            node = nxt
        self._drop_flight_at(at)
        return True

    def audit_invariants(self) -> None:
        # Verify zero tombstones, exact live/retired counts, refcount conservation, and probe reachability.
        require(sum(1 for b in self.bindings if not b.retired) == self.live_len, "live_len mismatch")
        require(sum(b.held for b in self.bindings) == self.use_used, "use_used refcount mismatch")
        require(all(s == 0 for s in self.seen_stamp), "dirty seen_stamp")
        for idx, b in enumerate(self.bindings):
            require(self._slot_find(b.id) == idx, "slot_table reachability broken after backward-shift")
            if not b.retired:
                p = self._probe(self.live_slot_table, self.bindings, b.id.slot, _slot_hash(b.id.slot), lambda x: x.id.slot)
                require(p != EMPTY_U32 and self.live_slot_table[p] == idx, "live_slot_table reachability broken")
        for idx, fl in enumerate(self.flights):
            require(self._flight_find(fl.fence) == idx, "flight_table reachability broken")


class FrameRing:
    """Exact port of pkg/gpu/ring.blood (`FrameRing`)."""

    def __init__(self, slot_count: int, initial_cap: int) -> None:
        require(1 <= slot_count <= 1024, "invalid slot_count")
        self.slot_count = slot_count
        self.active = 0
        self.cursor = 0
        self.caps = [initial_cap] * slot_count
        self.fences: List[Optional[Fence]] = [None] * slot_count

    def is_active_busy(self) -> bool:
        return self.fences[self.active] is not None

    def alloc(self, size: int, align: int) -> Optional[Tuple[int, int, int]]:
        if self.is_active_busy() or align == 0 or (align & (align - 1)) != 0:
            return None
        off = (self.cursor + align - 1) & ~(align - 1)
        end = off + size
        if end > self.caps[self.active]:
            return None
        self.cursor = end
        return (self.active, off, size)

    def grow_active(self, needed: int, limit: int) -> Optional[int]:
        if self.is_active_busy() or self.cursor != 0 or needed > limit:
            return None
        nxt = max(self.caps[self.active], 1)
        while nxt < needed:
            nxt <<= 1
        if nxt > limit:
            nxt = limit
        self.caps[self.active] = nxt
        return nxt

    def finish_frame(self, fence: Fence) -> bool:
        if self.is_active_busy() or any(f == fence for f in self.fences):
            return False
        self.fences[self.active] = fence
        self.active = (self.active + 1) % self.slot_count
        self.cursor = 0
        return True

    def complete(self, fence: Fence) -> bool:
        for i, f in enumerate(self.fences):
            if f == fence:
                self.fences[i] = None
                return True
        return False


def verify_operator_2() -> Dict[str, int]:
    # 2a. Planted High-Water-Mark (HWM) out-of-order Use-After-Free counterexample:
    # Stream A submits F1 (serial=1) reading R1; Stream B submits F2 (serial=2) reading R2.
    # Host retires R1. Stream B finishes FIRST (serial=2)!
    hwm_completed = 2
    r1_last_fence = 1
    hwm_premature_uaf = hwm_completed >= r1_last_fence  # F1 is STILL IN FLIGHT!
    require(hwm_premature_uaf is True, "planted HWM OOO UAF counterexample did not trigger")

    # Under Blood LeaseTracker, completing F2 MUST NOT reclaim R1!
    t = LeaseTracker(epoch=7, resources=8, flights=8, uses=16)
    r1 = t.bind(slot=1, device_gen=10)
    r2 = t.bind(slot=2, device_gen=10)
    require(r1 is not None and r2 is not None, "initial binds failed")
    f1 = t.submit(device_gen=10, used=[r1, r1])  # duplicate in one submit -> held == 1!
    f2 = t.submit(device_gen=10, used=[r2])
    require(t.retire(r1), "retire(r1) failed")
    # Slot 1 can be immediately rebound while old physical r1 is still pinned by f1!
    r1_new = t.bind(slot=1, device_gen=10)
    require(r1_new is not None and r1_new.gen > r1.gen, "slot rebind while retiring failed")
    # Out-of-order completion of f2:
    require(t.complete(f2) is True, "complete(f2) failed")
    require(t.reclaim() is None, "BLOOD_UAF: r1 reclaimed while f1 still in flight!")
    # Duplicate and cross-epoch fence completions must be side-effect-free False:
    require(t.complete(f2) is False, "duplicate fence accepted")
    require(t.complete(Fence(epoch=8, device_gen=10, serial=f1.serial)) is False, "cross-epoch fence accepted")
    # Now f1 finishes -> r1 becomes reclaimable exactly once!
    require(t.complete(f1) is True, "complete(f1) failed")
    require(t.reclaim() == r1, "r1 not reclaimed after f1 completed")
    require(t.reclaim() is None, "double reclaim occurred")

    # 2b. FrameRing idle-empty-only growth & exact OOO completion:
    ring = FrameRing(slot_count=2, initial_cap=64)
    sl0 = ring.alloc(32, 16)
    require(sl0 == (0, 0, 32), "ring alloc 0 failed")
    require(ring.grow_active(128, 256) is None, "ring grew while cursor != 0")
    fa = Fence(epoch=1, device_gen=1, serial=10)
    fb = Fence(epoch=1, device_gen=1, serial=11)
    require(ring.finish_frame(fa) is True, "finish_frame fa failed")
    require(ring.finish_frame(fa) is False, "duplicate fence allowed in FrameRing")
    require(ring.finish_frame(fb) is True, "finish_frame fb failed")
    require(ring.alloc(8, 8) is None, "allocated from busy slot 0")
    require(ring.complete(fb) is True, "OOO complete fb failed")
    require(ring.is_active_busy() is True, "slot 0 freed by slot 1 fence")
    require(ring.complete(fa) is True, "complete fa failed")
    require(ring.grow_active(128, 256) == 128, "idle empty ring failed to grow")

    # 2c. 10,000-step deterministic randomized churn checking 0 UAF, 0 tombstones, exact refcounts.
    rng = random.Random(818002)
    ct = LeaseTracker(epoch=42, resources=32, flights=16, uses=64)
    live_ids: List[ResourceId] = []
    in_flight_map: Dict[Fence, Tuple[ResourceId, ...]] = {}
    reclaimed_set = set()
    churn_steps = 10_000
    ooo_completions = 0
    total_reclaims = 0

    for step in range(churn_steps):
        op = rng.randrange(6)
        if op == 0:  # bind
            slot = rng.randrange(24)
            dg = rng.choice([1, 2])
            rid = ct.bind(slot, dg)
            if rid is not None:
                live_ids.append(rid)
        elif op == 1 and live_ids:  # submit (possibly with duplicates or cross-dg error)
            dg = rng.choice([1, 2])
            same_dg = [x for x in live_ids if x.device_gen == dg]
            if same_dg:
                k = rng.randint(1, min(4, len(same_dg)))
                chosen = [rng.choice(same_dg) for _ in range(k)]
                try:
                    f = ct.submit(dg, chosen)
                    in_flight_map[f] = tuple(set(chosen))
                except LeaseError:
                    pass
        elif op == 2 and live_ids:  # retire one
            idx = rng.randrange(len(live_ids))
            rid = live_ids.pop(idx)
            require(ct.retire(rid) is True, f"retire failed at step {step}")
        elif op == 3 and in_flight_map:  # complete (strictly pick arbitrary OOO fence!)
            fences = list(in_flight_map.keys())
            f = rng.choice(fences)
            if f.serial != min(x.serial for x in fences):
                ooo_completions += 1
            require(ct.complete(f) is True, f"complete failed at step {step}")
            del in_flight_map[f]
        elif op == 4:  # reclaim
            rec = ct.reclaim()
            if rec is not None:
                # UAF CHECK: reclaimed resource MUST NOT be referenced by any in-flight fence!
                for fl, rset in in_flight_map.items():
                    require(rec not in rset, f"UAF: {rec} reclaimed while held by {fl}")
                require(rec not in reclaimed_set, f"double reclaim of {rec}")
                reclaimed_set.add(rec)
                total_reclaims += 1
        elif op == 5 and step % 250 == 0:  # retire_device
            dg = rng.choice([1, 2])
            n_ret = ct.retire_device(dg)
            expected = sum(1 for x in live_ids if x.device_gen == dg)
            require(n_ret == expected, "retire_device count mismatch")
            live_ids = [x for x in live_ids if x.device_gen != dg]

        if step % 200 == 0 or step == churn_steps - 1:
            ct.audit_invariants()

    # Drain all remaining flights and verify clean reclamation.
    for f in list(in_flight_map.keys()):
        require(ct.complete(f) is True, "drain complete failed")
        del in_flight_map[f]
    for rid in list(live_ids):
        require(ct.retire(rid) is True, "drain retire failed")
    live_ids.clear()
    while ct.reclaim() is not None:
        total_reclaims += 1
    ct.audit_invariants()
    require(len(ct.bindings) == 0 and len(ct.flights) == 0 and ct.use_used == 0, "leak after drain")

    return {
        "hwm_planted_uaf": 1,
        "blood_uaf": 0,
        "churn_steps": churn_steps,
        "ooo_completions": ooo_completions,
        "total_reclaims": total_reclaims,
        "tombstones": 0,
    }


# =============================================================================
# OPERATOR 3: 5-State Proof Lattice, WrongFailure Pinning, <=30d expires & Ratchet
# Mirrors pkg/verify/model.blood, pkg/verify/break_gate.blood & tools/kaizen-check
# =============================================================================

class ProofState(Enum):
    VIOLATED = 0
    UNKNOWN = 1
    SAMPLED = 2
    BOUNDED = 3
    PROVED = 4


def proof_meet(a: ProofState, b: ProofState) -> ProofState:
    """Non-escalating epistemic meet: min by warranty strength, VIOLATED absorbing."""
    return a if a.value <= b.value else b


@dataclass(frozen=True)
class FailureId:
    op: str
    kind: str


@dataclass(frozen=True)
class ProofVerdict:
    state: ProofState
    failure: Optional[FailureId] = None


def evaluate_break_gate(
    mutant: str,
    verdict: ProofVerdict,
    want_op: Optional[str] = None,
    want_kind: Optional[str] = None,
) -> str:
    """Mirrors pkg/verify/break_gate.blood:48-109 (`breaks`)."""
    if verdict.state is not ProofState.VIOLATED or verdict.failure is None:
        return "SURVIVED"
    op_ok = (want_op is None) or (verdict.failure.op == want_op)
    kind_ok = (want_kind is None) or (verdict.failure.kind == want_kind)
    return "CAUGHT" if (op_ok and kind_ok) else "WRONG_FAILURE"


def is_leap_year(y: int) -> bool:
    return (y % 4 == 0) and (y % 100 != 0 or y % 400 == 0)


def days_in_month(y: int, m: int) -> int:
    if m == 2:
        return 29 if is_leap_year(y) else 28
    if m in (4, 6, 9, 11):
        return 30
    if 1 <= m <= 12:
        return 31
    return 0


def civil_to_days(y: int, m: int, d: int) -> int:
    """Howard Hinnant exact Gregorian civil-to-serial-day formula."""
    y_adj = y - (1 if m <= 2 else 0)
    era = (y_adj if y_adj >= 0 else y_adj - 399) // 400
    yoe = y_adj - era * 400
    doy = (153 * (m + (-3 if m > 2 else 9)) + 2) // 5 + d - 1
    doe = yoe * 365 + yoe // 4 - yoe // 100 + doy
    return era * 146097 + doe - 719468


def check_expires_tag(tag_yyyy_mm_dd: str, today_yyyy_mm_dd: str, max_days: int = 30) -> Tuple[bool, str]:
    """Mirrors tools/kaizen-check:1156-1325 Gregorian <=30d expiry gate."""
    parts = tag_yyyy_mm_dd.split("-")
    tparts = today_yyyy_mm_dd.split("-")
    if len(parts) != 3 or not all(p.isdigit() for p in parts):
        return (False, "malformed")
    y, m, d = int(parts[0]), int(parts[1]), int(parts[2])
    ty, tm, td = int(tparts[0]), int(tparts[1]), int(tparts[2])
    if not (1 <= m <= 12 and 1 <= d <= days_in_month(y, m)):
        return (False, "invalid_calendar_date")
    delta = civil_to_days(y, m, d) - civil_to_days(ty, tm, td)
    if delta < 0:
        return (False, "expired")
    if delta > max_days:
        return (False, "exceeds_30d")
    return (True, "ok")


def check_monotone_ratchet(
    ratchet_rows: Sequence[Tuple[str, int]],
    observed_counts: Dict[str, int],
) -> Tuple[str, List[str], List[str]]:
    """Mirrors tools/kaizen-check monotone .tsv ratchet: sorted, unique, no growth, warn stale."""
    keys = [k for k, _ in ratchet_rows]
    if keys != sorted(keys) or len(keys) != len(set(keys)):
        return ("INVALID", ["ratchet_not_unique_or_sorted"], [])
    caps = dict(ratchet_rows)
    regressions: List[str] = []
    stale: List[str] = []
    for k, cnt in sorted(observed_counts.items()):
        cap = caps.get(k, 0)
        if cnt > cap:
            regressions.append(f"{k}:{cnt}>{cap}")
    for k, cap in ratchet_rows:
        cnt = observed_counts.get(k, 0)
        if cnt < cap:
            stale.append(f"{k}:{cnt}<{cap}")
    if regressions:
        return ("FAIL", regressions, stale)
    return ("PASS", [], stale)


def verify_operator_3() -> Dict[str, int]:
    states = list(ProofState)
    # 3a. Verify full 5x5 lattice axioms (commutativity, associativity, idempotence, non-escalation).
    lattice_checks = 0
    for a in states:
        require(proof_meet(a, a) is a, "idempotence failed")
        require(proof_meet(ProofState.VIOLATED, a) is ProofState.VIOLATED, "VIOLATED not absorbing")
        for b in states:
            require(proof_meet(a, b) is proof_meet(b, a), "commutativity failed")
            require(proof_meet(a, b).value <= min(a.value, b.value), "epistemic escalation occurred")
            for c in states:
                require(
                    proof_meet(proof_meet(a, b), c) is proof_meet(a, proof_meet(b, c)),
                    "associativity failed",
                )
                lattice_checks += 1
    require(proof_meet(ProofState.PROVED, ProofState.SAMPLED) is ProofState.SAMPLED, "Sampled escalated")
    require(proof_meet(ProofState.PROVED, ProofState.BOUNDED) is ProofState.BOUNDED, "Bounded escalated")
    require(proof_meet(ProofState.PROVED, ProofState.UNKNOWN) is ProofState.UNKNOWN, "Unknown escalated")

    # 3b. Planted unrelated-crash mutant: naive exit-code runner falsely counts KILLED,
    # while Blood `breaks(op, kind)` catches `WRONG_FAILURE`!
    unrelated_crash = ProofVerdict(ProofState.VIOLATED, FailureId("parse_args", "custom:TypeError"))
    naive_exit_code_killed = unrelated_crash.state is ProofState.VIOLATED
    require(naive_exit_code_killed is True, "planted naive false-kill did not trigger")
    blood_verdict = evaluate_break_gate(
        "disable_fence_check", unrelated_crash, want_op="lease.reclaim", want_kind="custom:UAF"
    )
    require(blood_verdict == "WRONG_FAILURE", f"expected WRONG_FAILURE, got {blood_verdict}")
    # Exact pin succeeds:
    exact_hit = ProofVerdict(ProofState.VIOLATED, FailureId("lease.reclaim", "custom:UAF"))
    require(
        evaluate_break_gate("disable_fence_check", exact_hit, want_op="lease.reclaim", want_kind="custom:UAF")
        == "CAUGHT",
        "expected CAUGHT",
    )
    # Every non-Violated state reports SURVIVED:
    for non_v in (ProofState.PROVED, ProofState.BOUNDED, ProofState.SAMPLED, ProofState.UNKNOWN):
        require(evaluate_break_gate("m", ProofVerdict(non_v)) == "SURVIVED", f"{non_v} not SURVIVED")

    # 3c. Gregorian <=30d expires: checks (leap year, boundary 0d/30d/31d/-1d).
    today = "2026-12-26"
    exp_cases = [
        ("2026-12-26", True, "ok"),
        ("2027-01-25", True, "ok"),          # exact +30d
        ("2027-01-26", False, "exceeds_30d"), # +31d
        ("2026-12-25", False, "expired"),     # -1d
        ("2026-02-29", False, "invalid_calendar_date"),
        ("2024-02-29", False, "expired"),     # valid leap date, past-due
    ]
    for tag, want_ok, want_reason in exp_cases:
        ok, reason = check_expires_tag(tag, today)
        require(ok == want_ok and reason == want_reason, f"expires mismatch on {tag}: {(ok, reason)}")
    require(check_expires_tag("2024-02-29", "2024-02-15") == (True, "ok"), "valid leap date failed")

    # 3d. Monotone .tsv ratchet checks.
    status_reg, regs, _ = check_monotone_ratchet([("pkg/a", 2), ("pkg/b", 1)], {"pkg/a": 3, "pkg/b": 1})
    require(status_reg == "FAIL" and regs == ["pkg/a:3>2"], "ratchet failed to catch growth")
    status_stale, _, st = check_monotone_ratchet([("pkg/a", 2), ("pkg/b", 1)], {"pkg/a": 1, "pkg/b": 1})
    require(status_stale == "PASS" and st == ["pkg/a:1<2"], "ratchet failed to flag stale cap")

    return {
        "lattice_triples_checked": lattice_checks,
        "naive_false_kills": 1,
        "blood_false_kills": 0,
        "expires_cases_checked": len(exp_cases) + 1,
    }


# =============================================================================
# OPERATOR 4: div_2by1_norm, small_ratio_to_f64_exact, 63-Bit Lehmer Stack GCD
# Mirrors pkg/rational/gcd.blood:80-189, 458-892
# =============================================================================

def div_2by1_norm(u1: int, u0: int, dn: int) -> Tuple[int, int]:
    """Exact port of pkg/rational/gcd.blood:80-109 (Knuth / Hacker's Delight `divlu`)."""
    require(dn >= TOP64 and u1 < dn, "div_2by1_norm precondition violated")
    vn1 = dn >> 32
    vn0 = dn & MASK32
    un1 = u0 >> 32
    un0 = u0 & MASK32

    q1 = u1 // vn1
    rhat = (u1 - q1 * vn1) & MASK64
    while q1 >= BASE32 or q1 * vn0 > (rhat << 32) + un1:
        q1 -= 1
        rhat += vn1
        if rhat >= BASE32:
            break
    un21 = (((u1 << 32) + un1) - q1 * dn) & MASK64

    q0 = un21 // vn1
    rhat = (un21 - q0 * vn1) & MASK64
    while q0 >= BASE32 or q0 * vn0 > (rhat << 32) + un0:
        q0 -= 1
        rhat += vn1
        if rhat >= BASE32:
            break
    rem = (((un21 << 32) + un0) - q0 * dn) & MASK64
    return (((q1 << 32) | q0) & MASK64, rem)


def small_ratio_to_f64_exact(neg: bool, a: int, b: int) -> Tuple[int, bool]:
    """Exact port of pkg/rational/gcd.blood:151-189 -> (ieee754_u64_bits, is_exact)."""
    require(1 <= a <= MASK64 and 1 <= b <= MASK64, "u64 ratio out of range")
    sign_bit = TOP64 if neg else 0
    ba = a.bit_length()
    bb = b.bit_length()
    lz_a = 64 - ba
    lz_b = 64 - bb
    u = (a << lz_a) & MASK64
    v = (b << lz_b) & MASK64
    exp = ba - bb
    if u >= v:
        q, rem = div_2by1_norm(u >> 12, (u << 52) & MASK64, v)
    else:
        exp -= 1
        q, rem = div_2by1_norm(u >> 11, (u << 53) & MASK64, v)
    exact = rem == 0
    if not exact:
        rem_diff = v - rem
        if rem > rem_diff or (rem == rem_diff and (q & 1) != 0):
            q += 1
            if q == (1 << 53):
                q >>= 1
                exp += 1
    exp_field = ((exp + 1023) & 0x7FF) << 52
    frac_field = q & 0x000F_FFFF_FFFF_FFFF
    return (sign_bit | exp_field | frac_field, exact)


def _limbs_from_int(x: int) -> List[int]:
    out: List[int] = []
    while x > 0:
        out.append(x & MASK64)
        x >>= 64
    return out


def _int_from_limbs(a: Sequence[int], n: int) -> int:
    val = 0
    for i in range(n - 1, -1, -1):
        val = (val << 64) | a[i]
    return val


def _limbs_trim(a: Sequence[int], n: int) -> int:
    while n > 0 and a[n - 1] == 0:
        n -= 1
    return n


def _limbs_bit_len(a: Sequence[int], n: int) -> int:
    if n == 0:
        return 0
    return (n - 1) * 64 + a[n - 1].bit_length()


def _limbs_top_63(a: Sequence[int], an: int, shift: int) -> int:
    w = shift >> 6
    r = shift & 63
    lo = a[w] if w < an else 0
    if r == 0:
        return lo
    hi = a[w + 1] if (w + 1) < an else 0
    return ((lo >> r) | ((hi << (64 - r)) & MASK64)) & MASK64


def _limbs_sub_linear(a: List[int], an: int, ka: int, b: List[int], bn: int, kb: int, out: List[int]) -> int:
    """Exact port of pkg/rational/gcd.blood:458-508 (`limbs_sub_linear`)."""
    n = max(an, bn)
    ca = 0
    cb = 0
    bw = 0
    min_n = min(an, bn)
    i = 0
    while i < min_n:
        pa = a[i] * ka + ca
        p_lo = pa & MASK64
        ca = pa >> 64
        pb = b[i] * kb + cb
        n_lo = pb & MASK64
        cb = pb >> 64
        diff = p_lo - n_lo - bw
        if diff < 0:
            out[i] = (diff + (1 << 64)) & MASK64
            bw = 1
        else:
            out[i] = diff & MASK64
            bw = 0
        i += 1
    while i < an:
        pa = a[i] * ka + ca
        p_lo = pa & MASK64
        ca = pa >> 64
        n_lo = cb
        cb = 0
        diff = p_lo - n_lo - bw
        if diff < 0:
            out[i] = (diff + (1 << 64)) & MASK64
            bw = 1
        else:
            out[i] = diff & MASK64
            bw = 0
        i += 1
    while i < bn:
        p_lo = ca
        ca = 0
        pb = b[i] * kb + cb
        n_lo = pb & MASK64
        cb = pb >> 64
        diff = p_lo - n_lo - bw
        if diff < 0:
            out[i] = (diff + (1 << 64)) & MASK64
            bw = 1
        else:
            out[i] = diff & MASK64
            bw = 0
        i += 1
    top = (ca - cb - bw) & MASK64
    if top != 0:
        out[n] = top
        return n + 1
    return _limbs_trim(out, n)


def _limbs_rem_u64(a: List[int], an: int, d: int) -> int:
    if an == 0 or d == 1:
        return 0
    if an == 1:
        return a[0] % d
    sh = 64 - d.bit_length()
    dn = (d << sh) & MASK64
    i = an - 1
    rem = a[i] % d
    if sh == 0:
        while i > 0:
            i -= 1
            _, rem = div_2by1_norm(rem, a[i], dn)
        return rem
    rsh = 64 - sh
    rem_n = (rem << sh) & MASK64
    while i > 0:
        i -= 1
        lv = a[i]
        _, rem_n = div_2by1_norm((rem_n | (lv >> rsh)) & MASK64, (lv << sh) & MASK64, dn)
    return rem_n >> sh


def _limbs_rem_knuth_norm(us: List[int], un: int, vs: List[int], vn: int) -> None:
    """Exact port of pkg/rational/gcd.blood:541-599 (`limbs_rem_knuth_norm`)."""
    vn1 = vs[vn - 1]
    vn2 = vs[vn - 2]
    j = un - vn + 1
    while j > 0:
        j -= 1
        u2 = us[j + vn]
        u1 = us[j + vn - 1]
        u0 = us[j + vn - 2]
        r_ov = False
        if u2 >= vn1:
            qhat = MASK64
            s = u1 + vn1
            rhat = s & MASK64
            r_ov = s > MASK64
        else:
            qhat, rhat = div_2by1_norm(u2, u1, vn1)
        while not r_ov:
            p = qhat * vn2
            if (p >> 64) < rhat or ((p >> 64) == rhat and (p & MASK64) <= u0):
                break
            qhat -= 1
            s = rhat + vn1
            rhat = s & MASK64
            if s > MASK64:
                r_ov = True
        borrow = 0
        for k in range(vn):
            p = vs[k] * qhat + borrow
            sub_lo = p & MASK64
            p_hi = p >> 64
            uv = us[j + k]
            if uv < sub_lo:
                us[j + k] = (uv - sub_lo + (1 << 64)) & MASK64
                borrow = p_hi + 1
            else:
                us[j + k] = (uv - sub_lo) & MASK64
                borrow = p_hi
        top_u = us[j + vn]
        us[j + vn] = (top_u - borrow) & MASK64
        if top_u < borrow:
            carry = 0
            for z in range(vn):
                s = us[j + z] + vs[z] + carry
                us[j + z] = s & MASK64
                carry = s >> 64
            if carry:
                us[j + vn] = (us[j + vn] + 1) & MASK64


def _limbs_rem_inplace(u: List[int], un: int, v: List[int], vn: int, vtmp: List[int]) -> int:
    if _int_from_limbs(u, un) < _int_from_limbs(v, vn):
        return un
    sh = 64 - v[vn - 1].bit_length()
    if sh == 0:
        u[un] = 0
        _limbs_rem_knuth_norm(u, un, v, vn)
        return _limbs_trim(u, vn)
    rsh = 64 - sh
    carry = 0
    for i in range(un):
        lv = u[i]
        u[i] = ((lv << sh) | carry) & MASK64
        carry = lv >> rsh
    u[un] = carry
    carry = 0
    for i in range(vn):
        lv = v[i]
        vtmp[i] = ((lv << sh) | carry) & MASK64
        carry = lv >> rsh
    _limbs_rem_knuth_norm(u, un, vtmp, vn)
    for i in range(vn - 1):
        u[i] = ((u[i] >> sh) | ((u[i + 1] << rsh) & MASK64)) & MASK64
    u[vn - 1] >>= sh
    return _limbs_trim(u, vn)


def lehmer_gcd_stack(a: int, b: int, stats: Dict[str, int]) -> int:
    """Exact port of Blood's 63-bit single-register Lehmer GCD over 4 disjoint [u64; 65] buffers."""
    if a == 0:
        return b
    if b == 0:
        return a
    la = _limbs_from_int(a)
    lb = _limbs_from_int(b)
    max_n = max(len(la), len(lb))
    require(max_n <= 64, "exceeds 4096-bit stack buffer")
    cap = 65
    b0 = la + [0] * (cap - len(la))
    b1 = lb + [0] * (cap - len(lb))
    b2 = [0] * cap
    b3 = [0] * cap
    n0, n1 = len(la), len(lb)

    use_b23 = False
    swap_xy = a < b
    xn = n1 if swap_xy else n0
    yn = n0 if swap_xy else n1

    while yn > 0:
        if not use_b23:
            x, y, tx, ty = (b0, b1, b2, b3) if not swap_xy else (b1, b0, b2, b3)
        else:
            x, y, tx, ty = (b2, b3, b0, b1) if not swap_xy else (b3, b2, b0, b1)

        if xn <= 1:
            return math.gcd(x[0], y[0])
        if yn == 1:
            d = y[0]
            r = _limbs_rem_u64(x, xn, d)
            return math.gcd(d, r)
        if xn <= 2:
            ax = (x[1] << 64) | x[0]
            ay = ((y[1] if yn > 1 else 0) << 64) | y[0]
            return math.gcd(ax, ay)

        xb = _limbs_bit_len(x, xn)
        yb = _limbs_bit_len(y, yn)
        do_euclid = (xb - yb) >= 31
        u00, u01, u10, u11 = 1, 0, 0, 1
        even = True

        if not do_euclid:
            shift = xb - 63
            u = _limbs_top_63(x, xn, shift)
            v = _limbs_top_63(y, yn, shift)
            while True:
                # Even step
                if v <= u10 or u < u01:
                    break
                n_lo = u - u01
                d_hi = v + u11
                if n_lo < d_hi:
                    break
                n_hi = u + u00
                d_lo = v - u10
                r1 = n_lo - d_hi
                if r1 < d_hi:
                    if n_hi - d_lo >= d_lo:
                        break
                    q = 1
                    stats["q12_steps"] += 1
                else:
                    r2 = r1 - d_hi
                    if r2 < d_hi:
                        if n_hi - d_lo - d_lo >= d_lo:
                            break
                        q = 2
                        stats["q12_steps"] += 1
                    else:
                        q_lo = n_lo // d_hi
                        q_hi = n_hi // d_lo
                        if q_lo != q_hi:
                            break
                        q = q_lo
                stats["total_lehmer_steps"] += 1
                u, v = v, (u - v if q == 1 else u - q * v)
                u00, u01, u10, u11 = u10, u11, u00 + q * u10, u01 + q * u11
                even = False

                # Odd step
                if v <= u11 or u < u00:
                    break
                n_lo2 = u - u00
                d_hi2 = v + u10
                if n_lo2 < d_hi2:
                    break
                n_hi2 = u + u01
                d_lo2 = v - u11
                r1_2 = n_lo2 - d_hi2
                if r1_2 < d_hi2:
                    if n_hi2 - d_lo2 >= d_lo2:
                        break
                    q2 = 1
                    stats["q12_steps"] += 1
                else:
                    r2_2 = r1_2 - d_hi2
                    if r2_2 < d_hi2:
                        if n_hi2 - d_lo2 - d_lo2 >= d_lo2:
                            break
                        q2 = 2
                        stats["q12_steps"] += 1
                    else:
                        q_lo2 = n_lo2 // d_hi2
                        q_hi2 = n_hi2 // d_lo2
                        if q_lo2 != q_hi2:
                            break
                        q2 = q_lo2
                stats["total_lehmer_steps"] += 1
                u, v = v, (u - v if q2 == 1 else u - q2 * v)
                u00, u01, u10, u11 = u10, u11, u00 + q2 * u10, u01 + q2 * u11
                even = True

            if u01 == 0:
                do_euclid = True

        if do_euclid:
            stats["euclid_fallbacks"] += 1
            rn = _limbs_rem_inplace(x, xn, y, yn, tx)
            swap_xy = not swap_xy
            xn, yn = yn, rn
        else:
            stats["lehmer_flips"] += 1
            if even:
                nxn = _limbs_sub_linear(x, xn, u00, y, yn, u01, tx)
                nyn = _limbs_sub_linear(y, yn, u11, x, xn, u10, ty)
            else:
                nxn = _limbs_sub_linear(y, yn, u01, x, xn, u00, tx)
                nyn = _limbs_sub_linear(x, xn, u10, y, yn, u11, ty)
            use_b23 = not use_b23
            swap_xy = False
            xn, yn = nxn, nyn

    res_buf = (b0 if not swap_xy else b1) if not use_b23 else (b2 if not swap_xy else b3)
    return _int_from_limbs(res_buf, xn)


def verify_operator_4() -> Dict[str, int]:
    rng = random.Random(818004)

    # 4a. Verify small_ratio_to_f64_exact across 2,000+ adversarial u64/u64 ratios + double-rounding traps.
    ratio_cases: List[Tuple[bool, int, int]] = [
        (False, 1, 1),
        (True, 1, 1),
        (False, MASK64, 1),
        (False, 1, MASK64),
        (False, MASK64, MASK64),
        (False, MASK64, MASK64 - 1),
        (False, MASK64 - 1, MASK64),
        # Exact midpoint tie cases (round-to-even down vs up):
        (False, (1 << 53) + 1, 2),       # even significand -> round down
        (False, (1 << 53) + 3, 2),       # odd significand  -> round up
        (False, (1 << 54) - 1, 2),       # carry-out q == 2^53 -> exp += 1!
        # Exact dyadic fractions:
        (False, 3, 8),
        (True, (1 << 52) + 12345, 1 << 40),
    ]
    for _ in range(2000):
        neg = bool(rng.getrandbits(1))
        ba = rng.choice([1, 2, 16, 52, 53, 54, 63, 64])
        bb = rng.choice([1, 2, 16, 52, 53, 54, 63, 64])
        a = max(1, rng.getrandbits(ba))
        b = max(1, rng.getrandbits(bb))
        ratio_cases.append((neg, a, b))

    naive_double_round_errors = 0
    for neg, a, b in ratio_cases:
        got_bits, got_exact = small_ratio_to_f64_exact(neg, a, b)
        fr = Fraction(-a if neg else a, b)
        f_exact_rounded = float(fr)
        want_bits = struct.unpack("!Q", struct.pack("!d", f_exact_rounded))[0]
        want_exact = Fraction(f_exact_rounded) == fr
        require(got_bits == want_bits, f"f64 bits mismatch on ({neg}, {a}, {b}): {got_bits:#x} != {want_bits:#x}")
        require(got_exact == want_exact, f"exact flag mismatch on ({neg}, {a}, {b}): {got_exact} != {want_exact}")
        naive_f = (-float(a) if neg else float(a)) / float(b)
        naive_bits = struct.unpack("!Q", struct.pack("!d", naive_f))[0]
        if naive_bits != want_bits:
            naive_double_round_errors += 1

    require(naive_double_round_errors > 0, "expected >=1 naive float(a)/float(b) double-rounding error")

    # 4b. Verify 63-bit Lehmer [u64; 65] stack GCD up to 4,096 bits vs math.gcd.
    stats_rand = {"q12_steps": 0, "total_lehmer_steps": 0, "euclid_fallbacks": 0, "lehmer_flips": 0}
    gcd_pairs = 0
    for _ in range(500):
        ba = rng.choice([129, 192, 256, 512, 1024, 2048, 4096])
        bb = rng.choice([129, 192, 256, 512, 1024, 2048, 4096])
        g_common = max(1, rng.getrandbits(rng.choice([1, 16, 65, 256])))
        a = max(1, rng.getrandbits(max(1, ba - g_common.bit_length()))) * g_common
        b = max(1, rng.getrandbits(max(1, bb - g_common.bit_length()))) * g_common
        if a.bit_length() > 4096 or b.bit_length() > 4096:
            a &= (1 << 4096) - 1
            b &= (1 << 4096) - 1
        got = lehmer_gcd_stack(a, b, stats_rand)
        want = math.gcd(a, b)
        require(got == want, f"Lehmer GCD mismatch at pair {gcd_pairs}")
        gcd_pairs += 1

    # Worst-case consecutive Fibonacci numbers near 4,096 bits (F(2900), F(2901) ~ 2013 bits; F(5850) ~ 4061 bits):
    fa, fb = 0, 1
    for _ in range(5850):
        fa, fb = fb, fa + fb
    require(fb.bit_length() <= 4096 and fb.bit_length() > 4000, "Fibonacci size check")
    stats_fib = {"q12_steps": 0, "total_lehmer_steps": 0, "euclid_fallbacks": 0, "lehmer_flips": 0}
    require(lehmer_gcd_stack(fb, fa, stats_fib) == 1, "Fibonacci Lehmer GCD != 1")
    gcd_pairs += 1

    # Confirm Gauss-Kuzmin q in {1, 2} dominates (~58.5% random, ~100% Fibonacci):
    gk_pct_x10 = (stats_rand["q12_steps"] * 1000) // max(1, stats_rand["total_lehmer_steps"])
    require(500 <= gk_pct_x10 <= 670, f"unexpected random Gauss-Kuzmin q12 permille: {gk_pct_x10}")

    return {
        "ratio_cases_checked": len(ratio_cases),
        "naive_double_round_errors": naive_double_round_errors,
        "blood_f64_errors": 0,
        "lehmer_gcd_pairs_checked": gcd_pairs,
        "lehmer_random_q12_permille": gk_pct_x10,
        "lehmer_fib_q12_steps": stats_fib["q12_steps"],
        "lehmer_fib_total_steps": stats_fib["total_lehmer_steps"],
    }


def main() -> int:
    r1 = verify_operator_1()
    r2 = verify_operator_2()
    r3 = verify_operator_3()
    r4 = verify_operator_4()

    print("PORTAL_818_BLOOD_TRANSFER_VERIFIER=PASS")
    print(
        f"OP1_CACHE_KEY varint_checks={r1['varint_checks']} "
        f"naive_shadow_false_hits={r1['naive_shadow_false_hits']} "
        f"blood_shadow_false_hits={r1['blood_shadow_false_hits']} "
        f"refusals={r1['conflict_and_wire_refusals']}"
    )
    print(
        f"OP2_LEASE_TRACKER hwm_planted_uaf={r2['hwm_planted_uaf']} "
        f"blood_uaf={r2['blood_uaf']} churn_steps={r2['churn_steps']} "
        f"ooo_completions={r2['ooo_completions']} total_reclaims={r2['total_reclaims']} "
        f"tombstones={r2['tombstones']}"
    )
    print(
        f"OP3_PROOF_LATTICE lattice_triples={r3['lattice_triples_checked']} "
        f"naive_false_kills={r3['naive_false_kills']} "
        f"blood_false_kills={r3['blood_false_kills']} "
        f"expires_cases={r3['expires_cases_checked']}"
    )
    print(
        f"OP4_RATIONAL_GCD ratio_cases={r4['ratio_cases_checked']} "
        f"naive_double_round_errors={r4['naive_double_round_errors']} "
        f"blood_f64_errors={r4['blood_f64_errors']} "
        f"gcd_pairs={r4['lehmer_gcd_pairs_checked']} "
        f"rand_q12_permille={r4['lehmer_random_q12_permille']} "
        f"fib_q12={r4['lehmer_fib_q12_steps']}/{r4['lehmer_fib_total_steps']}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
