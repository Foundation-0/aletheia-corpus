#!/usr/bin/env python3
"""Track S118 (HoloSphere-Razor): Closed-Loop 30 kHz Self-Healing SU(2) Silicon Controller.

Fuses four verified Aletheia/HoloSphere/SiliSense primitives into one pure-stdlib,
exact-rational (int / Fraction) closed-loop specification and executable simulator:

1. Track S117 inline [16, 11, 4] A_16 Block-H4 LSB SECDED (`j = (s >> 1) & 0xF`) +
   cacheline-aligned 64 B `.sys` BER canary (`razor_abi_4byte_sys.h`), sampling
   physical bit-flips at 30 kHz (33.33 us/tok) vs 10 Hz GA104M NVML ZOH (3,000x faster)
   with ZERO PCIe atomic writes on clean cycles.
2. Three-tier exact-Q self-healing state machine:
   - Tier 0 (Nominal / Razor Margin Hunting): zero faults + SiliSense OP1/OP2/OP3 +
     5-gate pure-Fraction anti-Goodhart ratchet healthy -> bounded margin/power descent.
   - Tier 1 (1-bit LSB SEC): inline heal BEFORE IMMA.16832 (0 LSB numerical error) +
     immediate margin step-up 3,000x faster than NVML.
   - Tier 2 (2-bit LSB DED or upper-bit non-LSB canary): Weft 16 B Pi_{t_0} rollback
     snapping SU(2) holonomy U_t + S_fast back to last clean C=32 boundary (eliminating
     W10-OBS-43 infinite-half-life right-coset poisoning) + margin increase + chunk replay.
3. Bit-identical wire compatibility with `Moissanite-Labs/silisense` (`HoloSphereStepProfile`
   matching `silisense/holosphere_bridge.py` & `holosphere/telemetry.py` `profile_sha256()`)
   and exact-Q `FiveGateAntiGoodhartRatchet`.
4. Honest Law-4/Law-5 upper-bit boundary: bits 1..3 of A_16 nibbles lie outside the
   [16, 11, 4] LSB parity span; closed via dual-channel block CRC-16-CCITT (non_lsb_canary).

Strictly CPU-only, pure Python stdlib, zero floats on the exact trust path, zero bare
asserts, and zero hardware/sensor device opens.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass
from fractions import Fraction
import hashlib
import json
import math
import struct
from typing import Any, Mapping, Sequence

CANARY64_STRUCT = struct.Struct("<16I")
CANARY64_BYTES = 64
U32_MAX = (1 << 32) - 1
CHUNK_TOKENS = 32
PI_ROLLBACK_BYTES = 16

TUNING_PROFILE_SCHEMA = "holosphere.tuning_profile.v1"
VALID_TUNING_BACKENDS = frozenset({"auto", "cuda_sm86", "triton", "torch_cpu"})
VALID_BLOCK_TS = frozenset({32, 64, 128, 256})
MAX_COOLDOWN_MS_Q = Fraction(60_000, 1)
MAX_TOKEN_DIM = 1_000_000_000

# [16, 11, 4] Extended Hamming layout matching Track S117 CUDA `a16_secded_syndrome`
PARITY_POSITIONS = (0, 1, 2, 4, 8)
DATA_POSITIONS = (3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15)

# Exact rational sampling periods (OBS-S115-01 vs Track S117 30 kHz decode)
NVML_ZOH_PERIOD_US_Q = Fraction(100_000, 1)  # 100 ms = 10 Hz
RAZOR_BER_PERIOD_US_Q = Fraction(100, 3)     # 33.333... us/tok = 30 kHz
DELAY_BW_LIMIT_Q = Fraction(1, 6)            # f * tau < 1/6


class RazorError(ValueError):
    """Typed fail-closed error for Track S118 HoloSphere-Razor invariants."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise RazorError(code, message)


def _req_int(val: Any, name: str, code: str) -> int:
    require_ok(
        isinstance(val, int) and not isinstance(val, bool),
        code,
        f"{name} must be int (not bool), got {type(val).__name__}",
    )
    return int(val)


def _req_u32(val: Any, name: str, code: str) -> int:
    iv = _req_int(val, name, code)
    require_ok(0 <= iv <= U32_MAX, code, f"{name} out of uint32 bounds: {iv}")
    return iv


def _req_fraction(val: Any, name: str, code: str) -> Fraction:
    require_ok(
        isinstance(val, Fraction),
        code,
        f"{name} must be exact Fraction (zero floats on trust path), got {type(val).__name__}",
    )
    return val


def _req_str(val: Any, name: str, code: str) -> str:
    require_ok(isinstance(val, str), code, f"{name} must be str, got {type(val).__name__}")
    return val


def _frac_str(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}"


# ---------------------------------------------------------------------------
# 1. Exact [16, 11, 4] Extended Hamming LSB SECDED + Upper-Bit CRC-16-CCITT
# ---------------------------------------------------------------------------

def a16_secded_syndrome(w16: int) -> int:
    """Exact 5-bit [16, 11, 4] syndrome matching `holosphere_h256_chunk32_sm86.cu`."""
    word = _req_int(w16, "w16", "ERR_A16_WORD")
    require_ok(0 <= word <= 0xFFFF, "ERR_A16_WORD", f"w16 must lie in [0, 0xFFFF], got {word}")
    p0 = word.bit_count() & 1
    p1 = (word & 0xAAAA).bit_count() & 1
    p2 = (word & 0xCCCC).bit_count() & 1
    p3 = (word & 0xF0F0).bit_count() & 1
    p4 = (word & 0xFF00).bit_count() & 1
    return p0 | (p1 << 1) | (p2 << 2) | (p3 << 3) | (p4 << 4)


def a16_encode_lsb16(data11: int) -> int:
    """Encode 11 data bits (0..2047) into a 16-bit [16, 11, 4] codeword (syndrome == 0)."""
    payload = _req_int(data11, "data11", "ERR_A16_DATA11")
    require_ok(0 <= payload <= 0x7FF, "ERR_A16_DATA11", f"data11 must lie in [0, 2047], got {payload}")
    w16 = 0
    for bit_idx, pos in enumerate(DATA_POSITIONS):
        if (payload >> bit_idx) & 1:
            w16 |= 1 << pos
    if (w16 & 0xAAAA).bit_count() & 1:
        w16 |= 1 << 1
    if (w16 & 0xCCCC).bit_count() & 1:
        w16 |= 1 << 2
    if (w16 & 0xF0F0).bit_count() & 1:
        w16 |= 1 << 4
    if (w16 & 0xFF00).bit_count() & 1:
        w16 |= 1 << 8
    if w16.bit_count() & 1:
        w16 |= 1 << 0
    return w16


def a16_secded_classify(syndrome: int) -> tuple[str, int | None]:
    """Classify 5-bit syndrome -> ('CLEAN', None) | ('SEC', lane_j) | ('DED', None)."""
    s = _req_int(syndrome, "syndrome", "ERR_A16_SYND")
    require_ok(0 <= s <= 0x1F, "ERR_A16_SYND", f"syndrome out of 5-bit range: {s}")
    if s == 0:
        return ("CLEAN", None)
    if (s & 1) == 1:
        return ("SEC", (s >> 1) & 0xF)
    return ("DED", None)


def _validate_nibbles16(nibbles_16: Sequence[int]) -> list[int]:
    require_ok(len(nibbles_16) == 16, "ERR_NIBBLE_LEN", f"Expected 16 nibbles, got {len(nibbles_16)}")
    out: list[int] = []
    for idx, val in enumerate(nibbles_16):
        iv = _req_int(val, f"nibbles_16[{idx}]", "ERR_NIBBLE_VAL")
        require_ok(-8 <= iv <= 7, "ERR_NIBBLE_VAL", f"Nibble[{idx}]={iv} outside signed 4-bit [-8, 7]")
        out.append(iv)
    return out


def block_crc16_ccitt(nibbles_16: Sequence[int]) -> int:
    """Exact 16-bit CRC-CCITT (poly 0x1021) over all 4 bits x 16 nibbles (closes bits 1..3)."""
    nibs = _validate_nibbles16(nibbles_16)
    packed_bytes = bytes((((nibs[2 * i] & 0xF) << 4) | (nibs[2 * i + 1] & 0xF)) for i in range(8))
    crc = 0xFFFF
    for byte in packed_bytes:
        crc ^= byte << 8
        for _ in range(8):
            if crc & 0x8000:
                crc = ((crc << 1) ^ 0x1021) & 0xFFFF
            else:
                crc = (crc << 1) & 0xFFFF
    return crc


def a16_inline_secded_step(
    nibbles_16: Sequence[int],
    *,
    expected_crc16: int | None = None,
) -> dict[str, Any]:
    """Run inline [16, 11, 4] LSB SECDED (+ optional dual-channel upper-bit CRC-16 canary).

    - Tier 1 SEC (`synd != 0, parity == 1`): flips lane `j = (synd >> 1) & 0xF` LSB BEFORE
      IMMA.16832 (0 numerical error on LSBs!) and increments `sec_delta = 1`.
    - Tier 2 DED (`synd != 0, parity == 0`): does NOT miscorrect; sets `ded_delta = 1`.
    - Upper-bit extension: if `expected_crc16` is provided, checks post-SEC nibbles against
      `expected_crc16`; mismatch trips `non_lsb_delta = 1` (Tier 2 rollback!).
    """
    nibs = _validate_nibbles16(nibbles_16)
    w16 = 0
    for lane, val in enumerate(nibs):
        if val & 1:
            w16 |= 1 << lane
    synd = a16_secded_syndrome(w16)
    kind, fixed_lane = a16_secded_classify(synd)

    healed = list(nibs)
    sec_delta = 0
    ded_delta = 0
    if kind == "SEC" and fixed_lane is not None:
        healed[fixed_lane] = healed[fixed_lane] ^ 1  # stays in signed [-8, 7] identically to 4-bit LSB flip
        sec_delta = 1
    elif kind == "DED":
        ded_delta = 1

    non_lsb_delta = 0
    if expected_crc16 is not None:
        exp_c = _req_int(expected_crc16, "expected_crc16", "ERR_BAD_CRC16")
        require_ok(0 <= exp_c <= 0xFFFF, "ERR_BAD_CRC16", f"expected_crc16 out of range: {exp_c}")
        if ded_delta == 0 and block_crc16_ccitt(healed) != exp_c:
            non_lsb_delta = 1

    return {
        "status": "NON_LSB_FAULT" if non_lsb_delta else kind,
        "syndrome": synd,
        "fixed_lane": fixed_lane,
        "healed_nibbles": tuple(healed),
        "sec_delta": sec_delta,
        "ded_delta": ded_delta,
        "non_lsb_delta": non_lsb_delta,
        "pcie_atomic_writes": 0 if (sec_delta == 0 and ded_delta == 0 and non_lsb_delta == 0) else 1,
    }


def inject_nibble_bit_flip(nibbles_16: Sequence[int], lane: int, bit_pos: int) -> tuple[int, ...]:
    """Flip exact bit `bit_pos` (0..3) of signed 4-bit nibble at `lane` (0..15)."""
    nibs = _validate_nibbles16(nibbles_16)
    ln = _req_int(lane, "lane", "ERR_FLIP_LANE")
    bp = _req_int(bit_pos, "bit_pos", "ERR_FLIP_BIT")
    require_ok(0 <= ln <= 15, "ERR_FLIP_LANE", f"lane must be in 0..15, got {ln}")
    require_ok(0 <= bp <= 3, "ERR_FLIP_BIT", f"bit_pos must be in 0..3, got {bp}")
    raw4 = (nibs[ln] & 0xF) ^ (1 << bp)
    signed4 = raw4 - 16 if raw4 >= 8 else raw4
    nibs[ln] = signed4
    return tuple(nibs)


# ---------------------------------------------------------------------------
# 2. Cacheline-Aligned 64 B D2H .sys Canary Wire Struct (`razor_abi_4byte_sys.h`)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class RazorCanary64:
    """Exact 64-byte `<16I>` mirror of `HoloSphereRazorCanary64` in `razor_abi_4byte_sys.h`."""

    sec_count_u32: int = 0
    ded_count_u32: int = 0
    epoch_u32: int = 0
    rollback_token_u32: int = 0
    non_lsb_canary_u32: int = 0
    last_syndrome_u32: int = 0
    reserved_u32: tuple[int, ...] = (0,) * 10

    def __post_init__(self) -> None:
        self.validate()

    def validate(self) -> None:
        _req_u32(self.sec_count_u32, "sec_count_u32", "ERR_CANARY_U32")
        _req_u32(self.ded_count_u32, "ded_count_u32", "ERR_CANARY_U32")
        _req_u32(self.epoch_u32, "epoch_u32", "ERR_CANARY_U32")
        _req_u32(self.rollback_token_u32, "rollback_token_u32", "ERR_CANARY_U32")
        _req_u32(self.non_lsb_canary_u32, "non_lsb_canary_u32", "ERR_CANARY_U32")
        _req_u32(self.last_syndrome_u32, "last_syndrome_u32", "ERR_CANARY_U32")
        require_ok(
            isinstance(self.reserved_u32, tuple) and len(self.reserved_u32) == 10,
            "ERR_CANARY_PAD",
            "reserved_u32 must be a 10-element zero tuple",
        )
        for idx, v in enumerate(self.reserved_u32):
            iv = _req_u32(v, f"reserved_u32[{idx}]", "ERR_CANARY_PAD")
            require_ok(iv == 0, "ERR_CANARY_PAD", f"reserved_u32[{idx}] must be 0, got {iv}")

    def to_bytes(self) -> bytes:
        self.validate()
        return CANARY64_STRUCT.pack(
            self.sec_count_u32,
            self.ded_count_u32,
            self.epoch_u32,
            self.rollback_token_u32,
            self.non_lsb_canary_u32,
            self.last_syndrome_u32,
            *self.reserved_u32,
        )

    @classmethod
    def from_bytes(cls, buf: bytes | bytearray | memoryview) -> "RazorCanary64":
        raw = bytes(buf)
        require_ok(len(raw) == CANARY64_BYTES, "ERR_CANARY_LEN", f"Expected 64 B, got {len(raw)} B")
        words = CANARY64_STRUCT.unpack(raw)
        return cls(
            sec_count_u32=words[0],
            ded_count_u32=words[1],
            epoch_u32=words[2],
            rollback_token_u32=words[3],
            non_lsb_canary_u32=words[4],
            last_syndrome_u32=words[5],
            reserved_u32=tuple(words[6:]),
        )

    def canary_sha256(self) -> str:
        self.validate()
        payload = {
            "canon": "zone-canon-v0",
            "ded_count_u32": self.ded_count_u32,
            "epoch_u32": self.epoch_u32,
            "last_syndrome_u32": self.last_syndrome_u32,
            "non_lsb_canary_u32": self.non_lsb_canary_u32,
            "rollback_token_u32": self.rollback_token_u32,
            "sec_count_u32": self.sec_count_u32,
        }
        return hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("ascii")).hexdigest()


# ---------------------------------------------------------------------------
# 3. Exact-Q SU(2) Holonomy & Weft 16 B Pi_{t_0} Chunk-32 Rollback Engine
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class QuatQ:
    """Exact rational quaternion in Q^4 (zero IEEE-754 floats)."""

    w: Fraction
    x: Fraction
    y: Fraction
    z: Fraction

    def __post_init__(self) -> None:
        _req_fraction(self.w, "w", "ERR_QUAT_Q")
        _req_fraction(self.x, "x", "ERR_QUAT_Q")
        _req_fraction(self.y, "y", "ERR_QUAT_Q")
        _req_fraction(self.z, "z", "ERR_QUAT_Q")

    def norm_sq(self) -> Fraction:
        return self.w * self.w + self.x * self.x + self.y * self.y + self.z * self.z

    def conj(self) -> "QuatQ":
        return QuatQ(self.w, -self.x, -self.y, -self.z)

    def mul(self, other: "QuatQ") -> "QuatQ":
        require_ok(isinstance(other, QuatQ), "ERR_QUAT_TYPE", "Expected QuatQ")
        return QuatQ(
            self.w * other.w - self.x * other.x - self.y * other.y - self.z * other.z,
            self.w * other.x + self.x * other.w + self.y * other.z - self.z * other.y,
            self.w * other.y - self.x * other.z + self.y * other.w + self.z * other.x,
            self.w * other.z + self.x * other.y - self.y * other.x + self.z * other.w,
        )

    def diff_norm_sq(self, other: "QuatQ") -> Fraction:
        require_ok(isinstance(other, QuatQ), "ERR_QUAT_TYPE", "Expected QuatQ")
        return (
            (self.w - other.w) ** 2
            + (self.x - other.x) ** 2
            + (self.y - other.y) ** 2
            + (self.z - other.z) ** 2
        )


QUAT_IDENTITY = QuatQ(Fraction(1), Fraction(0), Fraction(0), Fraction(0))


def cayley_su2_q(wx: Fraction, wy: Fraction, wz: Fraction) -> QuatQ:
    """Exact rational trig-free Cayley map Q^3 -> S^3 subset Q^4 (norm_sq == 1 identically)."""
    _req_fraction(wx, "wx", "ERR_CAYLEY_Q")
    _req_fraction(wy, "wy", "ERR_CAYLEY_Q")
    _req_fraction(wz, "wz", "ERR_CAYLEY_Q")
    n2 = wx * wx + wy * wy + wz * wz
    den = Fraction(1) + n2
    return QuatQ((Fraction(1) - n2) / den, (Fraction(2) * wx) / den, (Fraction(2) * wy) / den, (Fraction(2) * wz) / den)


class WeftHolonomyRollbackBuffer:
    """Chunk-32 checkpointing with 16 B Pi_{t_0} rollback curing W10-OBS-43 right-coset poisoning."""

    def __init__(self, chunk_size: int = CHUNK_TOKENS) -> None:
        cs = _req_int(chunk_size, "chunk_size", "ERR_CHUNK_SIZE")
        require_ok(cs >= 1, "ERR_CHUNK_SIZE", "chunk_size must be >= 1")
        self.chunk_size = cs
        self.token_idx: int = 0
        self.u_state: QuatQ = QUAT_IDENTITY
        self.s_fast_acc: Fraction = Fraction(0)
        self.ckpt_token_idx: int = 0
        self.ckpt_pi_t0: QuatQ = QUAT_IDENTITY
        self.ckpt_s_fast_acc: Fraction = Fraction(0)
        self.rollback_count: int = 0

    def step_token(
        self,
        wx: Fraction,
        wy: Fraction,
        wz: Fraction,
        s_delta: Fraction,
        *,
        corrupt_delta: QuatQ | None = None,
    ) -> QuatQ:
        """Advance holonomy U_{t+1} = U_t * cayley_su2_q(w_t), committing clean chunk checkpoints."""
        _req_fraction(s_delta, "s_delta", "ERR_SFAST_Q")
        if self.token_idx % self.chunk_size == 0:
            self.ckpt_token_idx = self.token_idx
            self.ckpt_pi_t0 = self.u_state
            self.ckpt_s_fast_acc = self.s_fast_acc
        dq = cayley_su2_q(wx, wy, wz)
        if corrupt_delta is not None:
            require_ok(isinstance(corrupt_delta, QuatQ), "ERR_CORRUPT_Q", "corrupt_delta must be QuatQ")
            dq = dq.mul(corrupt_delta)
        self.u_state = self.u_state.mul(dq)
        self.s_fast_acc = self.s_fast_acc + s_delta
        self.token_idx += 1
        return self.u_state

    def rollback_to_last_clean_chunk(self) -> dict[str, Any]:
        """Execute 16 B Pi_{t_0} O(1) rollback snapping U_t and S_fast to last C=32 boundary."""
        rewound_tokens = self.token_idx - self.ckpt_token_idx
        self.token_idx = self.ckpt_token_idx
        self.u_state = self.ckpt_pi_t0
        self.s_fast_acc = self.ckpt_s_fast_acc
        self.rollback_count += 1
        return {
            "rollback_token_u32": self.ckpt_token_idx,
            "rewound_tokens": rewound_tokens,
            "rollback_state_bytes": PI_ROLLBACK_BYTES,
            "rollback_count": self.rollback_count,
        }


# ---------------------------------------------------------------------------
# 4. Canonical HoloSphereStepProfile (Exact Wire Parity w/ silisense & holosphere)
# ---------------------------------------------------------------------------

def _canonical_wire_float(val: Any, name: str, code: str) -> float:
    require_ok(
        isinstance(val, (int, float, Fraction)) and not isinstance(val, bool),
        code,
        f"{name} must be numeric (not bool), got {type(val).__name__}",
    )
    fv = float(val)
    require_ok(math.isfinite(fv), code, f"{name} must be finite")
    return 0.0 if fv == 0.0 else fv


@dataclass(frozen=True)
class HoloSphereStepProfile:
    """Bit-identical wire mirror of `silisense.holosphere_bridge.HoloSphereTuningProfile`."""

    backend: str = "auto"
    block_t: int = 128
    microbatch_size: int | None = None
    inter_step_cooldown_ms: float = 0.0
    r_loops_override: int | None = None
    schema: str = TUNING_PROFILE_SCHEMA

    def __post_init__(self) -> None:
        object.__setattr__(self, "schema", _req_str(self.schema, "schema", "TUNE_SCHEMA"))
        object.__setattr__(self, "backend", _req_str(self.backend, "backend", "TUNE_BACKEND"))
        object.__setattr__(self, "block_t", _req_int(self.block_t, "block_t", "TUNE_BLOCKT"))
        if self.microbatch_size is not None:
            object.__setattr__(self, "microbatch_size", _req_int(self.microbatch_size, "microbatch_size", "TUNE_MBS"))
        object.__setattr__(
            self,
            "inter_step_cooldown_ms",
            _canonical_wire_float(self.inter_step_cooldown_ms, "inter_step_cooldown_ms", "TUNE_COOLDOWN"),
        )
        if self.r_loops_override is not None:
            object.__setattr__(self, "r_loops_override", _req_int(self.r_loops_override, "r_loops_override", "TUNE_RLOOPS"))
        self.validate()

    def validate(self) -> None:
        require_ok(self.schema == TUNING_PROFILE_SCHEMA, "TUNE_SCHEMA", f"Unexpected schema {self.schema!r}")
        require_ok(self.backend in VALID_TUNING_BACKENDS, "TUNE_BACKEND", f"Unsupported backend {self.backend!r}")
        require_ok(self.block_t in VALID_BLOCK_TS, "TUNE_BLOCKT", f"Unsupported block_t {self.block_t}")
        if self.microbatch_size is not None:
            require_ok(1 <= self.microbatch_size <= MAX_TOKEN_DIM, "TUNE_MBS", "microbatch_size out of range")
        require_ok(
            0.0 <= self.inter_step_cooldown_ms <= float(MAX_COOLDOWN_MS_Q),
            "TUNE_COOLDOWN",
            f"Cooldown out of range: {self.inter_step_cooldown_ms}",
        )
        if self.r_loops_override is not None:
            require_ok(1 <= self.r_loops_override <= 65536, "TUNE_RLOOPS", "r_loops_override out of range")

    def to_dict(self) -> dict[str, Any]:
        self.validate()
        return asdict(self)

    def to_json(self) -> str:
        return json.dumps(self.to_dict(), sort_keys=True, separators=(",", ":"), ensure_ascii=True)

    def profile_sha256(self) -> str:
        return hashlib.sha256(self.to_json().encode("ascii")).hexdigest()

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> "HoloSphereStepProfile":
        require_ok(isinstance(data, Mapping), "TUNE_PAYLOAD", "Expected mapping")
        allowed = {"schema", "backend", "block_t", "microbatch_size", "inter_step_cooldown_ms", "r_loops_override"}
        extra = set(data.keys()) - allowed
        require_ok(not extra, "TUNE_FIELDS", f"Unexpected fields: {sorted(extra)}")
        return cls(
            backend=data.get("backend", "auto"),
            block_t=data.get("block_t", 128),
            microbatch_size=data.get("microbatch_size", None),
            inter_step_cooldown_ms=data.get("inter_step_cooldown_ms", 0.0),
            r_loops_override=data.get("r_loops_override", None),
            schema=data.get("schema", TUNING_PROFILE_SCHEMA),
        )


# ---------------------------------------------------------------------------
# 5. Pure-Fraction 5-Gate Anti-Goodhart Ratchet & SiliSense OP1/OP2/OP3 Gate
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class ExactPreAdaptationLatch:
    """Exact-Q Contract-4 Pre-Adaptation Projection Latch (zero floats)."""

    op1_leverage_q: Fraction
    op2_phi_asym_q: Fraction
    op3_neg_inertia: int
    mean_gpu_w_q: Fraction

    def __post_init__(self) -> None:
        _req_fraction(self.op1_leverage_q, "op1_leverage_q", "ERR_LATCH_Q")
        _req_fraction(self.op2_phi_asym_q, "op2_phi_asym_q", "ERR_LATCH_Q")
        ni = _req_int(self.op3_neg_inertia, "op3_neg_inertia", "ERR_LATCH_INT")
        require_ok(0 <= ni <= 3, "ERR_LATCH_INT", f"op3_neg_inertia must be in 0..3, got {ni}")
        mw = _req_fraction(self.mean_gpu_w_q, "mean_gpu_w_q", "ERR_LATCH_Q")
        require_ok(mw > 0, "ERR_LATCH_POS", "mean_gpu_w_q must be > 0")

    def latch_sha256(self) -> str:
        payload = {
            "canon": "zone-canon-v0",
            "mean_gpu_w_q": _frac_str(self.mean_gpu_w_q),
            "op1_leverage_q": _frac_str(self.op1_leverage_q),
            "op2_phi_asym_q": _frac_str(self.op2_phi_asym_q),
            "op3_neg_inertia": self.op3_neg_inertia,
        }
        return hashlib.sha256(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("ascii")).hexdigest()


class FiveGateAntiGoodhartRatchetQ:
    """Pure-Fraction 5-gate anti-Goodhart ratchet (exact mirror of `silisense.autotuner`)."""

    def __init__(
        self,
        *,
        min_edp_rel_gain_q: Fraction = Fraction(1, 50),
        max_tail_drift_q: Fraction = Fraction(1, 10),
        max_shock_z_q: Fraction = Fraction(7, 2),
    ) -> None:
        self.min_edp_rel_gain_q = _req_fraction(min_edp_rel_gain_q, "min_edp_rel_gain_q", "ERR_RATCHET_Q")
        self.max_tail_drift_q = _req_fraction(max_tail_drift_q, "max_tail_drift_q", "ERR_RATCHET_Q")
        self.max_shock_z_q = _req_fraction(max_shock_z_q, "max_shock_z_q", "ERR_RATCHET_Q")

    def evaluate(
        self,
        *,
        base_effective_tokens: int,
        cand_effective_tokens: int,
        base_edp_q: Fraction,
        cand_edp_q: Fraction,
        base_throttle_frac_q: Fraction,
        cand_throttle_frac_q: Fraction,
        cand_edp_head_q: Fraction,
        cand_edp_tail_q: Fraction,
        pre_adapt_latch_sha256: str,
        cand_max_shock_z_q: Fraction,
        expected_latch: Any,
    ) -> dict[str, Any]:
        bt = _req_int(base_effective_tokens, "base_effective_tokens", "ERR_RATCHET_INT")
        ct = _req_int(cand_effective_tokens, "cand_effective_tokens", "ERR_RATCHET_INT")
        for nm, qv in (
            ("base_edp_q", base_edp_q),
            ("cand_edp_q", cand_edp_q),
            ("base_throttle_frac_q", base_throttle_frac_q),
            ("cand_throttle_frac_q", cand_throttle_frac_q),
            ("cand_edp_head_q", cand_edp_head_q),
            ("cand_edp_tail_q", cand_edp_tail_q),
            ("cand_max_shock_z_q", cand_max_shock_z_q),
        ):
            _req_fraction(qv, nm, "ERR_RATCHET_NON_EXACT")
        require_ok(base_edp_q > 0 and cand_edp_q > 0 and cand_edp_head_q > 0, "ERR_RATCHET_POS", "EDP values must be > 0")
        require_ok(
            expected_latch is not None and callable(getattr(expected_latch, "latch_sha256", None)),
            "ERR_RATCHET_LATCH_REQUIRED",
            "expected_latch with latch_sha256() is required",
        )
        g1_cs08 = bt == ct and ct > 0
        rel_gain_q = (base_edp_q - cand_edp_q) / base_edp_q
        g2_edp = rel_gain_q >= self.min_edp_rel_gain_q
        tail_drift_q = (cand_edp_tail_q - cand_edp_head_q) / cand_edp_head_q
        g3_thermal = tail_drift_q <= self.max_tail_drift_q and cand_throttle_frac_q <= base_throttle_frac_q
        recomputed_sha = expected_latch.latch_sha256()
        g4_latch = (
            isinstance(pre_adapt_latch_sha256, str)
            and len(pre_adapt_latch_sha256) == 64
            and pre_adapt_latch_sha256 == recomputed_sha
        )
        g5_shock = cand_max_shock_z_q <= self.max_shock_z_q
        accepted = g1_cs08 and g2_edp and g3_thermal and g4_latch and g5_shock
        return {
            "accepted": accepted,
            "gates": {
                "G1_CS08_effective_batch_parity": g1_cs08,
                "G2_sustained_edp_gain": g2_edp,
                "G3_no_thermal_or_throttle_gaming": g3_thermal,
                "G4_pre_adaptation_latch_pinned": g4_latch,
                "G5_quotient_fork_shock_ceiling": g5_shock,
            },
            "edp_rel_gain_exact_q": _frac_str(rel_gain_q),
            "tail_drift_exact_q": _frac_str(tail_drift_q),
        }


@dataclass(frozen=True)
class SiliSenseHealthSnapshotQ:
    """Exact-Q SiliSense OP1/OP2/OP3 + 5-gate anti-Goodhart health verdict."""

    op1_leverage_q: Fraction
    op2_phi_asym_q: Fraction
    op3_neg_inertia: int
    ratchet_accepted: bool

    def __post_init__(self) -> None:
        lv = _req_fraction(self.op1_leverage_q, "op1_leverage_q", "ERR_HEALTH_Q")
        ph = _req_fraction(self.op2_phi_asym_q, "op2_phi_asym_q", "ERR_HEALTH_Q")
        require_ok(Fraction(0) <= lv <= Fraction(1), "ERR_HEALTH_RANGE", "op1_leverage_q must lie in [0, 1]")
        require_ok(Fraction(0) <= ph <= Fraction(1), "ERR_HEALTH_RANGE", "op2_phi_asym_q must lie in [0, 1]")
        ni = _req_int(self.op3_neg_inertia, "op3_neg_inertia", "ERR_HEALTH_INT")
        require_ok(0 <= ni <= 3, "ERR_HEALTH_RANGE", "op3_neg_inertia must lie in 0..3")
        require_ok(isinstance(self.ratchet_accepted, bool), "ERR_HEALTH_BOOL", "ratchet_accepted must be bool")


# ---------------------------------------------------------------------------
# 6. Three-Tier Exact-Q HoloSphere-Razor Closed-Loop Controller
# ---------------------------------------------------------------------------

def compare_nvml_vs_razor_latency_q(
    nvml_period_us_q: Fraction = NVML_ZOH_PERIOD_US_Q,
    razor_period_us_q: Fraction = RAZOR_BER_PERIOD_US_Q,
) -> dict[str, Any]:
    """Exact rational comparison of 10 Hz GA104M NVML ZOH vs 30 kHz .sys BER canary."""
    tn = _req_fraction(nvml_period_us_q, "nvml_period_us_q", "ERR_LATENCY_Q")
    tr = _req_fraction(razor_period_us_q, "razor_period_us_q", "ERR_LATENCY_Q")
    require_ok(tn > 0 and tr > 0, "ERR_LATENCY_POS", "Periods must be > 0")
    speedup_q = tn / tr
    nvml_hz_q = Fraction(1_000_000, 1) / tn
    razor_hz_q = Fraction(1_000_000, 1) / tr
    nvml_max_ctrl_hz_q = nvml_hz_q * DELAY_BW_LIMIT_Q
    razor_max_ctrl_hz_q = razor_hz_q * DELAY_BW_LIMIT_Q
    blind_tokens_nvml_q = tn / tr
    return {
        "nvml_period_us_q": _frac_str(tn),
        "razor_period_us_q": _frac_str(tr),
        "detection_speedup_exact_q": _frac_str(speedup_q),
        "nvml_sample_hz_q": _frac_str(nvml_hz_q),
        "razor_sample_hz_q": _frac_str(razor_hz_q),
        "nvml_max_stable_ctrl_hz_q": _frac_str(nvml_max_ctrl_hz_q),
        "razor_max_stable_ctrl_hz_q": _frac_str(razor_max_ctrl_hz_q),
        "worst_case_blind_tokens_nvml_q": _frac_str(blind_tokens_nvml_q),
        "worst_case_blind_tokens_razor_q": "1/1",
    }


class HoloSphereRazorController:
    """Three-tier exact-Q closed-loop self-healing Razor controller (zero floats on trust path)."""

    def __init__(
        self,
        *,
        base_profile: HoloSphereStepProfile | None = None,
        initial_margin_mv_q: Fraction = Fraction(40, 1),
        min_margin_mv_q: Fraction = Fraction(0, 1),
        max_margin_mv_q: Fraction = Fraction(100, 1),
        initial_power_cap_w_q: Fraction = Fraction(100, 1),
        min_power_cap_w_q: Fraction = Fraction(70, 1),
        max_power_cap_w_q: Fraction = Fraction(108, 1),  # strictly < 110 W SwPowerCap cliff!
        tier0_descent_mv_q: Fraction = Fraction(2, 1),
        tier0_power_step_w_q: Fraction = Fraction(1, 1),
        tier1_step_up_mv_q: Fraction = Fraction(12, 1),
        tier2_step_up_mv_q: Fraction = Fraction(25, 1),
        tier1_cooldown_ms_q: Fraction = Fraction(1, 2),
        tier2_cooldown_ms_q: Fraction = Fraction(2, 1),
        max_op1_leverage_q: Fraction = Fraction(1, 2),
        max_op2_phi_asym_q: Fraction = Fraction(1, 4),
    ) -> None:
        self.base_profile = base_profile if base_profile is not None else HoloSphereStepProfile(backend="cuda_sm86", block_t=128)
        self.base_profile.validate()

        for nm, qv in (
            ("initial_margin_mv_q", initial_margin_mv_q),
            ("min_margin_mv_q", min_margin_mv_q),
            ("max_margin_mv_q", max_margin_mv_q),
            ("initial_power_cap_w_q", initial_power_cap_w_q),
            ("min_power_cap_w_q", min_power_cap_w_q),
            ("max_power_cap_w_q", max_power_cap_w_q),
            ("tier0_descent_mv_q", tier0_descent_mv_q),
            ("tier0_power_step_w_q", tier0_power_step_w_q),
            ("tier1_step_up_mv_q", tier1_step_up_mv_q),
            ("tier2_step_up_mv_q", tier2_step_up_mv_q),
            ("tier1_cooldown_ms_q", tier1_cooldown_ms_q),
            ("tier2_cooldown_ms_q", tier2_cooldown_ms_q),
            ("max_op1_leverage_q", max_op1_leverage_q),
            ("max_op2_phi_asym_q", max_op2_phi_asym_q),
        ):
            _req_fraction(qv, nm, "ERR_CTRL_Q")

        require_ok(
            Fraction(0) <= min_margin_mv_q <= initial_margin_mv_q <= max_margin_mv_q,
            "ERR_CTRL_MARGIN_BOUNDS",
            "Invalid margin bounds",
        )
        require_ok(
            Fraction(0) < min_power_cap_w_q <= initial_power_cap_w_q <= max_power_cap_w_q < Fraction(110, 1),
            "ERR_CTRL_POWER_BOUNDS",
            "Power cap bounds must stay strictly below 110 W SwPowerCap cliff",
        )
        require_ok(
            tier0_descent_mv_q > 0 and tier1_step_up_mv_q > tier0_descent_mv_q and tier2_step_up_mv_q > tier1_step_up_mv_q,
            "ERR_CTRL_STEPS",
            "Require 0 < tier0_descent < tier1_step_up < tier2_step_up (asymmetric safety recovery)",
        )
        require_ok(
            tier0_power_step_w_q > 0 and Fraction(0) <= tier1_cooldown_ms_q <= tier2_cooldown_ms_q <= MAX_COOLDOWN_MS_Q,
            "ERR_CTRL_COOLDOWN",
            "Invalid power step or cooldown bounds",
        )

        self.margin_mv_q = initial_margin_mv_q
        self.min_margin_mv_q = min_margin_mv_q
        self.max_margin_mv_q = max_margin_mv_q
        self.power_cap_w_q = initial_power_cap_w_q
        self.min_power_cap_w_q = min_power_cap_w_q
        self.max_power_cap_w_q = max_power_cap_w_q
        self.tier0_descent_mv_q = tier0_descent_mv_q
        self.tier0_power_step_w_q = tier0_power_step_w_q
        self.tier1_step_up_mv_q = tier1_step_up_mv_q
        self.tier2_step_up_mv_q = tier2_step_up_mv_q
        self.tier1_cooldown_ms_q = tier1_cooldown_ms_q
        self.tier2_cooldown_ms_q = tier2_cooldown_ms_q
        self.max_op1_leverage_q = max_op1_leverage_q
        self.max_op2_phi_asym_q = max_op2_phi_asym_q

        self.prev_sec_u32: int = 0
        self.prev_ded_u32: int = 0
        self.prev_non_lsb_u32: int = 0
        self.epoch_u32: int = 0

    def step(
        self,
        canary: RazorCanary64,
        health: SiliSenseHealthSnapshotQ,
        *,
        rollback_buf: WeftHolonomyRollbackBuffer | None = None,
    ) -> dict[str, Any]:
        """Process one 64 B `.sys` canary poll + SiliSense health snapshot -> exact tier action."""
        require_ok(isinstance(canary, RazorCanary64), "ERR_BAD_CANARY", "Expected RazorCanary64")
        require_ok(isinstance(health, SiliSenseHealthSnapshotQ), "ERR_BAD_HEALTH", "Expected SiliSenseHealthSnapshotQ")
        canary.validate()

        sec_delta = canary.sec_count_u32 - self.prev_sec_u32
        ded_delta = canary.ded_count_u32 - self.prev_ded_u32
        non_lsb_delta = canary.non_lsb_canary_u32 - self.prev_non_lsb_u32
        require_ok(sec_delta >= 0, "ERR_CANARY_NONMONOTONIC", f"sec_count regressed: {canary.sec_count_u32} < {self.prev_sec_u32}")
        require_ok(ded_delta >= 0, "ERR_CANARY_NONMONOTONIC", f"ded_count regressed: {canary.ded_count_u32} < {self.prev_ded_u32}")
        require_ok(
            non_lsb_delta >= 0,
            "ERR_CANARY_NONMONOTONIC",
            f"non_lsb_canary regressed: {canary.non_lsb_canary_u32} < {self.prev_non_lsb_u32}",
        )

        self.prev_sec_u32 = canary.sec_count_u32
        self.prev_ded_u32 = canary.ded_count_u32
        self.prev_non_lsb_u32 = canary.non_lsb_canary_u32

        rollback_receipt: dict[str, Any] | None = None
        if ded_delta > 0 or non_lsb_delta > 0:
            tier = 2
            action = "TIER2_DED_ROLLBACK_AND_MARGIN_UP"
            self.margin_mv_q = min(self.max_margin_mv_q, self.margin_mv_q + self.tier2_step_up_mv_q)
            self.power_cap_w_q = max(self.min_power_cap_w_q, self.power_cap_w_q - self.tier0_power_step_w_q)
            self.epoch_u32 += 1
            cooldown_q = self.tier2_cooldown_ms_q
            if rollback_buf is not None:
                rollback_receipt = rollback_buf.rollback_to_last_clean_chunk()
        elif sec_delta > 0:
            tier = 1
            action = "TIER1_SEC_INLINE_HEALED_MARGIN_UP"
            self.margin_mv_q = min(self.max_margin_mv_q, self.margin_mv_q + self.tier1_step_up_mv_q)
            cooldown_q = self.tier1_cooldown_ms_q
        else:
            silisense_healthy = (
                health.op1_leverage_q <= self.max_op1_leverage_q
                and health.op2_phi_asym_q <= self.max_op2_phi_asym_q
                and health.op3_neg_inertia == 0
                and health.ratchet_accepted
            )
            tier = 0
            if silisense_healthy:
                action = "TIER0_NOMINAL_RAZOR_DESCENT"
                self.margin_mv_q = max(self.min_margin_mv_q, self.margin_mv_q - self.tier0_descent_mv_q)
                self.power_cap_w_q = max(self.min_power_cap_w_q, self.power_cap_w_q - self.tier0_power_step_w_q)
                cooldown_q = Fraction(0, 1)
            else:
                action = "TIER0_NOMINAL_HOLD_HEALTH_GATE"
                cooldown_q = self.tier1_cooldown_ms_q

        profile = HoloSphereStepProfile(
            backend=self.base_profile.backend,
            block_t=self.base_profile.block_t,
            microbatch_size=self.base_profile.microbatch_size,
            inter_step_cooldown_ms=cooldown_q,
            r_loops_override=self.base_profile.r_loops_override,
        )
        return {
            "tier": tier,
            "action": action,
            "sec_delta": sec_delta,
            "ded_delta": ded_delta,
            "non_lsb_delta": non_lsb_delta,
            "epoch_u32": self.epoch_u32,
            "margin_mv_q": _frac_str(self.margin_mv_q),
            "power_cap_w_q": _frac_str(self.power_cap_w_q),
            "cooldown_ms_q": _frac_str(cooldown_q),
            "profile": profile.to_dict(),
            "profile_sha256": profile.profile_sha256(),
            "canary_sha256": canary.canary_sha256(),
            "rollback_receipt": rollback_receipt,
        }


def run_standalone_certificate() -> dict[str, Any]:
    """Deterministic self-check certificate exercising all 3 Razor tiers + exact-Q invariants."""
    base_lsb = a16_encode_lsb16(0x5A3)
    clean_nibs = tuple(((i % 7) - 3) & ~1 | ((base_lsb >> i) & 1) for i in range(16))
    # Map clean_nibs strictly into [-8, 7] preserving LSB
    clean_nibs = tuple(v - 16 if v >= 8 else v for v in (x & 0xF for x in clean_nibs))
    crc16 = block_crc16_ccitt(clean_nibs)

    # Tier 1 SEC check across all 16 lanes
    sec_all_healed = True
    for lane in range(16):
        corrupted = inject_nibble_bit_flip(clean_nibs, lane, 0)
        res = a16_inline_secded_step(corrupted, expected_crc16=crc16)
        if res["status"] != "SEC" or res["fixed_lane"] != lane or res["healed_nibbles"] != clean_nibs:
            sec_all_healed = False

    # Tier 2 DED check across all 120 distinct 2-bit LSB pairs
    ded_pairs = 0
    for i in range(16):
        for j in range(i + 1, 16):
            c2 = inject_nibble_bit_flip(inject_nibble_bit_flip(clean_nibs, i, 0), j, 0)
            res = a16_inline_secded_step(c2, expected_crc16=crc16)
            if res["status"] == "DED" and res["ded_delta"] == 1 and res["sec_delta"] == 0:
                ded_pairs += 1

    # Upper-bit (bits 1..3) Law-4/Law-5 blindspot + dual-channel CRC-16 closure across all 48 cases
    lsb_only_missed_upper = 0
    crc16_caught_upper = 0
    for lane in range(16):
        for bp in (1, 2, 3):
            cu = inject_nibble_bit_flip(clean_nibs, lane, bp)
            r_lsb = a16_inline_secded_step(cu, expected_crc16=None)
            r_crc = a16_inline_secded_step(cu, expected_crc16=crc16)
            if r_lsb["status"] == "CLEAN":
                lsb_only_missed_upper += 1
            if r_crc["status"] == "NON_LSB_FAULT" and r_crc["non_lsb_delta"] == 1:
                crc16_caught_upper += 1

    return {
        "schema": "holosphere.track_s118.razor_certificate.v1",
        "sec_16_of_16_inline_healed": sec_all_healed,
        "ded_120_of_120_pairs_detected": ded_pairs == 120,
        "upper_bits_1_3_lsb_only_missed_48_of_48": lsb_only_missed_upper == 48,
        "upper_bits_1_3_crc16_caught_48_of_48": crc16_caught_upper == 48,
        "latency_comparison": compare_nvml_vs_razor_latency_q(),
        "canary_struct_bytes": CANARY64_BYTES,
        "rollback_state_bytes": PI_ROLLBACK_BYTES,
    }


if __name__ == "__main__":
    print(json.dumps(run_standalone_certificate(), indent=2, sort_keys=True))
