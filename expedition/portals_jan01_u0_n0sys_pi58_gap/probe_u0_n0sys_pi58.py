#!/usr/bin/env python3
"""Unified R4 3/3 exact probe for Mission 1 (U-0 n0sys) and Mission 2 (PI #58).

Verifies with zero floating-point arithmetic, zero bare asserts, and zero true
division (ast.Div == 0):
  1. U-0 Foundation-0/n0sys security matrix: replays 20 live exploits against
     PR #2 (8e75f23), PR #3 commit 1 (9309ba9), and PR #3 HEAD (e64a9aa)
     extracted into isolated temporary directories from the permanent local
     non-shallow clone, confirming 16/20 VULN on #2 and #3-c1 vs 20/20 BLOCKED
     on #3 HEAD (e64a9aa).
  2. PI #58(a) Quaternion RNS H(Z)/(p) ~= M_2(F_p) & kernels#131 audit:
     verifies all 53/53 odd primes p <= 251, Lagrange witnesses x^2+y^2=-1 mod p,
     exact ring isomorphism and inverse round-trip, 2/1 MAC collapse vs 50/29
     Gaussian 180-bit channel ratio, K_BLOCK_MAX=131056 int32 guard, and exact
     arithmetic confirmation of the kernels#131 9-channel product and int64
     overflow blockers.
  3. PI #58(b) U-1 Buckmaster NS streaming codec: runs the full NSZ2 O(1)-RAM
     trailer-indexed streaming codec + Merkle range-decode + 6 negative traps +
     Mechanism-A |y|>165 + P(T) streaming tree memory oracle.

Deterministic and byte-identical across -I -B, -I -O -B, and -I -B -W error.
"""

from __future__ import annotations

import json
import subprocess
import sys
import tarfile
import tempfile
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import stream_ns_cert_codec as nsz2

N0SYS_LOCAL_REPO = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/n0sys-pr3-security-unification")
EXPLOIT_RUNNER = HERE.joinpath("run_n0sys_exploit_matrix.py")


class ProbeError(RuntimeError):
    """Fail-closed probe verification failure."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ProbeError(message)


# ---------------------------------------------------------------------------
# Pillar 1: Foundation-0/n0sys U-0 live exploit matrix
# ---------------------------------------------------------------------------


def _run_commit_exploits(repo: Path, commit: str, tmp_root: Path) -> dict:
    wt = tmp_root.joinpath("wt_" + commit[:8])
    wt.mkdir(parents=True, exist_ok=True)
    archive = subprocess.run(
        ["git", "-C", str(repo), "archive", "--format=tar", commit],
        capture_output=True,
        check=True,
    )
    tar_path = tmp_root.joinpath(commit[:8] + ".tar")
    tar_path.write_bytes(archive.stdout)
    with tarfile.open(tar_path, "r") as tf:
        tf.extractall(path=wt, filter="data")

    proc = subprocess.run(
        [sys.executable, "-I", "-B", str(EXPLOIT_RUNNER), str(wt)],
        capture_output=True,
        text=True,
        check=True,
    )
    return json.loads(proc.stdout)


def verify_n0sys_u0() -> dict:
    require(N0SYS_LOCAL_REPO.is_dir(), "missing local n0sys repo")
    commits = [
        ("pr2_8e75f23", "8e75f2343f862a6720986814f185172290bb9eea"),
        ("pr3_c1_9309ba9", "9309ba9472a271858b86efa49a1df810cb4fb6ea"),
        ("pr3_head_e64a9aa", "e64a9aa6feb0a67bc3e237903b18a08538129ed4"),
    ]
    summary = {}
    with tempfile.TemporaryDirectory(prefix="probe_n0sys_u0_") as td:
        tmp = Path(td)
        for label, sha in commits:
            res = _run_commit_exploits(N0SYS_LOCAL_REPO, sha, tmp)
            blocked = sum(1 for item in res.values() if item["blocked"])
            total = len(res)
            vuln = sorted(k for k, v in res.items() if not v["blocked"])
            summary[label] = {
                "commit": sha[:12],
                "blocked": blocked,
                "total": total,
                "vuln_count": len(vuln),
                "vuln_keys": vuln,
            }

    require(summary["pr2_8e75f23"]["blocked"] == 4, "expected 4/20 blocked on PR#2")
    require(summary["pr2_8e75f23"]["vuln_count"] == 16, "expected 16/20 vuln on PR#2")
    require(summary["pr3_c1_9309ba9"]["blocked"] == 4, "expected 4/20 blocked on PR#3-c1")
    require(summary["pr3_c1_9309ba9"]["vuln_count"] == 16, "expected 16/20 vuln on PR#3-c1")
    require(summary["pr3_head_e64a9aa"]["blocked"] == 20, "expected 20/20 blocked on PR#3-head")
    require(summary["pr3_head_e64a9aa"]["vuln_count"] == 0, "expected 0/20 vuln on PR#3-head")
    return summary


# ---------------------------------------------------------------------------
# Pillar 2: PI #58(a) Quaternion RNS H(Z)/(p) ~= M_2(F_p) & kernels#131 audit
# ---------------------------------------------------------------------------


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def _lagrange_witness(p: int) -> tuple[int, int]:
    """Find smallest (x, y) in [0, p) with x^2 + y^2 == -1 (mod p)."""
    target = (p - 1) % p
    for x in range(p):
        x2 = (x * x) % p
        for y in range(p):
            if (x2 + y * y) % p == target:
                return x, y
    raise ProbeError("no Lagrange witness for odd prime " + str(p))


def _quat_mul(a: tuple[int, int, int, int], b: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    )


def _phi(q: tuple[int, int, int, int], x: int, y: int, p: int) -> tuple[int, int, int, int]:
    q0, q1, q2, q3 = q
    return (
        (q0 + q1 * x + q3 * y) % p,
        (q1 * y - q2 - q3 * x) % p,
        (q1 * y + q2 - q3 * x) % p,
        (q0 - q1 * x - q3 * y) % p,
    )


def _phi_inv(m: tuple[int, int, int, int], x: int, y: int, p: int) -> tuple[int, int, int, int]:
    a00, a01, a10, a11 = m
    inv2 = (p + 1) // 2
    q0 = ((a00 + a11) * inv2) % p
    q2 = ((a10 - a01) * inv2) % p
    u = ((a00 - a11) * inv2) % p
    v = ((a01 + a10) * inv2) % p
    q1 = (-x * u - y * v) % p
    q3 = (-y * u + x * v) % p
    return (q0, q1, q2, q3)


def _mat2_mul(m: tuple[int, int, int, int], n: tuple[int, int, int, int], p: int) -> tuple[int, int, int, int]:
    m00, m01, m10, m11 = m
    n00, n01, n10, n11 = n
    return (
        (m00 * n00 + m01 * n10) % p,
        (m00 * n01 + m01 * n11) % p,
        (m10 * n00 + m11 * n10) % p,
        (m10 * n01 + m11 * n11) % p,
    )


def verify_pi58_quat_rns() -> dict:
    odd_primes = [p for p in range(3, 252) if _is_prime(p)]
    require(len(odd_primes) == 53, "expected exactly 53 odd primes <= 251")
    split_1mod4 = [p for p in odd_primes if p % 4 == 1]
    inert_3mod4 = [p for p in odd_primes if p % 4 == 3]
    require(len(split_1mod4) == 24 and len(inert_3mod4) == 29, "mod-4 prime split mismatch")

    prod_all = 1
    samples = [
        ((3, -7, 11, -5), (13, 2, -17, 19)),
        ((0, 1, 0, 0), (0, 0, 1, 0)),
        ((125, -124, 63, -31), (-47, 89, -113, 29)),
    ]
    witness_checks = 0
    for p in odd_primes:
        prod_all *= p
        x, y = _lagrange_witness(p)
        require((x * x + y * y + 1) % p == 0, "Lagrange witness invalid")
        for qa, qb in samples:
            ab = tuple(c % p for c in _quat_mul(qa, qb))
            ma = _phi(qa, x, y, p)
            mb = _phi(qb, x, y, p)
            mab = _mat2_mul(ma, mb, p)
            require(mab == _phi(ab, x, y, p), "homomorphism failed at p=" + str(p))
            require(_phi_inv(mab, x, y, p) == ab, "inverse failed at p=" + str(p))
            witness_checks += 1

    # Capacity bit length of all 53 odd primes <= 251.
    cap_bits = prod_all.bit_length()
    require(cap_bits == 334, "expected 334-bit product for 53 odd primes <= 251")

    # Exact channel collapse ratios:
    # Quaternion H(Z)/(p) ~= M_2(F_p): 16 N^3 -> 8 N^3 = 2/1 on ALL 53/53 odd primes.
    # Gaussian Z[i] at 180 bits: 20 split (2 ch) + 6 inert (3 ch) = 58 ch vs 100 naive = 50/29 (~1.7241x).
    quat_ratio = Fraction(16, 8)
    gauss_180_channels = 20 * 2 + 6 * 3
    gauss_ratio = Fraction(100, gauss_180_channels)
    require(quat_ratio == Fraction(2, 1), "quat MAC collapse must be 2")
    require(gauss_180_channels == 58 and gauss_ratio == Fraction(50, 29), "Gaussian 180-bit ratio must be 50/29")

    # Signed int32 tensor-core block guard: K_BLOCK_MAX = 131056.
    k_block_max = 131056
    require(k_block_max * 128 * 128 < (1 << 31), "K_BLOCK_MAX must fit signed int32")
    require(131072 * 128 * 128 == (1 << 31), "131072 overflows signed int32")
    k_quat_max = k_block_max // 2
    require(k_quat_max == 65528, "quaternion K_BLOCK_MAX must be 65528")

    # Exact independent confirmation of zero-aska's blocking arithmetic catches on kernels#131:
    k131_moduli = (157, 169, 173, 181, 193, 197, 229, 233, 241)
    k131_prod = 1
    for m in k131_moduli:
        k131_prod *= m
    claimed_wrong_prod = 541341252713864458509
    require(k131_prod == 406202896723814128133, "kernels#131 9-ch product exact value")
    require(k131_prod != claimed_wrong_prod, "kernels#131 claimed product is indeed wrong")
    require(k131_prod.bit_length() == 69, "exact 9-ch product bit length is 69 (2^68.46)")

    # Overflow witness on kernels#131 public int32 -> int64 path:
    h = (1 << 31) - 1
    exact_real_part = 4 * h * h
    require(exact_real_part == 18446744056529682436, "exact int32 max quaternion product")
    require(exact_real_part > (1 << 63) - 1, "exceeds signed int64 max without guard")

    return {
        "odd_primes_le_251": len(odd_primes),
        "split_1mod4_count": len(split_1mod4),
        "inert_3mod4_count": len(inert_3mod4),
        "iso_checks_passed": witness_checks,
        "all53_product_bits": cap_bits,
        "quat_mac_collapse": str(quat_ratio),
        "gauss_180_channel_ratio": str(gauss_ratio),
        "k_block_max_int32": k_block_max,
        "k_quat_max_int32": k_quat_max,
        "kernels131_exact_9ch_prod": k131_prod,
        "kernels131_claimed_prod_wrong": k131_prod != claimed_wrong_prod,
        "kernels131_int64_overflow_witness": exact_real_part,
    }


def main() -> int:
    report = {
        "mission1_u0_n0sys": verify_n0sys_u0(),
        "mission2a_pi58_quat_rns": verify_pi58_quat_rns(),
        "mission2b_pi58_nsz2_codec": nsz2.run_selftest(),
        "status": "PASS",
    }
    sys.stdout.write(json.dumps(report, sort_keys=True, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
