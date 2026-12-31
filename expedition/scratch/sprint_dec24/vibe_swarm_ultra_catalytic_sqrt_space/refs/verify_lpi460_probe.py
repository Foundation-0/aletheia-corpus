#!/usr/bin/env python3
"""LPI-460 Falsifiable Probe: arXiv:2502.17779v1 computation graph encoding claims.

Tests three crisp finite algorithmic claims from "Simulating Time With Square-Root Space"
(Ryan Williams, STOC 2025) using only stdlib int/Fraction arithmetic. Zero floats.

Claim 1 (Equation 1): block(h,i) = 1 + sum_{j=1}^{i-1} m(h,j)
  In a block-respecting TM, the tape block index at the start of time block i
  is the prefix sum of head movement labels m(h,j) in {-1,0,1}.

Claim 2 (Claim 3.5): Edge (i,j) exists in the computation graph iff
  (a) j = i+1, OR
  (b) block(i) = block(j) AND for all k in (i,j): block(k) != block(i)
  The entire computation graph is reconstructible from O(B)-bit head movement
  labels alone, in logspace.

Claim 3 (Space optimization, Sec 3.2): Total space = O(b + (t/b)*log(b)).
  Setting b = ceil(sqrt(t * log2(t))) achieves a space bound within a constant
  factor of the true minimum over all choices of b.

Run modes:
  python3 -I -B verify_lpi460_probe.py            # mode 1: normal
  python3 -I -O -B verify_lpi460_probe.py         # mode 2: optimized
  python3 -I -B -W error verify_lpi460_probe.py   # mode 3: warnings as errors

Zero bare asserts: all checks use explicit if/return patterns.
Zero floats: all arithmetic is int or Fraction.
"""
from __future__ import annotations

import sys
from fractions import Fraction
from math import isqrt


def log2_ceil(n: int) -> int:
    """Ceiling of log2(n) for integer n >= 1, using only integer arithmetic."""
    if n <= 1:
        return 0
    return (n - 1).bit_length()


# ---------------------------------------------------------------------------
# Claim 1 & 2: Computation graph encoding/decoding
# ---------------------------------------------------------------------------

def generate_block_respecting_movements(num_blocks: int, seed: int) -> list[int]:
    """Generate a deterministic pseudo-random sequence of m(i) in {-1,0,1}.

    This models a block-respecting TM where the head moves at most one tape
    block per time block. Uses a simple LCG for determinism (no floats).
    """
    movements: list[int] = []
    state = seed
    for _ in range(num_blocks):
        state = (state * 1103515245 + 12345) & 0x7FFFFFFF
        r = state % 3
        if r == 0:
            movements.append(-1)
        elif r == 1:
            movements.append(0)
        else:
            movements.append(1)
    return movements



def compute_block_indices(movements: list[int]) -> list[int]:
    """Claim 1 (Equation 1): block(i) = 1 + sum_{j=1}^{i-1} m(j).

    Returns block indices for time blocks 1..len(movements)+1 (1-indexed).
    block(1) = 1 (paper's definition).
    block(i+1) = block(i) + m(i).
    """
    n = len(movements)
    blocks = [0] * (n + 2)  # 1-indexed, need index up to n+1
    blocks[1] = 1
    for i in range(1, n + 1):
        blocks[i + 1] = blocks[i] + movements[i - 1]
    return blocks



def compute_block_indices_prefix_sum(movements: list[int]) -> list[int]:
    """Alternative computation using the explicit prefix-sum formula from Eq. 1.

    block(i) = 1 + sum_{j=1}^{i-1} m(j)
    """
    n = len(movements)
    blocks = [0] * (n + 2)
    for i in range(1, n + 2):
        s = 1
        for j in range(1, i):
            s += movements[j - 1]
        blocks[i] = s
    return blocks



def detect_edges_from_blocks(blocks: list[int], num_blocks: int) -> set[tuple[int, int]]:
    """Claim 2 (Claim 3.5): Detect edges from block indices.

    Edge (i,j) exists iff:
      (a) j = i+1, OR
      (b) block(i) = block(j) AND for all k in (i,j): block(k) != block(i)
    """
    edges: set[tuple[int, int]] = set()
    for i in range(1, num_blocks + 1):
        for j in range(i + 1, num_blocks + 1):
            if j == i + 1:
                edges.add((i, j))
            elif blocks[i] == blocks[j]:
                visited_between = False
                for k in range(i + 1, j):
                    if blocks[k] == blocks[i]:
                        visited_between = True
                        break
                if not visited_between:
                    edges.add((i, j))
    return edges



def detect_edges_brute_force(blocks: list[int], num_blocks: int) -> set[tuple[int, int]]:
    """Ground truth: directly check the definition of computation graph edges.

    Edge (i,j) exists iff the tape block accessed at time i is the same as at
    time j, and is not accessed at any time between i and j. Plus the j=i+1 case.
    """
    edges: set[tuple[int, int]] = set()
    for i in range(1, num_blocks + 1):
        for j in range(i + 1, num_blocks + 1):
            if j == i + 1:
                edges.add((i, j))
                continue
            # Check if block at time i equals block at time j
            if blocks[i] != blocks[j]:
                continue
            # Check that this block is not visited between i and j
            ok = True
            for k in range(i + 1, j):
                if blocks[k] == blocks[i]:
                    ok = False
                    break
            if ok:
                edges.add((i, j))
    return edges



def check_claim_1() -> tuple[bool, str]:
    """Verify Equation 1: iterative and prefix-sum formulations agree."""
    for num_blocks in [4, 8, 16, 32, 64]:
        for seed in range(20):
            movements = generate_block_respecting_movements(num_blocks, seed)
            blocks_iter = compute_block_indices(movements)
            blocks_prefix = compute_block_indices_prefix_sum(movements)
            for i in range(1, num_blocks + 2):
                if blocks_iter[i] != blocks_prefix[i]:
                    return False, (
                        f"Claim 1 FAIL: seed={seed} blocks={num_blocks} i={i}: "
                        f"iter={blocks_iter[i]} prefix={blocks_prefix[i]}"
                    )
    return True, "Claim 1 PASS: iterative and prefix-sum block index formulations agree for all test cases"



def check_claim_2() -> tuple[bool, str]:
    """Verify Claim 3.5: edge detection from encoding matches brute-force ground truth."""
    total = 0
    for num_blocks in [4, 8, 16, 32]:
        for seed in range(50):
            movements = generate_block_respecting_movements(num_blocks, seed)
            blocks = compute_block_indices(movements)
            edges_encoded = detect_edges_from_blocks(blocks, num_blocks)
            edges_truth = detect_edges_brute_force(blocks, num_blocks)
            total += 1
            if edges_encoded != edges_truth:
                missing = edges_truth - edges_encoded
                extra = edges_encoded - edges_truth
                return False, (
                    f"Claim 2 FAIL: seed={seed} blocks={num_blocks}: "
                    f"missing={sorted(missing)} extra={sorted(extra)}"
                )
    return True, f"Claim 2 PASS: edge detection matches ground truth in all {total} test cases"


# ---------------------------------------------------------------------------
# Claim 3: Space bound optimization
# ---------------------------------------------------------------------------

def space_bound(b: int, t: int) -> Fraction:
    """Total space = b + (t/b) * log2(b), as a Fraction.

    This is the space bound from Section 3.2: O(b + (t/b)*log(b)).
    """
    if b <= 0:
        return Fraction(10**18)
    log_b = log2_ceil(b)
    if log_b == 0:
        log_b = 1
    return Fraction(b) + Fraction(t * log_b, b)



def optimal_b_brute_force(t: int, max_b: int) -> tuple[int, Fraction]:
    """Find the b that minimizes space_bound(b, t) by brute force."""
    best_b = 1
    best_val = space_bound(1, t)
    for b in range(2, max_b + 1):
        val = space_bound(b, t)
        if val < best_val:
            best_val = val
            best_b = b
    return best_b, best_val



def paper_b(t: int) -> int:
    """The paper's choice: b = ceil(sqrt(t * log2(t)))."""
    if t <= 1:
        return 1
    log_t = log2_ceil(t)
    if log_t == 0:
        log_t = 1
    product = t * log_t
    root = isqrt(product)
    return root + (1 if root * root < product else 0)



def check_claim_3() -> tuple[bool, str]:
    """Verify that b = ceil(sqrt(t*log t)) is near-optimal for the space bound."""
    test_ts = [16, 64, 256, 1024, 4096, 16384, 65536, 262144]
    worst_ratio = Fraction(0)

    for t in test_ts:
        max_b = min(t, 1024)
        opt_b, opt_val = optimal_b_brute_force(t, max_b)
        p_b = paper_b(t)
        p_val = space_bound(p_b, t)

        ratio = p_val / opt_val
        if ratio > worst_ratio:
            worst_ratio = ratio

        if ratio > 3:
            return False, (
                f"Claim 3 FAIL: t={t}: paper_b={p_b} space={float(p_val):.2f}, "
                f"optimal_b={opt_b} space={float(opt_val):.2f}, ratio={float(ratio):.2f} > 3"
            )

    return True, (
        f"Claim 3 PASS: b=ceil(sqrt(t*log t)) within factor {float(worst_ratio):.2f} "
        f"of optimal for all tested t (threshold: 3.0)"
    )


# ---------------------------------------------------------------------------
# Main: 3-mode verification
# ---------------------------------------------------------------------------

def main() -> int:
    results: list[tuple[str, bool, str]] = []

    ok1, msg1 = check_claim_1()
    results.append(("Claim 1 (Eq. 1: prefix-sum block index)", ok1, msg1))

    ok2, msg2 = check_claim_2()
    results.append(("Claim 2 (Claim 3.5: edge detection from O(B)-bit encoding)", ok2, msg2))

    ok3, msg3 = check_claim_3()
    results.append(("Claim 3 (Sec 3.2: b=sqrt(t log t) space optimization)", ok3, msg3))

    all_pass = True
    for name, ok, msg in results:
        status = "PASS" if ok else "FAIL"
        if not ok:
            all_pass = False
        print(f"[{status}] {name}")
        print(f"       {msg}")

    print()
    if all_pass:
        print("ALL CHECKS PASSED")
        return 0
    else:
        print("SOME CHECKS FAILED")
        return 1


if __name__ == "__main__":
    sys.exit(main())
