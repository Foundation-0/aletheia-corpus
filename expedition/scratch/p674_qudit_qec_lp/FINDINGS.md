# P674 — qudit [[n,k,d]]_q MacWilliams / Shor–Laflamme LP (exact) — FINDINGS

**Result.** Exact (ℤ/ℚ) Shor–Laflamme LP with Pauli alphabet Q = q², K = q^k, Farkas duals verified in Lean 4 (pure Init, axiom-free).

**Impossibility (Farkas, all Quantum-Singleton-admissible n−k ≥ 2(d−1); covers degenerate codes):**
- no [[11,7,3]]_3, [[12,6,4]]_3, [[13,5,5]]_3, [[18,14,3]]_4, [[27,23,3]]_5, [[51,47,3]]_7.
- d=3 cases sit just past the quantum Hamming bound (which only binds non-degenerate codes); LP extends to degenerate.
- binary control (SL + Rains shadow): no [[7,3,3]]_2, [[7,1,4]]_2, [[3,1,2]]_2, pure [[4,0,3]]_2.

**Achievability / non-vacuity (exact enumerators satisfy LP):**
- [[5,1,3]]_q q=2,3,5,7; [[4,2,2]]_q q=2,3,5; [[3,1,2]]_q q=3,5,7; pure [[6,0,4]]_2, [[4,0,3]]_3; MDS q=4: [[5,1,3]]_4, [[4,2,2]]_4.
- Exact quantum MacWilliams identities q^n B_j = K Σ A_i K_j(i) for 22 enumerator pairs; Krawtchouk involution q∈{2,3,4,5,7}, n≤5.

**Odd-q shadow sign obstruction:** naive (−1)^i Rains shadow S_j = Σ (−1)^i A_i K_j(i) is NOT valid for odd q:
- real codes give (q^n/K)·S_j < 0: [[3,1,2]]_3 −7, _5 −23, _7 −47; [[4,0,3]]_3 −320 (j=1); [[5,1,3]]_3 −800 (j=2), _5 −383, _7 −1919.
- naive-shadow LP Farkas-excludes existing [[3,1,2]]_3 and [[5,1,3]]_3. For q=2 all certified shadows ≥ 0.

**Verification.**
- Lean: `lake build` RC=0 (clean rebuild); 41 theorems, 41/41 `#print axioms` = no axioms; `leanchecker --fresh` RC=0 (~80 s);
  zero sorry/admit/axiom/native_decide/unsafe/partial.
- Python: `-I -B`, `-I -O -B`, `-I -B -W error` all exit 0, 996 checks, all_checks_passed=true, 0 floats, 0 asserts;
  cert SHA-256 51b92fdee1f34150743fab84f1efa3b6e8883021dccbad5d7262b2571f0ed3c2 (×3, identical to pre-existing file).

**Caveat.** LP infeasibility is a necessary-condition bound; no novelty claim vs. existing code tables is made here.
