# Findings: second-order arithmetic in the Laver inverse limit

**Result.** Theorem 1.1 is reconstructed with explicit parameter-free formulas in {*}. The proof uses no large cardinals and no unbounded periods.
It rests on one deep published result that is cited, not proved here: Drápal's threshold, "x -> 2^c x is a homomorphism A_s -> A_{c+s} iff s <= 2^(v2(c)+1)". The verifier confirms it for all 91 pairs c,s >= 1 with c+s <= 14.

**Formulas (all proved correct from that input).**
- Number i is the thread -2^i. Num(x): x*(x*r) = x*r for all r, and x is not the identity.
- Order: x <= y iff x*(y*r) = x*r for all r. Every element is a set code.
- Membership: n in s iff n'*s != n*s, where n' is the successor of n.
- Partition lemma: the mask [c,d) is maximal iff c = 0 or d-c <= 2^(v2(c)+1).
- So c -> c + 2^(v2(c)+1) is definable. This gives powers of 2, binary digits, addition by a carry set, divisibility, and multiplication.
- Addition and multiplication are exact in every finite A_m, truncated to numbers below m.

**Checks.** Every formula was evaluated by exhaustive quantification, with no mismatches.
- Predicate instances for A_1..A_6: 18, 63, 186, 525, 1564, 5131 (total 7487). Extension runs cover A_7..A_10.
- Left distributivity: all triples for A_1..A_7. Reductions: all products up to A_10 -> A_9.
- First-row periods of A_1..A_6: 1, 2, 4, 4, 8, 8.
- Negative controls all rejected: 496 corrupted tables, 6 orders that are not powers of 2, 105 non-codes, 2604 incoherent masks, non-maximal masks.

**Edge cases caught.**
- "Separated from dense countable subalgebras" is false as a blanket claim, since some are elementary substructures. It holds for the finite masks.
- At finite width the identity must act as the top cut, and Next must reject maxima caused only by the table ending.
- 2^c * 2^c = 2^(c+1) does not test the threshold (4*4 = 8 in A_7, yet x -> 4x fails on A_5).

**Open here.** A self-contained proof of Drápal's threshold; only c = 2^a is needed (Lemma 5). The Lean blueprint has not been compiled.

**R4 stdout SHA-256 (3 identical runs):** `7c146cbd13362ff9db7af2788e238741c991f7a4eac53be8f9b0e36e07a0d457`
**Files:** verify_laver_arith.py, r4_{normal,optimized,warnings}.out, LAVER_SECOND_ORDER_RECONSTRUCTION.md, LaverSecondOrderBlueprint.lean, FINDINGS.md, SHA256SUMS
