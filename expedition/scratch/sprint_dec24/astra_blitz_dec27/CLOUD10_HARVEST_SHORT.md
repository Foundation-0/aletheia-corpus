thread id: 6b315f95-0e0c-83e9-ad9d-51a3294f3175
codex
1. EXACT INTEGER MARK LISTS

Nine disjoint 13-mark Golomb rulers in [1,134]

R1 = [3,15,33,35,38,44,48,69,88,95,96,112,134]

R2 = [1,23,39,40,47,66,87,91,97,100,102,120,132]

R3 = [9,11,14,34,46,52,68,79,94,98,107,108,115]

R4 = [20,27,28,37,41,56,67,83,89,101,121,124,126]

R5 = [7,8,17,21,32,50,53,76,84,104,106,111,123]

R6 = [12,24,29,31,51,59,82,85,103,114,118,127,128]

R7 = [2,4,13,26,30,36,65,72,80,92,110,113,129]

R8 = [6,10,16,25,42,49,54,77,99,117,119,130,133]

R9 = [5,18,19,22,43,45,55,63,74,109,116,125,131]

Unused positions = [57,58,60,61,62,64,70,71,73,75,78,81,86,90,93,105,122]


Two disjoint 24-mark Golomb rulers in [1,427]

B = [2,11,35,39,40,99,124,131,142,144,154,193,207,210,254,280,288,328,334,355,370,386,405,427]

C = [1,23,42,58,73,94,100,140,148,174,218,221,235,274,284,286,297,304,329,388,389,393,417,426]


2. EXACT THEOREM SUMMARY

Definition. H(I,J) is the least positive integer N such that [1,N] contains I pairwise disjoint J-mark Golomb rulers.

THEOREM 1 — STRICT FINITE BOUND IMPROVEMENT

H(9,13) ≤ 134.

Previous located upper bound = 135.
New certified upper bound = 134.
Strict improvement = 1 position.

Each of the nine rulers has exactly 78 distinct positive differences and 91 distinct unordered pair sums including doubles. Their union contains exactly 117 distinct marks.

Using the previously reported computational lower bound gives

131 ≤ H(9,13) ≤ 134.

Using the reported H(8,13) = 128 gives

H(9,13) ≤ H(8,13) + 6.

Novelty classification N1 relative to the located December 27, 2026 record. Worldwide priority remains unconfirmed. Exact optimality at 134 remains open.

THEOREM 2 — EXACT TWO-RULER THRESHOLD

H(2,24) = 427.

The displayed pair establishes H(2,24) ≤ 427 unconditionally. Each ruler has 276 distinct positive differences and 300 distinct unordered pair sums including doubles. Their union contains 48 distinct marks.

The established optimal single 24-mark ruler has span 425. Every such ruler contained in [1,426] must therefore contain both endpoints. Two such rulers cannot be disjoint. Consequently H(2,24) ≥ 427.

Novelty classification N0 for priority. The exact result uses the established OGR-24 lower bound.

FORMAL VERIFICATION

Lean 4.37.1
Import Init only
Compiler exit status 0
Zero sorry
Zero axiom declarations
Zero native_decide

Five kernel-verified theorems

cert — Packing 9 13 134 rows.
bound — LeastScope 9 13 n implies n ≤ 134.
step — n = 128 and LeastScope 9 13 m imply m ≤ n + 6.
cert24 — Packing 2 24 427 pair24.
exact24 — Exclusion of a single 24-mark ruler in 425 positions implies LeastScope 2 24 427.

All five reported no axiom dependencies. The final theorem explicitly assumes the historical single-ruler exclusion.

Both independent exact Python verification oracles passed.

The general disjoint Golomb ruler conjecture remains unresolved.
1. EXACT INTEGER MARK LISTS

Nine disjoint 13-mark Golomb rulers in [1,134]

R1 = [3,15,33,35,38,44,48,69,88,95,96,112,134]

R2 = [1,23,39,40,47,66,87,91,97,100,102,120,132]

R3 = [9,11,14,34,46,52,68,79,94,98,107,108,115]

R4 = [20,27,28,37,41,56,67,83,89,101,121,124,126]

R5 = [7,8,17,21,32,50,53,76,84,104,106,111,123]

R6 = [12,24,29,31,51,59,82,85,103,114,118,127,128]

R7 = [2,4,13,26,30,36,65,72,80,92,110,113,129]

R8 = [6,10,16,25,42,49,54,77,99,117,119,130,133]

R9 = [5,18,19,22,43,45,55,63,74,109,116,125,131]

Unused positions = [57,58,60,61,62,64,70,71,73,75,78,81,86,90,93,105,122]


Two disjoint 24-mark Golomb rulers in [1,427]

B = [2,11,35,39,40,99,124,131,142,144,154,193,207,210,254,280,288,328,334,355,370,386,405,427]

C = [1,23,42,58,73,94,100,140,148,174,218,221,235,274,284,286,297,304,329,388,389,393,417,426]


2. EXACT THEOREM SUMMARY

Definition. H(I,J) is the least positive integer N such that [1,N] contains I pairwise disjoint J-mark Golomb rulers.

THEOREM 1 — STRICT FINITE BOUND IMPROVEMENT

H(9,13) ≤ 134.

Previous located upper bound = 135.
New certified upper bound = 134.
Strict improvement = 1 position.

Each of the nine rulers has exactly 78 distinct positive differences and 91 distinct unordered pair sums including doubles. Their union contains exactly 117 distinct marks.

Using the previously reported computational lower bound gives

131 ≤ H(9,13) ≤ 134.

Using the reported H(8,13) = 128 gives

H(9,13) ≤ H(8,13) + 6.

Novelty classification N1 relative to the located December 27, 2026 record. Worldwide priority remains unconfirmed. Exact optimality at 134 remains open.

THEOREM 2 — EXACT TWO-RULER THRESHOLD

H(2,24) = 427.

The displayed pair establishes H(2,24) ≤ 427 unconditionally. Each ruler has 276 distinct positive differences and 300 distinct unordered pair sums including doubles. Their union contains 48 distinct marks.

The established optimal single 24-mark ruler has span 425. Every such ruler contained in [1,426] must therefore contain both endpoints. Two such rulers cannot be disjoint. Consequently H(2,24) ≥ 427.

Novelty classification N0 for priority. The exact result uses the established OGR-24 lower bound.

FORMAL VERIFICATION

Lean 4.37.1
Import Init only
Compiler exit status 0
Zero sorry
Zero axiom declarations
Zero native_decide

Five kernel-verified theorems

cert — Packing 9 13 134 rows.
bound — LeastScope 9 13 n implies n ≤ 134.
step — n = 128 and LeastScope 9 13 m imply m ≤ n + 6.
cert24 — Packing 2 24 427 pair24.
exact24 — Exclusion of a single 24-mark ruler in 425 positions implies LeastScope 2 24 427.

All five reported no axiom dependencies. The final theorem explicitly assumes the historical single-ruler exclusion.

Both independent exact Python verification oracles passed.

The general disjoint Golomb ruler conjecture remains unresolved.
