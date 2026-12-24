# Math PR wave 2, 24 December 2026

- [exact-obstructions #2](https://github.com/Foundation-0/exact-obstructions/pull/2) at `df1c3bc` stacks on #1 at `ca12e97` (`feat/exact-obstructions-v1`). Both remain open.
- [Both CI jobs passed](https://github.com/Foundation-0/exact-obstructions/actions/runs/51619302032), including all four kernel replays.
- The subgroup of order 20 suffices. The determinant is 2 modulo 3. The actions modulo 2 and 5 each separate all 120 permutations. The oracles check all 14,400 products in each case.
- `det(I + J) = 5` explains the radical modulo 5 and the need for √5 to realise the standard even action by rotations.
- Hölder and Reynolds bounds apply to continuous repairs. The rank-three five-cycle Gram matrix costs 1/2. The integer minimum is 1, giving a gap of at least m/2 for m copies against elliptope bounds, including quadratic SOS.
- A [separate local proof](wave2/CycleCost.lean) verifies a feasible cost of 12/25, so 1/2 is not the SDP optimum. No claim covers higher degree SOS.
- Lean 4.37.1, no Mathlib. Build and all four fresh kernel replays passed. The audit counted 429 theorems and only the three standard axioms.
- Oracles passed 30/30, 14/14 and 84/84. Planted faults rejected 38/38 in Lean and 33/33 in Python.

- [quotient-lp-bounds #29](https://github.com/Foundation-0/quotient-lp-bounds/pull/29) received [one commit](https://github.com/Foundation-0/quotient-lp-bounds/commit/10b2d91855c6140c6dd3088e6482e50e4f6dbe81). All 16 checks passed. The changed project has no dedicated workflow.
- Local `check.sh` passed the build, fresh kernel replay, audit of 179 theorems, 45/45 oracle checks and 37/37 planted faults.
- At 5/6, C₅ L₁ rises from 11/96 to 55/468 = 5 L∞. Squared L₂ rises from 121/43848 to 605/219024.
- Strict L∞ ratio brackets are (97.1%, 97.2%) for C₄, (96.6%, 96.7%) for C₅ and (98.1%, 98.2%) for K₃,₃ minus a matching with fixed blocks.
- Both projects have zero bare asserts. Each oracle gave byte-identical output under `-I -B`, `-I -O -B` and `-I -B -W error`. Both original scripts also reproduced their recorded hashes.
- Published README files and the new PR title and body matched the checked text. The prose gate passed.
