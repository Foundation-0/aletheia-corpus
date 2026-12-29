# Target 2 (R_F2(<3,3,3>) >= 20): assessment only, no computation run

Pivot trigger: Target 1 was not solved on GitHub (see N0_check.md). Its full theta = 7 case hit a wall:
it contains the Huang-Yu-Zhou (3,4)-bipartite theorem (arXiv:1806.07017) and also graphs with
degree-4 vertices on both sides, which that paper's Section 4 says needs new ideas. Partial
Target 1 results were delivered instead (deliverable/).

Why no Target 2 attack was started in this session (literature as I understand it; not re-verified here):
- Rank lower bound 19 for <3,3,3> over any field is Blaser (2003), by substitution.
- Flattening / Koszul / Young-flattening invariants bound border rank, not rank. Border rank of
  <3,3,3> over C is between 17 (Conner-Harper-Landsberg) and 20 (Smirnov), so no such invariant can
  certify rank >= 20, and none currently certifies even 18. Over F_2 the Koszul flattening also loses
  its antisymmetric part.
- Exact search over F_2: SAT methods find rank-23 schemes; proving that no rank-22 scheme exists is,
  to my knowledge, still open. Ruling out rank 19 is far beyond that.
- So the only plausible route is a new substitution argument, which is a research programme rather than
  a session-sized computation.

Resume step if wanted: start from Blaser's proof, enumerate over F_2 the residual tensors after the
first 5-8 substitutions (the existing fmm_tcore_lean exact-rank tools can test small residuals), and
look for a residual whose F_2 rank is provably one higher than Blaser's accounting assumes.
