# Findings

**Verification.** 116 theorems in `lean/AxiomDeletionPhysics.lean` (about 50 of them results, the rest supporting lemmas) and 84 in the supporting `lean/ExactRing.lean`. No `sorry`; at most `propext` and `Quot.sound`; no choice principle; fresh kernel replay passes (`lean_replay.txt`). Separately, 17 exact rational models pass and 31 of 31 tampered controls are rejected for the reason named in advance, with byte-identical receipts in three interpreter modes.

**Verdicts** (anchors are lines of `lean/AxiomDeletionPhysics.lean`)

1. **Delete force.** Static equilibrium survives at zero power. Rotation does not: for `M >= 0` and `H` symmetric, `M H M H x = -w x` with `w > 0` gives `x = 0` (L393), so `v x b = -M H v` for all `v` gives `b = 0` (L422).
2. **What must be added back.** `F = J e + M s` reaches exactly
   `F.e = 0 and (F.s > 0 or F = 0 or (F.s = 0 and e not along s))` (L825). The skew part is needed exactly on nonzero reversible motion (L880).
3. **Delete a degeneracy.** First Law for all `s` iff `M e = 0` (L699). Second Law for all `e` iff `J s = 0` (L720).
4. **Delete friction.** The arrow goes: `F` and `-F` are both allowed iff production is zero (L905). No change of clock restores it (L1087).
5. **Delete symmetry or locality.** `(J e).c = 0 iff (J c).e = 0` (L1670). A causal cone for all times iff the update is local (L1704).
6. **Delete the external clock.** Degree-one rates survive every speed-up (L1078). Hovering and entropy clocks stop exactly on a kernel (L1198), but the horizon metric itself stays nondegenerate, so the two cases are not the same degeneracy (L1105).
7. **Delete one-signed interaction.** One reversal with exponent one (L1238, L1270); merging with exponent one half, `(x-y)^2 = 1 + 4c` (L1308).
8. **Discrete shell.** `2/(N^2+1) <= d <= 8/N^2` for even `N` (L1449). Three-point curvature has no defect (L1485).
9. **Delete the closed orbit.** `((n.v)(t'-t))^2 <= |n|^2 |x(t')-x(t)|^2` (L1518), so no return when `n.v != 0` (L1547). In-plane drift can return (L1562).
10. **Delete the lossless wave.** `1 - n g <= (1-g)^n <= 1/(1 + n g)` (L1599). The limit is not uniform in time (L1639).

**Corrected on the way.** Zero curl, volume contraction, a pull-free flat sheet, uniqueness of `(J, M)` and "any drift prevents return" all fail as commonly stated; counterexamples are in report section 2.

**Novelty.** Mostly known results, machine checked (N0). Items 2 and 8 and the mobility blow-up are provisional N1 after a light search. Nothing is claimed as N2.
