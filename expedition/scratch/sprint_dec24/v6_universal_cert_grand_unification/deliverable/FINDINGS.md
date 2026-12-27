# Findings: one certificate interface for seven physical domains

**Claim.** Safety margins from grid-forming inverters, lattice metamaterials, desalination, solid-state batteries, dynamic catalysis, fusion divertors and generic reachability are all instances of one Lean structure: `scale × (margin - reserve) = sum of price × slack`, every price and slack nonnegative.

**Caution.** The structure alone proves nothing about physics. Any true bound fits it with one term (`every_bound_fits`, L253). The content is in each domain's prices and slacks.

| Result | Lean anchor |
|:--|:--|
| Each instance is sharp: some state meets the reserve exactly (smallest size where the size is free) | L337 to L1036 |
| **A.** Under a shared budget `B` the best common margin is `(sum r_i/L_i - B) / sum 1/L_i`, reached by one split only | L1089, L1112, L1189 |
| **B.** On finitely many states a strict linear barrier exists iff no positive circuit does. One lemma blocks the battery pulse, the divertor fold and blend, and rotation | L1360, L1535 |
| **C.** If the interval and affine interpreter accepts a program, every run satisfies its claims, over any ordered field | L2886, L2903 |
| On a single rational point the verdict is exact: acceptance means nothing divides by zero and every claim holds | L3182 |
| Accepted programs imply the domain certificates themselves | L4201 to L4328 |
| Reachable velocities `F = J e + M s` are strictly fewer than those with a safe scalar margin | L864, L945 |

**Lean.** 317 named theorems, core library only. `lake build` without warnings, a fresh kernel replay passes, and every theorem uses at most `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no added axiom. Record: `lean_replay.txt`.

**Exact checks.** 25 of 25 genuine certificates accepted. 32 of 32 tampered ones rejected with the obstruction tags named in advance, at least 4 per domain. The Lean kernel recomputes every verdict, fault list and enclosure. Three Python modes agree byte for byte. Record: `receipt.json`.

**Where the unity ends.** A sign change needs two certificates. A rotation defeats every strict quadratic storage. Reversible motion needs the pair `(J, M)`. Fast switching leaves the envelope of the static catalysis bound.

**Novelty.** N0: linear alternatives, abstract interpretation, metriplectic degeneracy, each domain bound. N1: this combination, checked by machine. No N2 claim.

**Not shown.** The physical premises come from the seven studies and are assumed here. The Python checker is compared with the Lean model on these programs, not proved equal to it.
