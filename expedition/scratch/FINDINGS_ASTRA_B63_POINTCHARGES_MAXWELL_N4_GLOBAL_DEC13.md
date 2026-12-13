# Four positive charges, exactly eleven equilibria

- [PR 40](https://github.com/Foundation-0/point-charges/pull/40) open, unmerged. Branch `feat/maxwell-n4-global-exclusion`, HEAD `ff34bd23b0c6125db716978487c290c14d59c07c`.
- All 13 additions confined to `studies/maxwell-n4-global-exclusion/`. No overlap with main or 14 other open PRs.
- All 49 rational components and radius matched read-only source `Foundation-0/f0@47a4ec3fa7be530eaace710c0254bdc5f1ec6c8e`. Both temporary clones removed.
- Exact global count **11**, all non-degenerate. Hull exterior and four radius 1/8 charge shields excluded. Python and C checked 26,241 nodes, depth 21, 0 unresolved.
- 22,961 leaves comprise 21,556 signed exclusions, 1,394 shield boxes and 11 uniqueness boxes. Each contraction places its root inside the specified Euclidean ball of radius 10⁻⁶.
- DE = Hessian of −V. Seven index 1, four index 2, signed sum −3. For the positive potential V the indices reverse and the sum is +3.
- At fixed sites equal weights give five saddles. A regular equal-charge tetrahedron has one degenerate centre.
- Continuous parameter cover from −11/10⁶ to 1 checked 132,945 nodes. Four folds give 9 → 11 → 9 → 7 → 5, each parameter bracket of width 4 × 10⁻¹⁸.
- On this line the symmetric stability radius lies in [0.00001073955591873521, 0.00001073955591873921]. The first positive fold lies in [0.00004374804304057135, 0.00004374804304057535].
- Binary64 lost opposite field signs near saddle 10 and collapsed a 10⁻¹⁵⁵ offset onto charge four.
- Three isolated Python modes matched. Optimised C11 and ASan/UBSan replay matched Python byte for byte. All 265 mutants rejected (219 local, 30 trees, 16 charts).
- Optimised CPU rates were 86,576,338 mixed checks/s and 30,654,911 directional boxes/s on prepared witnesses, excluding traversal and generation.
- Lean 4.36.0 verified 16 public theorems with axioms []. Named `leanchecker --fresh MaxwellN4GlobalExclusion` returned 0 at 120,096 KiB peak RSS. Lean covers arithmetic and conditional coverage. Executable certificates and real analysis are separate.
- Full local suite passed at 164,156 KiB peak RSS. Python cover peaked at 20,328 KiB.
- Verification JSON SHA-256 `2b9e8f382ba304ae5cbe510012d50672a9ec9671bb8185e78f8b89ebf9eb1195`.
- Python/C original tree replay JSON SHA-256 `38caace3ec7adf493e82ad9f8afa18e93a7ae22257752a50322ac3f438a60a41`.
- Single GitHub checks snapshot 16 seconds after opening showed all four jobs pending.
