# Counter-audit of Draft B, and the d = 6 exponent

## 1. Outcome

**No new claim of Draft B was falsified, but its numbers at d = 3, 5 and 6 are far from what its own class of constructions allows.** For β = 1:

| d | Draft B | Proved here (every exponent below) | Wall for the class of §4 | Straight connections only |
|---|---:|---:|---:|---:|
| 3 | 6/5 | **5/4** | 5/4 | 5/4 |
| 4 | (3/2)⁻ | 3/2 (no change) | 3/2 | 3/2 |
| 5 | 921600/534503 ≈ 1.7242 | **7/4** | 7/4 | 82/47 ≈ 1.7447 |
| 6 | 33920000/17279947 ≈ 1.96297 | **19508/9849 ≈ 1.980709** | 19508/9849 | 51762/26321 ≈ 1.96657 |

- **Part 2 is both cases at once.** Case A: strictly larger exponents at d = 3, 5, 6, for example the explicit inclusive value **99/50 = 1.98** at d = 6. Case B: a matching upper bound, so the supremum over the class is exact.
- **α = 2 at d = 6 is not proved.** Within the class it is impossible. The remaining shortfall is 2 − 19508/9849 = 190/9849 ≈ 0.0193.
- **General wall.** For every d ≥ 3 and β in (0,1] the class obeys α ≤ (d+1+β)/(3+β). It is attained as a supremum for d = 3 (all β), d = 4, 5 (β = 1, 2/3, 1/2) and d = 6 (β = 2/3, 1/2).
- **What is machine-checked:** exponent arithmetic, finite schedules and dual certificates. **What is not:** the analysis and probability arguments in §§3 and 5. Those are my written proofs and nobody else has reviewed them. "Record" is meant relative to the supplied drafts only. I did no literature search.

### Input defect
The supplied `PAPER_TEXT.txt` (sha256 `6d9e3aa1…`) is the arXiv **abstract page as HTML**, not the paper. Draft B cites lines up to P3731 and records a different hash, `379d5251…`. I downloaded the public PDF of arXiv:2612.39689v1. Plain `pdftotext` output of it has exactly the hash Draft B records, so Draft B audited the real paper and its P-citations can be checked. I audited against that text. Draft A's own Python and Lean files were not supplied, so claims about "V" and "L" lines are unchecked.

## 2. Verdicts

| Claim in Draft B | Verdict | Reason |
|---|---|---|
| d = 3, exponent 6/5 **inclusive** | **AUDIT_PASS** | Equality is legitimate. See §2.1. Superseded by 5/4⁻. |
| d = 4, (3/2)⁻ | **AUDIT_PASS** | All rows re-derived and re-run. Also optimal for the class. |
| d = 5, 921600/534503 > 50/29 | **AUDIT_PASS** | Reproduced from the prose of §5.3. Superseded by 7/4⁻. |
| d = 6, 33920000/17279947 > 53/27 | **AUDIT_PASS** | Same. Superseded. |
| Formula (1), Hölder table, β = 31/39 at d = 7 | **AUDIT_PASS** | Closed form checked at d = 5–13 and three p each; the seven non-GD β < 1 table entries for d = 5–8 reproduced exactly. |
| Smoothness §6, small gradients §7 | **AUDIT_PASS** | §2.2 |
| Candidate simulation and hit tests §3 | **AUDIT_PASS** | §2.3 |
| Repair of R151 (ancestor counted as hit) | **AUDIT_PASS** | The defect is real. The repaired tests agree with the paper's connection and stage events. |
| Repair of E6 (endpoint 6/5 at d = 4) | **AUDIT_PASS** | E6 fails at g = 1/6, E6′ holds, from s′ ≤ 30(1−s)^{2/3}. |
| Theorem B scope repair | **AUDIT_PASS** | The eight-row dual is exact. It needs an internal nonroot block. |
| Theorem C(i) | **AUDIT_PASS** | |
| Theorem C(ii), gluing and transport | **AUDIT_PASS** | §2.4 |
| §9.2 round wall | **AUDIT_PASS** | Dual identity exact for d = 3–31. |
| §9.3 identity (8), threshold, prefix bound 2499/5000 | **AUDIT_PASS** | Identity exact. The prefix bound is valid but weak. |
| §9.1 rows (6)–(7) as a description of the class | **AUDIT_REPAIRED** | A necessary row is missing (§2.5). "Subcap supremum remains open" is now settled at β = 1, d ≤ 6. |
| Lean file, 90 theorems | **AUDIT_PASS** as arithmetic | Builds. `leanchecker --fresh` exits 0. Axioms in §6. |

### 2.1 Why equality is allowed at d = 3
With D = S^{2/3}, w(S) ≍ D^{1/4} and platform radius ≍ √D, three costs carry no power of slack: the last root stage, the last root connection, and the first stage inside D. Each is (number of pointer leaves) × (one-query probability) = (D/S₀)·O(1/D) = O(1/S₀). Each occurs a bounded number of times, and its constant does not depend on S₀. Above the transition the prices are Y^{−1/4}, summable from a large M. So S₀ large suffices, and no ε-loss is needed.

### 2.2 Geometry and gradients: the bug classes in the brief
- **(a) Overlap.** Siblings differ by at least twice the short parent displacement along the short axis. That exceeds the platform's short axis by a power, so the doubled ellipsoids are disjoint even though their long axes are much longer. Descendants stay within scaled norm 1/25 + o(1) of their ancestor's entrance.
- **(b) Corners and exits.** A platform is a function of one ellipsoidal norm, so there are no box corners. After the child, the scaled offset has positive inner product with the scaled travel vector whenever the wall is active. Since ⟨diag(W⁻²)h, y⟩ is exactly that inner product, anisotropy costs nothing.
- **The rounded front (3).** The singular 1/L_h term cancels because s₆′ ≲ dist(q+L_h, ℤ)⁵ ≲ L_h. Before arrival the ratio |∂_tΠ|/|∇_zΠ| is at most 3√2·33/32 or √257·33/32, both below 24. Then 24·(4/3)/256 = 1/8 < 1/3 gives the contradiction. The row W₊²/X = o(w(D)) is really used here.
- **(d) β < 1.** The segment argument uses only |∇²g| ≲ H·w(U)^{β−1}, |∇g| ≲ H·w(U)^β and that w(U) is Lipschitz. All three hold on both sides of g = 1/2.

### 2.3 Probability accounting
- The candidate query for leaf ℓ depends only on draws dated by the start of ℓ. It is never conditioned on the pointer reaching ℓ.
- The output point is scanned like a query, which gives the +1 in q + 1. An unqueried output at t > S is therefore covered: in the final well it triggers rule 1 or 2.
- The success average is at most 1/8 + 1/16 = 3/16 for one instance and 3/8 for two.

### 2.4 Sphere
I rechecked the exponents. The gradient bound satisfies M₀/R^β ≲ c₀L·S^{−β(1−g)}, the transport correction is at most M₀R^{2−β}/ρ², and arcs longer than R/4 use the sup bound. Arcs of length below R/4 that touch a cap stay in the doubled chart. Antipodal pairs are long arcs, so non-unique minimizers do no harm. The additive constant 2F₀πρ/λ is needed for the southern values, and the equatorial gradient is exactly 2F₀/λ. I found no remaining gap.

### 2.5 The missing row in §9
Draft B mentions in words that the detectable scale must fit in the minimum axis, but (6)–(7) omit it. A platform of height ≍ S^{x_{i−1}} vanishing across width S^{a_i} forces, by the Hölder budget,

    a_i ≥ g − p(1 − x_{i−1}).                                   (fit)

(Take a line along the short axis away from the well. Some gradient is ≳ height/width, while outside it is O(1).) Without this row the d = 3 and d = 5 walls are too weak, and the relaxed optima are not realizable.

### 2.6 Section-by-section record
"Hand" means re-derived on paper against the arXiv text. "Exact" means also recomputed in the verifier.

| Draft B | What was checked | How | Result |
|---|---|---|---|
| §1 scaling | s = (Δ/L)^{1/(1+β)}, both directions | hand | correct |
| §2.1 | paper's three margins −12/(nk²), −(3d−19)/k²+nrη, −(3d−4)/k²; failure at d = 6 | exact, d = 7–81 | correct |
| §2.2 E1–E6 | each row matched to the estimate it pays for; D/2 ≤ A ≤ 3X on whole blocks | hand; Draft A schedules exact | correct |
| §2.3 | 1−s = (1−u)³(1+3u+6u²), (s′)² ≤ 90(1−s), E6′, cubic derivatives | exact | correct |
| §3 | dates, misses, jumps; the known-ancestor counterexample | hand; ragged trees exact | correct |
| §4.1 | eight prices and common zero | exact, d = 3–31 | correct |
| §4.2 | rows 1–5 | hand | sufficient, as claimed. The sentence that waiting uses H_m = M is a choice, not a need |
| §5.1–5.3 | schedules rebuilt from prose; every level tested | exact | correct |
| §6.1 | w(A) = A^a + S^{g−p}A^p; budget A/w^{1+β} ≤ S^{1−(1+β)g} | hand | correct |
| §6.2 | front (3): support, full core, bounded Hessian, ∇Π = o(A/w(A)) | hand; constants exact | correct |
| §6.3 | gap ≤ 3S, Hölder bound by the segment argument | hand | correct |
| §7 | speed 63, ratios below 24, exterior regions, final rescaling | hand; constants exact | correct |
| §8 | bounded inner radius, constant-cost levels | hand | correct |
| §9.1 | derivation of (6), (7) by volume | hand | valid; (fit) missing |
| §9.2–9.3 | round dual, identity (8), prefix bound | exact | correct |
| §9.4 | structural remarks | hand | reasonable, informal |
| §10 | net bound, gluing, metric comparison, transport, topology remark | hand; exponents exact | correct |
| §11 | table and thresholds | exact | correct |
| §12 | verifier and Lean | re-run | reproduced; the Lean replay Draft B omitted is now done |

## 3. Why several shapes help

Notation: n = d−1, B = n−1, p = 1/(1+β), α = 1/(1−g). Platform i has block duration x_i (x_0 = 1), short semiaxis a_i, volume A_i, all as base-S logarithms. F_i = g − p(1−x_i) is the narrowest well the smoothness budget allows at depth S^{x_i}.

Draft B leaves two resources unused:

1. **Well widths fall faster than proportionally.** Below g = p, F_i/x_i decreases with depth and reaches 0 at x = 1 − g/p. Draft B switches to widths a·x_i after two blocks. Here every transition uses F_i, there are finitely many platforms, and a platform-free tree with a bounded well finishes. This is Draft B's own §8 device, used at every d. It alone gives the "straight" column of §1.
2. **The short axis may be shorter than the next block duration.** Draft B always has a_i > x_{i+1}. Dropping this needs the new connection of §5.2, and gives 7/4 and 19508/9849.

Draft B's repeated-shape limit 53/27 was the limit of two particular shapes, not a wall.

## 4. Upper bound for the class

**Class.** Draft B's §9.1 model: static convex platforms (any ellipsoid shapes, any orientations, any unequal levels and fanouts) with full-depth wells, single-pointer hit accounting and hits charged by volume, plus (fit). For i ≥ 1 its necessary rows are:

| Row | Inequality | Meaning |
|---|---|---|
| conn | n F_{i−1} ≤ A_i − a_i | escaping a known platform crosses a shell in time ≥ S^{a_i} |
| fit | F_{i−1} ≤ a_i | §2.5 |
| last | A_i ≤ B x_i | last stage: centres confined to a ball of radius S^{x_i} |
| stage (i ≥ 2) | A_i + x_{i−1} ≤ A_{i−1} | first stage inside platform i−1 |
| last-short (i ≥ 2) | A_i ≤ a_{i−1} + (B−1) x_i | last stage, also confined by the parent's short axis |

*Short chains.* If only M platforms exist, the tree below has none, so F_M ≤ 0 and x_M + nF_M ≤ A_M. Extend the chain by x_j = 0, a_j = F_{j−1} for j > M, with A_{M+1} = min(0, A_M − x_M, a_M) and A_j = min(A_{j−1}, a_{j−1}) after that. Here F_j = g − p ≤ F_M ≤ 0 for j > M, and a_M ≥ F_{M−1} ≥ F_M. So every term in each minimum is at least (n+1)F_{j−1}, which is conn and fit; the other rows hold by the choice of the minimum. The certificates below are exact identities and use no sign condition on the variables, so they cover short chains too.

**Theorem 1.** In the class, g ≤ (n−1)/(n+1+1/p), that is **α ≤ (d+1+β)/(3+β)**, whenever (n+1)p ≥ n−2. Otherwise the bound exceeds the cap g ≤ p.

*Proof.* conn + fit give (n+1)F_{i−1} ≤ A_i. So (n+1)g ≤ A₁ ≤ Bx₁. Also (n+1)(g − p + px₁) ≤ A₂ ≤ A₁ − x₁ ≤ (B−1)x₁. Hence (n+1)(p−g) ≥ ((n+1)p − (B−1))x₁ ≥ ((n+1)p − (B−1))(n+1)g/B, which rearranges to the claim. In the other regime ((n+1)p < n−2), (n−1)/(n+1+1/p) ≥ p follows because it is equivalent to (n+1)p ≤ n−2. ∎

At β = 1 this is (d+2)/4: 5/4, 3/2, 7/4 and, at d = 6, exactly 2. So d = 6 is the critical dimension, and one more row decides it.

**Theorem 2 (d = 6, β = 1).** In the class, g ≤ 9659/19508, so α ≤ **19508/9849**.

*Proof.* Multiply the rows (as slacks) by the following numbers over 19508 and add. The sum is exactly 9659/19508 − g. ∎

| Transition | conn | fit | last | stage | last-short |
|---|---:|---:|---:|---:|---:|
| 1 | 38 | | 919 | | |
| 2 | 1118 | | 199 | 881 | 38 |
| 3 | 364 | | | | 1118 |
| 4 | 1040 | | | 754 | 364 |
| 5 | 338 | 338 | | 78 | 1040 |
| 6 | 780 | 780 | | 780 | |

### 4.1 Exactly what blocks α = 2 at d = 6
**The row last-short**: the last-stage draws must fit inside the parent platform, whose short axis is too short. At g = 1/2 the self-similar chain

    x_{i+1} = (3/4)x_i,   A_i = 4x_i,   a_i = (2/3)x_i

satisfies conn, fit, last and stage, all with equality. It violates last-short by x_i/12, because the short axis (2/3)x_i is below the child duration (3/4)x_i. Removing last-short alone moves the optimum to exactly g = 1/2. Removing fit alone still gives an optimum below 2 (at most 1.9952).

The weights of conn at i and last-short at i+1 coincide for i = 1,…,4. So for those pairs only the sum matters:

    A_{i+1} ≤ A_i − nF_{i−1} + (B−1)x_{i+1}.

This suggests that non-convex platforms (combs or foams, thin locally but large) do not help either: a path that takes time S^{x_{i+1}} to leave such a cell exposes the well throughout the cell. That is a heuristic, not a theorem. A route to α = 2 would need a genuinely different mechanism, such as partial-depth crossings, moving platforms, or different progress accounting.

## 5. Constructions attaining the walls

**Theorem 3 (sufficient condition).** Let n ≥ 3, 0 < g < p, and let (x_i, a_i, l_i), i = 1..N, with A_i = a_i + B l_i and x_N = 1 − g/p, satisfy strictly:

- a_i < l_i < x_i, x_1 < 1, x_{i+1} < l_i, a_{i+1} < a_i;
- every row of §4;
- departure along the long axes: nF_{i−1} < a_{i−1} + (B−1)l_i (i ≥ 2);
- exit wait: x_i + nF_i < A_i;
- rounding: 2l_i < x_{i−1} + F_i.

Then C_{d,β}(ε,1,1) ≥ c ε^{−1/(1−g)} for small ε.

### 5.1 Levels inside a block
Interpolate linearly from (x_i; a_i, l_i) to (x_{i+1}; min(a_i, x_{i+1}) − η, x_{i+1} − η). Shrink the parameter each time by the factor (l_i − x_{i+1} + η)/(x_i − x_{i+1}) < 1. The next duration then exceeds every current displacement. The slack in t + A_{i+1} < Σr is affine in the parameter and positive at both ends (stage and last-short), so it is positive throughout. After finitely many levels the final displacement is used. The root starts from equal displacements just above (1 + A_1)/n. Below platform N there are no platforms and the well has bounded width. The same interpolation leads to a small duration, after which R = T^{13/20} and D = T^{4/5} repeat.

### 5.2 The L-shaped connection
This is used at a platform boundary when a_i < x_{i+1}. A straight segment fails there: at speed O(1) it must be parameterized by a long axis, which leaves the ellipsoid too slowly. Instead move first along the short axis, then along the remaining axes. Let L₁, L₂ be the longitudinal lengths of the two legs (short axis, one long axis), both with alternating signed draws, and let H = p_X(T_e − t − 2W₊) be the remaining time. Set

    θ₁ = p_X(L₁ − p_X(H − L₂)),      θ₂ = p_X(L₂ − H).

- *Path.* θ₂ > 0 forces θ₁ = L₁, so the legs do not overlap. The path is C², its speed is at most 27 on leg 1 and 63 on leg 2, and its acceleration is O(1/w(X)). No new random draw is needed, so dates, tests and the miss simulation are unchanged. Increase the constant 16 in the partition so that both legs fit.
- *Leg 1 hit, entrance known.* All B coordinates off the short axis equal the unknown child exit, at scales S^{l_{i+1}}. Remaining time determines L₂ up to O(w), and the fresh long draw has scale S^{x_{i+1}−η}. Probability ≲ w^n/(S^{x_{i+1}−η}·S^{Bl_{i+1}}). Multiplied by S^{x_{i+1}} positions this is the row conn.
- *Leg 2 hit.* The short coordinate is now the fresh draw at scale about S^{min(a_i, x_{i+1})}. One long coordinate is fixed by the remaining time. The other B−1 are interpolants with a coefficient at least 1/2. This gives the "departure along the long axes" row.
- *Small gradients.* On leg 1 the travel vector is along the short axis, so the inner-product argument of §2.2 applies verbatim. On leg 2 the short offset is ≫ the platform's short axis, so that platform is zero near the well. The waiting argument before arrival is unchanged.
- *Future stages.* All draws are fresh and larger, so the stage estimate dominates.

### 5.3 Smoothness
Use the single width w(A) = (1 + (A−1)/D)^p with D = S^{x_N}. This is Draft B's §8 profile, and it has w(S^x) ≍ S^{F_x} at every platform depth. Draft B's estimates with U replaced by D + U apply:

- the Hessian is ≲ D·w(U)^{β−1} and the gradient ≲ D·w(U)^β;
- D = S^{1−(1+β)g} is exactly the smoothness budget;
- |∇Π| = o(A/w(A)) follows from fit, using p > 1/6;
- all power gaps are strict and N is fixed, so error terms vanish as S → ∞. Only the final platform-free tree uses S₀ large.

The rescaling to L = Δ = 1 is unchanged. ∎

### 5.4 Suprema and explicit values
The closed optimum is feasible at each value below, and an explicit strict chain with the same N exists. Convex combinations are strict, so every smaller exponent is attained.

| d | Platforms N | Explicit strict exponent (inclusive) | Supremum |
|---|---:|---:|---:|
| 4 | 2 | 100/67 | 3/2 |
| 5 | 4 | 1000/573 ≈ 1.7452 | **7/4** |
| 6 | 13 | **99/50** | **19508/9849** |
| 5, straight | 4 | 500/287 ≈ 1.7422 | 82/47 |
| 6, straight | 12 | 983/500 = 1.966 | 51762/26321 |

The two "straight" rows do not use §5.2 and already beat Draft B at d = 5 and 6. If a reader doubts the L-connection, those rows survive. Their suprema are for the listed N, not claimed optimal over all straight schedules. For β = 2/3 and 1/2, closed optima meeting Theorem 1 and strict chains at 99% of g are in the verifier: 17/11, 20/11, 23/11 and 11/7, 13/7, 15/7 for d = 4, 5, 6.

**d = 3.** Here last and exit wait force A₁ = x₁, so Theorem 3 does not apply. Use one transition with g slightly below p/(1+3p), x₁ = 1 − g/p, a₁ slightly above g and l₁ = x₁ − a₁ slightly above 2g. This is Draft B's §8 construction with its circular platform replaced by an ellipse. The product of the axes is still D, so the equality costs are still O(1/S₀) as in §2.1. The straight connection along the short axis costs S^{2g − l₁}, which now has strict slack. Hence every exponent below **(4+β)/(3+β)**, i.e. 5/4 at β = 1. The endpoint is not claimed.

## 6. Verification

`verify_counter_audit.py` was written from scratch (`int` and `Fraction` only, no `assert`): **52,882 checks, 70 of 70 mutations rejected**, each for its intended reason. It rebuilds Draft B's schedules from the prose, checks each wall as an exact identity, builds every level of every new tree, and tests the L-connection exhaustively on two small lattices.

| Mode | Runs | Exit | stderr bytes | stdout sha256 |
|---|---:|---:|---:|---|
| `python3 -I -B` | 3 | 0 | 0 | `199e9a61bba29f591110d3b8c2cd194789afbd10f4a47ae9fae92306e5ad1868` |
| `python3 -I -O -B` | 3 | 0 | 0 | same |
| `python3 -I -B -W error` | 3 | 0 | 0 | same |

Draft B's verifier was also re-run in the three modes: 36,716 checks, 40 mutations, sha256 `d1ebb314…` as it states.

**Lean 4.37.1, Draft B's file.** `lake build` succeeded and `leanchecker --fresh` exited 0. `#print axioms` over its 90 theorems: 49 use none, 41 use `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no extra axiom.

**Lean 4.37.1, `GdCounterAuditPlus.lean`** (26 theorems, imports only `Init`). `lake build` succeeded, with unused-variable lint warnings only, and `leanchecker --fresh` exited 0. It proves the four walls for β = 1 as implications over all integers, the blocked self-similar chain, the five strict chains, their closed optima, and every level of the five β = 1 finite trees for d = 4–6. Axioms: 11 use none; 10 use `propext, Classical.choice, Quot.sound` (wallD3, wallD4, wallD5, d6part6, d6part5, d6part4, d6part3, d6part2, d6part1, wallD6); 5 use `propext, Classical.choice` (d4_tree, d5_tree, d5s_tree, d6_tree, d6s_tree). No `sorry`, no added axiom. d = 3 and β < 1 constructions are checked in Python only.

Transcripts are in `lean_receipt.txt`. The Lean statements concern exponents only; they do not formalize the oracle lower bound.

## 7. Limits
- Nothing here is a bound on all algorithms' true complexity from above. The best upper rate known from the paper at d = 3–6 is still ε⁻².
- Theorems 1 and 2 bound a class of constructions. They are not universal no-go results.
- Theorem 3's analytic and probabilistic parts are not formalized. The first things to review are §5.2 (leg 1 and leg 2 hit bounds) and §5.3 with several platform transitions.
- Constants depend on the chosen exponent and are extremely small. All statements are asymptotic.
- The lattice test and ragged-tree test are finite sanity checks, not proofs.

## 8. Files
`SHA256SUMS` covers the report, verifier, verifier output, Lean source and Lean receipt.

| File | sha256 |
|---|---|
| verify_counter_audit.py | `9ab0f614bb44f4105cd5dc6ba905212675d5e38ec69e702d4c503a98ae89146b` |
| verify_output.txt | `199e9a61bba29f591110d3b8c2cd194789afbd10f4a47ae9fae92306e5ad1868` |
| GdCounterAuditPlus.lean | `bcf1f872a8939644476f728be96da44a80a2562dc1c295c2537049682b7cf554` |
| Draft B report (input) | `5e46cc7ba7034f7853c984cd806493162fdc7a5c35086dc4686e6854a91b74fa` |
| Paper text used (`pdftotext` of arXiv:2612.39689v1) | `379d5251efe3385f02f0ce56de49bbcc16e081b9818c69654fd2e41c1ae3478d` |
