# Rigid frames, prestress, buckling and straight falls: statements, examples and limits

This report lists what the Lean project proves, with one exact example for each result. It covers four topics: counting the motions of a frame, stiffening a loose frame by tension, the load at which a column buckles, and when a falling frame stays above its base.

The general theorems hold over every ordered field, so they apply to real coordinates as well as to fractions. Every ordered field contains the fractions (`Embed.lean:133 emb_ofRat`).

Certificates about frames, prestress, columns, the cusp and mirror cuts state their claims over every ordered field. The other certificates about falling frames, and the examples, are statements about fractions.

## 1. Counting motions

A frame has `V` joints in `d` dimensions and `E` bars. The rigidity matrix has one row per bar. A vector in its kernel is a first-order motion. Moving the whole frame gives the trivial motions, and `m` counts the independent motions beyond them. A self-stress is a set of bar forces in balance, and `s` counts the independent ones.

| Statement | Lean source |
|---|---|
| For every matrix, `dim ker A + rows = dim ker A^T + columns` | `LinAlg.lean:316 index_law` |
| `m - s = d V - E - t`, where `t` is the number of independent trivial motions; no condition on the frame | `Rigidity.lean:322 maxwell_calladine_general` |
| `t = d (d + 1) / 2` if different rigid motions move the joints differently | `Rigidity.lean:336 maxwell_calladine` |
| Removing one bar either ends one self-stress and frees nothing, or frees one motion and keeps all self-stresses | `Rigidity.lean:375 cut_alternative` |
| `K(3,3)` in the plane has a self-stress exactly when its six joints lie on a conic, if the first three joints are not in line | `Conic.lean:199 k33_stress_iff_conic` |

The count alone does not decide rigidity. These frames show it.

| Frame | `m` | `s` | `m - s` |
|---|---|---|---|
| Triangle | 0 | 0 | 0 |
| Triangle pressed onto a line | 1 | 1 | 0 |
| Square of four bars | 1 | 0 | 1 |
| Square with both diagonals | 0 | 1 | -1 |
| `K(3,3)` with joints (0,0), (2,0), (1,2) and (3,1), (-1,1), (1,-1) | 0 | 0 | 0 |
| `K(3,3)` with joints (1,0), (0,1), (-1,0) and (3/5,4/5), (-3/5,4/5), (0,-1) | 1 | 1 | 0 |
| Tetrahedron in space | 0 | 0 | 0 |
| Double banana in space, 8 joints and 18 bars | 1 | 1 | 0 |

The second `K(3,3)` lies on the unit circle. `Examples.lean:32 k33_flexible_on_circle` derives its flex from the conic theorem, without a certificate.

## 2. Stiffening by tension

For a self-stress `w` let `Q(v)` be the sum of `w_e |v_i - v_j|^2` over the bars. The prestress stabilizes the frame if `Q(v) > 0` for every motion that is not trivial.

| Statement | Lean source |
|---|---|
| A motion extends to second order exactly when `Q(v) = 0` for every self-stress | `Prestress.lean:121 second_order_iff` |
| Under a stabilizing prestress only trivial motions extend to second order | `Prestress.lean:191 second_order_rigid` |
| The first moving term of every exact power-series motion is then trivial | `Prestress.lean:279 formal_rigid` |
| With enough pins, no other placement near the frame has the same bar lengths | `Local.lean:135 local_rigid` |
| `-w` destabilizes exactly when `w` stabilizes | `Prestress.lean:178 destabilizes_neg_iff` |
| With reversed forces the elastic energy falls below zero for an explicit range of amplitudes | `Prestress.lean:340 elastic_falls` |
| If the stress matrix is a sum of squares and two rank conditions hold, every placement that respects cables, struts and bars is congruent to the given one, in any dimension | `Global.lean:98 global_congruent` |

| Example | Forces | Result |
|---|---|---|
| Three joints in line | 2, 2, -1 | the flex is stiffened |
| The same line | -2, -2, 1 | the flex releases energy |
| Four joints in line | 3, 3, 3, -1 | two flexes, pivots 6 and 1/2 |
| Flat square with crossing struts, in space | 1 on four cables, -1 on two struts | the fold out of the plane is stiffened |
| `K(3,3)` on the circle | 10, -5, 4, 20, 20, -4, -5, 10, 4 | the flex is stiffened, pivot 1350 |
| Convex pentagon, five cables and three struts | 627, 722, 456, 264, 418, -418, -288, -242 | unique up to congruence in any dimension |
| Octahedron, twelve cables and three struts | 1 and -2 | unique up to congruence in any dimension |

## 3. Buckling

The column has rigid links of length `L` with springs of stiffness `k` at the inner joints. Its ends are held in line and it carries the load `P`. The energy is taken to second order in the sideways positions.

| Statement | Lean source |
|---|---|
| If no shape has negative energy at `Pc` and one bent shape has energy zero, then `Pc` is the critical load, for any number of links | `Column.lean:75 threshold_exact` |
| Two links: stable exactly below `2 k / L`, unstable exactly above | `Column.lean:174 two_link_threshold` |
| Three links: stable exactly below `k / L` | `Column.lean:207 three_link_stable_iff` |
| An imperfection `e` grows to `e Pc / (Pc - P)`, for two links and for the symmetric shape of three | `Column.lean:287 amplification` |
| At `Pc` an imperfect column has no equilibrium | `Column.lean:300 no_equilibrium_at_critical` |
| For large rotations of two links with springs that soften, the barrier is `2 k (1 - P / Pc)^2` | `Column.lean:342 soft_barrier` |
| The load acts as a prestress of `-P / L` in every link | `Column.lean:414 column_is_prestress` |

The last line ties this section to the previous one: buckling is prestress of the wrong sign.

With `k = 3` and `L = 2` the certificates prove the critical loads 3 (two links) and 3/2 (three links). With `k = L = 1` four links hold at 0.585 and give way at 0.586. Six links hold at 0.267 and give way at 0.268. The textbook values are `2 - sqrt 2` and `2 - sqrt 3`; Lean proves the brackets, not these closed forms.

The cusp potential is `V(x) = x^4 / 4 - a x^2 / 2 - b x`, with slope `V'(x) = x^3 - a x - b`. A two-link column with a side support and a side force has this energy (`Cusp.lean:458 column_is_cusp`).

| Statement | Lean source |
|---|---|
| At most one equilibrium if `4 a^3 < 27 b^2` or `a <= 0` | `Cusp.lean:69 unique_equilibrium` |
| Exactly two equilibria if `4 a^3 = 27 b^2` and `a > 0` | `Cusp.lean:82 wall_equilibria` |
| Exactly three equilibria if `4 a^3 > 27 b^2`, given the root property | `Cusp.lean:177 three_equilibria` |
| Two wells exactly if `4 a^3 > 27 b^2`, given the root property | `Cusp.lean:378 double_well_iff` |
| At `a = 3 r^2`, `b = 2 r^3` the jump from `-r` to `2 r` releases `27 r^4 / 4` | `Cusp.lean:433 fold_release` |
| For any larger `b` every equilibrium is more than `3 r` away from `-r` | `Cusp.lean:439 snap_through` |

The root property says that a cubic of this form has a root where it changes sign. The fractions lack it (`Examples.lean:103 rationals_lack_roots`), so it is a stated assumption. That the real numbers have it is standard, but it is not proved here.

| `a`, `b` | Certified |
|---|---|
| 7, 6 | wells at -2 and 3, barrier at -1, heights 3/4 and 32 |
| 3, 1.99 | three equilibria, each in its own interval |
| 3, 2 | jump 3, released energy 27/4 |
| 3, 2.01 | one equilibrium, between 2 and 2.01 |

## 4. Falling frames

The frame consists of point masses joined by members. Time advances in exact steps: first the velocities, then the positions. Member forces may be anything. A removed member carries nothing, and a removed support gives no reaction.

| Statement | Lean source |
|---|---|
| Horizontal momentum changes only through the ground | `Collapse.lean:127 momentum_step` |
| Angular momentum about the centre of mass changes only through the ground, for every step size | `Collapse.lean:148 spin_step` |
| On a level base, both stay zero exactly when at every step the horizontal reactions cancel and the vertical ones have no moment about the centre of mass | `Collapse.lean:224 zero_drift_iff` |
| Horizontal momentum stays zero exactly when the horizontal impulse up to every time is zero | `Collapse.lean:262 no_momentum_iff_impulse` |
| Mirror-symmetric cuts of a mirror-symmetric frame keep the centre of mass on the axis with no horizontal or angular momentum, if the force laws respect the mirror | `Collapse.lean:388 symmetric_cuts` |
| If loaded members are vertical and the ground pushes only upward, no mass moves sideways | `Collapse.lean:268 footprint_fixed` |

After an asymmetric cut the remaining supports stand on one side of the centre of mass, at distance `d` or more. They can push but not pull.

| Statement | Lean source |
|---|---|
| If the centre of mass sinks with acceleration `a`, the moment is at least `M (g - a) d` | `Toppling.lean:29 asymmetric_cut_moment` |
| It is zero only in free fall | `Toppling.lean:40 moment_zero_iff_free_fall` |
| At release a single free support carries `M g I / (I + M d^2)`, less than the weight | `Toppling.lean:69 release_exact` |
| A support that also holds sideways pushes the frame sideways from the first instant | `Toppling.lean:106 pinned_release` |
| If the outermost column is strong enough, weakening it alone is the least counter-cut | `Toppling.lean:140 least_counter_cut` |
| A counter-cut that comes `p` steps late leaves a tilt | `Toppling.lean:229 delay_leaves_tilt` |
| With `f` steps of free fall, the tilt stays within `T` exactly when `p (p + 1 + 2 f) <= 2 I T / (dt^2 M0)`, where `M0` is the moment | `Toppling.lean:246 delay_bound` |

| Example | Certified |
|---|---|
| Two-bay truss, middle support first, then the outer pair | falls 12/25 with no sideways motion |
| Frame without symmetry on two supports, both cut in one step | no rotation |
| The same frame, one support cut first | angular momentum 52/3 (`Examples.lean:84 order_of_cuts`) |
| Uniform beam of weight 120 released at one end | the other support carries 30 at that instant |
| Columns at -1, 1, 3 with force 10 each | least counter-cut 10, all at 3 |
| Columns at -1, 1, 2, 3 with forces 10, 10, 10, 5 | least counter-cut 15, taken from two columns |
| Counter-cut two steps late | rotation stops after two more steps, tilt 3/100 stays |

## 5. Phrasings that had to be corrected

| Usual phrasing | Problem | What is proved |
|---|---|---|
| `V'` is monotone if `4 a^3 < 27 b^2` | false for `a = 3`, `b = 4` | monotone exactly if `a <= 0` (`Cusp.lean:30 cuspF_mono_iff`) |
| No drift if horizontal forces cancel and vertical forces have no moment | false if the horizontal forces act at different heights (`Collapse.lean:412 level_base_needed`) | true on a level base |
| A zero total impulse is enough | momentum can be nonzero in between | the impulse must be zero up to every time |
| Symmetric cuts keep the footprint | two masses can be pushed apart symmetrically (`Collapse.lean:419 symmetric_spread`) | the centre line stays; the width stays under an extra condition |
| An asymmetric cut gives a moment of at least `M g d` | at release the reaction drops below the weight | the bound holds while the frame is held up |
| Reversed prestress collapses at any amplitude | stretching can win at large amplitudes | an explicit range of amplitudes |

## 6. Certificates

There are twelve kinds. For each kind Lean defines a function that lists the faults of a certificate. A theorem `sound` in `Checker.lean` states that a certificate without faults proves its claim. The kernel evaluates this function on all 120 certificates of the suite.

| Topic | Genuine | Tampered |
|---|---|---|
| Counting motions | 8 | 9 |
| Prestress | 11 | 12 |
| Columns and cusp | 18 | 12 |
| Falling frames | 15 | 35 |
| Sum | 52 | 68 |

The Python checker gives the same fault list as Lean on every one of them. All 55 fault names occur. Python also refuses 22 malformed inputs; in Lean such inputs do not have the right type.

Two more tests run in Python. A second method decides each accepted claim again from the raw data, for example by ranks, determinants or root counting. Then every single entry of the genuine certificates is changed in turn. Of 4104 changes, 3931 are rejected, 69 are refused and 104 are still accepted. The second method confirms those 104.

The tests give the same output in three Python modes, with nothing on the error stream (`receipt.json`).

## 7. What the Lean check covers

The project has 22 modules, 543 theorems and no import from outside Lean's core library. The build has no warnings; one style check, on unused section variables, is switched off in the sources. The kernel rechecks every declaration from an empty environment. The theorems use only `propext`, `Classical.choice` and `Quot.sound`. The full output is in `lean_replay.txt`.

## 8. Limits

- The falling frame is a step-by-step model. No statement about continuous time is proved.

- Material failure, friction, contact, debris and air are not modelled. The results are no guide for real demolition.

- Except for the two-link column, buckling is treated to second order in the sideways positions.

- `local_rigid` proves that a safe distance exists. It does not give its size.

- The prestress and global certificates use sufficient conditions. A frame can be rigid without having one.

- Critical loads that are not fractions can only be bracketed.

- The Python programs are tested, not proved.

## 9. What is new

| Label | Meaning | Content |
|---|---|---|
| N0 | known mathematics | the counting law, the conic theorem, prestress stability, Euler loads, the cusp, the balance laws |
| N1 | new work on known mathematics | the Lean proofs without external libraries, the certificate format with its proofs, the test suite |

No new mathematics is claimed. Three short web searches found no earlier formal proof of these results. That is not a full literature search.

## 10. Sources of the known results

- J. C. Maxwell, On the calculation of the equilibrium and stiffness of frames, Philosophical Magazine 27, 1864.

- C. R. Calladine, Buckminster Fuller's "tensegrity" structures and Clerk Maxwell's rules for the construction of stiff frames, International Journal of Solids and Structures 14, 1978.

- E. D. Bolker and B. Roth, When is a bipartite graph a rigid framework?, Pacific Journal of Mathematics 90, 1980.

- R. Connelly, Rigidity and energy, Inventiones Mathematicae 66, 1982.

- R. Connelly and W. Whiteley, Second-order rigidity and prestress stability for tensegrity frameworks, SIAM Journal on Discrete Mathematics 9, 1996.
