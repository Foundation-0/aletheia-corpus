# Several tail levels, same one-level certificate

This note describes `mech_a_j_relaxation.patch` for `tristanbuckmaster/navier-stokes`. The patch lets the Python checks accept more than one tail level. A certificate that still has one level keeps the same yes or no answers. The Lean type `PieceWeights` is already indexed by the number of pieces. The patch does not change Lean.

Line numbers below were read from commit `04d6f97`.

## Locks in the Python sources

`certificate/nsorbit/weights/functions.py` line 73 requires `J == 1`, where `J = len(levels)`. The message is "there is not exactly one tail level".

`certificate/nsorbit/weights/tail.py` lines 109-110 require every forcing mode to lie in the diamond of `levels[0]`. The message is "no mode of a forcing field lies in a piece".

`certificate/nsorbit/plane/admissible_charge.py` lines 55-57 require one level, zone 1, and `top_block == levels[0]`. Line 58 sets `l_star = levels[0]`. Line 122 indexes `class_functions[(1, 0)]`.

`certificate/nsorbit/final.py` lines 244-246 compare `fields["largest_force_mode"]` with `weights["first_tail_level"]`. Lines 247-248 still require `count["lb"] <= weights["first_tail_level"]`. That second check stays.

`certificate/nsorbit/weights/tail.py` lines 283-285 already require a zone in `1 .. len(levels)` and `top_block == levels[zone - 1]`. The patch does not edit those lines. The `J == 1` lock in `functions.py` is what keeps a second zone out of reach.

`tail.py` line 449 still writes `first_tail_level` from `levels[0]` and `last_level` from `levels[-1]`. The patch does not edit that writer. With one level the two numbers are equal, so `final.py` can read `last_level`.

## Lean contract

`lean/CoerciveChallenge.lean` line 732 defines `structure PieceWeights (C : Type) (nE nM : ℕ)`. There is no `J == 1` field. `multiplierGap` at line 860 is the period pairing of the force, minus `c` times the weighted energy, minus `cμ` times the seminorm, minus the actuator pairings.

`lean/CellLayerChallenge.lean` line 5200 sets coercivity to `3 / 50`. `certificate/nsorbit/checks/clauses.py` line 22 stores the same constant as `Fraction(3, 50)`. Python still builds one epsilon piece and one mu piece per level, so `nE` and `nM` stay equal to `J`. Lean allows those two sizes to differ. The patch does not change that.

## The four edits

Apply the patch with `patch -p1` from the repository root. Paths in the diff are `a/certificate/...` and `b/certificate/...`.

`functions.py` requires `J >= 1`. The message becomes "there is not at least one tail level". The next line still requires increasing integer levels and one piece per level. With one level, `np.diff` is empty and that increasing check still passes.

`tail.py` sets `forcing_level = levels[-1]` and uses that level for the forcing diamond. With one level, `levels[-1]` is `levels[0]`.

`admissible_charge.py` keeps the one-level branch as its own predicate. The message and `l_star = levels[0]` stay. With two or more levels, each cell has a zone in `1 .. J` and `top_block` equal to `levels[zone - 1]`.

A cell that is not strict exterior must use the highest zone. The test reads the closest corner, low rho and low z, as the float64 that was stored, then compares `rho^2 + z^2` with `165^2` in integer arithmetic on the significand from `math.frexp`. Equality stays inside the disk. A negative or non-finite corner is not treated as exterior. `l_star` becomes `int(levels[-1])`.

Float multiplication can put that same corner on the other side of the circle. The pair `0x1.d2b0c30200317p+6`, `0x1.d2b0c30200315p+6` is outside by the integer test and not outside by `rho * rho + z * z > 165.0 * 165.0`.

The class-function index becomes `(enc.level(l_star + 1), enc.level(v_q))`. `TailEnclosures.level` is `tail.py` line 64. With one level and `v_q <= l_star`, that pair is `(1, 0)`, which is the old index.

`final.py` compares the largest forcing mode with `weights["last_level"]`. The `l_b` check still reads `first_tail_level`.

## Fraction checks

`mech_a_oracle.py` repeats the predicates with `fractions.Fraction`. On one level it agrees with the old forcing gate on 7,726 cases. On levels `[40, 78]` the new gate accepts 18,643 modes in the outer diamond, and 12,084 of those fail the old gate.

The multiplier gap with pairing 1, energy 1, seminorm 0, no actuators, `c = 3/50`, and `c_mu = 1/10` is `47/50`. One actuator term of `1/10` makes the gap `21/25`. The difference is `1/10`. The float of `47/50` stays within 2 ulps of the fraction.

A unit-Omega1 transport floor (Omega1 = 1, force scale `|y| / 2`) clears `c = 3/50` at radius 166 when `k = 11`. The margin is `3533/344450`, the reduced form of `14132/1377800`. `k = 10` is negative as an integer and as a float.

`LIMITS.md` row 45 records Omega1 in `[17.4245371, 17.4245599]`, so this floor is stricter than the certified run. The floor is a stated normalization. It does not count cells the certificate turned off.

## Port files and the stack

`LIMITS.md` section 0 records radius 165, held exactly, and 80,670 data files. It also records 2,548 cells and no cell corner on the circle. `certificate/nsorbit/data/read.py` line 59 sets `PORT_FILES = 75799`. Line 60 sets `HOLD_FILES = 1334`. The ratio `75799/80670` rounds half-up at the hundredth to 93.96 percent. That ratio counts every port file.

On the alpha1 cell table the port files split as 75,022 interior, 210 on cells that meet `|y| = 165`, and 567 strict exterior. As shares of the 75,799 port files, half-up at the hundredth, those are 98.97 percent, 0.28 percent, and 0.75 percent. Cells split as 1,334 interior, 32 that meet the disk, and 1,182 strict exterior.

The 567 exterior port files sit on 27 cells, 21 files on each cell, in folders `040` through `114` (21 folders, 27 files in each). The other 1,155 exterior cells have no port file. The patch does not delete those files and it does not shrink the alpha1 archive. It lets a later certificate use more than one tail level.

The 567 exterior port files all sit on cells whose unit-Omega1 floor is below 78. The other 363 exterior cells have that floor at 78 or above and hold no port files.

The mesh is a quadtree: four children, depth at most 15, 3,397 nodes. 867 cells have at least one port file, and the heaviest cell has 119. A heavy-child-first post-order walk keeps a stack whose peak `P(T)` is 125 port slots. Light-first peaks at 164. Geometric child order peaks at 130. The unit-pebble peak is 12. The Strahler number is 6. `P(T)` is how many slots are live together. The files remain on disk.

A balanced 8-ary tree of depth 4 and leaf weight 5 peaks at 33 port slots in both child orders. Its Strahler number is 5 and its unit-pebble peak is 29. A skewed tree, one chain plus seven leaves at each internal node, peaks at 12 when the heavy child goes first and at 33 when the light child goes first. Its Strahler number is 2 and its unit-pebble peak is 8.

`cert_leaves.json` holds the rows `[level, i, j, port count]`. Its SHA-256 is `575894fa0013123a4936bc92d8e9178558fa1d05de0152a6f86fb97e64f6b15c`. `test_mech_a_pack.py` pins these numbers. If `NS_REPO` names a checkout, the same test dry-runs `patch -p1` and does not write the tree.
