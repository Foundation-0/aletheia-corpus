# Reproduction receipt for Foundation-0/math0 pull request 622

**PASS for the guarded Lean build and fresh replay, all isolated runs and the pinned checksums.** The mathematical scope and the negative answer to Section 9 Question 3 are detailed in the [audit](MATH0_622_TOMOGRAPHY_CONVERGENCE_WHYPEEL.md). The general classification uses explicit spectral and realization hypotheses. This receipt makes no claim of end-to-end formalization of the underlying real dynamics.

## Pinned input

[PR 622](https://github.com/Foundation-0/math0/pull/622) by zero-aska, “Add study: Lefschetz defect of greedy Pisot clocks and classification of exact clocks”. Branch `claude/friendly-franklin-q2fnk7`, head `3c49bfff89c52237e9fba8eefb2a5ef9846eed41`. Six added files, +16234/−0. Zero conversation comments and zero review comments at harvest. Metadata including the complete body and comment list is in [pr622.json](t0_pr622/pr622.json). REST metadata and paginated reviews accompany it. No checkout or nested repository was created.

```sh
gh pr view 622 --repo Foundation-0/math0 --json headRefOid,body,comments,title,author,files
gh api -H 'Accept: application/vnd.github.raw+json' "repos/Foundation-0/math0/contents/$path?ref=3c49bfff89c52237e9fba8eefb2a5ef9846eed41"
```

The second command was run once per returned file path. The raw file SHA-256 values follow.

```text
7026f998daba7b4a4ac2b859d2e46543f1f616df90aa6078d24466ef6a690eec  studies/pisot_clock_lefschetz_defect_and_metallic_rigidity/CERTIFICATES.json
0ab5a717beb5f9619453478ce89c3702b5a4eaad99569511dab44f30029097e2  studies/pisot_clock_lefschetz_defect_and_metallic_rigidity/MANUSCRIPT.md
233a9f1beae4ce62ede10d63c683d9d58aefa2449d75fc23738fa39a8c2fcfd0  studies/pisot_clock_lefschetz_defect_and_metallic_rigidity/README.md
97276e47d32953c700e32ac681629ae22ce8cc4a8345c4ba8b877297ce4fa5f0  studies/pisot_clock_lefschetz_defect_and_metallic_rigidity/SHA256SUMS.txt
57f57dabd108497f32be3bbe94e9acf1b7b2c1394fb3b6925f7b464324723a56  studies/pisot_clock_lefschetz_defect_and_metallic_rigidity/independent_oracle.py
0d03019792c0a91670650eb8586fd668742b25cac9817c955b59f569bd0a42a9  studies/pisot_clock_lefschetz_defect_and_metallic_rigidity/verify_lefschetz_defect.py
```

Upstream `sha256sum -c SHA256SUMS.txt` from the study directory returned 0. Its own manifest covers the other five files.

```text
CERTIFICATES.json: OK
MANUSCRIPT.md: OK
README.md: OK
independent_oracle.py: OK
verify_lefschetz_defect.py: OK
```

## Kernel runs

All runs used the artifact root with `export LEAN_PATH=.`. The compiler output is the complete axiom report, one line for every named theorem. The only dependencies printed are standard Lean foundations. A zero-byte stream is shown as an empty code block. Commands are recorded in [kernel.sh](evidence/kernel.sh).

### version

```text
python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- lean --version
```

RC=0

stdout (106 bytes, SHA-256 `5e9a25eeb9848082754640e5a8511f22bb8e57550dea00a471bf0ff763af93b7`)

```text
Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)
```

stderr (0 bytes, SHA-256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`)

```text
```

### lean

```text
python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- lean -o PisotClockLefschetzRigidity.olean PisotClockLefschetzRigidity.lean
```

RC=0

stdout (4748 bytes, SHA-256 `87384fcf48416adcba793eb102b273b65eb0b7ca6c493ed3cfc0c87e518af3ca`)

```text
'PisotClock.total_append' depends on axioms: [propext]
'PisotClock.mom_append' depends on axioms: [propext]
'PisotClock.mom_scaled' depends on axioms: [propext]
'PisotClock.shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.lift_filter' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.sieve_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.isolate' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.finite_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.alternating_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.SplitData.closed_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.nz' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.below' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.strict_drop' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.SplitData.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.SplitData.quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.SplitData.constant_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.SplitData.rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.commute' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.act_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.newton' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.defect_zeta' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.parry_zeta' does not depend on any axioms
'PisotClock.periodic_word' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.walk' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.attains_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.metallic_no_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.coercive_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.budget_trap' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.return_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.Realization.census_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.Realization.smith_of_census' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.Realization.exact_of_smith' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.Realization.unique_metallic' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.Realization.classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.Quadratic.basis_swap' depends on axioms: [propext]
'PisotClock.Quadratic.norm_power' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.Quadratic.metallic_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.Quadratic.recurrence' does not depend on any axioms
'PisotClock.Quadratic.companion_power' depends on axioms: [propext]
'PisotClock.Quadratic.return_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.Quadratic.golden' does not depend on any axioms
'PisotClock.Quadratic.silver' does not depend on any axioms
'PisotClock.Plastic.collision' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.Plastic.counts' does not depend on any axioms
'PisotClock.Plastic.no_equality' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.Plastic.first_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.full_class' does not depend on any axioms
'PisotClock.full_state' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.saturated_return' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.maximal_return' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.SplitData.common_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.SplitData.quadratic_negative' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.SplitData.quadratic_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.SplitData.cubic' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.Matrix.integer_count' depends on axioms: [propext]
'PisotClock.Matrix.tribonacci' depends on axioms: [propext]
'PisotClock.Plastic.second_collision' depends on axioms: [propext, Classical.choice, Quot.sound]
'PisotClock.Plastic.second_counts' does not depend on any axioms
```

stderr (0 bytes, SHA-256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`)

```text
```

### checker

```text
python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- leanchecker --fresh PisotClockLefschetzRigidity
```

RC=0

stdout (0 bytes, SHA-256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`)

```text
```

stderr (0 bytes, SHA-256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`)

```text
```

## Isolated verification

Python 3.14.8. Each script ran from its own directory. [replay.py](evidence/replay.py) captures binary stdout and stderr separately and compares stdout byte for byte. The AST scan checks assertions, floating and complex literals, true division, float constructor names and absolute-path literals. All lists are empty. The raw streams are in `evidence/`. For each script the shared output appears once below. The supplementary table check uses integer enclosures. Its reference to the manuscript is line-specific.

### verify_lefschetz_defect.py

```text
t0_pr622/studies/pisot_clock_lefschetz_defect_and_metallic_rigidity/verify_lefschetz_defect.py
{'bare_assert': [], 'float_literal': [], 'true_division': [], 'float_ctor': [], 'absolute_paths': []}
python3 -I -B verify_lefschetz_defect.py RC=0 bytes=2296 stdout_sha256=60811c237444f9fabf83c64fc6047b96c4f6e29a0121df95a9ffc0f915bd0a40 identical=True stderr_bytes=0
python3 -I -O -B verify_lefschetz_defect.py RC=0 bytes=2296 stdout_sha256=60811c237444f9fabf83c64fc6047b96c4f6e29a0121df95a9ffc0f915bd0a40 identical=True stderr_bytes=0
python3 -I -B -W error verify_lefschetz_defect.py RC=0 bytes=2296 stdout_sha256=60811c237444f9fabf83c64fc6047b96c4f6e29a0121df95a9ffc0f915bd0a40 identical=True stderr_bytes=0
```

```text
integer 2            d=1 d*=|1  first E!=0 at n=None  max|E|=0  words n<=16
integer 3            d=1 d*=|2  first E!=0 at n=None  max|E|=0  words n<=10
integer 10           d=1 d*=|9  first E!=0 at n=None  max|E|=0  words n<=4
metallic m=1         d=2 d*=|10  first E!=0 at n=None  max|E|=0  words n<=16
metallic m=2         d=2 d*=|20  first E!=0 at n=None  max|E|=0  words n<=10
metallic m=3         d=2 d*=|30  first E!=0 at n=None  max|E|=0  words n<=8
metallic m=4         d=2 d*=|40  first E!=0 at n=None  max|E|=0  words n<=6
metallic m=5         d=2 d*=|50  first E!=0 at n=None  max|E|=0  words n<=6
metallic m=6         d=2 d*=|60  first E!=0 at n=None  max|E|=0  words n<=5
norm+1 m=3           d=2 d*=2|1  first E!=0 at n=1  max|E|=1  words n<=10
norm+1 m=4           d=2 d*=3|2  first E!=0 at n=1  max|E|=1  words n<=8
norm+1 m=5           d=2 d*=4|3  first E!=0 at n=1  max|E|=1  words n<=6
norm+1 m=6           d=2 d*=5|4  first E!=0 at n=1  max|E|=1  words n<=6
nonunit x^2=2x+2     d=2 d*=|21  first E!=0 at n=1  max|E|=16777215  words n<=10
nonunit x^2=4x-2     d=2 d*=3|1  first E!=0 at n=1  max|E|=16777216  words n<=8
tribonacci           d=3 d*=|110  first E!=0 at n=1  max|E|=2161  words n<=16
plastic x^3=x+1      d=3 d*=|10000  first E!=0 at n=4  max|E|=46  words n<=16
x^3=x^2+1            d=3 d*=|100  first E!=0 at n=2  max|E|=162  words n<=16
x^3=3x^2-1           d=3 d*=22|1  first E!=0 at n=1  max|E|=3798308  words n<=10
x^3=2x^2+x-1         d=3 d*=2|01  first E!=0 at n=1  max|E|=1373464  words n<=10
x^3=2x^2+1           d=3 d*=|200  first E!=0 at n=2  max|E|=22784  words n<=10
x^3=x^2+2x+1         d=3 d*=|20010  first E!=0 at n=1  max|E|=11041  words n<=10
x^3=2x^2+x+1         d=3 d*=|210  first E!=0 at n=1  max|E|=76453  words n<=10
nonunit x^3=2x^2+2   d=3 d*=|201  first E!=0 at n=1  max|E|=118423551  words n<=10
tetranacci           d=4 d*=|1110  first E!=0 at n=1  max|E|=55184  words n<=16
x^4=x^3+1            d=4 d*=|1000  first E!=0 at n=3  max|E|=736  words n<=16
x^4=2x^3+1           d=4 d*=|2000  first E!=0 at n=3  max|E|=798464  words n<=10
pentanacci           d=5 d*=|11110  first E!=0 at n=1  max|E|=493573  words n<=16
hexanacci            d=6 d*=|111110  first E!=0 at n=1  max|E|=1037480  words n<=16
PASS primary: 29 bases, ages 1..24
```

### independent_oracle.py

```text
t0_pr622/studies/pisot_clock_lefschetz_defect_and_metallic_rigidity/independent_oracle.py
{'bare_assert': [], 'float_literal': [], 'true_division': [], 'float_ctor': [], 'absolute_paths': []}
python3 -I -B independent_oracle.py RC=0 bytes=1729 stdout_sha256=9b7bb060500b6a9b556a223ac879ddce49e2626886d0c49df42f913605f4f5f3 identical=True stderr_bytes=0
python3 -I -O -B independent_oracle.py RC=0 bytes=1729 stdout_sha256=9b7bb060500b6a9b556a223ac879ddce49e2626886d0c49df42f913605f4f5f3 identical=True stderr_bytes=0
python3 -I -B -W error independent_oracle.py RC=0 bytes=1729 stdout_sha256=9b7bb060500b6a9b556a223ac879ddce49e2626886d0c49df42f913605f4f5f3 identical=True stderr_bytes=0
```

```text
metallic m=1     Y=[3] gaps=3 saturated=57  Delta(q): 1:0 2:0 3:0 4:0 5:0 6:0 7:0 8:0 9:0 10:0 11:0 12:0 13:0 14:0 15:0 16:0 18:0 24:0
metallic m=2     Y=[2] gaps=1 saturated=13  Delta(q): 1:0 2:0 3:0 4:0 5:0 6:0 7:0 8:0 9:0 10:0 11:0 12:0
metallic m=3     Y=[2] gaps=1 saturated=6  Delta(q): 1:0 2:0 3:0 4:0 5:0 6:0 7:0 8:0 9:0 10:0
metallic m=4     Y=[2] gaps=1 saturated=4  Delta(q): 1:0 2:0 3:0 4:0 5:0 6:0 7:0 8:0 9:0 10:0
norm+1 m=3       Y=[2] gaps=1 saturated=18  Delta(q): 1:1 2:1 3:1 4:1 5:1 6:1 7:1 8:1 9:1 10:1 11:1 12:1
norm+1 m=4       Y=[2] gaps=1 saturated=7  Delta(q): 1:1 2:1 3:1 4:1 5:1 6:1 7:1 8:1 9:1 10:1
norm+1 m=5       Y=[2] gaps=1 saturated=2  Delta(q): 1:1 2:1 3:1 4:1 5:1 6:1 7:1 8:1
tribonacci       Y=[7, 4] gaps=17 saturated=41  Delta(q): 1:0 2:2 3:0 4:6 5:0 6:2 7:0 8:6 9:0 10:2 11:10 12:6 13:0 14:8 15:0 16:6 22:42 28:12
plastic x^3=x+1  Y=[8, 8] gaps=73 saturated=72  Delta(q): 1:0 2:0 3:13 4:14 5:4 6:13 7:0 8:14 9:13 10:4 11:0 12:27 19:9
x^3=x^2+1        Y=[7, 5] gaps=33 saturated=38  Delta(q): 1:0 2:7 3:10 4:7 5:0 6:17 7:0 8:35 9:58 10:7 11:5
x^3=3x^2-1       Y=[6, 2] gaps=7 saturated=10  Delta(q): 1:1 2:1 3:5 4:1 5:1 6:5 7:1 8:1
x^3=2x^2+x-1     Y=[10, 4] gaps=18 saturated=20  Delta(q): 1:3 2:3 3:3 4:3 5:3 6:3 7:3 8:3 13:170
x^3=2x^2+1       Y=[6, 3] gaps=12 saturated=6  Delta(q): 1:0 2:0 3:0 4:8 5:0 6:0
x^3=x^2+2x+1     Y=[8, 5] gaps=16 saturated=6  Delta(q): 1:0 2:0 3:9 4:7 5:0 6:9
x^3=2x^2+x+1     Y=[7, 3] gaps=5 saturated=4  Delta(q): 1:0 2:0 3:4 4:0 5:0 6:4
tetranacci       Y=[8, 7, 4] gaps=75 saturated=3  Delta(q): 1:0 2:10 3:8 4:30 5:0
x^4=x^3+1        Y=[11, 11, 9] gaps=663 saturated=20  Delta(q): 1:5 2:5 3:5 4:155 5:5
PASS oracle: 17 bases, 327 saturated (q, n) pairs
```

### verify_pisot_lefschetz_audit.py

```text
verify_pisot_lefschetz_audit.py
{'bare_assert': [], 'float_literal': [], 'true_division': [], 'float_ctor': [], 'absolute_paths': []}
python3 -I -B verify_pisot_lefschetz_audit.py RC=0 bytes=719 stdout_sha256=18ac7dac4dfe7f2d8d11e8de08ac31f978e70e251f34d9cc8b01d8d3820b725b identical=True stderr_bytes=0
python3 -I -O -B verify_pisot_lefschetz_audit.py RC=0 bytes=719 stdout_sha256=18ac7dac4dfe7f2d8d11e8de08ac31f978e70e251f34d9cc8b01d8d3820b725b identical=True stderr_bytes=0
python3 -I -B -W error verify_pisot_lefschetz_audit.py RC=0 bytes=719 stdout_sha256=18ac7dac4dfe7f2d8d11e8de08ac31f978e70e251f34d9cc8b01d8d3820b725b identical=True stderr_bytes=0
```

```text
plastic n=11,22 least_q=23 E=0,-44 P=12211 Delta=44 primitive=[[23, 44]] fibres=[[1, 12123], [2, 44]]
plastic n=12,24 least_q=35 E=-4,-20 P=43095 Delta=220 primitive=[[5, 4], [35, 216]] fibres=[[1, 42655], [2, 220]]
spectral=29 ages=24 word_histograms=311 units=17 moduli=167 saturated=327
section_6_saturation_rows=13 sharp=11 section_7_finite_witnesses=PASS
stress=126 integer=19 quadratic=96 cubic_nonunit=11 ages=24
mutants killed=20 bool-count,integer-flag,duplicate,numeric-exponent,NaN,base-one,reducible-integer,unit-circle,two-expanding,signed-norm,omit-period,absolute-E,wrong-cofactor,norm-minus-one,false-metallic,endpoint,subgroup,simple-only,surplus,nonunit-clock
PASS independent exact Pisot clock audit
```

### check_table.py

```text
evidence/check_table.py
{'bare_assert': [], 'float_literal': [], 'true_division': [], 'float_ctor': [], 'absolute_paths': []}
python3 -I -B check_table.py RC=0 bytes=1198 stdout_sha256=758efbc5dd271c1eaddf6dae35dfc5200c127700eb41b2726978d6ce630a6001 identical=True stderr_bytes=0
python3 -I -O -B check_table.py RC=0 bytes=1198 stdout_sha256=758efbc5dd271c1eaddf6dae35dfc5200c127700eb41b2726978d6ce630a6001 identical=True stderr_bytes=0
python3 -I -B -W error check_table.py RC=0 bytes=1198 stdout_sha256=758efbc5dd271c1eaddf6dae35dfc5200c127700eb41b2726978d6ce630a6001 identical=True stderr_bytes=0
```

```text
PASS 255 tribonacci 3 2 4 2 2 2
PASS 256 tribonacci 4 4 11 16 -5 6
PASS 257 tribonacci 6 14 36 28 8 8
PASS 258 tribonacci 10 22 443 484 -41 42
PASS 259 plastic x^3=x+1 4 5 1 5 -4 4
PASS 260 plastic x^3=x+1 9 19 10 19 -9 9
PASS 261 plastic x^3=x+1 13 3 40 27 13 13
PASS 262 plastic x^3=x+1 14 4 50 64 -14 14
PASS 263 x^3=x^2+1 5 11 6 11 -5 5
PASS 264 x^3=x^2+1 7 2 15 8 7 7
PASS 265 x^3=3x^2-1 2 3 8 3 5 5
PASS 266 tetranacci 4 3 11 3 8 8
PASS 267 x^4=x^3+1 5 1 6 1 5 5
PASS 219 nonunit x^2=2x+2 E[1..12], Theta, theta 2.000 0.690
PASS 220 tribonacci E[1..12], Theta, theta 1.356 0.500
PASS 221 plastic x^3=x+1 E[1..12], Theta, theta 1.151 0.500
PASS 222 x^3=x^2+1 E[1..12], Theta, theta 1.211 0.500
PASS 223 x^3=3x^2-1 E[1..12], Theta, theta 1.879 0.597
PASS 224 x^3=2x^2+x-1 E[1..12], Theta, theta 1.802 0.727
PASS 225 x^3=2x^2+1 E[1..12], Theta, theta 1.485 0.500
PASS 226 x^3=x^2+2x+1 E[1..12], Theta, theta 1.466 0.500
PASS 227 x^3=2x^2+x+1 E[1..12], Theta, theta 1.596 0.500
PASS 228 tetranacci E[1..12], Theta, theta 1.577 0.694
PASS 229 x^4=x^3+1 E[1..12], Theta, theta 1.298 0.809
PASS 230 pentanacci E[1..12], Theta, theta 1.712 0.796
PASS 231 hexanacci E[1..12], Theta, theta 1.798 0.856
```

## Turn-zero interposition

```sh
python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "Foundation-0/math0#622 Lefschetz defect of greedy Pisot clocks and classification of exact clocks" --text "A one-sided piecewise affine shift has strict prefix barriers and a periodic endpoint. Count marked cyclic blocks by logarithmic derivative of a renewal series. Subtract the unsigned lattice fixed point determinant via alternating exterior power traces. Cancel the shared characteristic factor. Separate a positive pair product from all opposite signed higher products by contraction and finite shift annihilation of linear recurrences. Bound signed cancellation by the sum of nonnegative fibre excesses over a finite permutation. Saturating a quotient exposes the residual sequence. Compare divisibility grids, gcd, Smith invariants, coercivity and vanishing of a defect." --json > SOP19_MATH0_622.json
```

The preserved JSON is a retrieval record. Candidate matches require separate mathematical verification.

## Seal

From the artifact directory, run `sha256sum -c SHA256SUMS.txt`. The manifest covers the five requested files, pinned inputs, reproduction scripts and captured evidence. It excludes itself, the generated object file and the live workspace log. No external publication was performed.
