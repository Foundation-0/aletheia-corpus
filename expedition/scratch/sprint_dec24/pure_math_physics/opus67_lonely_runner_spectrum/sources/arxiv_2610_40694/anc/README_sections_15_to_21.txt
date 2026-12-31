Ancillary files for Sections 16 to 19 and for the additions in Sections 11, 15, 20 and 21 of
"Barely lonely runners: four to six speeds and short odd relations"
(for the other ancillary files see README_sections_12_to_14.txt and README.txt)

checks_new.py            (Sections 11 and 15)
    Python 3, standard library only, exact rational arithmetic.
        python3 checks_new.py                 (a few seconds)
    Checks the constants n!(n-1)!/2^n of Proposition 11.6 for 4 <= n <= 8, the products of the
    numbers d_j that give the bounds 7,290 (Corollary 11.8), 5,145,525 (Corollary 15.3) and
    12,065,804,452,964 (Corollary 15.6), the bounds in the proof of Corollary 15.6(i),
    the value ML(2,7,9,11,13,20,54) = 9/65 with its witness time 11/65, the values
    ML(U_i u {8}) = 1/9, 2/17, 2/17, and the envelope inequality (23) at the 45, 69 and 87 points
    of the proof of Proposition 15.5.

plane7.c                 (Section 15, Theorem 15.2)
        gcc -O2 -o plane7 plane7.c
        ./plane7                              0.14 s
    For each r = 1..6: 967,680 candidates, 944,640 with distinct rows, 22 survivors, all products.

plane8.c                 (Section 15, Theorem 15.4, conditional on Marshall's classification)
        gcc -O2 -o plane8 plane8.c
        ./plane8 > plane8.out                 about 28 s per vector q, 21 vectors q
    For each q: 54,190,080 candidates, 53,222,400 with distinct rows, 26 survivors, all products.
    The optional arguments lo hi (indices from 0 to 20, inclusive) select a range of the vectors q,
    so the run can be split.

census.c                 (Sections 15 and 20: Table 4, Proposition 20.2, Theorem 15.7)
        gcc -O2 -o census census.c
        ./census n H [lo hi [rev]] > out.txt 2> out.log        (H <= 256)
    All sets of n distinct positive integers at most H with ML < 1/n, by a depth-first search over
    the constraints C_t = {a <= H : ||at|| < 1/n}, t = k/d reduced, d <= 2H (corner lemma).
    One line per primitive set: speeds, value p/q, Schur flag, family flag
    (family 1 for {1,...,6,7s}; family i = 1, 2, 3 for U_i u {8s}).
    The optional arguments restrict the root of the search to the branches lo, ..., hi-1
    (in reverse order if rev = 1); the root branches partition the sets, so runs over
    complementary ranges can be combined. Without them the whole tree is searched.
        ./census 7 256 > census7_256.txt      2.16e9 nodes, about 6 minutes
        ./census 8 256 0 32 0 > fwd.txt   and   ./census 8 256 0 32 1 > rev.txt   (two cores),
        stopped where the two runs meet; census8_256.log lists the 32 root branches with their
        node counts and times (2.80e10 nodes, 72 minutes of computing time in all), and
        census8_256.txt is the combined table.
    Summary for n = 7, H = 256: 449 near-tight sets with dilates, 63 primitive, 36 in the family,
    0 without a Schur triple, 4 with q - 7p != 1, largest element of an off-family set 112.
    Summary for n = 8, H = 256: 473 near-tight sets with dilates, 113 primitive, 96 in the families,
    0 without a Schur triple, 0 with q - 8p != 1, largest element of an off-family set 80.
    The number of near-tight sets with dilates is the sum of floor(256/max V) over the primitive sets V.
    Small cases: (n,H) = (5,70), (6,46), (7,34), (8,28) give 40, 74, 23, 13 primitive sets, and
    n = 5 gives 2*floor(H/5)+12 primitive sets for H = 27, 30, 44, 70, 100, 150.

dissociated_table.py     (Section 21, Table 5)
        python3 dissociated_table.py          about 2 seconds
    For each row: superincrease, the exact value by the corner lemma, and the set of maximizing
    times in [0,1/2] by interval intersection at that level, in rational arithmetic. Also checks that
    {1,2,4,9,19,36,73,179,322,660} has no odd signed relation and has ML = 4/21.


check_relations.py       (Sections 16 to 19, Proposition 1.21; the checks listed in Section 22)
        python3 check_relations.py            about 10 seconds
    Python 3, standard library only. Twelve checks C1 to C12, listed in the header of the file: the Fourier
    expansion and the sign of Phi (Lemma 16.1), the integral identity (Lemma 16.2), the thresholds of
    Lemma 17.1 with rational enclosures, Corollary 1.16(a) on random sets, the inequality of Theorem 1.17
    (with the counts 272 and 274 for {1,...,9}), the measures of Section 18, the sets V_j of Proposition 1.21,
    five speeds at most 24, the integer bounds of Theorem 1.12 for k up to 10^4, and Lemmas 19.2 and 19.3.

relsearch.c              (Section 21: the least loneliness of sets without odd signed relations)
        gcc -O3 -o relsearch relsearch.c
        ./relsearch 3 60 2 7    > rel3_60.txt       10 sets, the dilates of {1,2,6}
        ./relsearch 4 50 1 4    > rel4_50.txt       4 sets, the dilates of {1,2,6,11}
        ./relsearch 5 250 5 21  > rel5_250.txt      13 sets, the dilates of V_2 = {1,2,4,9,19}             40 s
        ./relsearch 6 120 9 41  > rel6_120.txt      3 sets, the dilates of V_3 = {1,2,4,9,19,39}           25 s
        ./relsearch 7 100 8 39  > rel7_100.txt      1 set, {1,2,4,9,19,36,76}                              85 s
    usage: relsearch k B P Q [dis]. All sets of k distinct positive integers at most B without odd signed
    relations and with ML <= P/Q, one line "SET speeds ML p/q gcd g" each (with dis = 1: dissociated sets).
    relsearch.log has the five summary lines that the runs print on stderr. No set has ML below the level
    in any of the five runs.

check_relations.py and relsearch.c were written for this version of the paper. The scripts and search programs
that were used when Sections 16 to 21 were first written are not included. The two files above reproduce
the checks and the five bounded minimum searches. The Table 5 witnesses for k >= 8 are verified separately
by dissociated_table.py. All numbers in the paper agree with the output of these files.

Additions for Proposition 18.5, Corollaries 18.6 and 18.7, and Proposition 20.3
-------------------------------------------------------------------------------
check_levels.py          (see README_sections_12_to_14.txt) now also tests the 29, 64 and 54 sets with ML = 1/n
                         of Theorem 14.15 for three distinct elements a, b, a+b. Only {1,2,6,11} has none.

brutelevel.c at the level 1/n + 1/(4nM)          (Proposition 20.3(c), sets with ML <= 1/n)
        gcc -O2 -o brutelevel brutelevel.c
        ./brutelevel 7 160 0 2 641 4480 > p0.txt ; ./brutelevel 7 160 1 2 641 4480 > p1.txt
        cat p0.txt p1.txt | LC_ALL=C sort > equal7_160.txt          466,251,591,520 sets, 2,728 primitive with ML <= 1/7
        ./brutelevel 8 88 0 2 353 2816 > q0.txt ; ./brutelevel 8 88 1 2 353 2816 > q1.txt
        cat q0.txt q1.txt | LC_ALL=C sort > equal8_88.txt           64,276,915,527 sets, 1,539 primitive with ML <= 1/8
    The summary lines that the four runs print are in equal_levels.log. The runs take a quarter of an hour on two cores.

check_equal.py           python3 check_equal.py          (a few seconds, prints ALL OK)
    Recomputes ML of every listed set exactly and checks that each set contains a, b, a+b.

schur_cert_lp.py         python3 schur_cert_lp.py 5 5 40 5      prints "no solution"      (one minute)
                         python3 schur_cert_lp.py 5 4 40 4      prints "solution found"
    The linear program at the end of Section 18. Needs NumPy and SciPy. Floating point.

Supplements A, B and C
----------------------
check_supplements.py     python3 check_supplements.py          (one second, prints ALL OK)
    Exact integer and rational checks of the tables and of the closed-form arithmetic in the supplements:
    Tables A1 and C1 (values, attaining times, marks), Schur triples and gaps in these sets, the counts of
    Proposition B6.1 and Corollary C1.2, Tables C2 and C3 and the counts in Theorems C3.1 and C5.1, the
    constants of Theorem B7.1 and Proposition B8.1, and the bounds in Theorems A6.1, B2.1, B3.1, B9.1 and
    Corollaries A3.4, A6.2, B10.1. It was written for the merged paper and uses no file of the supplements.

    The programs and output files that the supplements name (core_extensions.cpp, verify_lists.py,
    third_normals.cpp, fourth_normals.cpp, b2_universal_verify.py, b2_schur_verify.py and the others)
    are NOT in this directory. check_supplements.py does not repeat their searches.
