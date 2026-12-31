Ancillary files for Sections 12, 13 and 14, and for the five-speed check of Section 22, of
"Barely lonely runners: four to six speeds and short odd relations"
(these files are new, the ancillary files of the earlier sections are unchanged)

verify_sections_12_14.py
    Python 3, standard library only, exact integer and rational arithmetic.
        python3 verify_sections_12_14.py          (about 45 seconds)
    The header of the file lists the checks. Checks C6 and B9 read the output
    files below when they are in the same folder.

lonely_s24_verify.c      (Section 12)
        gcc -O2 -fopenmp -o lonely_s24_verify lonely_s24_verify.c
        ./lonely_s24_verify 8              n = 4, entries up to 8:  14,098,685 subtori
        ./lonely_s24_verify 4 5            n = 5, entries up to 4:  985,153 subtori
        ./lonely_s24_verify 2 6            n = 6, entries up to 2:  14,021 subtori
        ./lonely_s24_verify 60 4 400000    n = 4, sample of 400,000 matrices with entries up to 60:  305,134 subtori

three_check.c            (Section 13)
        gcc -O2 -fopenmp -o three_check three_check.c
        ./three_check adm 420              43,890 pairs (N,k), 5,965 admissible, 0 mismatches with N = kH - 2ja
        ./three_check adm 700              122,150 pairs (N,k), 13,735 admissible, 0 mismatches
        ./three_check tri 400 > tri400.txt 8,827,132 primitive triples of distinct speeds, 10,184 values below 1/2
    tri400.txt has one line "p q" for every value p/q < 1/2.

lrtree.c                 (Section 14, the search tree)
        gcc -O2 -o lrtree lrtree.c -lm
        ./lrtree 4 0        > tree4.out  2> tree4.log       0.01 s
        ./lrtree 5 0        > tree5.out  2> tree5.log       0.45 s
        ./lrtree 6 0 0 44   > tree6a.out 2> tree6a.log      about 2 minutes
        ./lrtree 6 0 45 47  > tree6b.out 2> tree6b.log      about 4 minutes
    Output: a line "FOUND v" for every line with ML < 1/n of a leaf with a ball,
    and a line "CRIT name" for every critical leaf (U1, U2 for n = 4, V1, V2 for
    n = 5, UA, UB, UC for n = 6). tree6a.out is empty: the depth-one nodes 0 to 44
    give no line with ML < 1/6 and no critical leaf. arXiv does not keep empty
    files, so tree6a.out is absent from the arXiv copy of this folder, and
    verify_sections_12_14.py reads a missing tree6a.out as an empty file. The logs
    contain the counts of Table 1 of the paper. The constant MAXB in the source is
    the largest number of balls per node (10 in these runs).

brute.c                  (Section 14, independent exhaustive search)
        gcc -O2 -o brute brute.c
        ./brute 5 300 > brute5_300.txt 2> brute5_300.log    19,582,837,560 sets, 132 with ML < 1/5
        ./brute 6 200 > brute6_200.txt 2> brute6_200.log    82,408,626,300 sets, 1,085 with ML < 1/6
    Output: a line "NT v ML p/q" for every primitive set with ML = p/q < 1/n.

five130.c                (Section 22, five speeds up to 130, Cordella's bounded search)
        gcc -O3 -o five130 five130.c
        ./five130 130 > five130.txt          about 35 seconds
    All sets of five distinct speeds at most 130: 296 with ML < 1/5, all with ML = p/q and q - 5p = 1,
    64 of them primitive (listed in five130.txt with their values), 52 on the two critical products, 12 on neither.

lrlevel.c                (Section 14.8, Theorem 14.15: the tree at a level above 1/n)
        gcc -O2 -o lrlevel lrlevel.c -lm
        ./lrlevel n 0 first last tlim sym2 par LA LB        level LA/LB; par = -1, or 0 or 1 to run the
                                                            depth-one nodes of even or odd index only
        ./lrlevel 4 0 0 1000000 1e18 1 -1 7 25 > raw4.out  2> tree4_7_25.log       0.3 s
        ./lrlevel 5 0 0 1000000 1e18 1 -1 3 14 > raw5.out  2> tree5_3_14.log       2 s
        ./lrlevel 6 0 0 1000000 1e18 1 0 7 40  > raw6a.out 2> tree6_7_40_a.log     1.5 minutes
        ./lrlevel 6 0 0 1000000 1e18 1 1 7 40  > raw6b.out 2> tree6_7_40_b.log     13 minutes
        LC_ALL=C sort -u raw4.out > tree4_7_25.out
        LC_ALL=C sort -u raw5.out > tree5_3_14.out
        cat raw6a.out raw6b.out | LC_ALL=C sort -u > tree6_7_40.out
    lrlevel.c is lrtree.c with the level as a parameter. Without the last two arguments the level is 1/n,
    and the output for n = 4 and n = 5 is that of lrtree. The raw output lists a set once for every leaf
    that reaches it, and the three files tree*_*.out are the raw outputs with repeated lines
    removed. These commands do not touch tree4.out, tree5.out, tree6a.out and tree6b.out, the outputs of
    lrtree at the level 1/n. check_levels.py reads the three files tree*_*.out.

brutelevel.c             (Section 14.8, independent exhaustive search at a level)
        gcc -O2 -o brutelevel brutelevel.c
        ./brutelevel 4 260 0 1 7 25 > brute4_260.txt       186,043,585 sets, 25,274 primitive with ML < 7/25
        ./brutelevel 5 200 0 1 3 14 > brute5_200.txt       2,535,650,040 sets, 9,923 primitive with ML < 3/14
        ./brutelevel 6 150 0 2 7 40 > part0.txt ; ./brutelevel 6 150 1 2 7 40 > part1.txt
        cat part0.txt part1.txt | LC_ALL=C sort > brute6_150.txt
                                                           14,297,000,725 sets, 5,527 primitive with ML < 7/40
    brute_levels.log has the four summary lines that the runs print on stderr.

check_levels.py          (Section 14.8, Theorem 14.15)
        python3 check_levels.py               about 1 second
    Recomputes every value by the corner lemma, checks the counts of Theorem 14.15 against the tree output
    and against the exhaustive search, and writes level4.txt, level5.txt and level6.txt: the sets with
    ML below the level that lie on no critical subtorus, one line "speeds  ML p/q" each
    (1,299, 343 and 161 sets; of these 1,269, 267 and 98 have ML > 1/n and 29, 64 and 54 have ML = 1/n).
