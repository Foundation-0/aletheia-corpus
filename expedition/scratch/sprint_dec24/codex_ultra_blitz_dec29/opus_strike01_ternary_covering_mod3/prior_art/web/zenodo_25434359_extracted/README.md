# Lower bounds in mixed Hamming spaces

This archive accompanies “Excess Bounds for Covering Codes in Mixed Hamming Spaces.” A triple (b,t;R) specifies b binary coordinates, t ternary coordinates and covering radius R. The codes need not be linear.

## Quick start

Extract the entire archive. From the directory containing this README, run the following command with Python 3.8 or later and assertions enabled.

    python -B verify.py

The verifier uses the Python standard library and exact integer or rational arithmetic. It reads the CSV tables and JSON proofs without changing them. It requires no network connection, solver installation or license. Expected output is in verify_log.txt. The last line reads “PASS. Verified all 87 improved lower bounds.”

Three additional entry points check the integer branch trees, test the two relaxed models and run finite consistency checks.

    python -B verify_shells.py
    python -B verify_ablation.py
    python -B sanity.py

The first two checks are included in verify.py. The last is supplementary. Its expected output is in sanity_log.txt. The scripts were tested with Python 3.13.14 under Windows.

## Data and methods

- updated.csv lists the full comparison grid. retained_lower takes account of the 87 results and the separate inherited implication labeled L. The label ref retains the reference lower endpoint. The file makes no claim of worldwide optimality or priority.
- The verifier checks the numerical spectral-gap example and the projection coefficients and denominators in Corollary 6. Its calculations complement the proof in the article.
- reference.csv holds 234 parameter sets with b,t >= 1, b+t <= 13, and R in {1,2,3}. The program checks parameter coverage and bound ordering. Published values are external inputs. The program does not reproduce proofs of the comparison bounds or establish priority.
- improvements.csv contains 87 strict gains over the reference lower bounds, ordered by R, b and t. Columns lower and gain give the new bound and the increase over reference_lower. The upper bound is retained for context.
- keri.csv records the Kéri mixed-table key and one-based PDF page number for the reference lower bound in each of the 87 comparisons. The checker verifies agreement of the transcribed lower bounds, using the coordinate order (b,t;R) in both files.
- global.csv contains 41 assigned residue calculations. Columns degree, N, H, m, S, V, J and alpha give the graph degree, space size, weight parameters, total weight of one center, ball volume, residue sum and final coefficient.
- projections.csv contains 13 calculation steps for nine assigned projection proofs. For a candidate size M, fix d coordinates of alphabet size q. Q = q^d and remainder = M mod Q. Values P, Delta and total give the weight correction, alternating sum and aggregate slack. For positive Delta and zero remainder, total below Delta times Q forces uniformity. For positive remainder, total below Delta times the remainder excludes M. Each chain starts at depth one and advances only after forcing uniformity at the preceding depth. Excluding M excludes all smaller covers by extension.
- certificates/ holds nine integer branch trees. The checker reconstructs their incidence and weight matrices using binomial coefficients. It checks the necessary condition ruling out an empty layer, all splits and all weighted leaf inequalities independently of the generator.
- ablation.json contains two integral shell profiles per model. The checker reconstructs contributions by a separate coordinate recurrence. In omit_weight, the ordinary coverage and layer conditions hold and a weight inequality fails. In omit_layer, coverage and weights hold and the layer block fails. That block includes the majority-parity restriction where applicable. These vectors certify feasibility of relaxations and carry no claim of actual code realizability.

The numerical verifier recomputes the improvements using the formulas in the paper, enumeration and the distributed certificates. With graph degree n = b+2t and z = n mod (R+1), the mixed coefficient for R = 2,3 is evaluated as follows.

- For z = 0, use alpha = n - min(1,(R-1)(R+2t(2R-1))/max(1,b-1)).
- For R = 2, z = 2 and b <= t-4, use alpha = n.
- In the remaining mixed cases use alpha = n-1.

The analytical estimates themselves require the proofs in the accompanying paper. The finite checks here test arithmetic and certificate validity.

## Counting conventions

| Label | Method | Rows credited |
|---|---|---:|
| A | Radius-one parity bound | 27 |
| S | Spectral refinement | 2 |
| G | Global residue bound | 41 |
| P | Slice inequality and projection integrality | 9 |
| C | Special enumeration for (9,1;2) | 1 |
| D | Two-distance branch certificates | 7 |

Ties are credited only once, in the order A, S, G, P, C, D. The two additional branch trees verify 168 for (2,8;2) and 46 for (1,9;3), also obtained by P and G, respectively. There are 30 strict improvements at radius one, 35 at radius two and 22 at radius three.

The reference file preserves the historical lower bound 45 for (1,5;1). An independent implication of the published bound K_3(6,1) >= 71 is 48. Replicating the smaller binary layer as a third layer gives a ternary covering of size at most M + floor(M/2). Thus 47 centers would yield at most 70. This inherited improvement is excluded from the reported 87.

## Certificate format

Each JSON object has three fields.

- case = [b,t,R,M] identifies the size M to exclude.
- tree is an integer leaf index into pairs or a list [j,k,left,right]. The children restrict integer variable j to at most k and at least k+1, respectively.
- pairs is a list of sparse vectors of nonnegative integer multipliers. Entry [i,c] means c copies of constraint i. Variable indices, row indices and leaf references start at zero. The shell order is lexicographic in binary weight and then ternary weight. The ordinary coverage rows precede the weighted rows, two inequalities fixing the total, the smallest-layer bound and, when the ternary block is fixed, the binary parity inequality.

Each leaf proves a strict contradiction on its variable box. The verifier sums the selected rows with the specified coefficients, maximizes the resulting left side by selecting the appropriate endpoints, and checks it is below the required right side. The nine trees contain 3,396 leaf occurrences. Six have one leaf each and the others have 442, 645 and 2,303 leaves.

## Optional regeneration

The two optional generators use gurobipy with Gurobi's ordinary licensing configuration. Neither is imported by any verifier. To generate fresh candidate files, run the following from a new empty subdirectory under the archive directory.

    python ../generate_shells.py
    python ../generate_ablation.py

The first script writes proof_*.json and the second writes regenerated_ablation.json to the current directory. Version differences and numerical settings may affect the proposed trees, profiles and whether the generator completes. To test a new set, place it in a separate copy of the archive, with the nine branch files under certificates/ and the ablation file named ablation.json at the root. Run verify_shells.py and verify_ablation.py there. The main verifier additionally checks the exact leaf count of the distributed trees. No solver status or floating-point tolerance certifies any bound.

## Special enumeration and independent checks

For (9,1;2), verify26.py processes shells in increasing binary distance. The main script confirms three profiles at minimum layer size eight and none at size seven. Applying the profiles at every center forces two parity classes of size four. The intra-class distances force each coordinate to be balanced, so the cross-class distance sum from every word must be 18. The remaining profile requires 16.

Two independent C++17 programs offer optional cross-checks. Compile separately with GCC or Clang.

    c++ -O2 -std=c++17 verify26.cpp -o verify26
    ./verify26
    c++ -O2 -std=c++17 verify_reverse.cpp -o verify_reverse
    ./verify_reverse

From a Visual Studio developer command prompt on Windows use

    cl /nologo /std:c++17 /O2 /EHsc verify26.cpp
    verify26.exe
    cl /nologo /std:c++17 /O2 /EHsc verify_reverse.cpp
    verify_reverse.exe

The first program enumerates a full within-layer profile before the outside counts. The second builds columns by direct distance tests on all 1,536 words, enumerates in reverse order and checks the parity obstruction. Their outputs are in cpp26.txt and cpp_reverse.txt. Their different search orders produce different node counts.

The optional sanity.py checks 18,079 subset/radius combinations in eight spaces and 823,258 coordinate slices of the 11,718 covers encountered. Each subset contains the origin and satisfies the stated size cap. It also evaluates 142,041 local combinations in the spectral estimate.

## Comparison sources

The coordinate order follows the first reference. Kéri lists (t,b;R) with the ternary count first. Labels in reference.csv indicate the immediate source of the comparison value. The keys in keri.csv reproduce the lower-bound annotations from the mixed table.

- BOW. R. Bertolo, P. R. J. Östergård and W. D. Weakley, “An updated table of binary/ternary mixed covering codes,” Journal of Combinatorial Designs 12 (2004), 157–176, Tables I–III. https://doi.org/10.1002/jcd.20008
- KERI. G. Kéri, Tables for Bounds on Covering Codes, mixed table and update log. https://old.sztaki.hu/~keri/codes/mixed_tables.pdf and https://old.sztaki.hu/~keri/codes/index.htm
- LQS. W. Lang, J. Quistorff and E. Schneider, 2007 lower bounds recorded in Kéri’s update log.
- The comparison with the classical analytical formula for (k,k;2) uses Theorem 5 of J. H. van Lint, Jr. and G. J. M. van Wee, “Generalized bounds on binary/ternary mixed packing and covering codes” (1991), also reproduced in Chapter 6 of https://pure.tue.nl/ws/files/1995874/353803.pdf. The verification log shows the classical bound, the intermediate coefficient n, and the final coefficient n−1.
- The six-coordinate ternary bound used in the separate replication example is listed at https://leapsinbounds.org/constants/covering-code-3-6-1/ with its source.

For (6,7;1), the reference upper bound 8352 is from Example 3.3 of BOW. No lower-bound change depends on this upper-bound choice.

