# LPI-159 Stage-1 summary
Means ± population SD across 3 seeds; decimals rounded to 9 places; source JSON retains full precision.
Parameters: 1A SchurGreen/SoftmaxAttn/LinearAttn 128 each; 1B BorderedBessel/PairwiseMLP 82 each.
Parameters: 2A all four models: v3_sum 700 each; mod36_mul 1116 each; gcd30 674 each.
Parameters: 3A KreinStrassen/SymmetricEuclidean/UnconstrainedBilinear 151 each; 3B exact calculation has no learned models.
1A SchurGreen MSE r=1 4.863458013 ± 0.958032004; r=16 4.903203979 ± 0.939096299; ratio 1.009233988 ± 0.011291475.
1A SoftmaxAttn MSE r=1 9.321329720 ± 0.523935851; r=16 8.806094470 ± 1.066467316; ratio 0.943170164 ± 0.085779845.
1A LinearAttn MSE r=1 9.778047010 ± 4.433640452; r=16 51.163720709 ± 33.412902406; ratio 5.488631724 ± 2.828318924.
1B BorderedBessel AUROC 1.000000000 ± 0.000000000; accuracy 0.963541667 ± 0.007365696.
1B PairwiseMLP AUROC 0.599283854 ± 0.108371552; accuracy 0.567708333 ± 0.095754043.
2A v3_sum accuracy: AdelicHaarTower 0.682291667 ± 0.009743899; ValuationOnlyAblation 0.682291667 ± 0.009743899; EuclideanSinusoidalMLP 0.682291667 ± 0.009743899; BinaryBitsMLP 0.682291667 ± 0.009743899.
2A mod36_mul accuracy: AdelicHaarTower 0.075520833 ± 0.038975598; ValuationOnlyAblation 0.093750000 ± 0.049820642; EuclideanSinusoidalMLP 0.085937500 ± 0.044652157; BinaryBitsMLP 0.080729167 ± 0.042472673.
2A gcd30 accuracy: AdelicHaarTower 0.640625000 ± 0.038801209; ValuationOnlyAblation 0.679687500 ± 0.052213379; EuclideanSinusoidalMLP 0.640625000 ± 0.038801209; BinaryBitsMLP 0.643229167 ± 0.042472673.
3A KreinStrassen accuracy: deep_d=3 0.678735634 ± 0.068537938; deep_d=4 0.662564119 ± 0.033737194; deep_d=5 0.689662198 ± 0.083826779; deep_d=6 0.685882986 ± 0.120925398; reversed 0.746626993 ± 0.098716646; contradictions 0.620833337 ± 0.058034943.
3A SymmetricEuclidean accuracy: deep_d=3 0.838177343 ± 0.045218778; deep_d=4 0.793846170 ± 0.094570554; deep_d=5 0.850834350 ± 0.061650135; deep_d=6 0.812050462 ± 0.136124317; reversed 0.868154764 ± 0.017802498; contradictions 0.812500000 ± 0.151038059.
3A UnconstrainedBilinear accuracy: deep_d=3 0.825862070 ± 0.061249369; deep_d=4 0.637435913 ± 0.060456309; deep_d=5 0.717541734 ± 0.130825143; deep_d=6 0.734621584 ± 0.097213397; reversed 0.709523817 ± 0.057241967; contradictions 0.718750000 ± 0.060164711.
3B exact-Q: Green identity, det=1, distortion=1; squared-distance Gram det=-4; numerical min eigenvalue=-1; non-Euclidean. No seeds or mean ± SD apply.
3B caveat: JSON labels 9/4 squared floor a claim, but its own equilateral analysis reports 4/3; the listed checks do not establish 9/4.
K1 PARTIAL: Bessel AUROC passes, but Schur does not beat Softmax on degradation as required.
K2 FALSIFIED: tower below 80% on all tasks and no required baseline margin; valuation-only v3=0.6823 is below leakage flag 0.75 but above H2b 0.60.
K3 FALSIFIED: reversed accuracy below 0.90 and contradiction trails UnconstrainedBilinear; K4 deferred, Stage-2 conditional on H1–H3 pass.
R4 exits 0/0/0; wall times 22.665/23.988/24.167 s; AST bare asserts 0; stdout empty and identical, experiment JSON values match; full JSON/stderr differ in runtime, no warnings/errors.
Probe SHA-256: `d0ca63912c4431a75a537d1afeabe33a239c63467eedf9fc4af809ce9b1bb6bb`; verdict SHA-256: `b21bf832714f31e4e1ba3a0401323905bdafc0c683655ac28e3b7299aaa1ab36`.
