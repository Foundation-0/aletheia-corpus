# LPI-159 Stage-1 v2 — SOP-25 autopsy
- 3A symmetry: v1 lines 825–829 concatenate ordered [e_i,e_j] into an unconstrained MLP. Lines 954–993 sample train negatives again in test; incomparable pairs stand in for cycles.
- 2A collapse: v1 lines 502–514 use scalar wrapped residues; 544–563 have only a plain ReLU stack, no Haar weights or character interaction. Lines 626–684 match tiny widths with inactive padding; 686–704 train only 150 single examples.
- 1A fairness / 3B precision: v1 lines 149–174 draw an independent Gaussian query, often outside the context hull; 101–110 average values with softmax weights and a shared affine output. Lines 1169–1185 hardcode 9/4 despite computing the equilateral ratio 4/3.

## Frozen v2 results (three fresh seeds 3–5; means, population SD and individual seeds in JSON)
- 1A (128 active params each), MSE train / OOD r=1 / r=4 / r=16; mean ratio r16/r1.
- Linear Gaussian: Schur 2.015/2.013/2.012/2.012 (1.000×); Softmax 6.737/7.807/7.811/7.834 (1.003×); LinearAttn 5.548/6.606/9.716/68.734 (10.467×).
- Bounded: Schur 6.05e-7/6.34e-7/9.28e-7/1.01e-6 (1.593×); Softmax .0665/.0734/.7563/2.514 (34.30×); LinearAttn .0770/.0828/2.193/42.355 (512.32×).
- Bounded Schur misses the 1.25× ratio gate despite sub-micro-scale absolute error change. Softmax is strong at r=1 and degrades sharply. Linear Gaussian Schur beats both by >3× at r=16.
- 1B (257 each): Bessel train/OOD AUROC .9945/.9990±.0008; MLP .6063/.4966±.0128. All six pairs satisfy budget <.98; global energies .75 vs 1.25; OOD scale 2.5×. Bessel starts from identity metric.
- Woodbury O(d²) state/update: all 43 prefixes including repeated keys agree with direct NxN solves to 1.14e-13.
- 2 (11,849 each; 1,800 steps, shared task heads): natural accuracy % train → OOD in order v3_sum / mod36_mul / gcd30; OOD macro in parentheses.
- AdelicHaarCharacterTower 100/100/100 → 98.76/92.42/100 (95.29/90.59/100).
- ValuationOnlyAblation 58.42/43.19/100 → 62.52/41.22/96.79 (44.63/24.32/95.64).
- EuclideanSinusoidalMLP 32.48/7.54/57.64 → 30.35/1.46/51.55 (25.30/2.59/49.12).
- BinaryBitsMLP 24.96/16.51/88.56 → 18.74/9.98/86.74 (24.41/10.89/83.62).
- Natural OOD majority baselines 67.55/12.92/63.23%; counts and per-class metrics in JSON. Inverse-frequency training avoids majority-only prediction, but Fourier/bits still underfit; Haar gcd gain over bits 13.26 pp misses +15 pp; valuation carry exceeds 60% gate.
- 3A (841 active params each): train / depth-3,4,5,6 balanced / forward, reverse / cycle, negation accuracy %.
- Krein 99.37 / 94.79,91.67,90.62,89.58 / 100,100 / 91.67,89.37; all shallow positives meet strict cone margin.
- Symmetric 66.67 / 59.90,54.86,54.17,45.83 / 17.08,82.92 / 55.21,57.71; all 3,136 swaps per seed exact, paired sum 1.
- Bilinear 100 / 60.42,45.83,35.42,52.08 / 42.92,52.50 / 49.38,48.54. Held-out witness pairs and incomparable reverse/negation orbits excluded from train.
- 3B exact Q: G=I₃, distortion 1; C_o=2I₃−11ᵀ, det −4, eigenvalues −1,2,2. Normalize maximum stretch to 1: 12/D² ≤ Σ leaf-pair squared distances ≤ 9; equilateral radius²=4/3 attains D²=4/3.
- Strict potentials require gap ≥ε=.05; cycles imply 0≥kε>0. Strassen consistency δ=minπ π(Rᶜ)=0 means supported coupling (zero forbidden mass).
- Exploratory seeds 0–2 were inspected; training objective/steps improved and orbit split repaired before fresh 3–5. Logic is transductive on random node embeddings; cycle/negation candidates share a closure-witness construction.
- Decision: H1 partial (bounded ratio), H2 partial/kill by preregistered gcd gain and valuation gate; H3 strong on this synthetic chain task. N0; no Stage-2 promotion.
- R4 -I -B / -I -O -B / -I -B -W error exits 0/0/0; runtimes 27.99/29.67/28.75s (sum 86.41s); identical metrics hash 2bcc05b7c65865f3…; 0 bare asserts; both v1 SHA-256 hashes unchanged.
