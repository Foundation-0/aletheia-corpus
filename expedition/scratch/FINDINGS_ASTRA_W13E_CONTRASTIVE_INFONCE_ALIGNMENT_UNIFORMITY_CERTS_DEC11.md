# Contrastive InfoNCE and spherical certificates
[Public repository](https://github.com/Moissanite-Labs/contrastive-infonce-alignment-uniformity-certs) · Apache-2.0 · WEIGHTS=0
Remote main `6b5b2f5872e0fa29076cefe27374bdec6015d732`
Fresh anonymous clone passed `OMP_NUM_THREADS=1 make check` and was removed.
10 theorem certificates and 8 counterexamples. Geometry 4/3, InfoNCE 5/4, binary32 1/1.
All three strict modes reproduced the exact files and SHA256SUMS.
4,096 batches, 424 shapes, 0 differing bits across scalar, AVX2, AVX-512F and the integer oracle.
ASan and UBSan passed. Both builds replayed 16 embedding records.
Python killed 53/53 mutations (41 data, 12 source). Native killed 18/18 source mutations. Both 100%.
Seven process CPU trials per path, 512 batches per trial, K=64 and d=256.
Medians were 113.903 ms scalar, 21.142 ms AVX2 (5.39×), 17.518 ms AVX-512F (6.50×).
`aletheia audit-check` PASS across all three scripts. 0 bare assertions, 0 warnings, 0 `__pycache__`, 0 leaks.
Centring alone permits a square. The simplex minimises maximum similarity and Gaussian energy.
The batch ceiling applies to the InfoNCE estimate. The three-candidate example has true mutual information ln 8.
