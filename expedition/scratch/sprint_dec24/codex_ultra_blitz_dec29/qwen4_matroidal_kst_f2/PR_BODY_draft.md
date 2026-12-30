This PR adds studies/binary-matroidal-kst-k35/, a self-contained certificate that the set A_m = {(x, y, x^3 + x y^2 + y^3) : x, y in F_{2^m}} inside F_2^{3m} contains no copy of K_{3,5} when gcd(m, 6) = 1.

The result holds with distinct vertex labels and with F_2-linearly independent vertex labels (the faithful, matroidal sense Vec_2[K_{3,5}]). The size is |A_m| = 2^{2m} = 2^{2n/3} with n = 3m, tightening the Peng-Tesoro-Timmons bound from t = 7 to t = 5.

## Contents

- README.md: scope, the kernel-versus-Python division, sharpness boundaries, and a summary table.

- verify_matroidal_kst_f2.py: exact verifier, zero floats, zero bare asserts, standard library only.

- supplementary_checks.py: negative controls.

- lean/: pure-Init Lean 4.37.1 formalization, 30 theorems by kernel `decide`, `import Init` only, no `sorry` or `axiom`.

- SHA256SUMS: SHA-256 of every staged file.

## Verification

- Python: three isolated modes (python3 -I -B, python3 -I -O -B, python3 -I -B -W error) all return RC=0 with empty stderr and byte-identical stdout.

- Lean: lake build returns RC=0. #print axioms on all 30 theorems reports only propext, Classical.choice, and Quot.sound, with two theorems axiom-free. leanchecker --fresh BinaryMatroidalKst returns RC=0.

- Fresh-clone replay of the pushed commit: sha256sum -c SHA256SUMS, the three Python modes, lake build, and leanchecker --fresh all return RC=0.

## Honest scope

Kernel-proved in Lean: the factorization t^5 + t^4 + 1 = (t^2 + t + 1)(t^3 + t + 1), the Frobenius obstruction for all gcd(m, 6) = 1, the characteristic-2 derivative and line-splitting identities, and finite-field witnesses for m = 2 to 5.

Checked in Python: exhaustive analysis for m = 2 to 7 and the Bezout step at m = 5 and m = 7.

Sharpness boundaries: K_{3,4} occurs at m = 5 and m = 7 (faithful max t = 4); m = 4 fails with a faithful K_{3,9} (max t = 9); m = 3 has distinct-label max 8 yet faithful matroidal max 4.

Posted via an automated research workflow on behalf of ahrazzle.
