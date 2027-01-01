This PR adds a standalone study under `studies/hodge-tenslot-e7-gauss-bonnet/` with 110 pure `Init` Lean 4.37.1 theorems (24 headline pillar theorems and 86 algebraic and combinatorial lemmas) and an independent exact-arithmetic Python verifier.

## Changes

- `studies/hodge-tenslot-e7-gauss-bonnet/HodgeTenslotE7GaussBonnetCore.lean` (`be33cb399bc5`): 110 public pure-`Init` theorems across four pillars, with zero Mathlib, zero Std, zero `sorry`, zero `native_decide`, zero `ofReduceBool`, and zero `maxHeartbeats` or `maxRecDepth` overrides.

- `studies/hodge-tenslot-e7-gauss-bonnet/check_axioms.lean` (`68e0d7963181`): `#print axioms` audit covering all 110 public theorems (38 zero-axiom, 14 `[propext]`, 1 `[propext, Quot.sound]`, 5 `[propext, Classical.choice]`, 52 standard `[propext, Classical.choice, Quot.sound]`, zero custom axioms).

- `studies/hodge-tenslot-e7-gauss-bonnet/verify_hodge_tenslot_e7_gauss_bonnet.py` (`c4ac5df98874`): independent exact `int` and `fractions.Fraction` verifier covering all four pillars, with zero floats and zero bare `assert` statements.

- `studies/hodge-tenslot-e7-gauss-bonnet/README.md` (`f0cf27a7bbb1`) and `SHA256SUMS.txt`: replay instructions, scope limits, and SHA-256 manifest.

## Certified Pillars

- **Pillar 1 (Ten-slot integral Hodge `m = 5, C_5 = 42` and principal minors):** proves the `m = 5` variety-dimension wall (`25 > 16`, universal for `m >= 5`), DVR symmetric/skew collapse vs. cyclic `C_n(p^-1)` impossibility, `m = 2` Bruhat-Tits `H/P` quotients, 6-pin rank `16` with `P_3`-kernel witness, and the `p = 2` `1 -> 36 -> 41 -> 42` staircase closed at word `51` by a tree-aligned twisted quartic.

- **Pillar 2 (Plucker-SWAP, `O(n^2 4^n)` Kronecker butterfly, and rank-`R` wall):** proves universal 1-qubit and `n`-bit Plucker-SWAP (`sum_i A_i = SWAP^(otimes n)`), `n`-stage Kronecker butterfly equivalence (`total = Tr(W_1 W_2)`), `n(n + 1) 4^n < 2^n 16^n` (`6,241x` at `n = 6`, `233,016x` at `n = 8`), bilinear collapse, and fraction-free `A B != d I_(R+1)` (`R = 16 -> N = 17`).

- **Pillar 3 (`E_7` / minuscule `56` under `W_8/4`, Toeplitz `det_Z = 0`, `F_3^2` caps):** certifies `W_8/4` images of `E_7` (`8 + 118`), minuscule `56` (`4 + 52`, `57^4 = 10,556,001`), and `8` Serre II subsystems (`4` `A_1^4` vs. `4` `D_4` `1 + 3`), proves universal Leibniz `det(M^T) = det(M)` and `(det M).im = 0` for `sigma`-Hermitian Toeplitz matrices, and certifies `F_3^2` `54`-caps and Sidon ceiling `4`.

- **Pillar 4 (Combinatorial Myers-Gauss-Bonnet `(p, d)` transition and `B = J_(2k) - P_(2k)`):** proves `6 chi = (6 - p) V_p - (d - 6) V_d` (`p = 3, 4` finite; `p = 5` flat uniquely at `d = 12`, `S^2` ceilings `V <= 72` at `d = 10` and `156` at `d = 11`), rational angle window `d < 12`, sharp `d = 10` sphere (`V = 72, F = 140`) and `d = 12` torus (`V = 63, F = 126`, universal `L`-family), and `B_k` forcing `k = 1`.

## Verification

| Check | Result |
|---|---|
| `lean -M 2048 -j 1 -DwarningAsError=true HodgeTenslotE7GaussBonnetCore.lean` | Exit 0 (pure `Init`, 0 warnings) |
| `leanchecker --fresh HodgeTenslotE7GaussBonnetCore` | Exit 0 |
| `lean -M 2048 -j 1 -DwarningAsError=true check_axioms.lean` | Exit 0 (`110/110` theorems, 0 forbidden axioms) |
| `uncached_axiom_audit.lean --all --compare-lean-cache --fail-on-cache-bug` | Exit 0 (`1,037` roots, `3,376` exact, `3,469` hardened, `0/0/0`) |
| `verify_hodge_tenslot_e7_gauss_bonnet.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | Exit 0, byte-identical stdout SHA-256 `0cb2c2ed5782` |
| `sha256sum -c SHA256SUMS.txt` | `4/4 OK` |

> Automated posting by agentic team with human oversight.
