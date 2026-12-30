# Exact Clifford+T circuit equivalences in Lean 4.37.1: report

All five equivalences are proved and accepted by the kernel. The library imports only `Init`. It contains no `sorry`, no added axiom, no `native_decide` and no `Lean.ofReduceBool`. Nothing has been committed or pushed.

## Theorems

Each theorem has exactly this form, on literal gate lists (`CliffordT/Equiv/*.lean`):

```lean
wellFormed n ref ∧ physical n ops ∧
cost n ops = (t, d, c, 0) ∧ measurements ops = 0 ∧
(∀ x y : Nat, x < 2^n → y < 2^n → amp n ops x y = amp n ref x y)
```

| index | Lean name (`CliffordT.`) | brief's name | n | ref gates | physical gates | (t, d, c, extra) |
|---:|---|---|---:|---:|---:|---|
| 0 | `u14_adder_exact` | same | 36 | 113 | 348 | (90, 25, 238, 0) |
| 1 | `u14_com_exact` | same | 24 | 95 | 312 | (67, 27, 203, 0) |
| 2 | `adder10_79_20_208_exact` | `opt_adder_exact` | 36 | 113 | 307 | (79, 20, 208, 0) |
| 3 | `com7_67_16_120_exact` | `opt_com_exact` | 24 | 95 | 229 | (67, 16, 120, 0) |
| 4 | `gf4_39_4_138_exact` | `opt_gf4_exact` | 12 | 33 | 221 | (39, 4, 138, 0) |

`amp n gs x y` is the matrix entry from input `x` to output `y`. The numerator `num` is an exact element of `ℤ[ω]`, and `amp` divides it by `√2^(number of h)` as four canonical `Rat` coordinates, so equality includes global phase. `num_append` proves that concatenating gate lists is multiplication of `2^n × 2^n` matrices, and `Matrix.lean` gives the matrix of every gate. The amplitude definition is therefore not just taken on trust.

## Proof structure

| file | content |
|---|---|
| `Cyclotomic.lean` | `ℤ[ω]`, ring laws, `ω⁴ = -1`, `√2 = ω - ω³`, division by powers of `√2` |
| `Semantics.lean` | gates, `num`, `amp`, `wellFormed`, `physical`, `cost`, `measurements` |
| `Matrix.lean` | matrix-product theorem and single-gate matrices |
| `PathSum.lean` | `path_expand`: path-sum expansion by induction on the gate list |
| `ANF.lean` | `check8_sound`: phase equals `4Q` mod 8; Boolean polynomial arithmetic |
| `CarryBijection.lean` | `coords_surjective`, `coords_injective`, carry-chain coordinates |
| `Checker.lean` | `eliminate`, `circuit_sound`, `certify_sound`, `amp_eq_of_realizes`, `amp_eq_of_realizes_conj` (`H² = 1`) |
| `Data/`, `Run/`, `Equiv/` | generated literals, closed kernel checks, headline theorems |

For the comparators, `body_eq` proves that the first candidate gate is `h 19`. The candidate without that gate is compared with `h 19 :: ref`, and `H²` is then cancelled.

## Where this differs from the handoff spec

The theorem statements are unchanged. These parts of the suggested route are different:

1. **Reference circuits.** They go through the same proved path-sum checker as the candidates, with `ccz` expanded into seven parities. There is no separate framed interpreter.
2. **Phase coefficients.** They are checked through discrete derivatives, one per path variable, instead of 29,317 (or 20,876 or 1,351) subset evaluations. `check8_sound` proves that this determines the phase on every assignment.
3. **Segments.** Gate slices follow the bundle's `chunks` boundaries, one opaque theorem per slice. Derivatives are grouped eight variables at a time. The rotation, coefficient, path, output and residual chunks are not used as boundaries: one theorem per circuit covers the closing equations, outputs and residual.
4. **Bundle tables not used in the proof.** `poly`, `oddRows`, `closeANF`, the packed truth tables in `identities`, and `u14Blocks`. The three carry identities are proved directly over `Bool`. The `u14Blocks` local circuits are not formalized separately.
5. **Row 3 residual.** All 63 terms are substituted together and the result is proved to be the empty polynomial. The claim that they vanish after six substitutions is not proved separately.

## Build, replay and memory

| step | RC | wall (s) | largest process RSS (MiB) | cgroup peak (MiB) |
|---|---:|---:|---:|---:|
| `lake build CliffordT` from an empty `.lake/`, 0 warnings | 0 | 39.85 | 609 | 1256 |
| `lake env leanchecker --fresh CliffordT` | 0 | 129.63 | 825 | 372 |
| `dev/Neg.lean` | 0 | 21.45 | 691 | |
| `dev/NegComparator.lean` | 0 | 20.40 | 1163 | |
| `dev/Axioms.lean` | 0 | 0.83 | 307 | |

* The build and the replay ran under the shared lock with `MemoryMax=8G` and `MemorySwapMax=0`. The other runs were single-file `lean` calls outside the lock and the memory cap.
* The replay takes over 60 s because `--fresh` also re-checks all of `Init` on one thread. The 60 s target applies to the library's own segments, and the slowest took 13.44 s.
* For the replay, process RSS is higher than the cgroup figure. The likely reason is that RSS counts mapped `.olean` pages already in the page cache.
* `/usr/bin/time` is not installed, so `dev/measure.py` reads the same kernel counters through `wait4`.

Each module elaborated on its own, four at a time, while the replay was running:

| module | RC | wall (s) | peak RSS (MiB) |
|---|---:|---:|---:|
| `CliffordT/ANF.lean` | 0 | 3.97 | 404 |
| `CliffordT/CarryBijection.lean` | 0 | 1.68 | 335 |
| `CliffordT/Checker.lean` | 0 | 2.77 | 382 |
| `CliffordT/Cyclotomic.lean` | 0 | 2.84 | 372 |
| `CliffordT/Data/Adder10.lean` | 0 | 1.83 | 338 |
| `CliffordT/Data/Comparator7.lean` | 0 | 1.23 | 334 |
| `CliffordT/Data/FamAdder10.lean` | 0 | 0.46 | 309 |
| `CliffordT/Data/FamComparator7.lean` | 0 | 0.39 | 310 |
| `CliffordT/Data/FamGF4.lean` | 0 | 0.27 | 308 |
| `CliffordT/Data/GF4.lean` | 0 | 1.14 | 326 |
| `CliffordT/Data/RefAdder10.lean` | 0 | 1.49 | 339 |
| `CliffordT/Data/RefComparator7.lean` | 0 | 1.40 | 333 |
| `CliffordT/Data/RefGF4.lean` | 0 | 0.95 | 316 |
| `CliffordT/Data/U14Adder.lean` | 0 | 1.56 | 341 |
| `CliffordT/Data/U14Comparator.lean` | 0 | 1.38 | 339 |
| `CliffordT/Equiv/Adder10.lean` | 0 | 4.00 | 583 |
| `CliffordT/Equiv/Comparator7.lean` | 0 | 1.95 | 442 |
| `CliffordT/Equiv/GF4.lean` | 0 | 1.24 | 387 |
| `CliffordT/Equiv/U14Adder.lean` | 0 | 3.81 | 612 |
| `CliffordT/Equiv/U14Comparator.lean` | 0 | 2.74 | 487 |
| `CliffordT/Matrix.lean` | 0 | 0.77 | 333 |
| `CliffordT/PathSum.lean` | 0 | 2.25 | 365 |
| `CliffordT/Run/Adder10.lean` | 0 | 9.06 | 532 |
| `CliffordT/Run/Comparator7.lean` | 0 | 7.15 | 555 |
| `CliffordT/Run/FamAdder10.lean` | 0 | 0.44 | 321 |
| `CliffordT/Run/FamComparator7.lean` | 0 | 0.43 | 317 |
| `CliffordT/Run/FamGF4.lean` | 0 | 0.29 | 306 |
| `CliffordT/Run/GF4.lean` | 0 | 2.46 | 418 |
| `CliffordT/Run/RefAdder10.lean` | 0 | 13.44 | 556 |
| `CliffordT/Run/RefComparator7.lean` | 0 | 8.75 | 512 |
| `CliffordT/Run/RefGF4.lean` | 0 | 1.71 | 391 |
| `CliffordT/Run/U14Adder.lean` | 0 | 7.58 | 540 |
| `CliffordT/Run/U14Comparator.lean` | 0 | 6.48 | 511 |
| `CliffordT/Semantics.lean` | 0 | 0.65 | 322 |
| `CliffordT.lean` | 0 | 0.21 | 310 |
| maximum | 0 | 13.44 | 612 |

## Axiom audit

Output of `dev/Axioms.lean`:

```text
'CliffordT.u14_adder_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordT.u14_com_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordT.adder10_79_20_208_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordT.com7_67_16_120_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordT.gf4_39_4_138_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordT.certify_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordT.circuit_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordT.amp_eq_of_realizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordT.amp_eq_of_realizes_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordT.path_expand' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordT.coords_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordT.coords_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'CliffordT.num_append' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Negative controls

`dev/Neg.lean` has 17 rejections and `dev/NegComparator.lean` has 7. For each one the kernel proves the check equals `false`, and an attempt to prove `true` is confirmed to fail. The unaltered GF(2⁴) and comparator certificates are accepted first.

| control | altered input | result |
|---|---|---|
| altered T sign | `t 8` to `tdg 8`; `tdg 4` to `t 4` | rejected |
| flipped mask bit | one closing monomial; one phase mask | rejected |
| wrong target wire | `cx 1 6` to `cx 1 5`; `cx 5 6` to `cx 5 7` | rejected |
| wrong H count | last `h` removed; extra `h`; entry `h` left in place | rejected |
| cost off by one | each of t, d, c, on two circuits | rejected |
| missing residual term | first of 63; last of 63 | rejected |
| global phase -1 | `x z x z` appended on wire 0 | rejected |
| reference missing a `ccz` | gate 3 removed | rejected |
| outputs exchanged | wires 0 and 1 | rejected |
| invalid gates | out of range, repeated operand, `ccz` as physical | rejected |

A rejected certificate shows that the checker does not accept the altered input. It is not by itself a proof that the altered circuit is inequivalent.

## Data integrity

* `gen_lean_data.py --check` finds every generated file in `Data/`, `Run/` and `Equiv/` byte-identical to a fresh generation.
* `dev/check_literals.py` does not use the generator. It confirms that all eight Lean gate lists equal the bundle's, and that the bundle's `hadamards`, `rotations` and `wireRows` tables follow from its gates.
* The kernel checks every table against the literal gate lists. The one thing it cannot check is that those lists are the intended circuits, which is what the literal comparison is for.

## Scope boundaries (Law 4)

* The theorems are about these five literal gate lists. They say nothing about optimality, other widths or circuit families.
* The reference lists are the bundle's. Their upstream `.qc` files were not downloaded or compared with the recorded pins.
* `cost` uses the spec's clock rule for T depth in the given gate order. It is not a minimum over reorderings.
* `extra = 0` means that no operand index reaches `n`. The gate syntax has no measurement constructor, so `measurements ops = 0` holds by construction.
* `amp` does not use its width argument. The width enters through `wellFormed`, `physical` and the bounds on `x` and `y`.
* Hardware noise, routing and connectivity are not modelled.

## Reproduce

```bash
python3 -I -B gen_lean_data.py --check
python3 -I -B dev/check_literals.py
flock "$HOME/.cache/aletheia-pools/lean.lock" bash -c 'lake build CliffordT'
flock "$HOME/.cache/aletheia-pools/lean.lock" bash -c 'lake env leanchecker --fresh CliffordT'
lake env lean dev/Axioms.lean
lake env lean dev/Neg.lean
lake env lean dev/NegComparator.lean
```

## SHA256SUMS

The manifest leaves out `.lake/`, itself, this report (which embeds it) and the session log `opus13_clifford_t_lean.log`, which is still being written and should not be shipped.

```text
835c00b111e0587d211ee37049d32ff5b8040f9a72a27543e1330e55f05b4583  CliffordT.lean
dd6219d7afe7d09198c26c77fa2b3a983cb84599d6cb64fc61e6c923788de64b  CliffordT/ANF.lean
d801572915b116e91eca0583e085cdb25845fa1e7403f441146a4f1f14d1a5fd  CliffordT/CarryBijection.lean
485585eeab893201612eb80901a93221420724c0c3465c18ebd09b1ba0322d28  CliffordT/Checker.lean
0c1700a710c3d22189f14d4b1e1597b6b600684f15fd7cb043c81d98d7e4a92b  CliffordT/Cyclotomic.lean
ee0173da5a56621681bc9afa665189f717d51b002d25aa8977572bcfff53395b  CliffordT/Data/Adder10.lean
de860b5d382060c83902ad99d959624d8242b1eff263dce124455fe7f9b3ca5d  CliffordT/Data/Comparator7.lean
b121b7ae08b703b8176a166e44bcb06b0062adb06e51832c3e52623d1b1e3468  CliffordT/Data/FamAdder10.lean
5db3420886231e36e3d86ecf66c1e3da8d1425dfadaf9e64c74513bc9be49eff  CliffordT/Data/FamComparator7.lean
647fd56f9ef797c99d3b77f6d764d38b16c8fca631d4b3917f3048126e2d96f4  CliffordT/Data/FamGF4.lean
22add62b1b013378b2e2cc6e42c7aeb69e510eae2f5bc7359120b382b6164a59  CliffordT/Data/GF4.lean
9bd438d4240f01f14c84c101345cc9f18c2734636d54b07899bc63f853041881  CliffordT/Data/RefAdder10.lean
e2c9a101f627c80521bc2ec5b71e6caecbe91c72bf054cefa815cec40381312d  CliffordT/Data/RefComparator7.lean
cf0439016e13ce50c4264ee4a440a030c19acd9863d22c5413ae30b646252cf9  CliffordT/Data/RefGF4.lean
46ae9813e7353e08ce345e3aaa58b571fb62aa5446124f7f8fde52f2a41ca96c  CliffordT/Data/U14Adder.lean
7b141938cf6f5340958182fc1899bbd70539a87f747f1d24e726be644ecb0cdd  CliffordT/Data/U14Comparator.lean
8c81bfc766ca28d903a01d9f05c88c10bbecb947825b763ad38d1b71af4b8bbb  CliffordT/Equiv/Adder10.lean
2aa762063a1f50cd06002b44423ed5915db191bdbd545aaae47734dd6277fa33  CliffordT/Equiv/Comparator7.lean
461aa7cea3d55927fb3bbae7466e56bbeb616b4317c4bacce38972010c69c821  CliffordT/Equiv/GF4.lean
80a2ab37783e9db6e22b492844eb54b7f678d710410d3083edfd647a33efd764  CliffordT/Equiv/U14Adder.lean
494bfc5a8455416924b101373083efdab1ffdc25c524a40c34e56879ed00505c  CliffordT/Equiv/U14Comparator.lean
4b15fdec4c1083f30f77be3f235ef4f65e980da0e6fe72c5d87164104a619460  CliffordT/Matrix.lean
9ed3e4e9a3f8baf618d75e475973b25298dbe478f5e581a37c2b72c65d2e6d2b  CliffordT/PathSum.lean
cf5df298bced8b3fcfe8cfdd6e10c4d32409b9da6f15425428189312548219ce  CliffordT/Run/Adder10.lean
40a88a6648e303b7c0f2a1b713266142a0fda4e0521d2c70505decbdbab6c5f0  CliffordT/Run/Comparator7.lean
c17e66d6c39e10c21be1cba91b9730fbf5ef8c3d98cf011f83001c938932f1f1  CliffordT/Run/FamAdder10.lean
070e08e8277a39c372d7b8403140f4aa05603cd8047a184a8e6611ca70d91a74  CliffordT/Run/FamComparator7.lean
e615868a288fed14dbd0099b8dedd9539a2cd0a7bf4946964f71e43d58a647c2  CliffordT/Run/FamGF4.lean
564d6fad721e7916374e7499176fb948a9b8515dd788f4745edcffa2de0bc334  CliffordT/Run/GF4.lean
da8064dde3ccab2dc8fa99e2d4d741efab0e14b78f3a3f9561f0344ecda8ab5d  CliffordT/Run/RefAdder10.lean
bff769009c90cc34c0aae17c2e989e6ab3cb16aa419b5bde08de3382e08c2a51  CliffordT/Run/RefComparator7.lean
cbe471b558cd820cf474f01451f96754a68ea7e182638d672b740eb352d39366  CliffordT/Run/RefGF4.lean
9499fcc35c11097d78edc6af97ddbaa6f6c8d80c47fb92099fcc1701b8c6a36b  CliffordT/Run/U14Adder.lean
7590cc053231eb8df27a9e90568c1e7eb53e133aba9061328077dbdf628622f6  CliffordT/Run/U14Comparator.lean
05c392b31fdfd93af38c0bbdd72f13f6f366a9dac845b6bff34628d8ea8f309a  CliffordT/Semantics.lean
328c42830a93ca6cf8710213885f5413efbf1fd1fd73e1c362b7a7980a982415  dev/Axioms.lean
aed2c75f9b90e7b89849ec76de645f7dedeeece13f3f4fb6491a852510968846  dev/Neg.lean
fad89a0770dc06c6f50cf05df827951ed8b6ef21235c21913c66b7b6af9ade55  dev/NegComparator.lean
ef2668aaaa577f2f18bd2f2248825051f466d0305bd2a66b0ee0d3074bdc018f  dev/Statements.lean
34bb169c40f7c8113f17a08263747c007fe39e9e273ef8a2dac95f70800e5cf5  dev/check_literals.py
4d84f2d5dc21ccfaed5d4865d540913b9b3800d798ffa4fea01bea31ebabb946  dev/measure.py
fa3a5fc9ef408c59716a4f85957dc10a52c85fa6aa5efbfc37f76c47a8d4ea2e  dev/receipts/axioms.txt
d12482ada1e67fe2a841e7880ffdf004638a977d017025849a6af292ddc712f9  dev/receipts/clean_build.txt
71817bc20997b1778a71ef7db557f65719909e8f9f979827b105bc686e285b83  dev/receipts/leanchecker_fresh.txt
fefc1cd5c8f19417d463068b455c1b3f4e43c003bd5281ddf2bad93d77cd0fb8  dev/receipts/literals_check.txt
065ea5c285a659258a39427fe2f618fd80a2df14c1ea634e6130525d67c16ee8  dev/receipts/module_timing.txt
7a5623c8d2748499c9fca82d8b711fc13b3fb05e68056cbf830bf436f674aba2  dev/receipts/negative_controls.txt
4c6a82fcc5811fb793aa463f8e047999ecd20c006146e02039dc085ac3babae4  dev/receipts/negative_controls_comparator.txt
a0e928ca6335dfff9c022ad12a02cf882567fc9f82e77bc30a6553cab7999c2b  dev/receipts/regenerate_check.txt
acc66cf31ee21bfb96e3cd43d0ee3a66364941b1f66244fc58b2a0540705e350  dev/receipts/statements.txt
eb987b65baceb1cb0210eda2afb6aa7af2ee64992f78c550bc798aa3c5c9b300  gen_lean_data.py
5c0ebb87fc4f6aa7cec536f38d0b02a3dbdfc495187da6bf6df6d881264734b8  inputs/LEAN_HANDOFF_SPEC.md
2078e80af10e711db3ab211f369e43df92ecba8462e6f1337ca24caee1bd9a84  inputs/lean_handoff_bundle.json
5e790ac71fbadef59ccc8453bd80533302d89d95f6d0d8fa1b16d50d50e15380  lake-manifest.json
55f9ea673c397cbcfe86781f9b508dd746b40dd18654711bbfdc86d9965c1518  lakefile.toml
8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205  lean-toolchain
```
