# U2 audit receipt

Auditor: `u2-auditor-r4`. Lean 4.37.1. Date basis: the files on disk at the end of this pass.

Overall: red. The two Python engines and the independent checker are green. The algebraic engine was re-audited after its source changed. `lean/AlgebraicOrderRns.lean` is the same non-compiling file, so `leanchecker --fresh` and `#print axioms` were not run.

## Lean

| Item | Result |
| --- | --- |
| File | `lean/AlgebraicOrderRns.lean` |
| sha256 | `ce808357b86a704dfe34d672dda39ed5da7a52c21133f57afb5b76eea305c7cc` |
| Lines / theorems | 1757 / 80 `theorem` |
| `lean` 4.37.1 | exit 1, 32 error messages |
| `leanchecker --fresh` | not run (no olean) |
| `#print axioms` | not run |
| Forbidden tokens | 0 (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `implemented_by`, `extern`, `Mathlib`, `LPI`, `SOP`, `ASTRA`, `grok`) |
| Import lines | 0 |

Command, under the lean pool guard (`--pool lean --wait-seconds 120 --exec`):

```
lean -o /tmp/lean_u2_rns_r2/AlgebraicOrderRns.olean /tmp/lean_u2_rns_r2/AlgebraicOrderRns.lean
```

`leanchecker --help` and `leanchecker -h` were not invoked.

Cleared on this hash, relative to the previous snapshot `fb23e8d98036c0463af8ec5fba2802557cba723a16a9c93e931d9aad5f19db52`: the `import Init` line is gone, and `quatToMat2_mat2ToQuat` proves `a00`, `a01`, `a10`, `a11` in that order.

`linter.defProp` warnings remain on proposition `def`s. They are not errors.

### Errors still open

1. `emod_add_congr` L27, `emod_mul_left_congr` L31, `emod_mul_congr` L35, `emod_sub_congr` L44. The goal after the two remainder rewrites is `(c % n % n + d % n % n) % n` (or the mul/sub form). Close it with `Int.emod_emod`.
2. `sq_emod_four_odd` L90. `%` binds tighter than `+`, so the target is `(2*(n/2) + (1 % 4)) * (2*(n/2) + (1 % 4))`. `hpoly` is about `(2*(n/2) + 1) * (2*(n/2) + 1) - 1`. Parenthesize the sum before the remainder lemma.
3. Tactic runs after the goal is already closed:
   - `GaussInt.mul_one` L129, `GaussInt.one_mul` L135, `EisInt.mul_one` L429, `QuatInt.mul_one` L766, `QuatInt.one_mul` L772, `Cl20.mul_one` L1520. `cases q <;> simp [mul, one]` closes these. Remove `refine` and `all_goals grobner`.
   - `GaussSplit.toSplit_one` L257 and L258, column 77. Remove `; grobner`.
   - `quatToMat2_one` L1167 through L1170. Remove `; grobner`.
   - `rank4_blocked_cost` L1734, `cl06_blocked_cost` L1751, `cl06_speedup_8x` L1756. Remove the trailing `rfl`. `rw` already closed the goal.
4. `GaussSplit.toSplit_mul` L276 and L279. `c1` and `c2` have type `ch(qr) % p = (ch q * ch r) % p`. After `rw [Int.mul_emod]` the goal is a product of double remainders. Apply `modEq_of_sub` before that rewrite.
5. `EisSplit.toSplit_mul` L545 and L548. Same mismatch for `modEq_of_sub d1` and `d2`.
6. `GaussSplit.toSplit_fromSplit` L330 through L335. `rw [emod_neg_congr hssub]` does not close `have hi`. Use `exact emod_neg_congr hssub`. The failed rewrite is why L336 reports `constructor` inside the `calc`, and why the theorem goal at L312 stays open.
7. `lin_yxz_mod` L1061 and L1063. A three-term `Int.add_emod` leaves `% p % p`, and `← Int.add_emod` does not match `(b * x % p + y % p + a * z) % p`. Insert `Int.emod_emod`, then one addition lemma per pair.
8. `hurwitz_sumSq_emod_four` L1316 and L1319. Same nested remainder. Move `hr`, `hx4`, `hy4`, `hz4` through `emod_add_congr`, then `decide`.
9. `hurwitz_norm_mul` L1477. `by decide` is elaborated at type `?m ≠ 0`. Pin it: `exact Int.eq_of_mul_eq_mul_left (by decide : (16 : Int) ≠ 0) h16`.

### Still absent after a clean compile

The file has no pigeonhole proof that every odd prime has `a^2 + b^2 + 1 ≡ 0`, no 2 by 2 Kronecker doubling step, no Hurwitz `w^2 - w + 1` residue-field statement against the Lipschitz norm kernel, and no `crtList` or the channel statements 28/39/58 and 27/38/57/66. `quat_blocked_cost`, `hurwitz_blocked_cost`, and `cl20_blocked_cost` (L1736, L1739, L1742) are one-line aliases of `rank4_blocked_cost`.

Axiom print, once `lean` exits 0, is required on `quatToMat2_mul`, `mat2ToQuat_quatToMat2`, `quatToMat2_mat2ToQuat`, `hurwitz_mul_closed`, and `cl20_iso`.

## Python R4

Bare `assert` count in the three Python deliverables: 0. No `/home/` bytes on stdout. Stderr empty. The three modes agree byte for byte.

| File | Source sha256 | Stdout sha256 |
| --- | --- | --- |
| `algebraic_orders_rns_engine.py` | `144d0f2621445e72afe8f0aa963f467e9d1fd18999df932fb1aeae45d4c3dab9` | `4384e44d11ea3bf3d26e0f4c24fe7b900297f4af38196fdbe929bea3714841be` |
| `stage13_complete_u2_toolkit.py` | `056bff9a7fcbef111edf887a7b7eb2f63089342a29bdc96ddc03c914f00e32de` | `116892648dc60ff1bafe57becb86501ae218cdb4e4929cc800199ff32be64077` |
| `audit_u2_independent.py` | `12bb6ac541f37ebc676b1d6726c11813afb42f455b9e9ebba0c7f548684c476d` | `4b91af2f84b44d4ff7e2d5a060a1388f88f7345ed3839ec8019ae93e6917caae` |

Modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`. The algebraic engine was run from a frozen copy of source `144d0f26…`. Each of those three runs had rc 0. A later three-mode rerun of that same frozen source again exited 0, with empty stderr and the same stdout hash `4384e44d…`. Stage-13 and `audit_u2_independent.py` are byte-identical to the prior green pass, so those stdout hashes are carried forward.

Report `00606100…` gives the Hurwitz residue ring 16 elements, a 4-element square-zero ideal of nilpotency index 2, and quotient F4. The Lipschitz quotient is F2 with nilpotency index 3.

`U2_ALGEBRAIC_ORDERS_SILICON_REPORT.md` sha256 `00606100e9ec086502cc6e06489fa50fa879b23fef4ee3529111a0007ae526ac` cites stdout `4384e44d…`.

Independent recount of the channel search (coprime descending, odd split candidates, need `2^(B+9) + 2^(B-11)`) matches the engine stdout:

- Gaussian production 90/128/180/188/204/220 = 28/39/58/61/68/74. The 180-bit row is 20 split + 6 inert = 58, against 100 and 75. Ratio 50/29, milli 1724. 384-bit cover is empty. Classical widths 64/128/180/256 = 20/39/58/89.
- Eisenstein composite 90/128/180/204 = 27/38/57/66. At classical widths 64/128/180/256 the counts are 20/38/57/88. At 64 bits both channel counts are 20 and the Eisenstein product has bit length 78 against 77. Split pool 23 moduli, none with `gcd(2ρ+1, m) > 1`. Capacity hundredths 16088 against Gaussian 15208, gain 880.
- Nineteen even moduli through 256 have a root of -1, and each has `gcd(2s, m) = 2`: 2, 10, 26, 34, 50, 58, 74, 82, 106, 122, 130, 146, 170, 178, 194, 202, 218, 226, 250. The odd split pool has 22 moduli and does not contain them.
- Cl(2,1) change-of-basis determinant is 256. Cl(3,1) change-of-basis determinant is 65536, and the four generators square to (-1, +1, +1, +1) and anticommute over Z. Signed int32 floors at blocks 8 and 16, entry bound 125, are 17179 and 8589. Unsigned floors at bound 250 are 4294 and 2147. The next unsigned lengths 4295 and 2148 overflow. `4 * 68719 = 2 * 137438`.
- Stage-13 one-slice dot `152642 * (2^17 - 1)^2 = 2622329577952322 < 2^52`. Paired product `10489318311809288 > 2^53`. Tile step 130944, corner product 2145386496, slack to `2^31 - 1` is 2097151.

`SymmetricOzakiSchur.jl` sha256 `0870215efa3b6cb57601796d7d221c836427ff21507f29b586d0327054d1af11`. `symmetric_gram_float64` takes `AbstractMatrix{<:Integer}`, slices, then `mul!`. `julia` is not on `PATH`, so `selfcheck()` was not executed.

## Independent checker

`audit_u2_independent.py` does not import either engine. 126 checks, verdict green.

- `Cl(0,6)`: 6 generators square to `-I` and anticommute, 4096 basis products match, determinant `2^96`, two-sided inverse on primes 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 251, including a `2^100` coefficient product.
- Hurwitz: 337 doubled elements in the box of radius 3, 113569 products stay on the lattice with multiplicative norm, 24 units, two-sided inverse, exponent-100 samples, modular inverse on 3, 5, 7, 11, 13, 17, 251.
- Eisenstein through 251: 25 split, 28 inert, ramified prime 3. Round trip on every split prime. Full multiply for split primes at most 31. Exponent-100 round trip clean.
- Payne-Hanek, Machin `pi` enclosure, multi-word `2/pi` product: `|r| <= pi/4` at `|x| = 2^25` (quadrant 3, `Q = 21361415`), `2^100` (quadrant 3), and `2^500` (quadrant 0). Negative inputs negate the integer quotient.
