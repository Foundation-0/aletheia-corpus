# Pure-Init Lean 4.36.0 Certificate Mission: `BF16BitPack.lean` + `VerifyAxioms.lean`

Work ONLY inside the current directory (`studies/uzu-feistel-had163-braid`). Do NOT create or modify any files outside this directory (except writing your concise receipt to `$HOME/Projects/expedition/scratch/DEVIN_UZU_FEISTEL_LEAN_RECEIPT.md`). Do NOT write any Python or C scripts here (another worker handles the independent zero-shared-code Python/C11 verification). Do NOT include any absolute host paths (`[REDACTED_SECRET:unix_home_path]`) in any `.lean` or `.md` file.

## Hard Constraints (Pure-Init Lean 4.36.0)
- Toolchain already configured: `leanprover/lean4:v4.36.0`, `lakefile.toml` with `BF16BitPack` and `VerifyAxioms`, zero external packages (`packages = []`).
- **ZERO** `Mathlib`, **ZERO** `Std`, **ZERO** non-`Init` imports (`BF16BitPack.lean` has ZERO `import` statements at all; `VerifyAxioms.lean` has ONLY `import BF16BitPack`).
- **ZERO** `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `native_decide`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `@[extern]`, `@[implemented_by]`.
- Every public theorem in `BF16BitPack` must be checked by `#print axioms` in `VerifyAxioms.lean` and depend ONLY on at most `[propext, Quot.sound]` (preferably `[]` or `[propext, Quot.sound]`, ZERO `Classical.choice`).
- Must pass:
  1. `lake build` with `0` errors and `0` warnings.
  2. `lake env lean VerifyAxioms.lean` confirming every public theorem's axioms are subset of `{propext, Quot.sound}`.
  3. `[REDACTED_SECRET:unix_home_path]/.elan/bin/leanchecker --fresh BF16BitPack` (`RC=0`) and `[REDACTED_SECRET:unix_home_path]/.elan/bin/leanchecker --fresh VerifyAxioms` (`RC=0`) (run via `lake env` or with `LEAN_PATH=.lake/build/lib/lean`!).

## Exact Mathematical Scope to Prove in `BF16BitPack.lean` (namespace `UzuFeistelBraid`)

### Section 1: Exact `MiraiS` LUT-Free Feistel Hash Bijectivity on `BitVec 32` (`trymirai/uzu` `trellis.h:24-103`)
Define the exact constants and operations from `trymirai/uzu @ 18bd84fff8d9` (`MIT`):
- `HASH_MULTIPLIER : BitVec 32 := 0xCFCCB83F#32` (exact modular inverse `HASH_MULTIPLIER_INV := 0x321337BF#32`)
- `HASH_INCREMENT : BitVec 32 := 0x584B4AA3#32`
- `HASH_AVALANCHE_MULTIPLIER : BitVec 32 := 0x85EBCA6B#32` (exact modular inverse `HASH_AVALANCHE_INV := 0xA5CB9243#32`)
- `feistelFold (x : BitVec 32) : BitVec 32 := x ^^^ (x >>> 16)`
- `hashWithoutFinalFold (s : BitVec 32) : BitVec 32 := (feistelFold (s * HASH_MULTIPLIER + HASH_INCREMENT)) * HASH_AVALANCHE_MULTIPLIER`
- `fullFeistelHash (s : BitVec 32) : BitVec 32 := feistelFold (hashWithoutFinalFold s)`
- Define explicit inverse `fullFeistelHashInv (y : BitVec 32) : BitVec 32 := ((feistelFold ((feistelFold y) * HASH_AVALANCHE_INV)) - HASH_INCREMENT) * HASH_MULTIPLIER_INV` (and `hashWithoutFinalFoldInv`).

Prove universally for ALL `x y : BitVec 32`:
1. `hash_mul_inv_left`, `hash_mul_inv_right`, `avalanche_mul_inv_left`, `avalanche_mul_inv_right`.
2. `feistelFold_involutive (x : BitVec 32) : feistelFold (feistelFold x) = x` (unbalanced 1-round Feistel self-inverse).
3. `hashWithoutFinalFold_left_inv` and `hashWithoutFinalFold_right_inv` (exact bijection on `BitVec 32`).
4. `fullFeistelHash_left_inv (x : BitVec 32) : fullFeistelHashInv (fullFeistelHash x) = x` and `fullFeistelHash_right_inv (y : BitVec 32) : fullFeistelHash (fullFeistelHashInv y) = y`, plus `fullFeistelHash_injective` and `fullFeistelHash_surjective`.
5. **Exact `state_pair_weights` Lane-Factorization Theorem (`trellis.h:97-103`):**
   Define `insertBits16Lo (base insert : BitVec 32) : BitVec 32 := (base &&& 0xFFFF0000#32) ||| (insert &&& 0x0000FFFF#32)` and `insertBits16Hi (base insert : BitVec 32) : BitVec 32 := (base &&& 0x0000FFFF#32) ||| ((insert &&& 0x0000FFFF#32) <<< 16)`.
   Define `statePairFolded (s0 s1 : BitVec 32) : BitVec 32`:
   `let h0 := hashWithoutFinalFold s0; let h1 := hashWithoutFinalFold s1; let lo := insertBits16Hi h0 h1; let hi := insertBits16Lo h1 (h0 >>> 16); lo ^^^ hi`.
   Prove universally for ALL `s0 s1 : BitVec 32` that:
   - Low 16 bits of `statePairFolded s0 s1` equal `(fullFeistelHash s0) &&& 0xFFFF#32`.
   - High 16 bits `(statePairFolded s0 s1) >>> 16` equal `(fullFeistelHash s1) &&& 0xFFFF#32`.
   (So `state_pair_weights` packs two independent 16-bit folded hashes with zero cross-state interference!)
6. **R5 Negative Control (Corrupted Even Multiplier):** Replacing `HASH_MULTIPLIER` by `0xCFCCB83E#32` (even) breaks injectivity (explicit collision `x = 0#32` vs `x = 0x80000000#32` have identical product/hash!).

### Section 2: Exact SWAR `biased_weights` Lane-Equivalence & Tight `[0, 109]` Range Bound (`trellis.h:88-95`)
Define:
- Scalar per-byte spec `biasedWeightByte (b : BitVec 8) : Nat`:
  `8 * (b0 + b1 + b2 + b3) + ((3 * (b.toNat % 16)) % 16)` where `b0..b3` are the four 2-bit fields of `b`.
- Exact 32-bit SWAR implementation `biasedWeightsSWAR (u : BitVec 32) : BitVec 32`:
  ```lean
  let nibbleFieldSums := u - 3#32 * ((u >>> 2) &&& 0x33333333#32)
  let byteFieldSums := (nibbleFieldSums + (nibbleFieldSums >>> 4)) &&& 0x0F0F0F0F#32
  let lowNibbleDither := ((u &&& 0x0F0F0F0F#32) * 3#32) &&& 0x0F0F0F0F#32
  (byteFieldSums <<< 3) + lowNibbleDither
  ```
Prove:
1. **Tight Exact Range Theorem (`biasedWeightByte_le_109`):** For ALL `b : BitVec 8`, `biasedWeightByte b ≤ 109` (tighter than upstream `moe_trellis.h:9`'s naive `0..111` comment!), WITH witnesses `biasedWeightByte 0x00#8 = 0`, `biasedWeightByte 0xFF#8 = 109`, and `∀ b : BitVec 8, biasedWeightByte b ≠ 110 ∧ biasedWeightByte b ≠ 111` (proving `110` and `111` are algebraically unreachable!).
2. **Exact 4-Lane SWAR Equivalence (`biasedWeightsSWAR_lane_eq`):** For ALL `u : BitVec 32` and all 4 byte lanes `k ∈ {0, 1, 2, 3}`, extracting byte `k` of `biasedWeightsSWAR u` equals `BitVec.ofNat 8 (biasedWeightByte (extractByte u k))` — proving ZERO cross-nibble borrow and ZERO cross-byte carry across all `2^32` inputs!
3. **Corollary (`biasedWeightsSWAR_lanes_le_109`):** Every byte lane of `biasedWeightsSWAR u` has `.toNat ≤ 109` (hence `≤ 128`, strictly inside the exact BF16 domain!).

### Section 3: Exact IEEE-754 BF16 Value Theorem for `| 0x43004300u` & Exact Overflow Boundary (`moe_trellis.h:9-10, 125-146`)
Model exact IEEE-754 BF16 decoding directly over exact integer-scaled rationals (or exact `Nat`/`Int` value for normal non-negative BF16 with `exp ≥ 127`, or general dyadic rational `Rat` pair `(num : Int, den : Nat)`):
For any `bits : BitVec 16` with sign bit `s = (bits >>> 15) &&& 1`, biased exponent `e = ((bits >>> 7) &&& 0xFF).toNat`, mantissa `m = (bits &&& 0x7F).toNat`:
When `s = 0` and `134 ≤ e` (exponent `e - 127 ≥ 7`, so `2^(e - 134)` is an exact integer!), the exact IEEE-754 BF16 mathematical value is an EXACT natural number:
`bf16ExactNat (bits : BitVec 16) : Nat := (128 + m) * (2 ^ (e - 134))` (valid for normal positive BF16 with `134 ≤ e ≤ 254` — and we can also define general exact rational `DyadicRat` with `(num : Int, shift : Nat)` representing `num / 2^shift` for ALL finite normal/subnormal BF16 values so the model is completely general!).
Prove for ALL `x : BitVec 8` (zero-extended `x16 := x.zeroExtend 16`):
1. **Exact Binade Decomposition:**
   - If `x.toNat ≤ 127`: `(x16 ||| 0x4300#16)` has `sign = 0`, `exp = 134`, `mant = x.toNat`, and exact BF16 value `= 128 + x.toNat`, so `bf16Value - 128 = x.toNat` with **ZERO rounding error**!
   - If `x.toNat = 128`: `(x16 ||| 0x4300#16) = 0x4380#16` has `sign = 0`, `exp = 135`, `mant = 0`, and exact BF16 value `= 256 = 128 + 128`, so `bf16Value - 128 = 128 = x.toNat` (**still exact at the binade boundary**!).
   - If `129 ≤ x.toNat` (`x.toNat ≤ 255`): `(x16 ||| 0x4300#16)` has `sign = 0`, `exp = 135`, `mant = x.toNat - 128`, and exact BF16 value `= 2 * x.toNat`, so `bf16Value - 128 = 2 * x.toNat - 128 = x.toNat + (x.toNat - 128) > x.toNat` (**strictly breaks**, with exact error `x.toNat - 128 ≥ 1`!).
2. **Exact Iff Characterization (`bf16_or_4300_exact_iff`):**
   For ALL `x : BitVec 8`: `bf16Nat (x.zeroExtend 16 ||| 0x4300#16) - 128 = x.toNat ↔ x.toNat ≤ 128`!
   And first-failure witness `x = 129#8`: `bf16Nat (129#16 ||| 0x4300#16) = 258`, `258 - 128 = 130 ≠ 129`.
3. **Dual-Lane 32-Bit Pack Theorem (`bf16_dual_lane_pack_exact`):**
   Define `unpackEvenBF16 (u : BitVec 32) : BitVec 32 := (u &&& 0x00FF00FF#32) ||| 0x43004300#32` and `unpackOddBF16 (u : BitVec 32) : BitVec 32 := ((u >>> 8) &&& 0x00FF00FF#32) ||| 0x43004300#32`.
   Prove for ALL `u : BitVec 32`:
   - Both 16-bit halves of `unpackEvenBF16 (biasedWeightsSWAR u)` and both 16-bit halves of `unpackOddBF16 (biasedWeightsSWAR u)` decode with **ZERO rounding error** to `biasedWeightByte(byte_k) + 128` (`k = 0, 2` in even, `k = 1, 3` in odd — matching `trellis_store_permuted`!).
4. **Bonus FP16 `| 0x64006400u` Theorem (`moe_trellis.h:132`):**
   For `x : BitVec 11` (`x.toNat < 2048`), exact FP16 decode `(x.zeroExtend 16 ||| 0x6400#16) - 1024 = x.toNat ↔ x.toNat ≤ 1024` (first failure at `x = 1025` giving `1026 ≠ 1025`).
5. **Exact `trellis_store_permuted` Involution (`moe_trellis.h:13`):**
   `storePermuted (lane : BitVec 32) : BitVec 32 := (lane &&& ~~~3#32) ||| ((lane &&& 1#32) <<< 1) ||| ((lane >>> 1) &&& 1#32)` is an involution (`storePermuted (storePermuted lane) = lane`), swapping mod-4 residues `1 ↔ 2` and fixing `0, 3`.

### Section 4: Exact `Had.16.3` Orthogonality, Parseval Norm-Preservation, and Composed Trellis Lattice Dot-Product / Distortion Isometry
Use the exact Sloane Class-III `Had.16.3` row negation bitmasks:
`0x0000, 0xAAAA, 0xCCCC, 0x6666, 0xF0F0, 0x5A5A, 0x3C3C, 0x9696, 0xFF00, 0x17E8, 0x8B74, 0x639C, 0x2DD2, 0xC53A, 0x59A6, 0xB14E`
and Sylvester `H_16` (`parity4 (r &&& c)`).
Prove constructively over arbitrary `Vec16 := Fin 16 → Int`:
1. `Had163_orthog`: `Had.16.3 * Had.16.3^T = 16 * I_16` and `Had163_orthog_left`: `Had.16.3^T * Had.16.3 = 16 * I_16`.
2. `H16_orthog` & `H16_symm` & `Had163_ne_H16` (Hall Class III vs Sylvester separation witness, e.g., row 9 of `Had.16.3` differs from Sylvester `H_16` and is non-symmetric).
3. `Had163_inner_scale16 (x y : Vec16) : dot16 (matVec16 had163 x) (matVec16 had163 y) = 16 * dot16 x y` and `Had163_parseval_norm_sq (x : Vec16) : normSq16 (matVec16 had163 x) = 16 * normSq16 x`, plus `Had163_transpose_left_inv`: `matVec16 (transpose16 had163) (matVec16 had163 x) = fun r => 16 * x r`.
4. **Exact Composition with the Integer Trellis Codebook Lattice & `| 0x4300` Bias Correction:**
   - `Had163_trellis_distortion_isometry (w q : Vec16)`:
     `normSq16 (fun i => matVec16 (transpose16 had163) q i - 16 * w i) = 16 * normSq16 (fun i => q i - matVec16 had163 w i)`
     (Proves that minimizing Euclidean Trellis quantization distortion in the `Had.16.3`-rotated basis is **algebraically isometric** to minimizing weight-space MSE!)
   - `trellis_bf16_bias_correction_exact`: Given 16 biased byte codes `b : Fin 16 → BitVec 8` with `∀ i, (b i).toNat ≤ 109` (e.g., from `biasedWeightsSWAR`), 4 phase offsets `c : Fin 4 → Int`, integer scale `sc : Int`, and rotated activation vector `x : Vec16`, let the true Trellis-quantized rotated weight be `q i = sc * ((b i).toNat - 54) + c (mod4 i)` and the BF16-shifted weight be `bf i = bf16Nat ((b i).zeroExtend 16 ||| 0x4300#16)`. Prove that:
     `dot16 q x = sc * dot16 (fun i => (bf i : Int)) x + sum4 (fun p => (c p - 182 * sc) * phaseColSum16 x p)`
     where `182 = 54 + 128 = WEIGHT_BIAS + TRELLIS_MXU_LEVEL_OFFSET` and `phaseColSum16 x p` sums `x i` over `i mod 4 = p`!
   - `Had163_trellis_bf16_end_to_end_dot`: Composing `Had.16.3` rotation on activation `a : Vec16` (`x = Had.16.3 * a`) with BF16 `| 0x4300` decoded weights `bf` + 4-phase column-sum correction equals `dot16 (matVec16 (transpose16 had163) q) a` with **ZERO algebraic discrepancy**!
5. **R5 Negative Control (`perturbed_Had163_not_orthog`):** Flipping a single entry `(0, 0)` of `Had.16.3` breaks `H * H^T = 16 I`.

## Verification Checklist Before Finishing
Run inside `studies/uzu-feistel-had163-braid`:
1. `lake build` -> must exit 0 with 0 warnings.
2. `lake env lean VerifyAxioms.lean` -> verify EVERY public theorem in `BF16BitPack` is listed and has axioms `⊂ {propext, Quot.sound}` (ZERO `sorryAx`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`).
3. `LEAN_PATH=.lake/build/lib/lean [REDACTED_SECRET:unix_home_path]/.elan/bin/leanchecker --fresh BF16BitPack` -> `RC=0`
4. `LEAN_PATH=.lake/build/lib/lean [REDACTED_SECRET:unix_home_path]/.elan/bin/leanchecker --fresh VerifyAxioms` -> `RC=0`
5. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia python3 -B -m aletheia audit-check --lean-audit --allow-project-import BF16BitPack .` -> check 0 Lean findings!
6. Write a concise receipt (<=25 lines, zero `/home/` paths) to `$HOME/Projects/expedition/scratch/DEVIN_UZU_FEISTEL_LEAN_RECEIPT.md` listing exact theorem count, axiom breakdown, `lake build` warning count, and `leanchecker --fresh` exit codes.
