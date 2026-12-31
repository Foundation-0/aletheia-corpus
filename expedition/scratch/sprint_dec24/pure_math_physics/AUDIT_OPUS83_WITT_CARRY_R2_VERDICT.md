VERDICT: PASS | P0:0 | P1:0 | P2:4

**Audit limits.** This session had no shell, so nothing was executed. I read all 9 files in full, re-derived the proofs, and re-derived most of the finite counts by hand. Three things are not independently confirmed:
- The SHA-256 digests were not recomputed. I only confirmed that `R4_RECEIPT.json` and `SHA256SUMS.txt` agree on the seven files they both list.
- The three-mode byte parity was not replayed.
- The finite ranks were not recomputed by machine. The general rank proof covers them.

`STUDY_REPORT.md`, named in the request, is not in the snapshot. The prose documents are `README.md` and `MANUSCRIPT.md`.

## P0 (blocking)
None.

## P1 (material)
None.

## P2 (minor)

1. **`mutate_witt_carry.py:167`: `crash_as_kill` is the literal `0`, not a measurement.**
   - The gate at `run_r4.py:149-151` and the README claim of "0 crashes counted as kills" therefore rest partly on a constant.
   - The property does hold. `classify_semantic` (lines 96-105) requires exit 23, empty stderr and the exact check ID, so crashes land in `unexpected_errors`, which is counted.
   - *Fix:* keep each result, then count those with status `killed_semantic` where `returncode != FAILURE_EXIT or stderr`. Otherwise drop the field.

2. **`run_r4.py:29-30`: the hygiene filter leaks and is narrow.**
   - Line 30 publishes the internal tracker prefixes it is meant to keep out of the release.
   - Line 29 only recognises `/home/` and `/Users/`. A path under `/root/`, `/tmp/`, `/var/` or `C:\` would pass.
   - I found no actual host path or tracking ID in the bundle.
   - *Fix:* move the prefix list to a pre-release tool outside the bundle, and broaden the path pattern.

3. **`run_r4.py:87-91`: the exactness lint is incomplete.**
   - It rejects float and complex literals, `/` and `assert`. It would accept `float(x)`, `math.sqrt(x)` or `2 ** -1`.
   - The current sources contain none of these, so this is a regression gap only.
   - *Fix:* also reject calls to `float` and `complex`, imports of `math`, `cmath` or `numpy`, and negative exponents.

4. **`mutate_witt_carry.py:21-63`: several headline checks have no mutant.**
   - No mutant targets `binary.pairing`, `odd.pairing`, `odd.rank`, `odd.nonzero_class`, `binary.fiber` or `global.full_rank`. None targets `independent_checks.py`.
   - The documents do not claim otherwise.
   - *Fix:* two existing edits can be reused.
     - Run the `carry_quotient` edit under `verify_odd_prime(3)`, expecting `odd.pairing`.
     - Run the `tangent_factor_replacement` edit under `verify_full_global_loci(8, 3, 32)`, expecting `global.full_rank`.

## Verified strengths

**Binary Fano witness**
- The construction cancels, and Λ annihilates all three types of variation.
- The integer incident dots are 12 zeros and 9 twos, giving pairing 9 ≡ 1 mod 2.
- The representative weight is 72 off-diagonal plus 18 diagonal, which is 90. The coordinate fibers are 135 and 12.
- Rank 146/147 also follows without a computer. The annihilator argument of §3.2 applies to the Fano rows and forces the annihilator to be spanned by Λ. The carry is therefore outside the tangent span.

**Odd-prime family, for every odd p**
- Row sums, column sums, incidences and the length 2p·4 + 2(p+1) = 10p+2 hold symbolically.
- Oddness is used only to make p(p−1)/2 divisible by p.
- The only nonzero supported integer dot is −p, at point (0,1,1) and normal d₍p−1₎ with coefficient +1. The pairing is therefore −1.
- The codimension-one proof in §3.2 is complete:
  - The normals are pairwise nonproportional.
  - Each normal has two independent incident points.
  - The triple-row relations connect all the coefficients.
- Nothing depends on the tested range, which is p ∈ {3, 5, 7, 11, 13, 17} in code and prose alike.

**Converse refutation**
- The tuple of terms (eᵢ, eⱼ, 0) has K = 0 and T = V, using 3m terms.
- This fits both budgets, since 21 ≤ 28 and 6p+6 ≤ 10p+2.
- Both global unions equal V while the witness class is nonzero, so the converse is strictly false.

**Thin-mode theorem (§4)**
- I checked the following steps and found no gap, including empty blocks and equal projective directions:
  - the Schur-complement identities F = 0 and ECʲD = 0
  - the inclusion W ⊆ H
  - the eigenspace lifting
  - the identity (C−λI)W + im D = W
  - the descent from 𝔽ₚ(t) to 𝔽ₚ
- The proof covers all primes and rectangular shapes. The 2,048 binary pencils are a cross-check, not the proof.
- By hand I reproduced:
  - the equation counts, totalling 36,480
  - the carry-bit counts 6, 186, 330 and 438
  - the correction counts 6, 96, 166 and 219, totalling 487. For rank 2, I spot-checked rather than exhausted the final overlap step.

**Length-seven theorem**
- The bound 3 ≤ r ≤ N−3 ≤ 4, the component splitting and the support bound s ≤ 1 + deps are all valid.
- The coverage 1 + (12² − 6) = 139 has no symmetry omission. The counts 132, 52 and 1,522 follow by direct counting.

**Exactness and independence**
- All arithmetic uses Python integers, with no floats and no bare `assert`.
- The oracle imports nothing from the primary verifier. It uses different elimination on the full column list, cuts instead of component growth, and direct mod-4 kernel lifting instead of dual equations.
- The two programs do share the witness formulas and the expected coverage constants, as they must to check the same objects.

**Mutation harness and sealing**
- All 14 semantic mutants change computation, and the acceptance checks stay intact.
- I traced most of the mutants to their expected failure IDs. This included `binary_pivot_update`, where coordinate (0,3,3) is never reached as a pivot. That is consistent with the rank check still passing at 146.
- The expected transcripts come to exactly 768 bytes for the mutation suite and 858 for the independent checker. Both match the receipt.
- `--check` never reaches `replace_artifact`. It compares exact manifest, certificate and receipt bytes, and it snapshots inventory, inode, mtime and digest before and after replay.

**Prose**
- Every number, prime range, hypothesis and scope limit I compared between the documents, code and certificate agrees.
- The open questions, the minimum binary length in [8, 28] and global separation at other budgets, are stated as open.
