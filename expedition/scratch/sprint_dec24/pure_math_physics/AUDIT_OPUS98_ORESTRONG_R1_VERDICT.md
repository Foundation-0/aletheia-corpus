VERDICT: PASS_WITH_FIXES | P0:0 | P1:0 | P2:10

The mathematics is sound, and I found no proof or code error. The ten P2 items concern scope wording, evidence that proves less than it appears to, and hardening. This verdict comes from reading and hand derivation only: **I did not run any code.**

## Method and execution limits

**Files read in full (9 of 9):** `MANUSCRIPT.md`, `README.md`, the four `.py` files, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt` and `CERTIFICATES.json`. The certificate is one 156,241-character line, so I read it in overlapping pieces covering all 597 exhaustive and 8 structured records.

**Not done, because I only had file read and search tools:**
- I did not run the verifiers, the mutation audit or the bundle runner.
- I did not recompute any SHA-256 digest. I only confirmed that the certificate digest in the receipt matches the one in the manifest.
- I did not check 0444/0555 modes or exercise the symlink, `TMPDIR` or CRLF guards. My conclusions on those come from the source.
- I read every certificate record but did not recompute every one.

**Re-derived by hand:**
- **Proofs:** switching normalization, rank 0 and rank 1 lower bounds (including the 8-cycle of classes), the six cross-edge equations, the witness construction, and the `pq − t` count.
- **Examples:** all eight displayed triples for the 4×4 and 5×5 matrices, the type-family packings, and the C₅ lift.
- **Census:** the counts (1,9,6), (1,21,42) and (1,49,294,168), giving totals of 597, 87 and 510.
- **5×5 matrix:** all 40 diagonal triples, both greedy runs, and a proof that the maximum packing is six.
- **Receipt arithmetic:** 2,161 colourings = 2 + 87 + 4·510 + 4·8. The same-colour pair totals (42,290 and 12,783) are consistent with each other.
- **Mutants:** I traced the kill path of the 34 source mutant pairs and found the receipt's reasons plausible throughout.

## Findings

### P0
None.

### P1
None.

### P2

1. **The manuscript never says that `pq − t` need not be tight.** (`MANUSCRIPT.md:98-106`, `129-144`; `README.md:3`)
   - No false claim is made, but the emphasis on maximum packings invites the wrong reading.
   - Counterexample: take rows `0000, 0011, 0101, 0110`. The certificate gives a maximum packing of 4, so the bound is 12 colours.
   - The four transversals `(i, i⊕c)`, with indices XORed as 2-bit numbers, each lift to two induced matchings of size 4. That gives **8 colours**.
   - Fix: add a remark that the bound uses only triples and that exact values at rank ≥ 2 are not claimed.

2. **The K₄,₄ table row understates the bundle's own result.** (`MANUSCRIPT.md:110`, `132`)
   - The table lists `t = 2` and 14 colours for rows `0000, 0101, 0110, 0000`.
   - The certificate has `greedy_size` 4 for that matrix, and its exhaustive record stores a verified 12-colouring.
   - Fix: label the row as illustrative, or add the 12-colour result.

3. **One notation is unused and one definition is missing.** (`MANUSCRIPT.md:27`, `164`)
   - `α'_ind(G)` is defined but never used.
   - Line 164 cites "the general definition of a double cover", but Section 1 defines only covers of K_{p,q}.

4. **"Row-major greedy" describes two different procedures.** (`MANUSCRIPT.md:160`; `verify_ore_strong.py:122-127`, `143-149`; `independent_oracle.py:131-139`)
   - The primary orders by row triple, then column permutation. The oracle sorts by cells.
   - They choose different packings on the 5×5 matrix, though I confirmed both reach size 5.
   - `certificate_record` compares `greedy_size` across them, and nothing proves the two sizes must agree.
   - The receipt totals also imply greedy equals maximum on all 597 exhaustive matrices. Only the single 5×5 fixture therefore separates exact search from greedy.

5. **The primary's ten certificate-tamper refusals are guaranteed in advance.** (`mutate_ore_strong.py:233-237`; `verify_ore_strong.py:363-365`)
   - Line 233 already requires `tampered != contents`, and the primary check is that same byte inequality.
   - Only the oracle column is real evidence. The receipt should say so.

6. **`crash_as_kill` can never be reported as non-zero.** (`mutate_ore_strong.py:226-228`; `verify_bundle.py:212`)
   - Any misclassified crash raises `AuditFailure` before the counter is returned. The protection is real, but the later `== 0` check is redundant.
   - All 12 injections hit one site per checker, the colouring validator. Add sites in the rank, lift and diagonal code.

7. **Five oracle mutant kills rest on a literal census table.** (`independent_oracle.py:303-308`)
   - They are: ignore last row, ignore last column, rank off by one, omit last matrix, and repeat first interior row.
   - The table is correct, and the primary uses a formula instead. Computing the oracle's expected counts by a separate method would remove the stored values.

8. **The exactness scanner is a denylist with gaps.** (`verify_bundle.py:25-26`, `94-106`)
   - `eval` is blocked but `exec` is allowed. Dunder calls such as `__truediv__` and `__pow__` also pass.
   - I found no inexact arithmetic in the four sources, so this is hardening only.

9. **The bundle guards have no negative self-tests.** (`verify_bundle.py:38-68`, `199`)
   - The symlinked root, `TMPDIR`-inside-root, inventory and CRLF-manifest guards read correctly.
   - However, no control exercises them. The only CRLF test is on the certificate.

10. **The mutant-pairing comment is too strong.** (`mutate_ore_strong.py:14`)
    - It says each row changes the same mathematical operation in both checkers.
    - "Drop anchor correction" (17-19) removes one term in the primary but the whole row clearing in the oracle.
    - "Admit incompatible diagonal entries" (87-90) inverts a parity test in one and drops a compatibility test in the other.

## Confirmed strengths

**Mathematics**
- **Theorem 1 holds for all p, q ≥ 1.** This includes p = 1 or q = 1, where the normalized rank is always 0.
  - At rank ≤ 1 the maximum induced matching is 2, so the `2pq` edges need at least `pq` colours.
  - The class cycle at `MANUSCRIPT.md:45` is correct, and three pairs cannot fit because 3 + 3 + 3 > 8.
- **The obstruction is the right one.** An odd 2×2 sign product alone is not enough, since it already occurs at rank 1. The manuscript correctly uses a nonsingular minor extended by row and column zero.
- **The diagonal-triple criterion is necessary and sufficient.** It is also invariant under switching, and its two solutions are complementary.
- **Theorem 2 is correct.** Shared rows, columns or parity entries between triples cause no conflict, because each triple has its own colours.
- **Six is the true maximum for the 5×5 matrix.**
  - At most five triples can use row 0. At most one more uses cell (1,0), and one more uses (4,0).
  - Reaching seven would leave no compatible triple through (0,3).
- **The C₅ test is valid.** The lift is two disjoint 5-cycles, and `(1,2,5,6,8)` is a genuine odd cycle in it.

**Verification**
- **The two checkers share no code.** Rank, lift construction, conflict testing, clique search and packing all use different algorithms. They do share edge-order conventions, fixtures and control cases.
- **Source mutants run the full `verify()`.** They count as killed only on the exact `MathRejection` type, never through a stored digest. Certificate tampering is handled separately.
- **Crash injections reach active code** inside a `try` that catches only `MathRejection`.
- **Bundle handling reads correctly:**
  - `lstat` runs on every path component before `.resolve()`.
  - The manifest is compared as raw bytes before replay.
  - Check mode writes nothing.
  - No verification depends on `assert`.
- **The text is clean.** I found no CR characters in any file. The Markdown, Python and manifest files have no non-ASCII characters, trailing whitespace, stray tags or TODO markers.
