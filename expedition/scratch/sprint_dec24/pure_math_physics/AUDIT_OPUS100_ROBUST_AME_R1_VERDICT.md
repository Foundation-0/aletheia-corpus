VERDICT: PASS_WITH_FIXES | P0:0 | P1:0 | P2:4

The mathematics is correct and all 28 bounds are right. The four P2 findings concern the verification controls and one unstated scope choice. None of them changes a published number.

## Method and execution limits

**This was a static audit.** I had only read and search tools, so I could not run any program or hash any file. These items are therefore not confirmed by execution:
- The actual exit codes, the live receipt match, and the `-O` and `-W error` runs.
- The SHA-256 digests.
- The real file modes (`0444/0555`).

Every statement about control behaviour below comes from tracing the source by hand.

**Files read in full (all 9):** `README.md`, `MANUSCRIPT.md`, `verify_robust_ame.py`, `independent_oracle.py`, `mutate_robust_ame.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`.

**Re-derived by hand:**
- The swap-trace identity, shadow positivity, Krawtchouk duality, normalization and the theorem.
- All 28 slacks `s`, all 28 masses, the coefficient rows and all 28 bounds, not just a sample.
- The rank-3 projector control.
- The rejection path of each of the 32 source mutants.

Prior-art citations were checked from memory only, because outside sources were out of scope.

## Findings

### P0
None.

### P1
None.

### P2

**P2-1. The exactness scanner can be bypassed, including by `eval` and `getattr`** (`mutate_robust_ame.py:60-97`, controls at `103-112`).

It works from a short denylist. By inspection, all of these pass undetected:
- `eval("1/3")`, `exec(...)`, and `getattr(math, "sq" + "rt")(2)`.
- `math.pow(2, 3)`. Lines 91-94 explicitly accept an attribute `pow` with a safe exponent, but this call returns a float.
- `math.tan(1)`, `math.pi`, `operator.truediv(1, 3)`, and `(1).__truediv__(3)`.
- `2 ** abs(Fraction(1, 2))`. Line 64 trusts any `abs(...)` exponent, but this one evaluates to a float.

The four shipped sources contain none of these constructs, so their exactness holds by inspection. The scanner does not establish it in general, and that audit item is only partly met.

*Fix:*
- Reject `eval`, `exec`, `getattr`, `__import__`, `importlib`, `operator` and dunder division.
- Allow only `isqrt`, `gcd` and `comb` from `math`.
- Reject attribute `pow`.
- Add a control for each case.

**P2-2. Crash separation covers only the mathematics stage** (`verify_robust_ame.py:257-258, 286-297`; `independent_oracle.py:259-260, 289-301`; `mutate_robust_ame.py:245-248`; claim at `MANUSCRIPT.md:280`).

- All 12 crash controls inject into `compute()` or `derive()`. None injects into the certificate stage.
- In that stage, an unexpected `ValueError` or `RecursionError` inside the parse-and-compare block becomes a certificate rejection. An `OSError` also exits 3 with a `CERTIFICATE:` prefix.
- `rejected(result, 3, b"CERTIFICATE: ")` would count any of these as a certificate kill.
- Other exception types there escape as a traceback with exit 1, not the documented status 4.

The manuscript's statement that a crash "has its own exit status and earns no rejection credit" is therefore too broad. I found no shipped certificate mutant that is miscredited this way.

*Fix:*
- Catch only `UnicodeDecodeError`, `JSONDecodeError` and the intended input errors as rejections.
- Send everything else to exit 4.
- Add crash controls in this stage and assert the specific rejection message.

**P2-3. The rule for choosing the 28 triples is never stated, and the natural family is incomplete** (`MANUSCRIPT.md:3, 159-198`; `verify_robust_ame.py:222-227`; `independent_oracle.py:214-218, 232`).

The rows follow `t = 4⌊n/4⌋` for `12 ≤ n ≤ 25` and `D ∈ {2,3,4}`. The same formula also gives strict contradictions at four omitted triples:

| (n, D, t) | s | M₊ | Bound |
|---|---:|---:|---:|
| (12, 2, 12) | -332 | 2046 | 83/32736 |
| (14, 2, 12) | -108 | 592 | 27/18944 |
| (16, 2, 16) | -4538 | 32766 | 2269/4194048 |
| (12, 4, 12) | -324 | 2046 | 27/698368 |

The first two exceed the table's largest bound, `9/14752`. The receipt's `maximum_bound` is therefore a maximum over the chosen rows only. The manuscript never claims completeness, so this is a disclosure gap and not a false statement.

*Fix:* State the selection rule and that the table is not exhaustive, or add the four rows.

**P2-4. The path, manifest and environment guards have no automated negative controls** (`mutate_robust_ame.py:230-285`; `verify_bundle.py:108-117`; `MANUSCRIPT.md:269-278`).

- No shipped test covers a symlinked root, a symlinked parent, `TMPDIR` inside the root, a CRLF manifest or a wrong digest.
- The engines' full mode (`verify_robust_ame.py:290-293`, `independent_oracle.py:293-297`) is never run by the bundle verifier, the mutation suite or the listed replay commands.

The code reads correctly, but a regression in it would go unnoticed.

*Fix:* Add those controls and one full-mode run per engine.

**Uncounted wording note:** `MANUSCRIPT.md:3` says the purity exceeds the mixed value "by a specified positive fraction". "By at least" would match the theorem.

## Confirmed strengths

### Theorem and identities
- **Swap identity:** `Tr[(A⊗B)F_I] = Tr[A_I B_I]` holds. `2^{-n}W_T` is a product of commuting projections, so `Σ_I (-1)^{|I∩T|} q_I ≥ 0`.
- **Normalization:** `C(n,t)K_j(t;n) = C(n,j)K_t(j;n)`, the shadow formula, the homogeneous polynomial identity and `S_{n-t}/C(n,t) = s/D^k + Σ c_j r_j` are all correct. The binomial and `2^{-n}` factors are correctly placed.
- **Bound:** `0 < -s/D^k ≤ Σ c_j r_j ≤ M_+ max r_j` is valid because `r_j ≥ 0` and `r_0 = r_n = 0`. `M_+ > 0` follows from the existence of any pure state. Moving to a single subset with `|I| ≤ k` is also valid.
- **Boundary cases:** odd `t` gives zero slack and `t = 0` cannot give a negative one. The endpoint values, reflection symmetries, `2M_+ = Σ|c_j| - 4`, the recurrence and the Krawtchouk square are all correct.

### Numerical rows
- **`(12, 3, 12)`:** `s = 2(729-2916+5346-5940+4455-2376)+924 = -480`, `M_+ = 2(66+495)+924 = 2046`, and `480/(729·2046) = 80/248589`.
- **Extremes:** `(25, 4, 24)` has `s = 2(-5844) = -11688`, giving `1461/5671021969408`. `(13, 2, 12)` has `s = -36`, giving `9/14752`. These are the table's minimum and maximum.
- The manuscript table matches `CERTIFICATES.json` on all 28 rows.

### Rank-3 control
- `P` has rank 4 and `Q` has rank 1 with `PQ = Q`. The expectations are 1 on 4 labels, `-1/3` on 12 and 0 on 240.
- Of `6·6² = 216` ordered pairs, exactly `2·3·2 = 12` contribute `(-1/3)³ = -1/27`. The mean is `-12/5832 = -1/486`.
- The explanation is sound. The shadow inequality is the expectation of a positive operator, whereas the signed moment averages off-diagonal entries of a positive semidefinite matrix, which may be negative.

### Prior art
- Scott's bound excludes exactly the stated 16 rows: 11 qubit and 5 qutrit. The other 12 match my recollection of the Huber–Eltschka–Siewert–Gühne list.
- Novelty is appropriately limited to the explicit gaps and their replay.

### Independence and exactness
- Neither engine imports the other or any shared local module.
- The primary uses linear-factor products and signed Pauli groups. The oracle uses Pascal-row binomial sums, the full transform square and an explicit 16×16 integer matrix.
- Both use only integers and `Fraction`. Certificate comparison happens after the live derivation.
- One oracle comparison, the `vertices` mass check at `independent_oracle.py:127-128`, is redundant on unmodified code. Separate checks cover the same quantity.

### Mutants and crash controls
- **Source mutants (32):** every edit anchor is unique. Each traced mutant raises the engine's mathematical exception inside `compute()` or `derive()` and exits 2. This happens before any certificate is read, and `--pure-math`/`--math` skips the digest, so no kill can come from a stored value.
- **Certificate mutants (16):** they run against unmodified engines and require exit 3, so they are separate from the source mutants. They give 32 rejections across the two engines.
- **Crash controls (12):** six exception classes per engine alternate between two active functions and require exactly exit 4. By trace, `crash_as_kill` is 0 within the mathematics stage (see P2-2).

### Path and environment handling
- All four entrypoints call `os.lstat` on every root component before `os.path.realpath`. A symlinked root or parent is rejected.
- All four reject `TMPDIR` inside the root and require POSIX and Python 3.10 or later.
- CR bytes are rejected in the manifest by both engines' full mode, and in every file by `verify_bundle.py`.
- `--check` contains no write path into the bundle, and mutants are written to an outside scratch directory. This is compatible with a read-only tree.

### Public prose
- Searches found no host paths, internal tags, personal identifiers or CR characters in any file.
