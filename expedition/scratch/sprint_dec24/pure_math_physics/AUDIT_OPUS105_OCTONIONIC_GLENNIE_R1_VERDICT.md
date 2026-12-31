VERDICT: PASS_WITH_FIXES | P0:0 | P1:4 | P2:7

The mathematics is correct: I re-derived the main identity, the bound and the equality case by hand. The four P1 findings cover attribution, two guard defects and one inaccurate evidence claim.

## Method and execution limits

**Read in full:** all 9 files, including the whole of `CERTIFICATES.json`, which I read in chunks.

**Not executed:** I only had read and search tools. These points are therefore unconfirmed by me:
- the programs actually exit 0
- the SHA-256 digests and `stdout_sha256`
- three-mode determinism and runtimes
- the recorded 30/30 kills, 24 certificate rejections and 92 guard rejections

Statements below about program behaviour come from reading the source.

**Literature:** I had no source open. Citation details and the normalisation comparison are from memory, so check them before use.

### Hand derivation of Q

For a single-entry `Y`, the entries of `A` and `Y` generate an associative algebra (Artin). Hence `U_A Y = AYA` termwise, and the same holds for `B`. Write `L = de+cf`, `u = −a²f + ab e₁H`, `κ = bdf − bce − 2adh₁`, `N = N(H)`, `q = h₀²+h₁²+h₂²+h₃²` and `z = N(V)`.

- `2D = F₁₂(bd) + F₂₃(−ad e₁) + F₃₁(−bc e₂)`
- `U_A U_B C = E₂₂(−2a²cd h₂) + F₁₂(a²cL) + F₂₃(abcL e₁)`
- `U_B U_A C = E₁₁(2b²cd h₂) + F₁₂(c² e₂ūe₂) + F₃₁(−cd ue₂)`
- `2U_C D` has diagonal `(0, 2bcf h₂, −2bde h₂)` and edges:
  - 12: `fκ − adf He₁`
  - 23: `κH + adN e₁`
  - 31: `eκe₂ − ade e₁(He₂)`

`U` is self-adjoint for the trace form, so `Q = ⟨U_A U_B C − U_B U_A C, U_C D⟩`. Two octonion inner products are needed:
- `⟨e₂(H̄e₁)e₂, He₁⟩ = q − 2h₂² − z`
- `⟨(e₁H)e₂, e₁(He₂)⟩ = q − z`. The minus sign is where nonassociativity enters.

All `κ` and `h₁` terms cancel, leaving

`4Q = −4a²bc²df h₂² + 2a²bcd[L(q+z) − cf(q−2h₂²−z) − de(q−z)]·1 + 4a²bcdLz − 2a²bcd·2Lz + …`

That last display is wrong. The correct line is

`2Q = −4a²bc²df h₂² + 2a²bcd[L(q+z) − cf(q−2h₂²−z) − de(q−z)] = 4a²bcdLz`

The two `h₂²` terms cancel exactly, so **`Q = 2a²bcd(de+cf)(h₄²+h₅²+h₆²+h₇²)` for arbitrary `H`**. The sign and the factor 2 are right, and every `h₀…h₃` term vanishes.

### Other results checked by hand

- **`G₈`:** I derived all three upper entries and all three zero diagonals (`MANUSCRIPT.md:84-94`). Both projections hold, and `Tr(C∘G₈) = 2(2Q+Q) = 6Q`.
- **Bound:** the cubic factorisation, all five telescoping differences, the three off-slice corrections and nonnegativity on the slice are correct (`MANUSCRIPT.md:139-185`).
- **Equality:** the conditions are necessary and sufficient. The witness gives `2·(2/3)·(1/√3)·(1/2)·(1/√3)·(2/3) = 4/27`.
- **Rational points:** all three slice values are correct, including `−510935040/23714112617`.
- **Adjugate route:** `U_X Y = ⟨X,Y⟩X − X^#×Y` follows as described. The oracle's scale factors (8 for `G₈`, 32 for `R`) are correct.
- **Certificate counts:** I counted 144 and 920 terms from the table itself. The diagonal of `R` sums to `Q`.

## Findings

### P0

None.

### P1

**P1-1. There is no attribution or statement of scope.** (`README.md:1-7`, `MANUSCRIPT.md:1-5`, `MANUSCRIPT.md:71`)
- Neither document contains a reference. "Use the Glennie normalisation below" gives no source.
- Glennie's identities, the Albert algebra, the adjugate/`U`-operator formalism and the Moufang identities are all prior work.
- The documents don't say which parts are standard and which are claimed here.
- They also don't say that `4/27` applies only to this 14-parameter family, not to general unit triples in `J₃(𝕆)`.
- The vanishing of `G₈` for quaternionic `H` (`MANUSCRIPT.md:117`) appears only as a computation. It also follows because `H₃(ℍ)` is special and Glennie's polynomial vanishes on special Jordan algebras.
- **Fix:** add a references and scope section covering:
  - Glennie's 1966 paper
  - a standard Jordan algebra text
  - a source for the cubic-norm formulas
  - the convention behind the factor 2 in `G₈`. From memory it matches the usual `{x,y} = 2x∘y` form.

**P1-2. The temporary-directory guard can write inside `--root`.** (`verify_bundle.py:54-63`)
- Only `TMPDIR` gets a pure path check. `TEMP` and `TMP` are handled through `tempfile.gettempdir()` at line 62.
- That function tests each candidate by creating, writing and deleting a file. If `TMPDIR` is unset or unusable and `TEMP` or `TMP` points into a writable root, the guard writes there before rejecting.
- If the root is read-only, the probe fails, a later directory is chosen, and the bad setting is accepted.
- All four entrypoints use this guard. The tests cover `TMPDIR` only (`mutate_glennie_slot.py:259-262`).
- **Fix:** run the existing lexical and resolved checks over all three variables before any `tempfile` call. Also reject a fallback working directory inside the root. Add `TEMP` and `TMP` controls that confirm the root is unchanged.

**P1-3. The exactness scanner has direct bypasses.** (`verify_bundle.py:22-31`, `81-127`)

Each of these passes the rules and yields a float:

| Bypass | Why it passes |
| --- | --- |
| `Fraction(1,2).__float__()` | `__float__` is not forbidden |
| `(1).__truediv__(2)` | only the `ast.Div` operator is rejected |
| `2 ** -1`, `pow(2, -1)`, `Fraction(2) ** Fraction(1,2)` | powers are not checked |
| `json.loads("0.5")`, `json.loads("NaN")` | `parse_float` and `parse_constant` are not required |
| `from fractions import math as m; m.sqrt(2)` | the alias is not tracked as `math` |
| `import fractions; fractions.math.sqrt(2)` | only receivers that are plain names are checked |
| `sys.float_info.epsilon` | the attribute is not forbidden |

- The bundle's own calls at `verify_bundle.py:173` and `mutate_glennie_slot.py:186` also omit the JSON hooks.
- I found no float use in the shipped engines, so the results are unaffected. The gate just doesn't establish what it is meant to.
- **Fix:**
  - forbid the numeric conversion and division dunders, `float_info` and `from_float`
  - allow-list importable members per module
  - reject module re-exports
  - require nonnegative integer exponents
  - require rejecting JSON hooks
  - add one control per row above

**P1-4. Some "regenerated" evidence is hardcoded.** (`README.md:25`)
- The README says the receipt holds "Counts regenerated by the live checks". `verify_bundle.py:201-202` and `211-219` write these as literals: 3654, 27, 14, 8, 144, 920, 5, 6 and 3.
- Both engines also emit `jordan_polarizations: 3654` as a literal (`verify_glennie_slot.py:461`, `independent_oracle.py:490`).
- **The oracle never runs the polarised Jordan check.** Its agreement on that field, and its rejection of the 3653 edit, confirm nothing independently.
- If the primary loop were shortened, every recorded count would stay the same.
- The values themselves are correct, and the oracle does enforce 144 and 920 live (`independent_oracle.py:372-377`).
- **Fix:** count inside the loops, return those counts, and build the receipt from them. Either drop the polarisation field from the oracle or implement the check there.

### P2

1. **`crash_as_kill` can never be reported as nonzero.** (`mutate_glennie_slot.py:202`, `228`)
   - It is computed from results, but `expectation(...)` has already aborted on any non-crash. The same applies to `survivors` and `semantic_kills`.
   - `certificate_rejections` and `guard_rejections` count tasks, not outcomes (lines 226 and 306).
   - A misclassification still fails the suite, so this is a reporting weakness. **Fix:** classify everything first, then assert on the totals.

2. **Certificate-stage crashes cover one class.** (`mutate_glennie_slot.py:215`) Only `OSError` is injected there; the other five classes run in the math stage only. **Fix:** loop over all of `CRASHES` for both stages.

3. **Mathematical failures are labelled as guard failures.** (`verify_bundle.py:163`, `259-261`) An engine's `MATH REJECT` or a timeout reaches the top level as `GUARD REJECT` with exit 4. **Fix:** use separate exception types and exit codes.

4. **The audited directory supplies its own guard.** (`verify_glennie_slot.py:483-489`, `independent_oracle.py:512-518`, `mutate_glennie_slot.py:116-118`) With `--root other`, the program runs `other/verify_bundle.py` before anything is checked. A tampered copy that exits 0 disables every guard. **Fix:** run the guard next to the invoked script and pass the other directory as data.

5. **Mutation coverage has gaps.** (`mutate_glennie_slot.py:23-56`)
   - No mutant directly targets:
     - the polarised Jordan identity
     - alternativity or Moufang checks
     - the adjugate or triple-product formulas
     - the five-term square identity's coefficients
     - the three slice corrections
   - Any `MATH REJECT` counts as a kill, and the failing claim is not recorded. **Fix:** add these mutants and assert the expected claim.

6. **Part of the theorem is proved only in prose.** (`README.md:3`, `README.md:16`) The programs check the polynomial identity and the sample witnesses. Nonnegativity of the summands and completeness of the equality set are argued only at `MANUSCRIPT.md:171` and `189-202`. Both arguments are correct. **Fix:** state this division in the README.

7. **Definitions and notation need tidying.**
   - "Mixing slot" is never defined, though it appears in both titles.
   - The README refers to "the specified unit slice", `Q` and `H` without defining them.
   - `D` means both `A∘B` (`MANUSCRIPT.md:62`) and the cubic deficit (`MANUSCRIPT.md:156`).
   - `u` is both a Jordan variable (line 46) and `4c²d²` (line 142).

## Confirmed strengths

- **Theorem:** the trace identity, the closed form of `G₈`, the sharp constant `4/27` and the full equality set are correct.
- **Octonion conventions:** the seven triples, the doubling formula, the certificate table and the stated Moufang identities agree with each other.
- **Engine independence:** the two engines share no code or imports. One uses sparse matrix products; the other uses cyclic coordinates with adjugate formulas. They share only the problem statement and the external guard script.
- **Exactness in the shipped code:** the engines use only integers, `Fraction` and exact radical coordinates. Both compute the mathematics before opening the certificate.
- **Mutation mode:** all 30 source mutants run with `--pure-math`, which skips the digest and certificate comparisons. A kill therefore has to come from a mathematical check.
- **Certificate tampering:** each of the 12 edits is submitted to both engines separately.
- **Path guards:** every unresolved component is checked with `lstat`, including those before `..`, and bundle files must be regular. All four entrypoints do this.
- **Manifest parsing:** it works on bytes and rejects CRLF, trailing data, missing entries and duplicates.
- **Read-only and optimised runs:** `--check` contains no intended writes to the root apart from the P1-2 probe. No check relies on `assert`, so `-O` should not weaken anything.
- **Prose hygiene:** I found no host paths, tracking jargon, unexplained acronyms or dangling citations. There are no citations at all, which is P1-1.
