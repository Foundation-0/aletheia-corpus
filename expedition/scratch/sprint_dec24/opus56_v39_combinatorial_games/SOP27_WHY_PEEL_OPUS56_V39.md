# SOP-27 Retrodictive Future-Back Inversion and Recursive "Why?" Peel

Companion to `AUDIT_FLASH_OPUS56_V39_VERDICT.md`. Scope: the combinatorial-games
deliverable under audit (impartial games, nimber field tower, subtraction periods,
Wythoff/Beatty, partizan order, infinitesimals, certificate checker). Every claim
below is anchored to a theorem name that the audit re-verified in the Lean kernel
(`lake build --wfail`, `leanchecker --fresh`, `AxiomAudit.lean`: 422 theorems,
0 forbidden axioms) or to an independent zero-shared-code Python recomputation.

---

## Stage A -> B: bare-operator extraction

Strip every combinatorial-game-theory label (heap, move, player, win) and what
remains is four bare operators on `Nat` / finite trees. This is the A->B
translation: the CGT vocabulary is a *coating*; the operators are the substance.

| CGT coating (Stage A) | Bare operator (Stage B) | Certified anchor |
|---|---|---|
| "Grundy value of a position" | well-founded `mex` recursion on finite option sets: `g(G) = mex { g(G') }` | `sprague_grundy`, `grundy_add`, `pPos_iff_grundy` |
| "Nim-product of heaps" | characteristic-2 carryless ring on `Nat`: add = XOR, multiply = `mex {(a'⊗b) ⊕ (a⊗b') ⊕ (a'⊗b')}` | `nimMul_comm/assoc/xor`, `nimMul_eq_zero_iff` |
| "Fermat blocks are fields" | Artin-Schreier quadratic tower in characteristic 2: each extension solves `x^2 + x + α` (`x⊗x ⊕ x = t` solvable iff `t < F/2`) | `artinSchreier_solvable_iff`, `fermat_nimMul_self`, `isFieldBlock_fermat` |
| "Wythoff cold pairs" | Sturmian complementary spectra: `a_n = floor(nφ)`, `b_n = floor(nφ²)`, forced by `1/φ + 1/φ² = 1`, stated as exact integer inequalities `a² - an - n² ≤ 0 < (a+1)² - (a+1)n - n²` | `beattyPhi_spec`, `beatty_partition`, `wythoffA_eq_beattyPhi` |
| "Numbers and infinitesimals" | Dedekind-cut dyadic completion `k/2^n` inside the game order, plus an Archimedean quotient: all-small games are exactly what dies in the quotient | `dyadic_le_iff`, `dyadic_add`, `allSmall_lt_dyadic` |
| "Certificate checking" | a total decoder `check : Cert → Option Fault` with `check c = none → Claim c` | `check_sound` |

The extraction test is: *does the theorem survive with the words "game",
"player", "heap" deleted?* For every row above, yes — the Lean statements are
already stated in bare form (e.g. `two_pow_block_closed_iff` quantifies over
`Nat` only; `beattyPhi_spec` is pure integer arithmetic).

---

## Future-Back Inversion

Imagine the solved exact-operator world of Stage B as the *present*, and look
backward at the standard CGT/decision-tree toolkit as the *past*. What looks
parochial from here?

1. **"Compute the game tree, then minimax."** Parochial: the tree is exponential
   and the answer is a single `mex` away. `sprague_grundy` collapses every
   finite impartial position to one heap; `winningMove_spec` computes the move
   from the XOR alone. Decision-tree search is the *slow witness* of a fact the
   operator already knows.

2. "Real numbers are needed for the golden ratio." Parochial: `beattyPhi` is
   `(n + isqrt(5n²)) / 2` — integer square root, zero reals. The entire
   Wythoff theory (`wythoff_theorem`, `wythoffReply_spec`) runs on
   `Int` inequalities. Any pipeline that floats `φ` is doing approximate
   work where exact integer work exists.

3. "Field extensions need polynomial rings and quotient constructions."
   Parochial: the nimber tower builds `GF(2^2^k)` by *recursive block packing*
   on bare `Nat` (`BlockData.pack/unpack`, `split_mul`), with the Artin-Schreier
   solvability condition `t < F/2` as the entire induction step. No
   polynomial machinery appears anywhere in the proofs.

4. "Order on games requires comparing option trees recursively forever."
   Parochial for numbers: `dyadic_le_iff` reduces game order to cross-multiplied
   integer inequality `k1·2^n2 ≤ k2·2^n1`. The recursive comparison is only
   needed off the number line — and there the answers are *classification*
   theorems (`switch_fuzzy_iff`, `allSmall_lt_dyadic`), not searches.

5. "Verification means trusting the checker's implementation." Parochial:
   here the checker is a `Bool`/`Option` function *inside* the kernel, its
   soundness is a proved theorem (`check_sound`), and an independent Python
   implementation must agree code-for-code on all 824 parity rows. Two
   independent implementations plus a kernel proof is the inverted trust model:
   not "trust the tool", but "the tool must prove itself and match a stranger".

---

## 5-Layer recursive "Why?" peel

Each layer asks WHY the layer above holds, and stops only at certified
algebraic/logical bedrock. The peel is applied to the four headline phenomena.

### Peel 1 — WHY does the nim-product force the Fermat tower `2^(2^k)`?

- **L1 (phenomenon):** `{0..2^m - 1}` is closed under `⊗` exactly for
  `m = 0` or `m = 2^k` (`two_pow_block_closed_iff`), and is a field exactly
  for `n = 2^(2^k)` (`isFieldBlock_iff`).
- **L2 (mechanism):** closure fails at every non-power-of-two `m` because of an
  explicit escape pair: if `2^k < m < 2^(k+1)` then `2^(m-2^k) ⊗ 2^(2^k) = 2^m`
  (`block_not_closed`; audit independently recomputed `2⊗4=8`, `2⊗16=32`,
  `4⊗16=64`). Closure holds at Fermat exponents because `x < F → x⊗F = x·F`
  (`nimMul_fermat`) and `F⊗F = F ⊕ F/2` (`fermat_nimMul_self`) keep every
  product inside the block.
- **L3 (algebraic cause):** `F⊗F = F ⊕ F/2` says `F` satisfies `x² + x = F/2`
  in characteristic 2 — an Artin-Schreier equation. The block below `F` is
  `GF(2^(2^k))` precisely because the quadratic `x² + x + α` is solvable in the
  block exactly when `α < F/2` (`artinSchreier_solvable_iff`), which is what
  lets `BlockData.succ` lift `GF(2^(2^k))` to `GF(2^(2^(k+1)))`.
- **L4 (structural cause):** in characteristic 2 the Frobenius map `x → x²`
  is a ring homomorphism, so squaring is *linear over the XOR addition*;
  subfields of the nimber field are therefore closed under square roots, and
  the tower of quadratic extensions can only double the exponent each time:
  `2 → 4 → 16 → 256 → ...`, i.e. exponents `2^k`. Any other closure size
  would contradict `block_not_closed`'s explicit escape pair.
- **L5 (bedrock):** well-founded `mex` recursion on `Nat` + characteristic-2
  ring axioms (`nimMul_comm`, `nimMul_assoc`, `nimMul_xor`,
  `nimMul_eq_zero_iff`) + the kernel's induction on `Nat`. Nothing else.
  Audit note: my zero-shared-code recomputation confirmed the full field
  axioms for `GF(2)`, `GF(4)`, `GF(16)` from the raw `mex` rule, and the
  closed-exponent classification `{0,1,2,4}` exhaustively for `m ≤ 6`.

### Peel 2 — WHY does `±x` fail total order while switches stay bounded?

- **L1:** `-x < {x | -x} < x` is **false** — both inequalities fail
  (`switch_not_strictly_between`).
- **L2:** in `{x|-x} - x` the first player wins, so `±x` is fuzzy with `x`;
  by negation also fuzzy with `-x`. The exact confusion interval is *closed*:
  `±x ∥ y ↔ -x ≤ y ≤ x`, endpoints included (`switch_fuzzy_iff`).
- **L3:** but the switch is not wild: `±x ≤ y ↔ x < y` for dyadic `y`
  (`switch_le_dyadic`), and `-y < ±x < y` exactly when `x < y`
  (`switch_bounds_iff`). So every strictly larger number bounds it above and
  every strictly smaller (in absolute value) bounds it below — the order
  information is fully retained, only the *endpoint* comparisons flip from
  `<` to `∥`.
- **L4:** the cause is that `±x + ±x ≈ 0` (`switch_add_self`): a switch is its
  own negative, so it cannot sit strictly between `x` and `-x` — that would
  make `x - (-x) = 2x` compare inconsistently with a self-negative element.
  Fuzzy-at-endpoints is the unique resolution consistent with
  `switch_add_self` and the dyadic order embedding.
- **L5 (bedrock):** the recursive definition of `≤` on finite games
  (`le_iff`, `not_le_of_left/right`) + dyadic integer arithmetic
  (`dyadic_le_iff`). No reals, no choice beyond the three standard axioms.

### Peel 3 — WHY do all-small games sit strictly below every `1/2^n`?

- **L1:** `allSmall_lt_dyadic`: every all-small `G` satisfies `G < dyadic 1 n`
  for **all** `n` — i.e. below every positive dyadic, hence infinitesimal
  relative to the number line.
- **L2:** proof is a double induction: on `n` (strong) and on the all-small
  derivation of `G`. Left's options are answered by the induction hypothesis
  at the same `n`; Right's options of `dyadic 1 n` descend to `m < n`, where
  the outer induction applies.
- **L3:** the algebraic content: all-small means "both players can move or
  neither can, in every position" — so `G` has no *number* option to hide
  behind, and every dyadic `1/2^n` has a Right option `1/2^(n+1)`-style
  descendant that still dominates `G`. The gap never closes because the
  dyadic descent is infinite while the game tree is finite.
- **L4:** this is exactly the Archimedean-quotient statement: mapping every
  game to its "number part" (Dedekind cut over dyadics) kills all all-small
  games; the quotient of the game order by infinitesimals is Archimedean.
  Consequences verified in the deliverable: `up_pos`, `up_lt_dyadic`,
  `nsmul_up_lt_dyadic` (every multiple of *up* still below every `1/2^n`),
  `star_fuzzy_zero`, `star_add_star`.
- **L5 (bedrock):** finite game induction + dyadic order arithmetic. The
  statement needs no non-Archimedean field, no reals, no ultrafilter — the
  "infinitesimal" is a *theorem about finite trees*, not an axiom.

### Peel 4 — WHY is the checker trustworthy?

- **L1:** 824 parity rows, Lean kernel and independent Python agree on every
  verdict code (audit re-verified: 824/824, 0 mismatches, 27 distinct codes
  incl. 0; 26 nonzero fault codes all occur).
- **L2:** `check_sound`: `check c = none → Claim c` — acceptance implies
  truth, proved inside the kernel per certificate kind
  (`runNim_sound` ... `runSwitch_sound`).
- **L3:** refusal is total and typed: 28 tampered + 13 malformed stored
  certificates all refused with specific fault codes; 720 seeded corruptions:
  657 refused, 63 still-true accepted; audit independently re-ran tampered
  certs through the kernel (`#eval`) and got the exact recorded codes
  (10, 81, 80, 3, 1).
- **L4:** the Python verifier shares no code path with Lean where an
  independent method exists (per FINDINGS: powers-of-two product, integer
  `isqrt` for φ, direct period tables, `Fraction` dyadics) — audit confirmed
  stdlib-only imports, zero bare `assert`, zero shadowed loop variables,
  byte-identical output across 3 interpreter modes.
- **L5 (bedrock):** kernel type-checking + `leanchecker --fresh` replay +
  two-implementation agreement. Trust = proof + replay + parity, not authority.

---

## T1–T4 false-bedrock sieve

A recursive "why" peel can stop too early at a *false bedrock* — a statement
that looks fundamental but is actually parochial or wrong. The audit sieves
four candidates explicitly:

| ID | False-bedrock candidate | Sieve result | Certified refutation |
|---|---|---|---|
| T1 | "`mex` recursion needs an external well-ordering oracle beyond `Nat`" | **REJECTED** | All recursion is structural/well-founded on `Nat` and finite lists; `AxiomAudit` shows only `propext`, `Classical.choice`, `Quot.sound` |
| T2 | "Field closure at `2^m` is empirical / requires `m` prime" | **REJECTED** | Exact iff classification proved for all `m`, `n`: `two_pow_block_closed_iff` (`m = 0 ∨ ∃k, m = 2^k`), `isFieldBlock_iff` (`n = 2^(2^k)`); independently recomputed exhaustively for `m ≤ 6` |
| T3 | "`±x` order failure means switches are incomparable with everything" | **REJECTED** | `switch_le_dyadic`, `switch_bounds_iff`: bounded by every strictly larger number; confusion interval is exactly the closed interval `[-x, x]` (`switch_fuzzy_iff`) |
| T4 | "All-small `< 1/2^n` requires non-Archimedean reals / infinitesimal axioms" | **REJECTED** | `allSmall_lt_dyadic` proved by finite induction for all `n`; no reals anywhere in the development |

Sieve verdict: 0 of 4 candidates survive. The true bedrock in every peel is
(bare `Nat` recursion) + (characteristic-2 ring laws) + (integer arithmetic) +
(kernel induction), all inside the three standard Lean axioms.

---

## Cross-pillar operator transfers: bare-form transfer test

The test: take an operator from one pillar, strip its home vocabulary, and ask
whether it *transports* to another pillar unchanged. Pass = the bare operator
means the same thing in the target pillar and the target's theorems re-derive
it; fail = the transport is vocabulary-dependent or approximate.

| Transfer | Bare form | Verdict | Evidence |
|---|---|---|---|
| Characteristic-2 carryless tower → finite-field library | `x² + x + α` Artin-Schreier lift, `F⊗F = F ⊕ F/2` | **PASS** | `BlockData.succ`, `artinSchreier_solvable_iff`, `isFieldBlock_fermat` for all `k`; audit recomputed `GF(2)/GF(4)/GF(16)` axioms from raw `mex` |
| Carryless tower → error-correcting codes (BCH/Reed-Solomon over `GF(2^m)`) | same tower, `m = 2^k` only | **PASS (conditional)** | Closure classification says the nimber tower supplies exactly `GF(2^(2^k))`; non-Fermat `m` needs a different construction — the transfer itself flags where it stops |
| Archimedean infinitesimal tie-breakers → lexicographic order theory | all-small = kernel of the number-part quotient | **PASS** | `allSmall_lt_dyadic` + `dyadic_le_iff`: quotient is exactly the dyadic order, Archimedean by construction |
| Infinitesimal tie-breakers → real-number nonstandard analysis | "infinitesimal" as a real-field object | **FAIL** | No reals exist in the development; the infinitesimal relation is proved, not axiomatized (T4). Transporting to NSA would add machinery the bare form does not need |
| Exact integer Sturmian Beatty schedules → discrepancy/sequence scheduling | `a_n = (n + isqrt(5n²))/2`, step ∈ {1,2}, complementary spectra | **PASS** | `beattyPhi_spec`, `beattyPhi_hit_of_jump/single`, `beatty_partition`; audit recomputed `n = 0..40` inequalities and partition from first principles |
| Beatty schedules → floating-point `φ` pipelines | `floor(nφ)` via doubles | **FAIL** | The bare operator is integer `isqrt`; any float transport is approximate where the source is exact (Future-Back Inversion item 2) |
| `mex` recursion → general impartial-game solvers | `g = mex(options)` | **PASS** | `sprague_grundy`, `grundy_add`, `winningMove_spec` — the bare operator *is* the solver |
| `mex` recursion → cyclic/ loopy games | `mex` on infinite option sets | **FAIL** | Declared limit: all games finite; transfinite nimbers out of scope (FINDINGS "Limits") |
| Certificate decoder → other proof artifacts | `check : Cert → Option Fault` + `check_sound` | **PASS (pattern)** | The pattern (total decoder + soundness theorem + independent reimplementation parity) transports; the specific 8 certificate kinds do not |

Summary: 6 pass, 3 fail, 1 conditional. The failures are informative, not
damning: each fail marks exactly where the bare operator's home vocabulary
(finite trees, integer exactness) is load-bearing.

---

## Audit anchoring

- Kernel: `lake build --wfail` exit 0; `leanchecker --fresh -v CombinatorialGames`
  exit 0; `AxiomAudit.lean` 422 theorems, 30 axiom-free, 392 on
  `{propext, Classical.choice, Quot.sound}` only, 0 forbidden.
- Parity: 824/824 rows identical (audit-parsed `ParityData.lean` vs
  `lean_verdicts.txt` vs `certificates.json` + `mutation_parity.json`:
  0 missing, 0 code mismatches); Python 3-mode stdout byte-identical
  (SHA-256 `982b883e…`, matching the shipped `verifier_receipt.txt`).
- Zero-shared-code recomputation (audit script, since deleted): nim-product
  values and field axioms `GF(2)/GF(4)/GF(16)`, closed exponents `{0,1,2,4}`
  for `m ≤ 6` with escape pairs `2⊗4=8`, `2⊗16=32`, `4⊗16=64`; Wythoff
  `n = 0..40` with exact Beatty inequalities (strict for `n > 0`, `≤` at
  `n = 0` — confirming the delivered correction) and disjoint partition;
  subtraction periods `{1..k} → k+1`, `{1,3,4} → 7`, `{2,5} → 7`,
  `{1,3,6} → 9` (preperiod 0), `{2,4,7} →` preperiod 8 + period 3, all
  minimal — matching the deliverable's receipts exactly.
- Negative controls: tampered/malformed certificates refused in-kernel with
  exact recorded fault codes (10, 81, 80, 3, 1); false claims
  (`4⊗4 = 7`, block-8 closure) refuted by kernel computation.
