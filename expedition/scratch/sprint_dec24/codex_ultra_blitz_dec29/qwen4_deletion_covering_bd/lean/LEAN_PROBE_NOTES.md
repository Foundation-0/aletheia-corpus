# Pure-Init Lean 4.37.1 probe findings (empirically tested on v4.37.1)

Toolchain binary: `~/.elan/toolchains/leanprover--lean4---v4.37.1/bin/lean`
Compile a single file: `timeout 200 <that>/lean File.lean`

## What WORKS in pure `import Init` (no Mathlib)
- `decide (∀ i : Fin n, p i)` — forall over `Fin n` IS decidable (core instance), when written INLINE.
- `decide (∃ a : Fin n, p a)` — exists over `Fin n` IS decidable INLINE (core instance).
- `funext` is available.
- Nat bitwise: `&&&` (land), `|||` (lor), `^^^` (xor), `<<<` (shiftLeft), `>>>` (shiftRight) all work.
- Custom instance `DecidableEq (Fin k → Bool)` via `if h : ∀ i, f i = g i then isTrue (funext h) else isFalse [...]` — COMPILED and evaluated correctly.
- `decide (boolExpr = true)` where boolExpr : Bool — works.
- `List.finRange n` exists and evaluates.

## What does NOT work in pure Init
- `omega` tactic — NOT available (it is Mathlib). Use explicit `Nat` lemmas / `by decide` for arithmetic side conditions.
- `∀ y : Fin k → Bool, ...` (quantification over a FUNCTION type) — NOT decidable. Core has no Fintype/Decidable-forall for function types. This is the central obstacle for the spec `CoversByDeletion`.
- Hiding a proposition behind a `def ... : Prop := ...` then `decide thatDef` — FAILS (typeclass search does not unfold the def). Write the proposition INLINE in the `theorem` goal, or provide a custom `Decidable` instance.
- `∀ x ∈ [list], ...` / `∃ x ∈ [list], ...` (List membership quantification) behind a def — not decidable.
- `native_decide`, `sorry`, `axiom`, `unsafe`, `partial` — FORBIDDEN by the task.

## Consequence / recommended architecture
The spec `CoversByDeletion k w := ∀ y : Fin k → Bool, ∃ a d, delAt (window w a k) d = y`
is NOT directly `by decide`-able because of the outer `∀ y : Fin k → Bool`.
Two viable routes:
  (A) Provide a custom `Decidable (CoversByDeletion k w)` instance that enumerates all
      `Fin k → Bool` via a bijection `Fin (2^k) → (Fin k → Bool)` (decode), reducing to
      `∀ y' : Fin (2^k), ...` which IS decidable. Needs a surjectivity/reflection lemma.
  (B) Do the kernel computation entirely on `Nat` bitmasks (fast in kernel), state
      witnesses as Nat equalities proved by `decide`, and prove a reflection theorem
      connecting the Nat computation to the spec `CoversByDeletion` Prop.
Route (B) is likely fastest at kernel-eval time; route (A) keeps the spec signature
directly decidable. Either is acceptable if documented. Whichever route, the final
witness theorems must be `CoversByDeletion` proofs (or proven equivalent to it).

## Kernel-eval performance warning
`by decide` uses KERNEL reduction. Comparing `Fin k → Bool` functions via
`∀ i, f i = g i` is SLOW for large enumerations. Prefer comparing via `Nat` bitmask
encode (encode both sides to Nat, compare Nats) inside the decidable computation.
For n=8 (k=7, p=44): 128 targets x 44 windows x 8 deletions — keep each comparison O(1)
Nat ops, not O(k) function-forall.
