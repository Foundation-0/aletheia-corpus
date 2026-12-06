# Peer Engineering Task: Lean 4.36.0 Alpha-Equivalence Canonicalizer & Anti-RCE Static Verifier (`EXP-SGQ4-V1`)

You are collaborating as a peer engineer on `studies/siligoedel-qwen4/` (`$0` live spend, CPU-only, DO NOT invoke `lean` or `leanchecker`, DO NOT modify any files under `studies/siligoedel-qwen4/`).

Write a single self-contained, zero-bare-assert, LF-only Python module at:
`scratch/peer_qwen4_sgq4_hardening.py`

You may import from `studies/siligoedel-qwen4/sgq4_common.py` (`SGQ4Error`, `require_ok`, `find_hidden_unicode`, `lex_lean_strip_comments_and_strings`, `sha256_text`). Read only bounded slices of `studies/siligoedel-qwen4/{sgq4_common.py,sgq4_dataset.py,sgq4_lean_verifier.py}` as needed.

## Deliverable 1 (`P0-4` + `P2-2`): Alpha-Equivalence Signature Canonicalizer & Proof Split Fix

1. `canonicalize_lean_signature_alpha(stmt_sig: str) -> str`:
   - Uses `lex_lean_strip_comments_and_strings(stmt_sig, strict_unclosed=True)` to strip comments/strings.
   - Strips leading `@[...]`, visibility/modifier prefixes (`private`, `protected`, `noncomputable`), `theorem`/`lemma` `<name>`, and normalizes universe params `.{u, v}` -> `.{_u0,_u1}` (alpha-renaming universe variables inside the signature too).
   - Tokenizes Lean 4 expressions cleanly: identifiers (including Unicode Greek/subscripts and guillemets `«...»`), dotted access chains (`a.NonNeg`, `Int.ofNat`), numerals, multi-char operators (`:=`, `::`, `->`, `=>`, `≤`, `≥`, `≠`, `↔`, `→`, `∧`, `∨`, `¬`, `∀`, `∃`, `λ`, `Π`, `⦃`, `⦄`, `⟨`, `⟩`), punctuation/delimiters.
   - Unifies theorem-header binders AND leading `∀` / `forall` / `Π` quantifiers into a single canonical binder stream:
     - Handles explicit `(x y : T)`, implicit `{x y : T}`, strict-implicit `⦃x y : T⦄`, instance `[inst : C x]` and anonymous `[C x]`, and default-value `(x : T := v)`.
     - Splits multi-variable binders `(x y : Nat)` into per-variable canonical binders so `(x y : Nat)` == `(a : Nat) (b : Nat)` == `∀ a b : Nat,` == `∀ (a : Nat) (b : Nat),`!
     - Canonicalizes binder kind uniformly for mathematical equivalence (e.g., `(x : T)` vs `{x : T}` vs `∀ x : T,`: keep type signature and de Bruijn index `_v0`, `_v1`, ...; note `{a b : Int} (ha : a.NonNeg) : ...` and `(x y : Int) (hx : x.NonNeg) : ...` are mathematically identical!).
     - Properly handles lexical scoping & shadowing for nested `∀`, `forall`, `Π`, `∃`, `exists`, `fun`, `λ`, `let` binders inside the statement body (e.g. `(∃ k : Nat, ...) ∨ (∃ k : Nat, ...)` must unwind `k` at closing `)` and re-bind cleanly!).
     - Dotted bound-variable projections: if `a` is bound to `_v0`, then `a.NonNeg` or `a.num.natAbs` becomes `_v0.NonNeg` / `_v0.num.natAbs`, while free qualified names like `Int.ofNat` or `Nat.add` remain untouched!
     - Canonical spacing around all tokens so `-(-x)=x` == `-(-a) = a` and `x*Int.ofNat 1=x` == `z * Int.ofNat 1 = z`.
   - Must NEVER collapse genuinely distinct mathematical theorems (e.g., `a + b = b + a` vs `a * b = b * a`, or `∀ x y : Nat, x = y` vs `∀ x y : Nat, x = x`, or different types `Nat` vs `Int`).

2. `find_proof_split_offset_v2(cleaned_block: str) -> int | None`:
   - Fixes `P2-2`: handles top-level `let ... := ...` inside statement types such as `theorem foo : let x := 1; x = 1 := rfl` (does NOT split at `let`'s `:=`), while preserving all existing cases (`(h : P := by decide)`, equation-compiler `|`, multiline statements).

## Deliverable 2 (`P0-2`): Hardened Anti-RCE & Anti-Reward-Hack Static Audit

Implement BOTH:
- `static_audit_context_prefix_v2(context_prefix: str, *, axiom_mode: str = "pure_init") -> dict[str, Any]`
- `static_audit_proof_body_v2(proof_body: str, *, axiom_mode: str = "pure_init") -> dict[str, Any]`

Requirements:
- Check LF-only, hidden Unicode (including `Cf`, `Cc` except `\n`/`\t`, `Zl`, `Zp`, combining marks `Mn`/`Mc`/`Me` on identifiers if suspicious — wait: preserve legitimate Lean math subscripts/superscripts like `₀-₉` which are `No`, NOT `Mn`!), and strict Lean lexing (`lex_lean_strip_comments_and_strings(..., strict_unclosed=True)`).
- Inspect `cleaned`, guillemet-unwrapped (`«`/`»` replaced with spaces), AND NFKC-normalized copies so `«sorry»`, `«#eval»`, homoglyph/NFKC tricks cannot evade.
- **ZERO line-start/semicolon anchor loopholes!** Reject ANYWHERE in `cleaned`/`unwrapped`/`nfkc` for BOTH `proof_body` AND `context_prefix`:
  - `#eval`, `#reduce`, `#check`, `#print`, `#exit`, `#guard`, `#guard_msgs`, `#synth`, `#align`, `#where` (note `#` commands anywhere, including after `open System in #eval`!)
  - `open System` (regex `\bopen\s+(?:scoped\s+)?System\b` plus standalone `\bSystem\b` and `\bIO\b`)
  - `set_option`, `macro`, `macro_rules`, `elab`, `elab_rules`, `run_cmd`, `run_elab`, `syntax`, `syntax_rules`, `declare_syntax_cat`, `notation`, `infix`, `infixl`, `infixr`, `prefix`, `postfix`
  - `unsafe`, `extern`, `implemented_by`, `meta`, `partial`, `axiom`, `opaque`, `sorry`, `admit`, `sorryAx`
  - `native_decide`, `bv_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `ofReduceBool`, `trustCompiler`, `Grind.BVDecide`, `decide (config := ...)`
  - `local instance`, `scoped instance`, `attribute`, `addDecl`, `Lean.Elab`, `Lean.Meta`, `Lean.Environment`, `Lean.addDecl`
  - `Classical` whenever `axiom_mode in ("pure_init", "pure_init_strict")` (allowed in `"mathlib"`).
- Additionally in `proof_body` ONLY (unanchored — anywhere in proof body!):
  - `@[` attribute syntax
  - Secondary declarations & commands: `theorem`, `lemma`, `def`, `abbrev`, `inductive`, `structure`, `class`, `instance`, `example`, `namespace`, `section`, `end`, `open`, `import`, `export`, `open_locale`, `variable`, `universe`, `deriving` (so `open Init in theorem t2 : True := trivial` and `open System in #eval ...` are ALWAYS rejected!).

## Self-Test Requirement
Include `if __name__ == "__main__":` self-test (ZERO bare `assert`s — use `require_ok`!) that you execute via:
`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B scratch/peer_qwen4_sgq4_hardening.py`

The self-test MUST verify:
1. Alpha-canonicalization equivalence & non-collision tests (including all edge cases: `(x : Int) : -(-x)=x` == `∀ a : Int, -(-a) = a`, multi-var `(x y : Nat)` == `(a : Nat) (b : Nat)`, nested `∃` shadowing, `a.NonNeg` vs `b.NonNeg`, `Int.ofNat` preserved, distinct theorems NOT colliding).
2. Read-only scan over `studies/siligoedel-qwen4/data/{train,val,test_pure_init}.jsonl`: report exact count of cross-split alpha duplicates caught (`>= 51` train/test, `>= 42` train/val, `>= 25` val/test!) AND confirm `0` false positives on valid clean `proof_body`s in `data/`.
3. `find_proof_split_offset_v2` on `theorem foo : let x := 1; x = 1 := rfl` and real corpus samples.
4. Anti-RCE tests: `':= trivial\nopen System in #eval IO.FS.writeFile ⟨"/tmp/pwn"⟩ "x"'`, `'open Init in theorem t2 : True := trivial'`, `'open Init in #exit'`, `context_prefix='#eval IO.FS.writeFile ...'`, `context_prefix='open System in #reduce 1'`, `context_prefix='local instance ...'`, `proof_body=':= Classical.em p'` (pure_init rejected, mathlib allowed), and comment/string-wrapped `sorry` still accepted.

Finish with a concise summary (<= 20 lines) of exact test results and file SHA-256.
