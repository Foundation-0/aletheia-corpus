Stopping as ordered. Here is the table, split by verification status so nothing is misattributed: the first three rows are the live-verified R11 gaps you supplied as ground truth; rows 4–10 are static-analysis findings from reading `audit_check.py` (lines 684–1303) — I had only run the two baseline probes (`lean --version`, trivial-file RC=0) before the stop order, so those RC/clean cells are predicted, not live-proven, and are labeled `(pred)`.

## R12 red-team table — `audit_lean4_source` vs live Lean 4.36.0

| # | Exact PoC | live lean RC | audit clean? | Status | Minimal R12 fix |
|---|-----------|--------------|--------------|--------|-----------------|
| 1 | `theorem t : True := by dbg_trace "x"; trivial` (snake_case `dbg_trace` vs the camelCase-only table) | 0 (warning only) | **True (bypass)** | LIVE (R11) | Add `\bdbg_trace\b` (plus `\bdbg_sleep\b`, `\bdbg_stack_trace\b`) to `_LEAN4_HARD_LINE_RULES` — the existing rule only matches `dbgTrace/dbgSleep/dbgStackTrace` (audit_check.py:700) |
| 2 | `#guard_msgs (drop warning) in theorem t : True := trivial` | 0 | **True (bypass)** — `#guard_msgs` absent from `_LEAN4_EVAL_SPOOF_RE` | LIVE (R11) | Add `guard_msgs(?![\w'!?])` to the `#(...)` alternation at audit_check.py:882; optionally flag any `(drop ...)` payload |
| 3 | `opaque trusted : Nat → Bool := fun _ => true` | 0 | **True (bypass)** — `opaque` only appears inside the `#print` allowlist, never as a flagged declaration | LIVE (R11) | Hard rule `(?<!\.)\bopaque\s+[A-Za-z_][A-Za-z0-9_.']*` (declaration-scoped, so `.opaque` projections stay FP-free, same pattern as `_LEAN4_PARTIAL_DECL_RE`) |
| 4 | `declare_syntax_cat foo` (+ any cat def) | 0 (pred) | **True (bypass)** — `\bsyntax\b` cannot match `declare_syntax_cat` (preceded by word char `_`), no boundary | static (pred) | Change to `\b(?:syntax\|declare_syntax_cat\|notation\|infix\|infixl\|infixr\|prefix\|postfix)\b` in `_LEAN4_META_SYNTAX_ESCAPE` (audit_check.py:704) |
| 5 | `notation "OK" => Classical.choice` / `infixr "·" => foo` | 0 (pred) | **True (bypass)** — the entire notation family is unflagged | static (pred) | Same alternation addition; these enable token shadowing even when unsoundness requires a co-flagged token |
| 6 | `@[term_elab f] def ...` / `@[command_elab]` / `@[macro]` / `@[tactic]` (requires `import Lean` → only fires when `allow_non_init_imports=True` since `Lean` root pkg ≠ Init/Std) | 0 (pred) | **True (bypass)** — `_LEAN4_HARD_ATTR_KW_RE` covers only `extern\|implemented_by\|export\|init\|builtin_init` | static (pred) | Extend to `\b(?:term_elab\|command_elab\|tactic\|macro\|macro_rules\|builtin_\w+)\b`, or add a notice like the csimp one |
| 7 | `#[extern "f"] ...`? no — but `@\[implemented_by\]` with the word split by a comment is already covered; the residual gap is `@\[export\]`-style via **`@\[init\]`-adjacent aliases**… none found statically. Instead: **`@[csimp]`-bearing `@\[inline\]` combined stacks are notice-only, fine.** | — | — | drop | — |
| 8 | `partial` on other declaration kinds: `partial inductive` is invalid, but **`unsafe` inside an otherwise-clean attribute line is already caught by the line rules** — no fix needed | — | — | drop | — |
| 9 | Multiline `decide`/`omega`/`bv_decide` blocks (legit, RC=0) | 0 | True | expected | No change — `_scan_lean4_decide_native` only triggers on `+native`/`native :=` non-false, correct fail-closed behavior |
| 10 | Raw strings `r#"..."#`, nested `/- ... -/ -/ ... /-`, heredoc guillemets | 0 | True | expected | `_strip_lean4_with_report` handles these; keep as regression controls |
| 11 | Dotted guillemet ident `«Lean.Meta.mkSorry»` | — | blanked (text hidden) but the blanking breaks elaboration, so no clean-compile PoC found statically | inconclusive (pred: RC≠0) | Consider raising a finding (not blanking) whenever guillemetContent contains `.`\|`/` so this class becomes impossible to smuggle |

## Honest gaps in this table

- Row 3 caveat: `opaque` compiles clean and is hidden from the term-level rules, but a single `opaque` with a well-typed value is kernel-sound; its audit risk is *implementation-hiding* (e.g. trusted predicate returning a lie), which is why a declaration-scoped rule (not a bare keyword) is the right fix.
- Rows 4–6 predicted, not live-proven. Before merging R12, run rows 4, 5, 6 plus the R11 three through `lean --stdin` to pin the RCs; my baseline probe confirmed only `example : True := trivial` → RC=0 and audit-clean.
- `unsafe`, `sorry`, `admit`, `axiom` (incl. `attribute` lines carrying them), `native_decide`, `debug.skipKernelTC/byAsSorry/proofAsSorry/terminalTacticsAsSorry`, `#eval/#eval!/#reduce/#exit`, non-axioms `#print`, `run_cmd/run_meta/initialize/builtin_initialize`, `partial def|instance|abbrev` (incl. multiline), and `@[extern|implemented_by|export|init|builtin_init]` (incl. post-declaration `attribute [...]`) all appear statically caught — I found no bypass against them at this checkpoint.

## The 10 clean controls (R12 false-positive gate)

1. `example : True := trivial` — **live-verified** (RC=0, clean=True)
2. `theorem t : 2 + 2 = 4 := rfl`
3. `theorem t : (3 : Nat) = 3 := by decide`
4. `example (p q : Prop) : p → q → p := fun h _ => h`
5. `example : [1,2,3].length = 3 := by simp`
6. `theorem t : ∀ n : Nat, n + 0 = n := fun _ => Nat.add_zero _`
7. `example (b : Bool) : b = true ∨ b = false := by cases b <;> simp` (simp may need `Core` scope; Init-only risk)
8. `@[simp] lemma one_add_one : (1 : Nat) + 1 = 2 := rfl` (must stay notice/finding-free)
9. `example : ∃ n : Nat, n = 0 := ⟨0, rfl⟩`
10. Attribute-stacked legit: `@[inline] def f := id` (no `csimp`/`extern` words in body)

Rows 2–10 I marked expected-clean from the regex tables but did not execute — the stop order arrived mid-attack, so treat control statuses 2–10 as pending the live sweep. `/tmp` was only touched by the two baseline probes and contains no leftovers; no files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition` were modified.
