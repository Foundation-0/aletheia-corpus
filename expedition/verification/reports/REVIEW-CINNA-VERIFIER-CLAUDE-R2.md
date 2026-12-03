# REVIEW-CINNA-VERIFIER-CLAUDE-R2 — Cross-Family R2 Security & Lean-4 Verifier Delta Review of `1337isnot1337/verifier`

- **Review ID:** `REVIEW-CINNA-VERIFIER-CLAUDE-R2`
- **Timestamp:** `2026-11-25T10:23Z`
- **Reviewer Provenance:** Anthropic **Claude Code** (`claude 2.1.332`, `--strict-mcp-config --add-dir /tmp --tools Read,Grep,Glob,Bash --disallowedTools Edit,Write,NotebookEdit --permission-mode dontAsk --effort high`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`)
- **Repository & Target Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/cinna-verifier-hardening/` — branch `fix/lean-build-isolation-axiom-audit-and-parser-hardening` @ `ed934885bb4b8b0fe2cadc006fa80591ca940da1` vs `origin/main` (`4 files, +742/-74`)
- **Post-Review Repo Hygiene:** `git status --porcelain` verified empty (`HEAD ed934885bb4b8b0fe2cadc006fa80591ca940da1` untouched; `/tmp` probe directories auto-deleted)
- **Verdict:** **`REQUEST_CHANGES`** — **1 real blocking header-parser bypass remains (`B1`):** `import«VerifierChallenge»` / `import«Submission.Hidden»` (no space before `«`) is read as one unknown token by `_next_header_token` (`scripts/verifier.py:299`), causing `parse_imports()` to stop and return `[]` while Lean's tokenizer still lexes `import` + `«VerifierChallenge»`, bypassing `plan_sources()` reserved-module, cycle, and build-chain checks. All other R1 items (`AuditAxioms.lean:13` `(loadExts := false)`, `parse_axiom_audit()`, `_phase_dirs` `exist_ok=False`, dead `return`s in `inside.py`, `96/96 OK ×3`) are **CLOSED**.

---

## Independent Verbatim Reviewer Output

**Verdict: REQUEST_CHANGES.** There is one blocking gap: R1 finding (a), the header import bypass, is only partly closed. Everything else checks out.

### Receipts
- **Tests:** 96 tests pass in all three modes (`-I -B`, `-I -O -B`, `-I -B -W error`). `tests/test_hardening.py` puts `scripts/` on `sys.path` itself, so `-I` works.
- **Clean tree:** `git status --porcelain` is empty. The probe's temporary directories were deleted automatically. Nothing was written to the repo.
- **No Lean run:** Repo `AGENTS.md` forbids running Lean on the office box, so Lean runtime behaviour below was checked from source only.

### Blocking

**B1. `import«X»` with no space skips the header parser** (`scripts/verifier.py:299`, used by the reserved-module check at `:411`)

`_next_header_token` only ends a token at whitespace, `--` or `/-`. So `import«VerifierChallenge»` is read as one unknown token and `parse_imports` stops there. In Lean's tokenizer, `«` cannot continue an identifier, so `import` is still read as the keyword and `«VerifierChallenge»` as the module name. Lake would then really import it.

What the probe returned:
```
import«VerifierChallenge»               -> []
import A\nimport«VerifierChallenge»     -> ['A']
public import«VerifierChallenge»        -> []
prelude\nimport«VerifierChallenge»      -> []
module\nimport«VerifierChallenge»       -> []
plan_sources(glued reserved import)     -> [['Submission']]   (no reserved-module error)
plan_sources(import«Submission.Hidden», where Hidden imports VerifierChallenge)
                                         -> [['Submission']]   (Hidden is never visited)
```
This gets past the reserved-module check and also hides modules from the cycle and build-chain checks. The old regex parser had the same gap, so it isn't new, but the commit says these checks now "cover these header forms", and they don't.

**Fix:** in `_next_header_token`, also end a token at `«`. Then reject any guillemet token in an import target, or any token that is a header keyword followed directly by `«`. Add the five cases above to `test_multiline_and_module_imports_cannot_bypass_plan_sources`.

### R1 findings, re-checked
| R1 | Status | Evidence |
|---|---|---|
| (a) header parser | **Partly closed** | 30 of 35 probes are correct. These all give `['VerifierChallenge']`: `prelude import`, `module import`, `module prelude public import`, `public meta import`, `meta import`, `private import`, `import/-c-/`, BOM, tab, NBSP, EM space, CRLF, doc comment, nested comment, and `-- c\nprelude\nimport`. `import A import B` and `import A public import B` give `['A','B']`. `«…»` with a space, `all`, `all all`, `import public`, `A; import B`, a trailing `import` and an unclosed `/-` all raise `ValueError`. An `import` after a `def` or `theorem` is not scanned (`['A']`). The five no-space `«` forms in B1 are the only misses. |
| (b) AuditAxioms | **Closed (source only)** | `scripts/AuditAxioms.lean:13` passes `(loadExts := false)` explicitly. There is no `#print axioms` or `enableInitializersExecution`, and the script imports only `Lean`. `inside.py:27` puts the toolchain's `lib/lean` first on `LEAN_PATH`, so a submission can't shadow `Lean.*`. Even if an `initialize` hook printed a fake result line, it would show up as a duplicate or extra line and fail the strict parser. |
| (c) audit parser | **Closed** | Both accept forms pass: zero axioms, and `[Classical.choice, Quot.sound, propext]`. These are all rejected: leading or trailing space, whitespace-only lines, `[]`, `[ ]`, `[propext, ]`, `[propext,Quot.sound]`, `[[propext]]`, `sorryAx`, a `\r` or `\u2028` spoof prefix, duplicate lines, and empty output. Blank lines are skipped (`:369`), which is harmless. |
| (c) phase directories | **Closed** | `exist_ok=False` at `:677` and `:681`. Probe order: audit before lean gives `FileNotFoundError`; lean, then lean again gives `FileExistsError`; audit reuse and nanoda reuse each give `FileExistsError`; an unknown phase gives `ValueError`. The preflight scratch directory is named after the phase set (`:704`), so `verify_lean()` (`scratch-preflight-lean-audit`) followed by `verify_nanoda()` (`scratch-preflight-nanoda`) works, while a re-run fails closed. |
| (c) dead returns | **Closed** | An AST check of `inside.py` shows the `os.execve` calls at L30, L40 and L56 are each the last statement in their block. |
| (c) lexer | **Closed but now dead code** | The three `!"{"` forms, `s!"{n} /-"` and the `'"' … sorry … '"'` case all lex without error, and `sorry` and the theorem stay visible. See N1. |

### Non-blocking
- **N1. `strip_comments` (`verifier.py:212`) has no callers left in `scripts/verifier.py`.** It still has two lexer errors:
  - `get!"{"` is treated as an interpolated string, which hides a following `theorem … := sorry` (`sorry_visible=False`). In Lean, only real `s!`/`m!`/`f!` tokens start interpolation.
  - `x.r"\""` is read as a raw string and raises `ValueError`.
  Nothing in `verifier.py` uses it, so neither error can be exploited there. Either delete it (if unused across all scripts), or narrow/document it as not safe for security scanning.
- **N2. Commit message wording.** Emphasize that CI on the pinned toolchains (`v4.33.1` and `v4.34.1`) is required before merge to confirm `loadExts`, `CoreM.toIO`, and `List.mergeSort` exist there and compiling `AuditAxioms.lean` prints nothing to stdout.
- **N3. Unchecked Lake claim.** `inside.py:32` says "`lake env` prepends its toolchain bin to PATH" — mark as observed behaviour.
- **N4. Remaining trust in build output.** The audit loads `.olean` files from `build-lean`, which submission code could write to during the lean phase (existing behavior; strictly better than elaborating `#print axioms`, with the Comparator kernel check remaining the primary defense).

**To get to APPROVE:** fix B1 and add its tests; N1 and N2 should be addressed in the same pass.
