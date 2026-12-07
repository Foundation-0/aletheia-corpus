# REVIEW-CINNA-VERIFIER-CLAUDE-R3 — Cross-Family R3 Final Security Sign-Off of `1337isnot1337/verifier`

- **Review ID:** `REVIEW-CINNA-VERIFIER-CLAUDE-R3`
- **Timestamp:** `2026-11-25T10:33Z`
- **Reviewer Provenance:** Anthropic **Claude Code** (`claude 2.1.332`, `--strict-mcp-config --add-dir /tmp --tools Read,Grep,Glob,Bash --disallowedTools Edit,Write,NotebookEdit --permission-mode dontAsk --effort high`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`)
- **Repository & Target Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/cinna-verifier-hardening/` — branch `fix/lean-build-isolation-axiom-audit-and-parser-hardening` @ `c757aef874397161ce12e4a78e98b63ee9265f5c` vs `origin/main` (`1e009d7a`, `4 files, +620/-76`)
- **Post-Review Repo Hygiene:** `git status --porcelain` verified empty (`HEAD c757aef874397161ce12e4a78e98b63ee9265f5c` untouched; `/tmp` scratch removed cleanly)
- **Verdict:** **`APPROVE`** (conditioned on standard pre-merge CI validation on pinned `v4.33.1` and `v4.34.1` toolchains, already written into the commit message; ready for collegial Ready PR push!)

---

## Independent Verbatim Reviewer Output

**Verdict: APPROVE**, with one condition already written into the commit message: CI must pass on the pinned v4.33.1 and v4.34.1 toolchains before merge. Lean was not run here (repo `AGENTS.md` forbids it on the office box), so `AuditAxioms.lean` hasn't been run on those versions. The repo is unchanged (`git status --porcelain` printed nothing), and the scratch directories were removed.

### Live receipts (HEAD `c757aef8`, base `1e009d7a`)

| Check | Result |
|---|---|
| `python3 -I -B -m unittest discover -s tests` | 96 tests, OK |
| `python3 -I -O -B …` | 96 tests, OK |
| `python3 -I -B -W error …` | 96 tests, OK |
| `git grep strip_comments` | 0 matches |
| `git status --porcelain` | empty (0 lines) |

### R2 closures

**B1, guillemet handling: closed.** All 12 required forms raise `unsupported import header`. These also raise:
- unclosed `«` (with or without a space): `unclosed guillemet identifier`
- `import/-c-/«X»` and `import«X»/-c-/`
- `import\tVC`, `import\u00a0VC`, CRLF, `/--/`, nested `/-/-/ -/ -/`, `--` comments inside the header
- `meta import`, `public meta import all`, `import VerifierAudit`, `VerifierChallenge.Foo`

The relevant code:
- `scripts/verifier.py:149-155`: a `«` token is read through `»`, or it raises.
- `scripts/verifier.py:159`: plain tokens stop at `«` and `»`.
- `scripts/verifier.py:190`: the import target must match the ASCII `NAME` pattern, so any guillemet name is rejected.
- `scripts/verifier.py:288-290`: reserved-module check.

**N1, `strip_comments` removal: closed.** There are no references left. The body literals tested (`get!"{"`, `x.r"\""`, `!"{" == "x"`, `'"'`, `r#"/-"#`, `«/-»`, `"/-"`) give `plan_sources → [['Submission']]`. Only the header is scanned (`scripts/verifier.py:169`, parser stops at line 220).

**N2: closed.** The commit body says: *"CI on the pinned v4.33.1 and v4.34.1 toolchains is required before merge to confirm loadExts, CoreM.toIO, List.mergeSort, and clean stdout…"*

**N3: closed.** `scripts/inside.py:32` reads: `` # `lake env` has been observed to prepend its toolchain bin to PATH. ``

### Probe expectation clarifications (no bypasses)

- **11 glued-punctuation forms** (`import;`, `import(`, `import"`, `import'`, `import#`, `` import` ``, with or without `VC`): the parser treats each one as a single non-header token and stops, returning `[]`. Lean doesn't import anything from these either:
  - `'` is an identifier character in Lean, so `import'VC` is one identifier, the same as `importVC`.
  - `;`, `(`, `"`, `#` and `` ` `` can't be an import target, so Lean fails to parse the header and the build fails. That makes it a proof failure, not a reserved import that slipped through.
  - The only character that can sit directly after `import` and still start a valid target is `«`, plus comments and whitespace. All of those are handled.
- **The CRLF axiom line** is accepted because `splitlines()` strips `\r\n`. That's harmless: the content is identical, and Lean on Linux prints `\n`.

The "not an import in Lean" forms (`prelude«VC»`, `module«VC»`, `public«VC»`, a whole import inside a nested comment, `importVC`, `import A\n  VC`, `import A\nprelude\nimport VC`, `import A\npublic prelude import VC`) never return a reserved module.

### Other delta checks (all fine)

- **Axiom audit parser** (`scripts/verifier.py:226`, `:245`, `:256`, used at `:627-630`): rejects `«sorryAx, propext»`, duplicate or conflicting lines, and trailing junk; accepts 0-axiom output. Any `Name` that needs escaping prints with `«…»`, fails `NAME`, and is rejected.
- **`scripts/AuditAxioms.lean:13`**: `importModules … (loadExts := false)` checks compiled constants only, with no submission elaborators. Unknown declarations throw (`:16-17`).
- **Isolation** (`scripts/verifier.py:494-507`, `:534-546`): each phase gets its own build and scratch directories, created with `exist_ok=False`, and the audit phase mounts `build-lean` read-only. `verify(['lean','audit'])` (`:644`) runs before the audit needs `build-lean`.
- **`scripts/inside.py:9-14`, `:27`, `:37`**: the toolchain `lib/lean` goes first in `LEAN_PATH`, so stage builds can't shadow `Lean`.

### Non-blocking notes

1. **Optional uniformity hardening:** raise an error when a token starts with `import`/`public`/`meta` followed by ASCII punctuation, so `import;X` fails in `prepare()` instead of in Lean. This isn't a safety gap.
2. **Audit trust:** the audit reads oleans that were written while submission code ran in the lean phase. Comparator and the audit see the same files, which are frozen read-only afterward, so they stay consistent. This risk already existed, and this change shrinks it.
3. **Nanoda cost:** nanoda now rebuilds into a fresh `build-nanoda`. That's correct isolation, but it adds compute.
