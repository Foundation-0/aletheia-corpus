# External Adversarial Audit Report: `AUDIT-198` on Frozen `Track S98` (`track-s98-5org-trust-boundary-unification/`)

- **Report ID:** `AUDIT-198-CLAUDE`
- **Date (UTC):** `2026-11-25T09:27Z`
- **Auditor Provenance:** Anthropic **Claude Code** (`claude 2.1.332`, `--tools "Read,Grep,Glob,Bash" --disallowedTools "Edit,Write,NotebookEdit"`, strictly read-only, zero model/harness identity in prompt)
- **Target Directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s98-5org-trust-boundary-unification/` (`9` frozen files)
- **Verdict:** **`PARTIAL` (`scan_lean4_r10_plus` standalone "0 bypass" claim `FALSIFIED` via live `Char` literal `'"'` bypass hiding `sorry` with `[sorryAx]`!)**
- **Directory Hygiene Post-Run:** Exact `9` files unchanged (same SHA-256, mode, mtime), `0` `__pycache__`, `0` `/tmp` scratch

---

# AUDIT-198: Track S98 (5-Org Trust Boundary Unification), Read-Only Adversarial Audit

**Overall verdict: PARTIAL.** The frozen manifest, the certificate integrity, the Lean companion and the Python test suite all hold up under live replay. One headline security claim is **falsified**: the R10+/R11/R12 static Lean scanner can be bypassed by a Char literal holding a double quote, and Lean accepts the resulting file with `sorryAx`. The environment scrub is **fragile**, because the caller's `PATH`, `HOME` and `TMPDIR` pass through to the tools unchanged. Rust/Python parity and the certificate-file CLI path were **not independently replayed**.

The audit was read-only and used 3 tool calls. All 9 repo files had the same SHA-256, mode and mtime after the audit as before, and no `__pycache__`, `.pyc`, `.lake` or `.olean` files were created.

---

## 1. Manifest and digest integrity: VERIFIED

I checked line count, byte size, mode and SHA-256 for each file against the manifest table in `REPORT.md:155–162`.

| File | Result |
|---|---|
| `TrustBoundaryUnification.lean` | OK (`d6c4d61a…4969`) |
| `lakefile.toml` | OK |
| `lean-toolchain` | OK |
| `zone_canon_v1_ref.rs` | OK (`1bbf2fac…8442`) |
| `s98_trust_boundary_oracle.py` | OK (`366258f8…c011`) |
| `verify_s98_trust_boundary.py` | OK (`ff644077…7a44`) |
| `test_s98_r5.py` | OK |
| `s98_trust_boundary_certificate.json` | OK (`e7538594…8a46`, mode `0o600`) |
| `REPORT.md` | Not checkable; it lists itself as "(self)" |

- **Digests:** `payload_sha256 = 0657cc6b…2b84` and `certificate_sha256 = b8ccc312…7881` match `REPORT.md:8–9` exactly.
- **Signing scheme, recovered by brute-force matching:**
  - `payload_sha256` is SHA-256 of `json.dumps(cert["payload"], sort_keys=True, separators=(",",":"), ensure_ascii=False)`, with no domain prefix.
  - `certificate_sha256` is the same encoding applied to the certificate minus `certificate_sha256`.
  - This is consistent with `verify_s98_trust_boundary.py:620–637`.
  - Note: the certificate is **not** domain-prefixed, even though it advocates `zone-canon-v1` domain separation for other artifacts.

## 2. Lean 4.36.0 companion: VERIFIED

I compiled with Lean 4.36.0 (commit `611c117b`) under `env -i PATH HOME lean --stdin`, appending `#print axioms` for all 19 public `theorem` declarations.

- **Compile:** `lean rc=0`, 0 errors, 0 warnings, `sorryAx=0`, `Classical.choice=0`, `Quot.sound=0`.
- **Axiom profile:**
  - Raw output was 22 × "depends on axioms: [propext]" and 16 × "does not depend on any axioms".
  - That is exactly 2× the claimed 11 `[propext]` + 8 `[]` split (`REPORT.md:112`).
  - The duplication of each message is unexplained but the ratio is exact; treat it as an output artifact, not a defect.
- **Private helpers:** `list_append_ne_of_head_ne` (`:72`) and `list_cons_append_ne` (`:77`) were not printed separately, but they are covered transitively through Theorem 1 (`:85–99`).
- **Scope honesty:**
  - Theorems 6–8 (`:174–193`) are trivial Nat/Bool algebra; they do not formalize the scanner.
  - `REPORT.md:114` discloses this correctly.
  - The Lean proofs give **no** formal guarantee about `scan_lean4_r10_plus`.

## 3. Test suite replay: VERIFIED (with one operator note)

| Command | Result |
|---|---|
| `python3 -I -B test_s98_r5.py` | `S98_R5_PASS 6/6 tests (0 skips)`, rc=0 |
| `python3 -I -O -B test_s98_r5.py` | 6/6, 0 skips, rc=0 |
| `python3 -I -B -W error test_s98_r5.py` | 6/6, 0 skips, rc=0 |
| `s98_trust_boundary_oracle.py --check` | rc=2 (unrecognized argument) |

The rc=2 is an audit-invocation error, not a track defect. `--check` belongs to the verifier (`verify_s98_trust_boundary.py:794`); the oracle CLI only has `--standalone/--json/--write` (`s98_trust_boundary_oracle.py:1054–1056`). As a result, **the CLI `--check` file path was not replayed by me.**

As a substitute, `build_certificate()` called in-process produces a dict equal (`==`) to the frozen certificate. That confirms the payload and both digests are reproducible from the oracle. It is not a byte-level `cmp` of the oracle's stdout, which I did not run.

## 4. Probe (a): R12 environment scrub under poisoned env: PARTIAL / FRAGILE

I poisoned `LEAN_PATH`, `LEAN_OPTS`, `LEAN_SRC_PATH`, `ELAN_TOOLCHAIN`, `ELAN_HOME`, `LEAN_CC`, `LD_PRELOAD`, `LD_LIBRARY_PATH`, `RUSTFLAGS`, `RUSTC_WRAPPER`, `RUSTC`, `LEAN_NUM_THREADS`, `LEAN_ABORT_ON_PANIC`, `PYTHONPATH`, `GCONV_PATH`, `MALLOC_CONF`, plus `PATH=/evil_bin:…`, `HOME=/evil_home` and `TMPDIR=/evil_tmp`.

- **Allowlist works:** `_scrubbed_tool_env()` (`verify_s98_trust_boundary.py:661`) returned only `{HOME, LANG, PATH, TMPDIR}`. None of the poisoned `LEAN_*`, `ELAN_*`, `LD_*` or `RUST*` keys leaked.
- **Live run passes under poison:** `verify_lean4_file_live(TrustBoundaryUnification.lean)` returned `PASS` in 2.4 s (`r10_findings: 0`, `theorems_verified: 19`, `allowed_axioms: ["propext"]`, SHA pinned).
- **Fragility:** the passed-through values are attacker-controlled verbatim: `PATH` begins with `/evil_bin:`, `HOME=/evil_home`, `TMPDIR=/evil_tmp`.
  - Binary resolution goes through `resolve_tool_binary(tool_name, home_rel)`, which takes a HOME-relative path.
  - So a caller who controls `PATH` or `HOME` can likely substitute a fake `lean` or `rustc` that prints the expected output and exits 0.
  - Not exploited live here (my `/evil_bin` did not exist), but the "R12 scrub" does not cover tool-identity hijack.
- **Wording:** the oracle exposes no `_scrubbed_tool_env` or `verify_*_live` functions (oracle function list, n=29). Scrubbing exists only in the verifier, which is consistent with `REPORT.md:82`.

## 5. Probe (a′): `scan_lean4_r10_plus` static bypass battery: FALSIFIED

I ran 15 adversarial sources through the scanner in both the oracle and the verifier.

**Flagged (finding count ≥ 1 in both O and V):** `r"\"`, `r#"…"#`, a string containing `"/-"`…`"-/"`, a string containing `"--"`, a macro building `sorryAx` from string concatenation, bare `sorryAx`, `«sorryAx»`, `open Lean in … ofReduceBool`, `set_option debug.skipKernelTC`, `#eval IO`, `unsafe def`, `@[implemented_by]`, `@[extern]`, and `syntax`.

**Bypassed (0 findings in both O and V):** `char_dquote`:
```lean
def c : Char := '"'
theorem t : (1:Nat) = 2 := sorry
def d : Char := '"'
```

- **Live receipt:** `lean --stdin` returned rc=0 and `#print axioms t` reported `depends on axioms: [sorryAx]`. The theorem is false and the file compiles.
- **Root cause:** the comment/string stripper (`strip_lean4_comments_and_strings`, used by `scan_lean4_r10_plus` in both files) does not lex Lean `Char` literals. It treats the `"` in `'"'` as opening a string, which swallows the `sorry` keyword up to the next `"`.
- **Claims falsified:**
  - "`0/24` missed" and R11/R12 hardening as a standalone gate (`REPORT.md:80, 82`). The scanner misses the most basic A01 attack (bare `sorry`) when it is wrapped this way.
  - The upstream recommendation to replace the `mcproof` gate with `scan_lean4_r10_plus` (`REPORT.md:144`) would carry this bypass into that repo.
- **Mitigation:** `verify_lean4_file_live` also enforces `allowed_axioms=["propext"]` through live `#print axioms`, so the full verifier likely still rejects this file. I did not run it on the bypass file, so end-to-end rejection is **unverified**.

## 6. Probe (b): re-signed SEC/FR0 mutation of every leaf: VERIFIED (FR0 dict surface)

- **Surface:** `verify_certificate_dict(cert, full_replay=False)` (`verify_s98_trust_boundary.py:615`); baseline result was `PASS`.
- **Method:** I mutated each of the 407 non-digest leaves (219 of them strings, i.e. narrative fields) one at a time:
  - integers +1, booleans negated, strings with `"X"` appended, `None` replaced by `0`;
  - then fully re-signed both digests using the recovered scheme.
- **Result: 407/407 tested, 0 bypasses**, in 4.2 s. Every rejection was a typed `S98Error` (for example `P1_COUNTS`, `P1_AC_BYTES`), so it fails closed with no stray exceptions.
- **No input aliasing:** the verifier did not modify the input dict (`INPUT_MUTATED False`).
- **Limits:**
  - Single-field, single-strategy mutations only (no type swaps, no coupled edits).
  - `secondary_audit_payload` was not targeted directly as a separate SEC surface.
  - FR1 (`full_replay=True`) was not batteried, though `ORACLE_DRIFT` (`:637`) would also catch any payload change.

## 7. Probe (c): large-integer (>4300 digit) DoS: VERIFIED for parsers; CLI not replayed

- `sys.get_int_max_str_digits()` stayed at 4300 before import, after import and at the end. The modules do not change this global.
- **Rejections (all fail closed with typed errors):**

| Function | Input | Result |
|---|---|---|
| `parse_strict_json_bytes` | 5000-digit integer (bytes) | `INT_DIGITS_EXCEEDED` |
| `parse_zone_canon_iterative` | 5000-digit integer | `INT_DIGITS_EXCEEDED` (78-digit cap) |
| `canonicalize_zone_v1` | 5000 digits | `INT_DIGITS_EXCEEDED` |
| `canonicalize_zone_v1` | 4299 digits (just under the Python limit) | `INT_DIGITS_EXCEEDED` |
| `_parse_int_strict` | 5000 / 4299 digits | `INT_DIGITS_EXCEEDED` |
| `_independent_zone_canon` | 5000 digits | `INT_DIGITS_EXCEEDED` |
| `verify_certificate_dict` | Python int `10**5000` injected into the dict | `INT_BITS_EXCEEDED` |

- **CLI:** my CLI probes used the wrong flag names and stopped at argparse with rc=2, so the `--check FILE` path with a large integer was **not** exercised live.
  - That path goes `verify_certificate_file` (`:642–646`) → `parse_strict_json_bytes`, which is covered above, so exposure is low but not live-confirmed.
- **Rust:** the reader is bounded with `io::stdin().take(MAX_INPUT_BYTES + 1)` (`zone_canon_v1_ref.rs:580–588`) and rejects invalid UTF-8 (`:589–594`). This was inspected statically only.

## 8. Probe (d): mutable global aliasing: VERIFIED

- `build_certificate()` matches the frozen certificate. I then deep-vandalized the returned object (added a key to every dict and appended to every list) and called `build_certificate()` again; the output was byte-identical.
- Module-level dicts, lists and sets in both the oracle and the verifier were unchanged after building and after verifying.

## 9. Probe (e): Rust/Python canonicalization parity: NOT INDEPENDENTLY VERIFIED

- `rustc 1.100.0` is present, but I did not run `--verify-rust`.
- The test suite passed 6/6, but I did not confirm that it exercises Rust compilation.
- The claim of 10/10 accept, 15/15 reject and invalid-UTF-8 parity (`REPORT.md:168`) therefore rests on the authors' receipts, not on this audit.

## 10. Environment hygiene

- Repo: unchanged (SHA-256, `ls` modes and mtimes identical before and after).
- My `/tmp` scratch directory was removed by the cleanup trap.
- Entries `/tmp/s101_ptx_wugz0sdc`, `/tmp/s99_t.out` and `/tmp/s96_mutroot_3VJCEZ` appeared during the window. Their names point to other tracks running concurrently, not S98; I did not touch or delete them.

---

## Verdict matrix

| Claim | Verdict |
|---|---|
| 9-file frozen manifest and certificate digests (`REPORT.md:8–9, 155–162`) | **VERIFIED** |
| 19/19 Lean theorems, 0 sorry/choice/Quot.sound, 0 warnings, 8 `[]` / 11 `[propext]` | **VERIFIED** |
| Test suite 6/6, 0 skips under `-I -B`, `-I -O -B`, `-W error` | **VERIFIED** |
| Re-signed FR0 field-forgery resistance (407 leaves, 0 bypass) | **VERIFIED** (single-field scope) |
| Large-integer DoS fail-closed across parsers and dict path | **VERIFIED** (CLI path not live) |
| No global/input aliasing in build and verify | **VERIFIED** |
| Env scrub of `LEAN_*`/`ELAN_*`/`LD_PRELOAD`/`RUSTFLAGS` | **VERIFIED** |
| R12 scrub as a defense against tool hijack | **FRAGILE**: `PATH`/`HOME`/`TMPDIR` pass through verbatim |
| Live-gate PASS under a poisoned environment | **VERIFIED** |
| `scan_lean4_r10_plus` "0 bypass", ready to port to `mcproof` (`REPORT.md:80, 82, 144`) | **FALSIFIED**: `'"'` Char-literal bypass hides `sorry`; Lean compiles with `[sorryAx]` |
| Rust/Python 0-byte parity (`REPORT.md:168`) | **NOT REPLAYED** |
| Standalone `cmp` and verifier `--check` ×3 (`REPORT.md:166`) | **NOT REPLAYED** (in-process equivalent passed) |

## Required fixes

1. **Lex Char literals.** Teach `strip_lean4_comments_and_strings` to handle `'…'` Char literals (including `'\''`, `'"'` and `'\\'`). Add `char_dquote` as a regression attack in both the oracle and the verifier.
2. **Treat the scanner as a pre-filter only.** Document it that way, make `#print axioms` mandatory in any port, and run `verify_lean4_file_live` on the bypass file to confirm end-to-end rejection.
3. **Pin tool identity.** Use absolute, SHA-pinned `lean`/`rustc` paths, or set fixed `PATH`/`HOME`/`TMPDIR` values instead of inheriting the caller's.
4. **Replay the missing gates.** Run `verify_s98_trust_boundary.py --check s98_trust_boundary_certificate.json` (with and without `--no-replay`), the byte-level `--standalone --json | cmp`, and `--verify-rust zone_canon_v1_ref.rs` to close the unreplayed rows.
