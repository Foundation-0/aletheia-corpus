# External & Deterministic Delta-2 Audit Report — `AUDIT-HOLOSPHERE-S130-DELTA2`

- **Audit ID / Queue Item:** `AUDIT-HOLOSPHERE-S130-DELTA2` (Queue `#5`, `#3974`)
- **Repository / Branch / Commit:** `publish/holosphere-s130-loopcd-strang` (`HEAD = a794021f6cf4ece67621484d0f752af10eba12c7`, `git merge-tree --write-tree origin/main HEAD` `RC=0`)
- **Timestamp (UTC):** `2026-11-26T17:52:00Z`
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Read-only external review via `claude 2.1.332` (`--strict-mcp-config --tools "" --permission-mode dontAsk --permission-prompts none --effort low --max-turns 1`, excerpts of `verify_loopcd_strang.py` -> `NEEDS-FIX`: `4` HIGH, `4` MED, `6` LOW) paired with direct code inspection (`verify_loopcd_strang.py`), `aletheia audit-check --lean-audit`, `3× -I` isolated verifier parity, R5 tests, `aletheia mutate`, AST `BoolOp` sweep, AST escape probes, and Lean/symlink tamper probes in an isolated `--shared` `/dev/shm` clone (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
- **Overall Verdict:** **`NEEDS-FIX`**

---

## 1. Verified Artifact Manifest (`12` Files)

| File | SHA-256 |
|---|---|
| `lean/loopcd_strang/AxiomAudit.lean` | `43775e2730b1c7d8c464c45ad79461367a3971a662fa93e557fe7b86f2232d6e` |
| `lean/loopcd_strang/LoopCDStrang.lean` | `cd067e930862bf628fe88aad30bbbffb00bf0375c0c9f34034c0c55e70b07006` |
| `lean/loopcd_strang/LoopCDStrang/IntPoly.lean` | `4d1a7c54f188baef931e0f3863672bf6dd5034813b0f970de634776a4a4b5603` |
| `lean/loopcd_strang/LoopCDStrang/QuatStrang.lean` | `664b38394a6ef7822959c518249bb578a919117461976a6efcbc20314f7b5505` |
| `lean/loopcd_strang/LoopCDStrang/SphereChord.lean` | `8b71fad44937bbf4dfc226a7c8ad7363e470548addc5a6ec5fa0e2291a1b9f2f` |
| `lean/loopcd_strang/README.md` | `670c149ebab5f402601053e6d8f47cebae206e1e7055ad884af7195057d271bb` |
| `lean/loopcd_strang/lake-manifest.json` | `f664f84ffe4b7ee66a9e116d7c6a1d62d55d429830c8432501a439bdbc36c511` |
| `lean/loopcd_strang/lakefile.toml` | `aae789c28d8021d751bf40bfb3fd72d9e82bf793218cf03b2f53cf83a0f83a67` |
| `lean/loopcd_strang/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lean/loopcd_strang/loopcd_strang_certificate.json` | `e93c8e731658b692ff7b4f4de0887365c096811ea5822deaa1e38baceca53be5` |
| `lean/loopcd_strang/verify_loopcd_strang.py` | `bee8d25806efdfc9ea02444db7c76a6e91c5355dc0a3238312ab63e20dd78069` |
| `tests/test_loopcd_strang_r5.py` | `21ad30f457372dcfce8855d7e4748218ac9012645e420035c1a4e6f13ba618a6` |

---

## 2. Deterministic & Mutation Gate Results

- **Mergeability:** `git merge-tree --write-tree origin/main HEAD` exited `RC=0`.
- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `lean/loopcd_strang/verify_loopcd_strang.py --check` produced bit-identical stdout (`SHA-256 = 1c99309f0c3313490181cc61199288410b0463de9f7b94cad041b726004e2135`).
- **Tests (`python3 -I -B tests/test_loopcd_strang_r5.py`):** `Ran 6 tests in 4.624s — OK`.
- **Hygiene & Lean/Safety Scan (`aletheia audit-check lean --lean-audit --allow-project-import HoloSphereLean LoopCDStrang --safety-scan`):** `PASS` (`leak_count = 0`, `lean_findings_count = 0`, `safety_findings_count = 0`).
- **Mutation Testing:**
  - `aletheia mutate lean/loopcd_strang/verify_loopcd_strang.py`: **`135 / 135` killed** (`survived = 0`, `null_mutant = passed`, `truncated = false`).
  - Whole-file AST `BoolOp` sweep: **`24 / 24` killed** (`surv = []`).
- **Large-Int JSON Tamper (`4400`-digit integer):** Exited `RC=2` (`IO_ERROR` exceeding 4300 digits).

---

## 3. Blocking Findings (External Audit + Live Reproductions)

### Finding 1 (HIGH): Lean Trust-Escape Regex Gaps (`#eval`, `elab_rules`, `run_tac`, `simproc`)
- **Location:** `lean/loopcd_strang/verify_loopcd_strang.py:112-126` (`_FORBIDDEN_LEAN_CODE_RE`)
- **Details & Live Reproduction:**
  1. `_FORBIDDEN_LEAN_CODE_RE` omits `#eval`, `#reduce`, `#synth`, `#guard_msgs`, `#guard`, `#exit`, `#check_failure`, `#print` outside `axioms`. Injecting `#eval 1 + 1` into `LoopCDStrang.lean` exited **`RC=0` (`PASS`)** under `verify_loopcd_strang.py --json` (though `--check` caught `SOURCE_SHA256_MISMATCH`).
  2. `\belab\b` (`:117`) misses underscore-suffixed metaprogramming commands (`elab_rules`, `term_elab`, `command_elab`, `tactic_elab`, `declare_syntax_cat`, `syntax_cat`), and `run_tac`, `simproc` / `dsimproc`, and attributes (`command_elab`, `term_elab`, `tactic`, `env_extension`, `init` attribute hooks) are also omitted.

### Finding 2 (HIGH): Symlinked Certificate Returns `RC=0` & Missing `O_NOFOLLOW` on Read/Write
- **Locations:** `lean/loopcd_strang/verify_loopcd_strang.py:694-710, :1010-1033`
- **Live Reproduction & Mechanics:**
  1. Replacing `loopcd_strang_certificate.json` with a symlink and running `verify_loopcd_strang.py --check` exited **`RC=0` (`PASS`)**.
  2. `read_package_snapshot` (`:706-708`) and `--check` (`:1012-1013`) use `.is_file()` / `.read_bytes()` with no `is_symlink()` or `O_NOFOLLOW` / size-cap check, and `--write-cert` (`:1030-1031`) calls `write_text(...)`, which follows symlinks and truncates target files.

### Finding 3 (MED): `verify_pure_q_ast` Dunder, Operator, & Attribute Bypass Surface
- **Locations:** `lean/loopcd_strang/verify_loopcd_strang.py:33-55, :160-161, :191-307`
- **Details & Live Reproduction (`verify_pure_q_ast(src + "\n" + snippet)`):**
  1. Four live probes returned **`ALLOWED -> {'pure_q_ast_clean': True}`**:
     - `x = (1).__getattribute__('__truediv__')(2)` (`__getattribute__`, `__class__`, `__dict__`, `__mro__`, `__globals__`, `truediv` absent from `:40-55`)
     - `x = 1 // 2` (`ast.FloorDiv`)
     - `x = f'{1:.3f}'` (`format_spec`, `format()` also unblocked)
     - `x = (1).real`
  2. `_is_safe_int_ast` (`:160-161`) trusts `.numerator` / `.denominator` on any receiver, allowing a custom class whose property returns a float to feed `Fraction(...)` inside a pure module.
  3. Untyped `ValueError`/`UnicodeDecodeError` in `strict_json_loads`/`toml` (`:1014`) surfaces as `IO_ERROR` rather than structured `LoopCDStrangVerifyError`, and non-dict `lake-manifest.json` raises `AttributeError`.
