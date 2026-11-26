# External & Deterministic Audit — `Foundation-0/point-charges` `formal_pure_init` Delta (`S21h` / `#3945`)

- **Target Repository & Commit:** `Foundation-0/point-charges` (`isPrivate == false`) at `b6f5027e734b56a6f00f51c27c0f5806bdc3a966` (`formal_pure_init/`, `10` files, `3,932` lines / `236,624` bytes)
- **Overall Verdict:** **`NEEDS-FIX`**
- **Audit Scope:** Full read-only external cross-family verification + isolated `/dev/shm` deterministic checks (`3x -I` gate environment, AST mutation, `BoolOp` flip sweep, JSON/symlink tamper probes, `aletheia audit-check`, AST static-gate fuzzing, and manual Lean 4 source & live driver inspection). Zero repository files were modified.

---

## External Model & CLI Provenance

| Slot | Harness & Version | Model | Status & Notes |
| :--- | :--- | :--- | :--- |
| Primary Structural / Lean + AST Review | `claude 2.1.332` (plan/read-only CLI) | `sonnet` | Completed (`5.9 KiB` analysis); zero model/harness info in prompt |
| Independent Cross-Family Audit | `hermes v0.23.4` (`--oneshot --ignore-rules`) | `nous` | Completed (`40` lines, `RC=0`); zero model/harness info in prompt |
| Secondary Frontier Slots (Overflow / Quota) | `commandcode`, `vibe`, `opencode-go` | — | Unavailable due to harness quota/config limits (`commandcode RC=5`, `vibe RC=3`, `opencode-go RC=1`); covered via dual-family `claude` + `hermes` plus live deterministic reproducers |

---

## Deterministic Gate Summary

| Check | Result | Details |
| :--- | :--- | :--- |
| Clean Merge Preview (`git merge-tree --write-tree`) | **PASS (`RC=0`)** | Conflict-free merge tree verification |
| Static & Safety Audit (`aletheia audit-check`) | **PASS** | `formal_pure_init --lean-audit --allow-project-import PointChargesExactCert --safety-scan --strict-unseeded --scripts test_point_charges_lean_cert.py` (`clean=True`, `finding_count=0`) |
| Mutation Testing (`aletheia mutate`) | **PASS (`100.0%`)** | `255 / 255` mutants KILLED (`0` survived, `truncated=False`, `null_mutant=passed`) |
| Whole-File AST `BoolOp` Sweep | **PASS (`100.0%`)** | `17 / 17` `and`/`or` flips KILLED |
| Input Tamper Probes (`bom`, `sym`, `nan`, `dup`, `big4400`) | **PASS (`RC=2`)** | UTF-8 BOM (`NON_ASCII_JSON`), symlink (`NON_REGULAR_FILE`), `NaN`, duplicate keys, and `4400`-digit payloads all fail closed cleanly with `RC=2` |
| Lean 4.36.0 Live Compile, `AxiomAudit`, & `leanchecker` Inspection | **PASS** | `strip_lean_comments_and_strings` (`:1602-1674`), `resolve_lean_binaries` (`:1695-1728`), and `verify_lean4_live_and_fresh` (`:1731-1833`) enforce fail-closed nesting/string checks, empty compiler stderr/warnings, strict theorem/axiom matching across `22` theorems, and `leanchecker --fresh` exit `0` |

---

## Findings

### 1. [HIGH] Multiple Pure-Q AST Purity Gate Bypasses in `verify_pure_q_ast` (`compile_point_charges_lean_cert.py:217-305`)
Live execution of `compile_point_charges_lean_cert.verify_pure_q_ast` against synthetic probes confirms all of the following disallowed float/builtin/alias constructs return without raising (`ALLOWED`):

1. **Unchecked `pow()` builtin calls:** `_FORBIDDEN_ATTRS` lists `"pow"`, so `ast.Call` only inspects `frac_aliases` and `math`/`fractions` attributes while bare `pow(x, -1)` and `pow(x, 0.5)` pass (`PC_AST pow_neg: ALLOWED`, `PC_AST pow_float: ALLOWED`).
2. **`getattr()` bypass:** `getattr` is omitted from both `_FORBIDDEN_BUILTINS` and `_FORBIDDEN_ATTRS`, so `getattr(math, 'sqrt')(x)` passes (`PC_AST getattr_math: ALLOWED`).
3. **`float()` / `complex()` / `float.fromhex()` bypasses:** `float` and `complex` live only in `_FORBIDDEN_ATTRS` rather than `_FORBIDDEN_BUILTINS`, and `fromhex` is omitted; `float('1.5')`, `complex(1, 2)`, and `float.fromhex('0x1.0p0')` all pass (`ALLOWED`).
4. **Bypassable aliasing & order-dependent traversal:** Only bare `Assign`/`AnnAssign` targets with `ast.Name` RHS are tracked during single-pass `ast.walk` BFS traversal. Live-reproduced bypasses include `f = fractions.Fraction` (attribute RHS), `f = math.sqrt`, `F, G = fractions.Fraction, math` (tuple unpacking, `PC_AST tuple_unpack: ALLOWED`), `(F := Fraction)` (`ast.NamedExpr` walrus), and starred constructor calls `Fraction(*a, *b)`.
5. **Unblocked float/transcendental constructs:** `math.pi`, `1 // 2`, and `f'{1:.3f}'` also pass `verify_pure_q_ast`.

### 2. [MEDIUM] Lean 4 Static Gate Allows `instance` and `attribute` Append Commands (`compile_point_charges_lean_cert.py:1677-1693`)
Testing `static_gate_lean4_source` against the full `PointChargesExactCert.lean` source shows that while newline macro attribute syntax and `opaque` are rejected (`LEAN4_TRUST_ESCAPE`), injecting `attribute` and `instance` declarations/commands passes `static_gate_lean4_source` (`ALLOWED`). (By direct inspection, `strip_lean_comments_and_strings` at `:1602-1674` does properly track nested `/-` and `/--` comments and fail closed on unclosed blocks or strings.)

### 3. [LOW] `canonical_json_bytes` Omits `allow_nan=False` (`compile_point_charges_lean_cert.py:213-214`)
While external file loaders reject `NaN` (`RC=2`), `canonical_json_bytes` (`:213-214`) calls `json.dumps` without `allow_nan=False`, leaving a defense-in-depth serialization gap for programmatic callers.

### 4. [LOW] Lean 4 Doc-Comment Omission (Theorem Math Confirmed Sound)
`PointChargesExactCert.lean` (`lines 250-266, 768-793`) lacks `/--` and `/-!` doc comments on definitions/theorems. Independently verified against Lean source: `t22_compiled_stereographic_s2q_and_cayley_s3q_bridges` (`:775-791`) is genuinely discharged by kernel `decide` over literal rational coordinates (`w_stereo_p0a..p1b`, `w_cayley_q0..q1`) and `equatorialCayleyMatchesStereo` (`:262-266`) faithfully enforces denominator checks via `ratEq` (`:222-223`, refuting an initial external reviewer hypothesis).

---

## Verified File Manifest (`10` Files, `3,932` Lines / `236,624` Bytes)

| File | Lines | Bytes | SHA-256 |
| :--- | ---: | ---: | :--- |
| `formal_pure_init/AxiomAudit.lean` | 25 | 1,855 | `2800fbed581cf0297d5dd646d94dbe03f2afe30899f5803f48af7b5539fa88af` |
| `formal_pure_init/compile_point_charges_lean_cert.py` | 2,134 | 103,402 | `27ba6202a7dc4ca04a773045584eeabbe273cb31629b4d49f84ef670e967168f` |
| `formal_pure_init/lakefile.toml` | 6 | 137 | `e11e3b27c82f439c9377bdf2e254134f5fbc2ddb5a3cb4ffc4d106ff1c9d8f00` |
| `formal_pure_init/lake-manifest.json` | 1 | 114 | `c9229c9a78046e89f94973ad183fd527f701055d0fad6b6c1871b0d2bdd042d5` |
| `formal_pure_init/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `formal_pure_init/PointChargesExactCert.lean` | 793 | 36,613 | `dcaa27a2e67388d68aa6de42ee63c2d28ebefbb556cc19e54273cc3f8608022f` |
| `formal_pure_init/point_charges_lean_cert.json` | 1 | 4,919 | `1d1de0daa0a3c78ae5e540022611aa492f92775e5fcac3266b377a9f941eb05e` |
| `formal_pure_init/README.md` | 95 | 9,336 | `bbebd81a055d06e223c1cd018dd3666078ade266387cc91e2facc0f070639102` |
| `formal_pure_init/test_point_charges_lean_cert.py` | 875 | 56,304 | `2215686c374cf949ec94404f6b3bba5ac0f95b53a34b326636e1a7b3cf138c9a` |
| `formal_pure_init/witness_pack.json` | 1 | 23,919 | `58d87781411a9550240689a016cabe4e4118ae831cc2e3cb949734740b37a846` |

## Verdict & Remediation Checklist
1. Reject bare `pow`, `float`, `complex`, `getattr`, and `float.fromhex` in `verify_pure_q_ast`, resolve aliases cleanly across tuple unpacks / attributes / `NamedExpr` / parameters without BFS order sensitivity, and block starred arguments, floor division of non-ints/aliases, and formatted float f-strings.
2. Extend `static_gate_lean4_source` / `_LEAN4_BANNED_CORE_RE` to block mutating `attribute` and `instance` declarations in the pure-`Init` gate.
3. Add `allow_nan=False` to `canonical_json_bytes` (`:213-214`) and document `PointChargesExactCert.lean` definitions with `/--` doc comments.
