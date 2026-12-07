# External & Deterministic Audit — `Foundation-0/point-charges` `S21h` (`Pure-Init Lean 4.36.0`)

- **Target Repository:** `Foundation-0/point-charges` (`isPrivate == false`, branch `feat/pure-init-lean436-rational-cert`, `Refs #6`)
- **Commit Audited:** `f4034816f067ddffb39d1676e3687201a253122c` (`10` additive files under `formal_pure_init/`, `3,715` lines, `225,677` bytes)
- **External Provenance:** Cross-architecture read-only review (`claude 2.1.332` `sonnet` on `PointChargesExactCert.lean` `t01`–`t09`, `grok 1.0.92` `grok-4.7-build-fast` on `t10`–`t22`, `vibe 3.1.4` `deepseek-v4-1-flash-1017` on `compile_point_charges_lean_cert.py`) + direct `Lean 4.36.0` / AST / CLI verification in isolated `/dev/shm` clone
- **Verdict:** **`NEEDS-FIX`**

---

## 1. 10-File SHA-256 Manifest (`formal_pure_init/`, `f4034816f067`)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `AxiomAudit.lean` | 25 | 1855 | `2800fbed581cf0297d5dd646d94dbe03f2afe30899f5803f48af7b5539fa88af` |
| `PointChargesExactCert.lean` | 727 | 33812 | `4e301f9981b3f8b4f7b3c81679cd66158d0d312d44769da0b71426d250eced7e` |
| `README.md` | 91 | 8766 | `c08b554d441d0f95ae1c869489fa735047ef272765e3629889a653b7218cf635` |
| `compile_point_charges_lean_cert.py` | 2007 | 97443 | `289c1cc01637da0fd5ba69c5a716222b06c844cd48f5630ef0e80ace42da29f4` |
| `lake-manifest.json` | 1 | 114 | `c9229c9a78046e89f94973ad183fd527f701055d0fad6b6c1871b0d2bdd042d5` |
| `lakefile.toml` | 6 | 137 | `e11e3b27c82f439c9377bdf2e254134f5fbc2ddb5a3cb4ffc4d106ff1c9d8f00` |
| `lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `point_charges_lean_cert.json` | 1 | 4919 | `38fd005c084608ffec2ec9dc57f04ab1e586fcae08f87899ecb8afba32445712` |
| `test_point_charges_lean_cert.py` | 855 | 54687 | `f1ecebe46c2153beb26806c23d5bb8e5a1ddf1b9742289c717abdcf2ba61d957` |
| `witness_pack.json` | 1 | 23919 | `58d87781411a9550240689a016cabe4e4118ae831cc2e3cb949734740b37a846` |

---

## 2. Deterministic Baseline Verified (`PASS` Inside Test Envelope)

- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `compile_point_charges_lean_cert.py --standalone --json` produces bit-identical SHA-256 `38fd005c084608ffec2ec9dc57f04ab1e586fcae08f87899ecb8afba32445712` across all `3` modes (exact match to committed `point_charges_lean_cert.json`).
  - `test_point_charges_lean_cert.py` passes **`7 / 7 OK` ×3** (`0` skipped).
- **Live Lean 4.36.0 + `leanchecker --fresh` Certificate Check:**
  - `compile_point_charges_lean_cert.py --check --json` exits `RC=0` with `valid: true`, `live_lean_checked: true`, `theorems_verified: 22`, `allowed_axioms: ["Quot.sound", "propext"]`, `leanchecker_fresh_ec: 0`, `certificate_sha256: "6862ea38e71f07d4bd6020011a11e1ed76bd4178ce06a419a46198002615b1c2"`, `payload_sha256: "6d66b3832cfffac366138b7072af5d23a5931731913fb43c274d03f77e3ad36e"`.
- **Mutation & `BoolOp` & Strict Float Gate:**
  - `aletheia mutate`: **`255 / 255 = 100.0%` KILLED**; AST `BoolOp`: **`17 / 17 = 100.0%` KILLED**.
  - `--check` on `1e400` exits `RC=2` (`FLOAT_FORBIDDEN`).
  - `aletheia audit-check formal_pure_init --lean-audit --allow-project-import PointChargesExactCert --safety-scan --strict-unseeded` exits **`PASS`** (`clean: true`, `0` safety findings).
- **Theorems `t01`–`t21` Mathematical Soundness (`PASS`):**
  - Dual independent theorem-by-theorem mathematical audits of `t01`–`t21` confirmed no `sorry`, no `admit`, no extra axioms, and non-vacuous arithmetic/polynomial proofs covering sphere coordinates, cubic cancellation, `sqrt(3)` irrationality, Morse counts (`11` boxes for `n=4`, `51` boxes for `n=8`), interval isolation, Thomson `S^2(Q)` dominance, and stereographic/Cayley points `w_stereo_p0a`/`p0b`/`p1a`/`p1b`.

---

## 3. Live-Verified Blocking & Non-Blocking Findings (`NEEDS-FIX`)

1. **[HIGH / BLOCKING] Vacuous Ground-Integer Conjunct in `t22` (`PointChargesExactCert.lean:724`):**
   - **Code:** `t22_compiled_stereographic_s2q_and_cayley_s3q_bridges` (`lines 716-725`) concludes with `(11 = -((-11 : Int)) ∧ 0 = 0)`.
   - **Impact:** Both equalities (`11 = 11` and `0 = 0`) are ground-integer tautologies that do not reference `w_stereo_p0a`, `w_stereo_p0b`, `w_stereo_p1a`, `w_stereo_p1b`, or any stereographic/Cayley rational map.
   - **Required Fix:** Replace line `724` with an actual algebraic identity tying the Cayley `S^3(Q)` coordinates `(-37, 144, -192, 216) / 325` and/or stereographic `S^2(Q)` numerator/denominator polynomials to `w_stereo_p*` (or drop the vacuous constant padding conjunct).

2. **[MEDIUM] Static AST Purity Check Bypasses & Uncaught `SyntaxError` (`compile_point_charges_lean_cert.py`):**
   - **Live Reproducers (`verify_pure_q_ast` returned `[]` cleanly):**
     - `x = (2).__pow__(-1)` -> `[]` (bypassed AST pow guard)
     - `x = (1).__float__()` -> `[]` (bypassed AST float guard)
     - `x = vars(math)['sqrt'](2)` -> `[]` (bypassed AST builtin/import blocklist)
     - `exp = -1; x = 2 ** exp` -> `[]` (bypassed negative literal exponent check)
   - **Uncaught Exception Leak:** Passing malformed Python (`"def (\n"`) to `verify_pure_q_ast` raises an uncaught `SyntaxError` instead of a structured violation / `CertError` refusal.

3. **[LOW] Degenerate Boxes in `w_n8_sites` (`PointChargesExactCert.lean`):**
   - Entries 4 through 7 of `w_n8_sites` have `lo == hi` on all axes (exact zero-width point intervals rather than non-degenerate width-1 boxes); mathematically valid for closed-interval avoidance, worth noting accurately if interval widths are cited.
