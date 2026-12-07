# External & Deterministic Verification Audit — `formal_pure_init/` Delta-2 (`point-charges` #21 / PR follow-up)

- **Queue ID / Board Ref:** `#3993` (`AUDIT-POINT-CHARGES-S21H-DELTA2`)
- **Commit / Branch:** `publish/point-charges-s21h-lean-cert` (`15bb1cb6d6795e5ab8dcc258c5d11e2465683790`, clean merge-tree with `origin/main`, `PC_D2 MERGE_RC=0`)
- **External Reviewer:** `grok 1.0.92` (`grok-4.7-build-fast`, low reasoning, read-only `read_file,grep,list_dir`)
- **Verdict:** **`NEEDS-FIX`** *(All security, AST, static Lean, live Lean 4.36.0, determinism, tamper, mutation, and BoolOp gates **PASS**; rejected solely for documentation-vs-theorem overclaims in `formal_pure_init/README.md` relative to the proved goals in `formal_pure_init/PointChargesExactCert.lean`.)*

---

## 1. Audited Artifact SHA-256 Inventory (`10` Files)

| File | SHA-256 |
|---|---|
| `formal_pure_init/AxiomAudit.lean` | `2800fbed581cf0297d5dd646d94dbe03f2afe30899f5803f48af7b5539fa88af` |
| `formal_pure_init/PointChargesExactCert.lean` | `3d3e6482661de2a3a59b6b54fb723c0ff13a167fc50fedaa4260379ecbfe2419` |
| `formal_pure_init/README.md` | `bbebd81a055d06e223c1cd018dd3666078ade266387cc91e2facc0f070639102` |
| `formal_pure_init/compile_point_charges_lean_cert.py` | `3447f0ac39102c92d2b6d947c1a6ab2e71a4a9543b243dc5f226a0849c1c75` |
| `formal_pure_init/lake-manifest.json` | `c9229c9a78046e89f94973ad183fd527f701055d0fad6b6c1871b0d2bdd042d5` |
| `formal_pure_init/lakefile.toml` | `e11e3b27c82f4a9c9377bdf2e254134f5fbc2ddb5a3cb4ffc4d106ff1c9d8f00` |
| `formal_pure_init/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `formal_pure_init/point_charges_lean_cert.json` | `e829028dba235a90af52b6f344d965fcda8ba059fd90bf9d2dee195fb18de3d3` |
| `formal_pure_init/test_point_charges_lean_cert.py` | `c5064c2cee16ef72fd63a08a2fffab0e5bdafa8c16ae520a07b874ee7f83533` |
| `formal_pure_init/witness_pack.json` | `58d87781411a9550240689a016cabe4e4118ae831cc2e3cb949734740b37a846` |

---

## 2. Deterministic & Adversarial Security Verification (`ALL PASS`)

| Gate / Check | Result | Measured Evidence |
|---|---|---|
| Git merge cleanly onto `origin/main` | **PASS** | `git merge-tree --write-tree origin/main HEAD` -> `RC=0` |
| `aletheia audit-check formal_pure_init --lean-audit --allow-project-import PointChargesExactCert --safety-scan` | **PASS** | `status=PASS`, `passed=true`, `leak_count=0`, `lean_findings_count=0`, `safety_findings_count=0` |
| Offline `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) | **PASS** | Identical stdout SHA-256 `0d038b6fd5c841980900b7bed201dcc4430ebbfc4ba708d98b20f32b4ace8263` |
| Live `Lean 4.36.0` `--check --json` (`leanchecker --fresh`) | **PASS** | `valid=true`, `theorems_verified=22`, `allowed_axioms=["Quot.sound","propext"]`, `leanchecker_fresh_ec=0`, `certificate_sha256=937c259fcf06e00e8123de2d63ee189b7785e97344e744ffed5444dbfd4831d8`, `payload_sha256=5c4a594d935233669ebdbfebb97adb17cdc27f0cec1642641e1907ae76251f9f` |
| `--standalone` determinism vs committed JSON | **PASS** | Byte-for-byte match against `point_charges_lean_cert.json` |
| Unit / R5 test suite (`test_point_charges_lean_cert.py`) | **PASS** | `7/7 OK` |
| `aletheia mutate` (default & `--guards require_ok`) | **PASS** | `258/258` killed (`100.0%`), `0` survived |
| Exhaustive AST `BoolOp` flip sweep | **PASS** | `20/20` killed (`100.0%`), `0` survived |
| Python AST purity tamper probes (`21` vectors incl. `pow`, `getattr`, `fromhex`, aliases, walrus, `ann_assign`, `comp_alias`) | **PASS** | `21/21` BLOCKED (`non-call Fraction reference/alias forbidden` / `forbidden builtin/name reference`) |
| Static Lean R10+ tamper probes (`attribute`, `instance`, `#eval`) | **PASS** | `3/3` BLOCKED (`LEAN4_TRUST_ESCAPE`) |
| Input hardening (`bom`, `sym`, `big4400`) | **PASS** | `3/3` fail closed (`RC=2`) |

---

## 3. Blocking Findings (Documentation vs. Formalized Lean Theorem Scope)

Reproduced and verified both by `grok 1.0.92` and direct inspection of `formal_pure_init/README.md` vs `formal_pure_init/PointChargesExactCert.lean`:

1. **[HIGH] `t18` Coulomb / Radius Overclaim (`formal_pure_init/README.md:57` vs `formal_pure_init/PointChargesExactCert.lean:114-116, :563-569`):**
   - `README.md:57` states that `t18` checks a Pythagorean triangle with `r_k = 5` and `V_z = -12/125`.
   - In `PointChargesExactCert.lean:114-116, :563-569`, `t18` proves `planarForceZ 4 w_offplane_weights < 0`, `planarHessZZ < 0`, and `planarInPlaneTrace > 0` for `w_offplane_weights = [1, 1, 1]` (specifically `-12 < 0`). Neither `r_k = 5`, denominator `125`, nor `-q z / r^3` Coulomb sums appear in the Lean theorem (`off_plane_summary.vz_q` is recorded separately in JSON, not proved in `t18`).
2. **[MED] `t12` Slice Hypothesis & Stereographic Bridge Overclaim (`formal_pure_init/README.md:46` vs `formal_pure_init/PointChargesExactCert.lean:446-456`):**
   - `README.md:46` claims `t12` matches the stereographic `z`-coordinate sign on the slice `w_3 = 0`.
   - `PointChargesExactCert.lean:446-456` proves the Cayley unit-norm identity and `(1 - s2) = -(s2 - 1)` for `s2 = w1*w1 + w2*w2`, with no `w3 = 0` hypothesis and no stereographic map (the 4-coordinate bridge `equatorialCayleyMatchesStereo` only appears inside `t22` at `:267-272, :797`).
3. **[MED] `t16` / `t17` Reduced-Fraction Hessian Overclaim (`formal_pure_init/README.md:55-56` vs `formal_pure_init/PointChargesExactCert.lean:540-548, :553-561`):**
   - `README.md:55-56` claims the Lean kernel checks `diag(384/625, 384/625, -768/625)` and `diag(30780/48841, 30780/48841, -61560/48841)` (the JSON `hessian_diag_q` values).
   - The Lean theorems actually prove cleared integer forms `diagSym 882000000 882000000 (-1764000000)` and `diagSym 1703087936222400 1703087936222400 (-3406175872444800)` (same `1:1:-2` Morse signature ratios, but different reduced witnesses than `README.md` states).
4. **[LOW] `t21` Reduced-Value & Denominator Grid Precision (`formal_pure_init/README.md:60` vs `formal_pure_init/PointChargesExactCert.lean:687-751, :754-772`):**
   - `t21` checks unit-sphere flags, bracket validity, `qLt <9, 4> (sumE2 w_th_n4_lo_br)`, and two `E_1` separations; it does not state reduced strings `83825/36864`, `5/2`, `27/4`, `2641/288` verbatim (though recoverable from the brackets), and denominators span `{128, 256, 1024, 2048, 4096}` rather than uniformly "strict 12-bit".

---

## 4. Required Fixes Before Ready

- Update `formal_pure_init/README.md:46, :55-57, :60` so every row in the "exact kernel witness" column accurately states the exact Lean theorem goal proved in `PointChargesExactCert.lean` (distinguishing cleared-integer `diagSym` / `planarForceZ 4 [1,1,1] < 0` / Cayley `s2` identities proved in Lean vs reduced rational summaries in `point_charges_lean_cert.json`, and noting mixed `{128..4096}` denominators in `t21`).
- Zero code, AST, Lean-gate, tamper, or mutation changes needed — all technical hardening in `compile_point_charges_lean_cert.py` and `PointChargesExactCert.lean` passes cleanly.
