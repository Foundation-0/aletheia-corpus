# External & Deterministic Delta-3 Verification — `point-charges` `formal_pure_init/` (`#4020`)

- **Queue ID / Board Ref:** `#4020` (closing `#3993` / `AUDIT-POINT-CHARGES-S21H-DELTA2`)
- **Commit / Branch:** `publish/point-charges-s21h-lean-cert` (`b899150c90ce91adda75b09749ffae46fceebdcf`, `+1` DCO commit on `origin/main` `17d7e2ba4648`, clean merge-tree `PC_D3 MERGE_RC=0`)
- **Delta Diff Scope vs. `15bb1cb6d6795e5ab8dcc258c5d11e2465683790`:** `formal_pure_init/README.md` ONLY (`1 file changed, 10 insertions(+), 9 deletions(-)`); all `9/10` code, Lean, JSON, manifest, toolchain, and R5 test files are bit-identical.
- **External Reviewers:** `claude 2.1.332` (read-only `--tools ""` line-by-line mathematical check of updated `README.md` vs `PointChargesExactCert.lean` definitions & theorem statements) + `grok 1.0.92` baseline on byte-identical Lean/Python artifacts
- **Verdict:** **`PASS`**

---

## 1. Audited Artifact SHA-256 Inventory (`10` Files)

| File | SHA-256 | Unchanged vs Delta-2 |
|---|---|---|
| `formal_pure_init/README.md` | `51cf7501a12c358ae7252f395ddba950d67497a8f7e6e30c5cb7fd61a49af426` | Updated (`96` L, `11,025` B) |
| `formal_pure_init/AxiomAudit.lean` | `2800fbed581cf0297d5dd646d94dbe03f2afe30899f5803f48af7b5539fa88af` | Bit-identical |
| `formal_pure_init/PointChargesExactCert.lean` | `3d3e6482661de2a3a59b6b54fb723c0ff13a167fc50fedaa4260379ecbfe2419` | Bit-identical |
| `formal_pure_init/compile_point_charges_lean_cert.py` | `3447f0ac39102c92d2b6d573a7c1a6ab2e71a4a9543b243dc5f226a0849c1c75` | Bit-identical |
| `formal_pure_init/lake-manifest.json` | `c9229c9a78046e89f94973ad183fd527f701055d0fad6b6c1871b0d2bdd042d5` | Bit-identical |
| `formal_pure_init/lakefile.toml` | `e11e3b27c82f439c9377bdf2e254134f5fbc2ddb5a3cb4ffc4d106ff1c9d8f00` | Bit-identical |
| `formal_pure_init/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` | Bit-identical |
| `formal_pure_init/point_charges_lean_cert.json` | `e829028dba235a90af52b6f344d965fcda8ba059fd90bf9d2dee195fb18de3d3` | Bit-identical |
| `formal_pure_init/test_point_charges_lean_cert.py` | `c5064c2cee16ef72fd63a08a2fffab0e5bdafa8c16ae520a07b874ee47f83533` | Bit-identical |
| `formal_pure_init/witness_pack.json` | `58d87781411a9550240689a016cabe4e4118ae831cc2e3cb949734740b37a846` | Bit-identical |

---

## 2. Delta-2 Doc Finding Closure Matrix (`4/4` Closed)

| Delta-2 Finding | Verification at `b899150c90ce` | Result |
|---|---|---|
| `[HIGH]` `t18` (`README.md:57`) overclaimed `r_k = 5, V_z = -12/125` | Now states cleared integer `planarForceZ 4 w_offplane_weights < 0` (`-12 < 0`), `planarHessZZ < 0`, `0 < planarInPlaneTrace` for `[1,1,1]` at `z = 4`, explicitly scoping `r_k = 5, V_z = -12/125` to Python `validate_off_plane_witness` & JSON | **CLOSED** |
| `[MED]` `t12` (`README.md:46`) overclaimed `w_3 = 0` slice & stereographic map | Now states cleared Cayley `S^3` identity and `(1 - s2) = -(s2 - 1)` (`s2 = w1^2 + w2^2`), noting 4-coordinate `equatorialCayleyMatchesStereo` lives in `t22` | **CLOSED** |
| `[MED]` `t16`/`t17` (`README.md:55-56`) listed JSON reduced Hessians as Lean goals | Now states exact Lean cleared integers `diagSym 882000000 882000000 (-1764000000)` and `diagSym 1703087936222400 1703087936222400 (-3406175872444800)` alongside Python/JSON scope | **CLOSED** |
| `[LOW]` `t21` (`README.md:60,:70,:76-80`) "strict 12-bit" & bracketed values | Now lists exact Lean predicates and dyadic denominators `{1, 128, 256, 1024, 2048, 4096}`, scopes `83825/36864, 5/2, 27/4, 2641/288` to JSON, and clarifies `0`-based indices `3..6` for `w_n8_sites` | **CLOSED** |

---

## 3. Verification Gates (`100.0% PASS`, Post-Amend + Delta-2 Code Baseline)

| Gate | Result | Evidence |
|---|---|---|
| `git merge-tree --write-tree origin/main HEAD` | **PASS** | `PC_D3 MERGE_RC=0` (`b899150c90ce91adda75b09749ffae46fceebdcf`) |
| `aletheia audit-check formal_pure_init --lean-audit --allow-project-import PointChargesExactCert --safety-scan` | **PASS** | `status="PASS"`, `passed=true`, `leak_count=0`, `lean_findings_count=0`, `safety_findings_count=0` |
| `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) `--check --offline --json` | **PASS** | Bit-identical stdout SHA-256 `0d038b6fd5c841980900b7bed201dcc4430ebbfc4ba708d98b20f32b4ace8263` |
| `test_point_charges_lean_cert.py` | **PASS** | `Ran 7 tests in 1.194s OK` |
| External `claude 2.1.332` mathematical doc review | **PASS** | `PC_D3_CLAUDE RC=0` (`4,025` B): `HIGH: none`, `MED: none`, `Verdict: PASS` |
| Inherited bit-identical Delta-2 code/Lean gates | **PASS** | Live `Lean 4.36.0` `22/22` (`leanchecker_fresh_ec=0`, `certificate_sha256=937c259f...`), `258/258` `mutate` KILLED, `20/20` `BoolOp` KILLED, `21/21` AST + `3/3` Lean R10+ + `bom`/`sym`/`big4400` (`RC=2`) BLOCKED |
