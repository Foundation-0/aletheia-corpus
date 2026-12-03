# AUDIT-206A-GROK47 — Independent Cross-Family Verification of `Track S106` Phase 1A (`SphereDenomPiOperators` & `H2b` Physics Benchmarks)

- **Report ID:** `AUDIT-206A-GROK47`
- **Date:** 2026-11-25
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/track-s106-sphere-denom-pi-forces/formal_and_physics/` (9 frozen files, `0` subdirs; verified 9/9 SHA-256 unchanged pre/post)
- **External Collaborator Provenance:** xAI Grok 4.7 Build Fast (`grok-4.7-build-fast`, `--reasoning-effort low`, Grok CLI `1.0.92`, session `01a21298-e107-7e11-919c-5f4029d1e236`, strict read-only `--disallowed-tools search_replace`, CPU-only, zero-model-pollution clean-room prompt per `SOP-11`)
- **Verdict:** **`VERIFIED`** — Matches its frozen 9-file manifest, fail-closed `2,070/2,070` certificate gates, `13/13` R12+/`#2645`/`#2728` Lean red-team & live `Init.olean` hijack immunity, `34/34` live `Lean 4.36.0` `#print axioms` (`3 [] + 2 [propext] + 29 [propext, Quot.sound]`), independent zero-shared-code 30-digit `Decimal` `H2b` & Hopf recomputation, and honest `PARTIAL` scope parity.

---

**AUDIT-206A verdict: VERIFIED.** Track S106 Phase 1A matches its frozen manifest, its fail-closed certificate gates, and its stated Lean and physics claims, including the honest `H2b` grade `PARTIAL`.

## 1. Manifest and hygiene

Nine files, zero subdirectories. The eight pinned rows in `REPORT.md:127–134` matched size, mode, and SHA-256 on the live snap (`claim8_mismatch=0`). `REPORT.md` is the ninth file and is not self-hashed in that table. Post-run digest comparison: `FILES 9 dirs=0 unchanged=True`.

| Check | Receipt |
|---|---|
| Python AST `float` / bare `assert` / `AUDIT-*` in `*.py` | `0` / `0` / `[]` |
| `__pycache__`, `.lake`, `.pyc` | absent |
| Dotted numeral in Lean | one hit, `SphereDenomPiOperators.lean:2`, inside the header comment: `Lean 4.36.0`. Not an executable literal. |

## 2. Verifier, oracle, tests

```
CHECK rc=0 out=OK TRACK-S106-SPHERE-DENOM-PI-FORCES-PHASE1A cert_sha256=af42a3077b0a64b953d0eed937c07d7fedfe98ff59777b36490e26f7ca62af05
TEST -I -B rc=0 last=OK
TEST -I -O -B rc=0 last=OK
CMP oracle_rc=0 cmp_rc=0 bytes=20592
PINS rc=0 out=PINS_OK external=2
```

`--standalone --json` is byte-identical to `s106_formal_physics_certificate.json` (`cmp -s` exit 0). `--verify-pins` passed on both note roots (`…/notes/sphere_pi_forces_2026_11_25` and the publish corpus copy).

`--verify-lean` is not a CLI mode on `verify_s106_sphere_denom_pi.py`: line `539` allows only `--check`, `--write`, and `--verify-pins`, failing closed with `rc=2` (`{"code":"UNKNOWN_FLAG","detail":"unknown flag: '--verify-lean'","valid":false}`). The kernel gate is `verify_lean4_file_live` (`verify_s106_sphere_denom_pi.py:339–363`), exercised by both `--check` and `test_s106_sphere_denom_pi_r5.py` *(staging note: expose `--verify-lean` cleanly on the CI wrapper if required by `evidence-tracks` CI loop)*.

## 3. Leaf sweep and Lean red-team

```
LEAVES n=690 SEC=690 FR0=690 FR1=690 surv=0 crash=0 immutable=True
DOS INVALID_RATIONAL_STR
REDTM caught=13/13 miss=[]
POISON build=0 leaks=[] live=34 raw_rc=1
AX rc=0 errB=0 warn=False buckets={'[]': 3, 'propext, Quot.sound': 29, 'propext': 2}
```

All 690 leaves were re-signed and mutated on SEC (`secondary_audit_payload`), FR0 (`full_replay=False`), and FR1 (`full_replay=True`): **2,070/2,070 rejects**, `0` survivors, `0` crashes, caller payload restored (`immutable=True`). FR1 rejects inside the secondary pin compare (`verify_s106_sphere_denom_pi.py:476–485`) before Lean is launched. A 4,500-digit rational is rejected by `_RAT_RE` (`verify_s106_sphere_denom_pi.py:35`, `410–414`) as `INVALID_RATIONAL_STR`.

Static rule R01 (`verify_s106_sphere_denom_pi.py:45`) caught all 13 lexer probes: raw `r#"…"#`, guillemets `«…»`, `'\n'`, `s!"…"`, nested `/- /- … -/ -/`, and `sorry` / `axiom` / `unsafe` / `partial` / `opaque` / `native_decide` / `implemented_by` / `extern`. A fake `Init.olean` built successfully (`build=0`). With `LEAN_PATH` and `ELAN_TOOLCHAIN` poisoned, `scrubbed_lean_env()` (`verify_s106_sphere_denom_pi.py:310–312`) leaked none of `LEAN_*`, `ELAN_*`, `LAKE_*`, `LD_*`, `DYLD_*`; scrubbed `verify_lean4_file_live` still verified 34 theorems, while the same source under the poisoned environment exited `rc=1`.

`lean --stdin` on the real file: `rc=0`, stderr 0 bytes, no warning, 34 `#print axioms` lines (`SphereDenomPiOperators.lean:732–765`): **`3 [] + 2 [propext] + 29 [propext, Quot.sound]`**. No `sorryAx`, no `Classical.choice`.

## 4. Independent Decimal recomputation

No import of the bench or oracle. Integer checks over the four Hopf samples `(1,2,3,4)`, `(0,-5,7,1)`, `(9,0,0,2)`, `(-3,8,-1,6)` and rotations `(u,v) ∈ {(1,0),(3,4),(2,-1),(0,1)}`:

- `hopfX²+hopfY²+hopfZ² = (a²+b²+c²+d²)²`
- U(1) rotation scales both the $S^3$ norm-square and `(hopfX, hopfY, hopfZ)` by `u²+v²`

For every `a < 33`, `∑(2i+1) = a²` and `3∑(2i+1)² = a(4a²−1)`. The midpoint deficit versus `4a³` is `1/(4a²)`, so the `a=4` to `a=8` ratio is exactly `4`. For `b < 80`, `3 ∤ 2^b` and `5 ∤ 2^b`. Receipt: `MATH hopf4=True mom=True ratio=4 div=True`.

`N=1024` physics, 30-digit `Decimal`, Machin $\pi$:

```
S2 1.566337e-3 3.498043e-3 RAT 81.5489 27.3489 14.6616 12.1351 0.1853 0.0821 FIB 26.4534 2.7114
S3 z=0 1.674107e-3 8.542838e-4 scale=4.0000 UN 129.2543 462.7889 JAC 1.9091 0.5011 z256=0
```

These match `REPORT.md:48–54` and `REPORT.md:64–68` verbatim. Equal-weight Numerator-$\pi$ and Cartesian box beat the `≥ 3×` gate. `NumPi_SinWeight` at `0.1853×` / `0.0821×` and `NumPi_JacWeight` Poisson at `0.5011×` fail it. `DenomPi_EQ_Hopf_S3` is exact `0` on `1s/2s/2p` at `N=256` and `N=1024`, and the `n=1..3` error scales by `4.0000`. Fibonacci beats sin-weight by `26.4534×` / `2.7114×`. The `PARTIAL` grade is the correct reading of that pole-singularity split (`REPORT.md:42`, `REPORT.md:75–77`).

## 5. Scope parity

`REPORT.md:83` limits the 34 named theorems to `Nat`/`Int` identities and places the 30-digit integrals in the Python bench. The Lean statements agree: Hopf (`SphereDenomPiOperators.lean:682–728`), odd-midpoint moments (`513–597`), and `pow2_not_div_by_{three,five}` (`599–635`). `thin_shell_chebyshev_monotone` (`639–644`) is only “a positive factor preserves `<`”; `REPORT.md:100` states that same inequality and does not claim a concentration theorem. Twelve helper theorems are excluded from the 34, as the report says.

No track file was created, edited, or deleted. SHA-256 of all nine files was unchanged after this run.
