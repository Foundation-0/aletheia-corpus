# Forensic Timeline: physics0#31 (-0.88336) to physics0#33 (exact 2^82 certificate)

Internal audit trail. Every fact below is copied from the primary artifacts on disk in this
directory: `OPUS09_HUBBARD_BEAT_HAN_REPORT.md`, `PHYSICS0_HUBBARD_PR_RECEIPT.md`, `R4.txt`,
`lean_receipt.txt`, `SHA256SUMS`. Nothing is reconstructed from memory.

## 0. Starting point

- Prior certified bound, physics0#31: `e >= -5521/6250 = -0.88336`, exact rational. Its commit
  SHA is not recorded in the local artifacts; see the physics0 repository, pull request 31.
- External target: Han 2020, `K = 7` numerical SDP bound `-0.867` (arXiv:2006.06002, Table 2).
  Han's `K = infinity` entry `-0.77(3)` is an extrapolation, not a bound; DMET `-0.749(7)` is
  a numerical estimate.

## 1. Certificate search and construction (2026-12-29, source session)

- Search programs under `search/` (`ipm.cpp`, `sf.cpp`, `mom.cpp`, `elim.cpp`, `final.py`,
  `mklean.py`) produced `cert_main80.json.gz`.
- Certificate structure (from `R4.txt` stdout): 80 seed operators; 10 blocks (A1:80, A2:36,
  B1:69, B2:45, E:114 in each of two sectors), each an `L L^T` with positive pivots; 51840
  operator products and 909 Ward identities re-derived from the CAR; 5472 operator classes,
  5339 carrying a rounding residual; total residual charge 0.000000009511649664;
  `mu = 1.827396488603`.
- Resulting exact bound: `B = -4178090731359259806605745 / 4835703278458516698824704`
  (denominator `2^82`) `= -0.864008912616969980...`.

## 2. Lean formalization and the residual-bound fix

- As first written, the Lean sources stated `-4178091275520923633498761/2^82 = -0.864009025...`,
  about 1.1e-7 below the Python value, because every rounding residual was charged with the
  uniform bound `8*2^7` while the Python verifier uses `2^p` for an operator with `p` pairs.
- Fix: `State.wb_abs`, `Bound.cv_bound`, `Bound.rest_le`, `Bound.final_sound` and the checker
  functions `cw`, `tailAbs`, `final` now use the length-dependent bound `8*2^p`. Certificate
  data unchanged (regenerating `Hubbard/Data/*` from `cert_main80.json.gz` gives byte-identical
  files). `Hubbard.lean`, which had never compiled, received explicit types on its composition
  steps. After the fix the Lean value equals the Python value exactly.

## 3. Kernel verification (Lean 4.37.1, `import Init` only)

Theorems (namespace `Hubbard`), each depending only on `propext, Classical.choice, Quot.sound`:

- `energy_exact`: `EnergyBound 4178090731359259806605745 4835703278458516698824704`
- `energy_ge_exact`: `-4178090731359259806605745 <= 4835703278458516698824704 * S.w M.ham`
- `energy_ge_decimal`: `-864008912617 <= 1000000000000 * S.w M.ham`
- `energy_ge`: `-86401 <= 100000 * S.w M.ham`
- `energy_gt_han`: `-867 < 1000 * S.w M.ham`
- `Cert.run_sound`: an accepted certificate implies its bound, whatever the data are.

No `sorryAx`, no `Lean.ofReduceBool`, no `native_decide` on any of the six.

Kernel evaluation: `decide +kernel` over 16 pair segments, one Ward segment, one symmetry
segment and the final comparison; the end state of each segment is the start state of the next.

Timings, source session (`lean_receipt.txt`; 8 GiB cap, no swap, serialized via the shared
`lean.lock`, `LEAN_NUM_THREADS=4`, from a clean `lean/` with no `.lake`):

| step | rc | wall | peak |
|---|---|---|---|
| `lake build Hubbard`, empty build dir, 101 jobs | 0 | 57.3s, 0 warnings | 3319 MiB whole job |
| `lake env leanchecker --fresh Hubbard` | 0 | 166.0s, silent | 1628 MiB |
| `#print axioms` check | 0 | 0.3s | 314 MiB |
| `lake env lean dev/Neg.lean` | 0 | 17.0s | 3104 MiB |

Negative controls: 6/6 corrupted statements evaluate to `false` (`neg_claim` depends on no
axioms; `neg_segment` on `propext, Classical.choice`). Corruptions include a claim improved by
one unit of the numerator, a segment with the wrong start or end state, and the Ward identities
left out. `leanchecker --help` / `--version` were never run (known CLI crash on this toolchain).

## 4. Independent exact Python verification (`R4.txt`, Python 3.14.8, 2026-12-29 21:02:42 CST)

- `verify_hubbard_doped_beat_han.py`: standard library only, integers and `Fraction`, no
  `assert`, no float literal, no use of `float`; failures raise `RuntimeError`, exit code 1.
- Three runs, all rc=0, 0-byte stderr, byte-identical stdout sha256
  `2734cb4d067c97753bbdd7b51272f9d1a25b70b4189158faaccaeb4190b17654`:
  `python3 -I -B` 54s; `python3 -I -O -B` 51s; `python3 -I -B -W error` 51s.
- 63/63 mutations rejected. The Seed-12 case had been a no-op (its pair `(-3,-1)→(-3,-1)` is
  its own reversal); the suite now reverses seed 15, the first seed whose pair is not symmetric,
  and that is rejected.
- 4 corrupted inputs rejected rc=1 with 0-byte stderr: Lunit factor entry +1, a float in the
  certificate, wrong density, missing file.
- The bound lies below two rigorous small-cluster upper bounds, -0.4556 and -0.5508.

## 5. Ship to physics0#33 (staging clone + independent fresh-clone verification)

- PR: `https://github.com/Foundation-0/physics0/pull/33`, branch
  `feat/doped-2d-hubbard-u8-n78-exact-bound`, commit
  `6b708ac5173b508921665cb25b9deaa5c5dec4d0`, 61 files, study dir
  `studies/doped-2d-hubbard-u8-n78-exact-bound/`.
- `sha256sum -c SHA256SUMS`: 60/60 OK in the staging clone and 60/60 OK in an independent
  fresh clone of the pushed branch (the source-directory manifest has 55 entries).
- Clean-clone re-verification (recorded in `PHYSICS0_HUBBARD_PR_RECEIPT.md`): `lake build
  Hubbard` rc=0, 62s, 0 warnings; `leanchecker --fresh` rc=0, 148s; `dev/Neg.lean` rc=0, 18s,
  6/6 false; `python3 -I -B` rerun rc=0, 0-byte stderr, stdout sha256 `2734cb4d...` (exact
  match; that receipt records walls of 18s/17s/17s for its three parity runs, against the
  54s/51s/51s recorded in `R4.txt` for the source-session runs).
- apros gate (`verify_apros_gate.py --dupes --strict`): study `README.md` PASS 0 failures /
  0 warnings; staged PR body PASS 0/0; live PR body re-fetched PASS 0/0.
- Staging clones deleted after verification; source artifacts read-only throughout.

## 6. File hashes

Full values for the two headline artifacts (from `R4.txt`); remaining 48 Lean modules and
support files are pinned in `SHA256SUMS` (first 16 hex shown here, full values on disk):

| artifact | sha256 |
|---|---|
| `cert_main80.json.gz` | `aa97271409177c22a568792f333e13ff6ed54a8837f3822946ec0876bb291a26` |
| certificate JSON (decompressed) | `4296f625f44735f6dc39d3c380c366c0904da8ef8998114a3d97698f15f4e3df` |
| `verify_hubbard_doped_beat_han.py` | `b8651f94897990018c59e52c0b1cd2ad174d075738e860c3ee5b49daa08e5fa7` |
| verifier stdout (all parity runs) | `2734cb4d067c97753bbdd7b51272f9d1a25b70b4189158faaccaeb4190b17654` |
| `lean/lakefile.toml` | `57d424015d6a8e40...` |
| `lean/lean-toolchain` | `8fb7c58358b1b6d4...` |
| `lean/Hubbard.lean` | `c2c9db1bfbcf1c9b...` |
| `lean_receipt.txt` | `ccdf165f17100623...` |
| `R4.txt` | `123f1b77aff92f2c...` |

## 7. Known false positive (benign, recorded for the audit)

The mandated forbidden-ID grep flags the binary `cert_main80.json.gz` ("binary file matches").
Root cause: the three ASCII bytes `43 53 2d` occur by chance at byte offset 130619 inside the
deflate-compressed stream (surrounding bytes `37 43 53 2d a4 03 dc 69`, high entropy). The
decompressed JSON (sha256 `4296f625...`) scans completely clean. The gz was kept byte-identical
on purpose: the verifier prints the gz sha256 into its stdout, so the recorded stdout hash
`2734cb4d...` pins the gz bytes; recompressing would have broken both the certificate hash
`aa972714...` and the required stdout hash. No content leak exists.

## 8. Scope limits carried into every external claim

1. Lean does not prove that the thermodynamic-limit ground-state energy per site at density
   7/8 equals the infimum over translation-invariant states of that density (standard averaging
   argument).
2. Existence of the CAR algebra and state is textbook; the theorems are universally quantified.
3. `leanchecker` replays every declaration with Lean's own kernel, including big-number
   arithmetic; it is not a second implementation. The independent check is the Python verifier.
4. No "world record" claim: Anderson-type ED bounds from larger clusters were not exhaustively
   audited. Supported wording: "improves on Han's `K = 7` bound, with an exact, machine-checked
   certificate".
