# `PREREG_Q129_ARM4_GL` (`Track S261 / EXP-Q129`) — Arm 4 Pure-`Init` Lean 4.36.0 `GLGaugeTheory` Formalization Addendum

- **Track / Experiment / Arm ID:** `Track S261` / `EXP-Q129` / `arm4_gl_gauge_theory` (`GLGaugeTheory`)
- **Governance Status (`SOP-12` / `Law 4`):** Per-arm traceability addendum staged during Round-1 audit remediation (`P2-13` of `verification/reports/AUDIT_S261_Q129_ARM4_R1.md`, `sha256:3ce1c31b5c9293ac110a5c49ad4576726ca04a771cb0ce68c055ff46fd016dce`). Sealed parent anchors `../PREREG_Q129.md` and `../PRIOR_ART_AND_GAP_AUDIT_Q129.md` remain **strictly read-only and untouched**.
- **Novelty Accounting (`Law 4`):** **`N0`** (strictly locked at `N0`; honest formalization & obstruction boundary verification only; does NOT authorize any alphaXiv paper submission under `PREREG_Q129.md §4.4`).
- **Execution Constraint:** Strictly **`CPU_ONLY`** (`0` GPU launches, `0` model weights, `0` `.lake` / `__pycache__` / ELF / symlink / CRLF leftovers in `expedition/`).

---

## 1. Read-Only Sealed Parent Anchors

| Parent Anchor (`$HOME`-Rooted Path) | Verified SHA-256 | Status |
| :--- | :--- | :--- |
| `$HOME/Projects/expedition/track-s261-transverse-interpretability/PREREG_Q129.md` | `6bde60c6e17cd03fa931ae68c4a3d83d4daf5486a6bfb2636e43e8b9e30b0d55` | Read-only, untouched |
| `$HOME/Projects/expedition/track-s261-transverse-interpretability/PRIOR_ART_AND_GAP_AUDIT_Q129.md` | `d808ca3bb43ca40b9ecb4627f09f6b9ba730d643e8213b815bca1d0c4ee8518c` | Read-only, untouched |

---

## 2. Scope Mapping from `PREREG_Q129.md §4.4` to `arm4_gl_gauge_theory/`

`PREREG_Q129.md §4.4` defined `arm4_boundaries_and_pub_gate/` (`KG_4_1..KG_4_3`) covering adversarial identifiability boundaries and the track-wide paper Go/No-Go gate. Following the Arm 3B/3C/3D bridge experiments and prior-art synthesis (Karkada et al., `arXiv:2602.15029v3`, ICML 2026; Michaud et al., `https://simplex.pub/character-counts/`; Ray et al., `https://belief-updates.pub/nonergodic-geometry/`; Cheng et al., *Plato's Key*), `arm4_gl_gauge_theory/` instantiates the **Pure-`Init` Lean `4.36.0` formalization of the `GL(d)` gauge obstruction, Hankel linear-realization rank lower bounds, and Kronecker `Fourier x Walsh` spectral diagonalization** targeting standalone Wave C formalization verification (`Moissanite-Labs/transverse-interp` and `Foundation-0/ground0`).

- **Explicit Go/No-Go Separation:** Passing `arm4_gl_gauge_theory` (`KG_4_1..KG_4_5`) certifies the standalone Lean formalization and exact-`Q` verifier ONLY. Track-wide alphaXiv paper authorization (`PREREG_Q129.md §4.4 KG_4_2`) remains strictly independent (`upload_authorized = false`).

---

## 3. Formal Kill Gates (`KG_4_1..KG_4_5`)

| Kill Gate | Scope | Exact Pass Requirement |
| :--- | :--- | :--- |
| `KG_4_1_live_pure_init_lean_axioms` | `in_script` (live mode) | Isolated `/tmp` `lake build` (`RC=0`, `packages=[]`, Lean `4.36.0`, `0` Mathlib) + `lake env lean VerifyAxioms.lean` (`RC=0`) covering 100% of explicit public source declarations (`315/315`) with axioms strictly `<= [propext, Quot.sound]` (`0` `Classical.choice`, `0` `sorryAx`, `0` `ofReduceBool`/`trustCompiler`). Static-only runs MUST set `UNVERIFIED_STATIC_ONLY`, `overall_pass=false`, and exit nonzero (`1`). |
| `KG_4_2_bilinear_gl_gauge_procrustes_mknn` | `in_script` | Formalized in `BilinearGLGaugeObstruction.lean` and cross-checked in exact `Fraction`/`Int`: `GL(d)` dual readout invariance, asymmetric indefinite Gram obstruction, diagonal balance collapse, scaled `O(d)` Procrustes lower bound `2||sR - A||_F^2 >= (sigma_p - sigma_q)^2` vs. zero-error oblique/whitened quotient recovery, and isotropic 1-NN inversion (mKNN mechanism witness) vs. readout-pullback separation. |
| `KG_4_3_vandermonde_periodic_hankel_rank` | `in_script` | Formalized in `HankelRankLowerBound.lean` and cross-checked in exact `Fraction`/`Int`: constructive zero-choice rank-nullity left-kernel theorem, factor dimension lower bound `m <= d`, Vandermonde/exponential Hankel lower bound vs. repeated-node `rank <= 1` sharpness boundary (exact rank `1` whenever `m >= 1` and total weight `!= 0`, including `lam = 0`, and rank `0` iff `m = 0` or total weight `= 0`), periodic mod-`P` lower bound, and direct-sum `P = 4 oplus P = 8 -> d >= 12`. |
| `KG_4_4_kronecker_fourier_walsh_thm5` | `in_script` | Formalized in `KroneckerWalshSpectral.lean` and cross-checked in exact `Fraction`/`Int`: arbitrary-dimension Walsh orthogonality/inversion/Parseval, binary-spin factorization, Kronecker `Fourier x Walsh` orthogonality & Parseval, combined PMI eigenvector diagonalization, and full `Fourier_4 x Walsh_d` eigenbasis instantiation verified on non-singular `circ4(5, 2, 1)` (`7` nonzero principal modes + `25` exact zero cross/higher-order modes). |
| `KG_4_5_r5_controls_and_hygiene` | `in_script_plus_external_cli_gates_required` | `4/4` domain-valid scientific boundary controls (`R5_S1..R5_S4`), full negative/tamper R5 suite (`--test`), `O_NOFOLLOW` ancestor walk + pre/post `fstat` (`st_ino`, `st_dev`, `st_size`, `st_mtime_ns`), strict JSON, `0` `ast.Div` / float / banned calls in AST audit, `0` `.lake`/`__pycache__`/ELF/CRLF/symlinks/leaks; external `3x -I` bit-identical parity and `audit-check --lean-audit --strict-ancestors --safety-scan --include-host-hygiene` required. |

---

## 4. Anchor Modes (`expedition` vs. `standalone`)

- **`expedition` mode (default when both parent anchors exist, or forced via `--require-expedition-anchors`):** Verifies `../PREREG_Q129.md` (`6bde60c6...`), `../PRIOR_ART_AND_GAP_AUDIT_Q129.md` (`d808ca3b...`), and records `PREREG_Q129_ARM4_GL.md` SHA-256 fail-closed. Missing one parent anchor when the other exists always fails closed (`PREREG_ANCHOR_PARTIAL`).
- **`standalone` mode (explicit `--standalone` or auto-detected when neither parent expedition file exists and `--require-expedition-anchors` is unset):** Verifies the self-contained package (`lean/`, `verify_gl_gauge.py`, `LICENSE`, `README.md`), explicitly disclosing `"anchor_mode": "standalone"` and `"parent_anchors_verified": false` in `STAGE1_VERDICT.json` and `STAGE1_REPORT.md`.
