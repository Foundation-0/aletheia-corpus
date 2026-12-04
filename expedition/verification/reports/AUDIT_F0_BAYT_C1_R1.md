# Blinded External R1 Audit Report — `EXP-F0-BAYT-C1-UNIFY` (`studies/f0_bayt_c1_unify/`)

- **Audit ID:** `EXP-F0-BAYT-C1-R1-AUDIT`
- **Date (UTC):** `2026-12-03 22:42Z`
- **Target Study:** `$HOME/Projects/expedition/studies/f0_bayt_c1_unify/` (`15` artifacts + `SHA256SUMS`, `5,557` total lines across study + Lean sources + tests)
- **Law-4 Novelty Tier:** **`N1`** (rigorous typed formalization, sharp algebraic obstructions, and live kernel axiom-tomography audit)
- **Execution Envelope:** CPU / Pure-`Init` Lean `4.36.0` / Exact-$\mathbb{Q}$ only (`CUDA_VISIBLE_DEVICES=""`, `0` GPU calls, `0` public remote pushes)
- **External Reviewer Provenance (`SOP-11` / `H4` ZERO Claude):**
  - Primary attempt: `opencode` (`opencode-go/glm-5.3`) returned `rc=1` in `1.9s` (`HTTP 429 GoUsageLimitError`, monthly Go limit reached).
  - Fallback executed: `vibe` (`mistral-large-4-0`, `--thinking low`, `--read-only` / `--enabled-tools read_file`, `--auto-approve`, `--trust`, `--max-turns 48`, `--time-limit 720`, `PYTHONDONTWRITEBYTECODE=1`) over an isolated `chmod -R a-w` snapshot (`$HOME/.cache/aletheia-snaps/f0_bayt_c1_r1_audit/r1/`, `$0` credits, `0` Claude).
  - External invocation summary: `rc=0`, `109.4s`, `11` assistant text blocks across `58` log entries (`46` tool records), `prompt_sha256: a88c291ce5aceb601eb068e5bea7fb399d7b7d4fdb126a6d06a62da816176163` (`PROMPT_CLEAN=1`, zero model/vendor/tier/CLI/worker names or host paths), `log_sha256: 67845ae5e85fd1fc35c6c8b76cfe2d4e17379163860705dca2fbb9de3777fddf`, saved transcript `$HOME/Projects/expedition/scratch/BLIND_AUDIT_F0_BAYT_C1_R1.md` (`sha256: f32d5453e519de696669cf7a097df76acbe544d62e88f694fa50bc446ef87fd8`, `audit-check` `0` findings).
  - Post-run RO snapshot parity: `POST_RO_SNAP_PARITY_RC=0` (`diff -rq` against `studies/f0_bayt_c1_unify/`), `SNAP_GONE=1`, `PYCACHE=0`.

---

## 1. Verdict

**`PASS`** — **`P0: 0 | P1: 0 | P2: 6`** (0 blocking defects; all mathematical proofs, axiom hygiene, exact-$\mathbb{Q}$ parity, mutation kill rate, R5 falsification controls, and Seed Bridge 3 staged patch replay pass cleanly).

- **External Reviewer Verdict:** `PASS` (`P0: 0 | P1: 0 | P2: 4`)
- **Host Cross-Check Delta:** Confirmed all `4` external `P2` findings and documented `2` additional non-blocking `P2` findings (`P2-5` report-to-code witness/formula drift inside `STAGE1_REPORT.md`, `P2-6` subprocess/IO `GuardError` wrapping).

---

## 2. Deterministic Host Parity Checks

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **Cold Lean `4.36.0` Replay** | Clean temp copy: `lake build -R`, `lake env lean -DwarningAsError=true VerifyAxioms.lean`, `lake env leanchecker --fresh F0BaytC1Unify` & `VerifyAxioms` | **`PASS`** (`RC=0` all 4 commands, `packages = []`, zero `leanOptions`, **`107/107`** `does not depend on any axioms` [`45` `IntRingNorm` + `26` `C1Bridge` + `24` `C2Bridge` + `12` `BaytResonance`]) |
| **AST Purity Scan** | `oracle.py` & `test_oracle.py` AST walk | **`PASS`** (`floats=0`, `float_names=0`, `ast.Div=0`, `asserts=0`) |
| **`3x -I` Bit-Identical Parity** | `-I -B`, `-I -O -B`, `-I -B -W error` on `test_oracle.py`, `oracle.py --test`, `oracle.py` | **`PASS`** (`test_oracle.py`: `9/9` OK; `--test` `12/12` R5: `ae1bd55daf7fcbe00a1bb97aba23d704245a5bf85ac86ccb6f72a708c74aaa32`; static: `1988171531504c39b1b9d9d9a4f1c055ffddc0de6ad326704209e322002fb852`) |
| **Live-Lean Parity** | `CUDA_VISIBLE_DEVICES="" python3 -I -B oracle.py --live-lean --check` | **`PASS`** (bit-identical `STAGE1_VERDICT.json`: `4b3c4cc1209f94acd67a1c49791d06a6b34b7554cb9d491eeea3fdee0cb7e380`) |
| **Mutation Testing** | `aletheia mutate oracle.py --test-cmd "python3 -I -B test_oracle.py" --max-mutants 0` (default & `--guards require`) | **`PASS`** (**`157/157` (`100.0%`)** default & **`157/157` (`100.0%`)** `--guards require`, `survived=0`, `truncated=False`) |
| **Aletheia `audit-check`** | `--scripts oracle.py test_oracle.py --lean-audit --allow-project-import F0BaytC1Unify --safety-scan --include-host-hygiene --strict-ancestors` | **`PASS`** (`0` findings, `16` files, `py=2`, `json=2`, `r4=2/2`, `lean=6/6`, `PYCACHE=0`, `CRLF=0`, `leak_count=0`) |
| **Artifact SHAs** | `sha256sum -c SHA256SUMS` | **`PASS`** (`15/15` OK; `SHA256SUMS` `9c34a460929ab35811ad77a7fdd8217dbb5e33586dac8c77921c02adbed27994`) |
| **Seed Bridge 3 Patch Replay** | Clean temp copy of `$HOME/.cache/f0-continuum-mirror/bayt-al-hikma @ a66b43d1f897` + `patches/bayt_al_hikma_pure_init_upgrade.patch` | **`PASS`** (baseline `S150Pilot1Theorems`: `811` constants, `2` Choice leaks `totalVariation_nonneg`/`._f`; patched `4/4` pkgs `lake build=0`, `VerifyAxioms`/`AxiomAudit -DwarningAsError=0`, `leanchecker --fresh=0`, full-env `114+169+44+810 = 1,137` constants, **`0` Choice leaks**, `0` bad axioms) |

---

## 3. Findings Table (Verified Against Target Files)

| ID | Severity | Location | Technical Mechanism | Minimal Fix |
|---|---|---|---|---|
| **P2-1** | `P2` | `C2Bridge.lean:992-1005` (`c2_fh_p0_idempotent`) | Lean proves $P_0^2 = 2D^2 P_0$ explicitly while $P_+^2 = 2D^2 P_+$ and $P_-^2 = 2D^2 P_-$ idempotence are verified in `oracle.py:662-663` (`C2_FH_IDEMP_PP_FAIL`, `C2_FH_IDEMP_PM_FAIL`) and implied by `c2_fh_resolution_of_identity` + orthogonality/self-adjointness rather than stated as standalone Lean theorems (`README.md:15`, `STAGE1_REPORT.md:22`). | Add `c2_fh_ppos_idempotent` / `c2_fh_pneg_idempotent` in `C2Bridge.lean` or narrow prose to $P_0$ Lean idempotence + oracle $P_\pm$ idempotence. |
| **P2-2** | `P2` | `C1Bridge.lean:716-726` (`c1_nonscalar_krein_ul_lu_split`) | Ground `rfl` witness checking exact diagonal matrices `(66, -83, 16)` vs `(66, -2, -11)` and signs `0 < 16`, `-11 < 0` on `.r2.z`, rather than a general matrix inertia/signature theorem (`STAGE1_REPORT.md:46` summarizes as `n_- = 1` vs `2`). | Reword `STAGE1_REPORT.md:46` to specify the concrete diagonal defect-matrix sign split. |
| **P2-3** | `P2` | `oracle.py:844-936` (`strip_lean_comments`, `validate_lean_dir_static`) | `strip_lean_comments` handles nested `/- ... -/`, `--`, and `"..."` with `\` escapes, but omits Lean raw strings (`r#"..."#`), interpolated strings (`s!"..."`), and char literals; `validate_lean_dir_static` checks `lakefile.toml` for `leanOptions` and regexes `^theorem\s+`, without explicitly scanning `.lean` for `set_option`. Current 6 `.lean` files contain none of these constructs. | Add raw/interpolated string & char states to `strip_lean_comments` and include `set_option` in `FORBIDDEN_LEAN_TOKENS`. |
| **P2-4** | `P2` | `BaytResonance.lean:17-22,237-244` | `bayt_corpus_tomography_accounting` is an `rfl` arithmetic identity (`17+20+21+36=94`, `114+169+44+811=1138`), not a dynamic link to the upstream corpus; additionally, header comments at `L18,L20` still reference `bayt_foster_uniform_kn_cleared_zero` and `bayt_thabit_amicable_product_zero` (omitting `bayt_totalVariation_nonneg_zero`) while `STAGE1_REPORT.md:122` accurately states `7` elevations. | Align `BaytResonance.lean:17-22` header list with the `7` implemented theorems. |
| **P2-5** | `P2` | `STAGE1_REPORT.md:59,72,75,76` vs `oracle.py:47-56,431-434` & `C2Bridge.lean:130-132,1306-1309` | Minor doc-to-code witness/formula discrepancies inside `STAGE1_REPORT.md` (zero verdict/oracle impact): (a) `L75` lists `(6,6,7;11), (3,4,12;13), (2,5,14;15)` whereas `oracle.py:47-56` tests `(1,0,0), (0,1,0), (0,0,1)` + the first 5 quadruples; (b) `L59` writes `B=(1/3,0,2/3,2/3)` vs `oracle.py:433` `(1/3,2/3,2/3,0)`; (c) `L72` states `(s_alpha s_theta c_theta)^2 > 0` whereas `C2Bridge.lean:130-132` proves the sharper hippopede defect `0 < 2 * sa * (D - ca) * (st * st) * ct`; (d) `L76` claims `∀ d ∈ Z, 3 ≠ d^2` for `c2_nonpythagorean_fh_obstruction` whereas `C2Bridge.lean:1306-1309` fixes `D = 2` (`oracle.py` `R5_C2_F3_NONPYTH_K` checks integer non-square `isqrt(3)^2 != 3`). | Update those 4 lines in `STAGE1_REPORT.md` to match the exact implemented witnesses and Lean signatures. |
| **P2-6** | `P2` | `oracle.py:999-1037,1228-1231` | `verify_lean_suite` subprocess calls (`lean`, `lake`, `leanchecker`) and `read_lf_text` on `STAGE1_VERDICT.json` do not wrap `subprocess.TimeoutExpired` / `OSError` / `UnicodeDecodeError` into `GuardError` (error-formatting detail only; `0` impact on verified runs). | Wrap subprocess/IO boundaries in `try ... except (OSError, UnicodeDecodeError, subprocess.SubprocessError)` raising `GuardError`. |

---

## 4. Verification Coverage Summary

1. **Lean `4.36.0` Pure-`Init` Library (`F0BaytC1Unify`):**
   - `IntRingNorm.lean` (`45` thms): Grothendieck `subPair` ring/order axioms + sparse multivariate polynomial normalizer (`zEvalPoly_zNorm`, `zpoly_eq_of_znorm_eq`) — non-vacuous, literal `[]`.
   - `C1Bridge.lean` (`26` thms): `Quat4Z <-> QuatZ` isomorphism (`c1_phi_*`), `c1_comm_w_universal`, Hurwitz composition, Fricke-Cayley Lagrange commutator, `SU(2)` reduction, 4-term associative holonomy scan, `SO(3)` trace/Frobenius, `2x2` Krein conservation / eigen-pairing / broken-PT null-norm (`lam.im ≠ 0`), `3x3` `G_3` defect split, `64/64` tetrahedral $\mathbb{Z}_2$ Bianchi, and `4` non-vacuous obstructions (`c1_nonunit_scale_obstruction`, `c1_split_gl2_nonpos_obstruction`, `c1_split_cf53_strict_neg_witness`, `c1_obtuse_cayley_sign_flip`, `c1_abelian_commutator_vanishes`).
   - `C2Bridge.lean` (`24` thms): `List Int` shift adjoint/isometry/contraction/left-inverse + non-unitarity obstruction, Tusi rotation norm/adjoint + hippopede obstruction, 4-point DFT Parseval, 4D & 16D Walsh-Hadamard self-adjoint involution & Parseval, universal `6x6` Flux-Helicity projector algebra (`resolution_of_identity`, `self_adjoint`, `p0_idempotent`, pairwise orthogonality, `weighted_parseval` over `kx^2+ky^2+kz^2=D^2`), skew-Hadamard & non-Pythagorean `(1,1,1)` obstructions.
   - `BaytResonance.lean` (`12` thms): `TAU`-ladder (`s3_tau_cliff_gap >= 600`, `s3_tau_score_antitone`, `s3_statement_invariance_soundness`, `s3_zero_elevation_gain`), `7` elevated `bayt-al-hikma` zero-axiom theorems (including `bayt_totalVariation_nonneg_zero`), and `bayt_corpus_tomography_accounting`.
   - `VerifyAxioms.lean` (`107` `#print axioms` commands): exact set match with all `107` public theorems (`45+26+24+12`), all printing `does not depend on any axioms` under `-DwarningAsError=true` and `leanchecker --fresh RC=0`.
2. **Exact-$\mathbb{Q}$ Oracle (`oracle.py`) & Test Suite (`test_oracle.py`):**
   - Verified `390,625/390,625` C1 pairs, `SU(2)` witness, `64/64` Bianchi, `4` shift checks, `3` Tusi triples, `200/200` DFT4 vectors, `16/16` Walsh basis vectors, `8/8` Pythagorean `6x6` Flux-Helicity wavevectors, strict-type JSON parity (`reject_duplicate_keys`, `reject_any_float`, `strict_json_eq`, CRLF rejection), `12/12` domain-valid R5 controls, honest static-mode `KG3=false`/`overall_pass=false`, and `157/157 (100.0%)` mutation kill rate.
3. **Seed Bridge 3 Staged Patch & Cross-Repo Pin Grounding:**
   - Verified clean `git apply --check` and full `4/4` Lean package replay on `$HOME/.cache/f0-continuum-mirror/bayt-al-hikma @ a66b43d1f897` (`origin/main`; note `$HOME/Projects/expedition/publish/bayt-al-hikma` local checkout is at `feat/initial-bayt-al-hikma-studies @ 15d48261df82`): structural `induction xs` + `cases rest` replacement in `Topic2ValveKhipu.lean:132` eliminates both private `Classical.choice` leaks (`2 -> 0`, `1,138 -> 1,137` constants, `0` Choice, `0` regression on `t2_valve_bounded_chatter_tv_universal`), and the 3 new `VerifyAxioms.lean` files match all `17/20/21` public theorems exactly. Local read-only anchor commits (`continuum @ 1c9a9efa068b`, `incentre-lattices @ 33ff6da0c52b`, `fractals @ f6cb822d9ac5`) verified on disk with `0` public writes.
