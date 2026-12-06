# Blinded 2-Arch H4 Re-Audit (R2) Report — `studies/ground0-para-polytr/` (`335/335 []` Pure-`Init` Lean `4.36.0`)

- **Audit ID:** `AUDIT-GROUND0-PARA-POLYTR-R2-DEC06`
- **Audit Date (UTC):** `2026-12-06`
- **Auditor Role:** `council-para-polytr-r2` (`#7084`, `SOP-11`, `SOP-17`, `SOP-20`; strict `H4` Zero-Claude; `$0.00` GPU/API spend; target tree untouched read-only)
- **Target Study:** `$HOME/Projects/expedition/studies/ground0-para-polytr/` (`11` files, `10/10 OK` vs `SHA256SUMS` `6529f2765de7550271d4011cf763c09b5d654d61d54a7b07495d54855e17c462`)
- **Prior R1 Audit:** `$HOME/Projects/expedition/verification/reports/AUDIT_GROUND0_PARA_POLYTR_DEC06.md` (`sha256:6234bc6273fde27e85e8acde27e1bf70262a839175ae1a9550105e77808832fe`, `FIX_REQUIRED` `0 | 1 | 9`)
- **Updated Receipt:** `$HOME/Projects/expedition/scratch/GROUND0_PARA_POLYTR_RECEIPT.md` (`sha256:f3c0f1f1bbb2ceb8562d26ad82d6ebb495eae9e553f283e616bbfa0a3493bc89`)
- **Blinded Critiques Transcript:** `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PARA_POLYTR_R2_CRITIQUES.md` (`sha256:31b7ac33f5db7ae8f75f57939b7ea0abbae1c88a21dfaca03b3000fc56bba3b6`)
- **Snapshot Isolation:** Single strict `chmod -R a-w` RO snapshot staged at `$HOME/.cache/aletheia-snaps/para_polytr_r2_audit/r2` (`11` study files + `RECEIPT.md`, `0` mutations possible), deleted post-verdict with **`SNAP_GONE=1`**.

---

## 1. Executive Verdict Summary

| Component / Module | Panel A (`vibe` `mistral-large-4-0`) | Panel B (`hermes` `deepseek/deepseek-v4.1-flash-1017`) | Host Formal & Independent Synthesis | Counts (`P0 \| P1 \| P2`) |
|---|---|---|---|---|
| **`Ground0ParaOptic.lean` (`146/146 []`)** | `PASS` | `PASS` (`P2-5`, `P2-10` notes) | **`PASS` (`0 P0`, `0 P1`, unchanged `f376afb0`)** | `0 \| 0 \| 2` |
| **`Ground0PolyTr.lean` (`104/104 []`)** | `PASS` (`P2-1` note) | `PASS` (`P2-1`, `P2-4` notes) | **`PASS` (`0 P0`, `0 P1`, `R1 P1-1` `P522 Prop 6.12` CLOSED)** | `0 \| 0 \| 3` |
| **`Ground0PCWSCFunctor.lean` (`85/85 []`)** | `PASS` | `PASS` (`P2-2`, `P2-3` notes) | **`PASS` (`0 P0`, `0 P1`)** | `0 \| 0 \| 2` |
| **`verify_para_polytr.py` + `test_para_polytr.py`** | `PASS` | `PASS` (`P2-6..P2-8` notes) | **`PASS` (`0 P0`, `0 P1`, `3x -I` bit-exact, `12/12x3` OK)** | `0 \| 0 \| 1` |
| **Metadata / Receipt / `SHA256SUMS`** | `PASS` (`P2-2` caveat) | `PASS` (`P2-9` note) | **`PASS` (`0 P0`, `0 P1`, `10/10 OK`, `audit-check PASS`)** | `0 \| 0 \| 1` |
| **Combined Overall** | **`PASS` (`0 \| 0 \| 2`)** | **`PASS` (`0 \| 0 \| 10`)** | **`BLINDED_PASS` (`P0: 0 \| P1: 0 \| P2: 9`)** | **`0 \| 0 \| 9`** |

### External Panel Provenance (`H4`: `0` Claude)
1. **Panel A — `vibe` (`mistral-large-4-0`, Western / Mistral):** `ext_worker_run.py --cli vibe --read-only --thinking low --model mistral-large-4-0 --timeout 360 --scope pure-lean`; `rc=0`, `67.9s`, `5` assistant turns, `22/22` completed `file_system.read_file` RO calls across all `12` snapshot files (`0` denied calls), `homing=ORBITING p_fail=0.23 score=+0.55 (0.3ms)`; raw log `vibe.log` (`407,744 B`, `sha256:990bd741c1f8e0b9fae3eabc8fc7028ae4875aacc2cd0019d6f7adbd6dcccc27`), extracted `4,301 B` (`sha256:7a8850f2608f59584dba975f4715583335a5009016505f09a33bf83db0138912`).
2. **Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, Eastern / DeepSeek):** `ext_worker_run.py --cli hermes --read-only --model deepseek/deepseek-v4.1-flash-1017 --timeout 600 --scope pure-lean`; `rc=0`, `235.9s`, `session_id=local-3fe10ca4af1ec1dee0fbefeeebdb7960da9546a3c5715798248a4023b213ed2a`, `homing=ORBITING p_fail=0.22 score=+0.56 (0.3ms)`; log/critique `hermes.log` (`15,871 B`, `sha256:c2d21f375be7fc8fa840d112a31041682da3f253a986a87d8d59f9783e23ea1a`).
3. **Blinded Prompt (`PROMPT_BLIND_AUDIT.md`):** `7,844 B`, `58` lines (`sha256:e6a6d17a4f349fbaa65c5b8c2dd2c4e4901968f6a91731e9ef6a14621be0c553`), `0` vendor/model/tier/CLI/home-path literals (`0` banned hits).

---

## 2. Host Deterministic Verification Matrix (`$0.00`, CPU-Only, Targets Untouched)

| Check | Scope & Command | Observed Result |
|---|---|---|
| **Lean `4.36.0` `lake build`** | Isolated temp copy (`/tmp/ground0_para_polytr_host_r2`), `leanprover/lean4:v4.36.0`, `"packages": []` | **`RC=0` (`13` jobs, `0` errors, `0` warnings)**; source `.lake/` count = **`0`** |
| **Live `#print axioms` Replay** | `lake env lean VerifyAxioms.lean > live_axioms.log` + `diff -u axioms.log live_axioms.log` + AST decl scan | **`335/335` literal `does not depend on any axioms`** (`146` `Ground0ParaOptic` + `104` `Ground0PolyTr` + `85` `Ground0PCWSCFunctor`), **`0` private**, **`0` missing/extra** (`exact_order_match_va=True`, `exact_order_match_log=True`), **`0` `sorry`/`axiom`/`native_decide`/`propext`/`Classical.choice`/`Quot.sound`/`funext`**, **`0 B` stderr**, `diff=0` |
| **Kernel Replay (`leanchecker --fresh`)** | `lake env $HOME/.local/bin/leanchecker --fresh` on all `4` modules | **`4/4 RC=0`** (`Ground0ParaOptic` `49s`, `Ground0PolyTr` `48s`, `Ground0PCWSCFunctor` `47s`, `VerifyAxioms` `51s`; `3m19s` total, temp copy removed post-check) |
| **Clean-Room / AGPL Quarantine** | `import` + grep scan across all `11` study files (`lake-manifest.json` `"packages": []`, `lakefile.toml`) | **Pure-`Init` only** (`0` Mathlib, `0` external packages, `0` references to `AGPL`/`GPL`/external repos) |
| **`SHA256SUMS` Parity** | `sha256sum -c SHA256SUMS` in `$HOME/Projects/expedition/studies/ground0-para-polytr/` | **`10/10 OK`** (`SHA256SUMS` sha256: `6529f2765de7550271d4011cf763c09b5d654d61d54a7b07495d54855e17c462`) |
| **`3x -I` Python Parity (`verify_para_polytr.py`)** | `python3 -I -B`, `-I -O -B`, `-I -B -W error` `verify_para_polytr.py --check` | **`3/3 RC=0`, `0 B` stderr, bit-exact `1,824 B` JSON** (`sha256:b3b45a6b6d1ee19ae6fae6711ae84cbbe488c635954d391078080c25d8e55286`, `overall_pass: true`) |
| **`3x -I` Test Suite (`test_para_polytr.py`)** | `python3 -I -B`, `-I -O -B`, `-I -B -W error` `test_para_polytr.py -v` | **`3/3 RC=0`, `12/12` tests `OK`** (`1` Lean parity + `9` R5 negative controls incl. `ERR_POLYTR_COPROD_MEDIATOR` + AST hygiene gate incl. `ast.AugAssign` `/=` + `3x -I` CLI JSON parity) |
| **`aletheia audit-check` & Hygiene** | `$HOME/.local/bin/aletheia audit-check . --lean-audit --allow-project-import Ground0ParaOptic Ground0PolyTr Ground0PCWSCFunctor --scripts verify_para_polytr.py test_para_polytr.py --safety-scan --include-host-hygiene --strict-ancestors` | **`PASS`** (`11` files, `4/4` Lean clean, `0` Lean findings/notices, `2/2` R4 scripts passed, `0` safety findings, `0` bare asserts, `PYCACHE=0`, `0 .lake/`, `0` `/home/<user>` literals, `0` CRLF) |

---

## 3. R1 Closure Verification & Source Cross-Check

### A. Closure of R1 `P1-1` (`FinPolyTree.coprod` Universal Property — `P522` Prop 6.12) — **CLOSED**
- **`Ground0PolyTr.lean` (`06b3ac23`, `1,839` lines, `104/104 []`, `+17` public theorems verified on source `L719-1144, L1267-1290`):**
  1. **Transport & Pointwise Extensional Equivalence (`L719-850`):** `FinPolyTrHom.cast` transports morphisms along domain/codomain equalities without axiom-introducing type erasure (`finPolyTr_cast_cast` by `subst`/`rfl`). `FinPolyTrHom.ExtEquiv` (`L739-751`) defines recursive pointwise equivalence matching root `PolyHom.Equiv` and `cast`-aligned child continuations, with `finPolyTr_extEquiv_refl`, `finPolyTr_extEquiv_of_equiv`, `finPolyTr_extEquiv_cast_both`, `finPolyTr_extEquiv_symm`, `finPolyTr_extEquiv_trans`, `finPolyTr_cast_comp_id_left`, and `finPolyTr_extEquiv_of_cast_comp_id_left` proved strictly with `[]` axioms (zero `funext`/`propext`).
  2. **Arbitrary-Depth Copairing, Beta-Laws, & Uniqueness (`L852-1144`):** `FinPolyTree.coprodElim α β : FinPolyTrHom (k + 1) (FinPolyTree.coprod p q) r` (`L997-1000`) routes root positions/directions via `FinPoly.coprodElim` and child trees via `treeCoprodElimCont` (`L955-994`). Both beta-laws (`coprodElim_inl` `L1073-1086`, `coprodElim_inr` `L1089-1102`) and extensional uniqueness (`coprodElim_uniq` `L1107-1143`) hold for ALL `k : Nat`, non-vacuously inhabited by `coprodElim_depth2_witness` (`L1270-1290` on `yThenOne + y2Branch -> yThenOne`).
  3. **Python Independent Witness & R5 Control:** `verify_para_polytr.py:488-586, 724-795` (`verify_polytr_coprod_universal`) exhaustively enumerates `10/10` depth-2 pairs (`2` homs to `yThenOne`, `8` homs to `coprod(yThenOne, yThenOne)`) and checks both beta-laws and uniqueness; `test_para_polytr.py:91-94` verifies tampered mediators fail with `ERR_POLYTR_COPROD_MEDIATOR`.

### B. Closure of R1 `P2` Polish Items — **VERIFIED CLOSED**
- **Lean & Receipt Docstring/Scope Alignment:** `Ground0PCWSCFunctor.lean:374-379` (`DriftMetric` Lawvere hemimetric/pseudometric scope), `Ground0PolyTr.lean:1443-1445` (`UTree k` truncation tower), and `Ground0PolyTr.lean:1663-1666` (`OrgCoalition.feedback` pre-step delay latch + `Inv ∘ fst`) align with `RECEIPT.md:27, 34, 35, 40`.
- **Python Verifier & Test Hardening:** `verify_para_polytr.py:100-106` adds `mat_add` row/col shape checks; `L169-179, L1101-1104` instantiate `3` distinct `ParaLens` witnesses (`lin1`, `lin2`, `lin3`); `L905-922` verifies depth-2 Theorem 8.21 `16/16` exact `curry`/`uncurry` roundtrips alongside depth-1 cardinality (`1440`); `L999-1003` computes `k_max`/`e_max` dynamically via `max()`; `test_para_polytr.py:126-127, 131-145` checks `ast.AugAssign` `/=` and runs all `3` isolated CLI modes (`-I -B`, `-I -O -B`, `-I -B -W error`).

### C. Remaining Modules (Spot-Verified Sound & Unregressed)
- `Ground0ParaOptic.lean` (`f376afb0`, `1,701` lines, `146/146 []`): bitwise identical to R1; `ZDiff`/`QPair` (`den > 0`), `intNullProj`/`matNullProj`, `Optic`/`ParaLens`, `gd_quadratic_strict_descent`, `S_M ⊠` Nash (`PD`, `Coord`, `Matching Pennies`), and `pcwscLayerLens` + `gd_a` + `2x3` witness remain sound.
- `Ground0PCWSCFunctor.lean` (`063dcd61`, `1,299` lines, `85/85 []`): `QNonNeg`, $L$-layer chain functor, `telescopic_eq_closedDrift` (`217/240 <= 1`), constructive fraction-free Gaussian elimination (`exists_nonzero_nullvec_of_rows_lt_cols`), and both `OVERFIT_OBSTRUCTION` duality directions (`Ncal < K` vs `FullRankCalCert`, `91809 >= 101`) remain sound.

---

## 4. Adjudicated Findings List (R2)

### Blocking `P0` — None (`0`)
Zero soundness defects, zero vacuous headline theorems, zero `sorry`/disallowed axioms, zero Mathlib/AGPL contamination, and zero Python parity or safety-scan failures.

### Blocking `P1` — None (`0`)
R1 `P1-1` is completely closed across `Ground0PolyTr.lean`, `VerifyAxioms.lean`/`axioms.log`, `verify_para_polytr.py`, `test_para_polytr.py`, and `GROUND0_PARA_POLYTR_RECEIPT.md`.

### Non-Blocking `P2` Scoped Observations — `9`
1. **`P2-1` (Panels A `P2-1` + B `P2-1`, carried R1 `P2-3`):** `rem720_no_trace_preserving_product_exists` (`Ground0PolyTr.lean:1319-1334`) conditions on the strong retention hypothesis `hpreserve` (non-vacuously satisfied by `traceProd` + `traceProdSnd`, though no standalone lemma states `traceProd` satisfies `hpreserve`), and still discards two unused `RootEquiv` conjuncts in `huniv`.
2. **`P2-2` (Panel B `P2-2`, carried R1 `P2-1`):** `DriftMetric` / `LayerContract` (`Ground0PCWSCFunctor.lean:376-395, 512-531`) remain hypothesis-carrying and uninstantiated on a concrete `(W0, delta)` layer (`LayerContract.err` is uniform in `x`, whereas `P_null(M_g ⊙ ΔW)·x` grows linearly in `x`); `RECEIPT.md:40` discloses `LayerContract` as a hypothesis structure.
3. **`P2-3` (Panel B `P2-3`):** `CompiledLayer.org` (`Ground0PCWSCFunctor.lean:229-235, 267-273`) bundles an `OrgCoalition Nat (homPoly 2 2) (homPoly 2 2)` and evolves `chainOrgStep` independently of `(W0, delta)` and `spec` (honest in the docstring).
4. **`P2-4` (Panel B `P2-4`, carried R1 `P2-2`):** `UTree k` (`Ground0PolyTr.lean:1443-1614`) establishes Theorem 8.21 at every finite depth `k : Nat` without truncation maps `UTree (k+1) -> UTree k`, inverse limit `lim_k UTree k`, or right-variable naturality (`RECEIPT.md:34` explicitly states this).
5. **`P2-5` (Panel B `P2-5`, carried R1 `P2-4`):** `Optic` / `ParaLens` bicategorical laws (`Ground0ParaOptic.lean:1052-1260`) hold definitionally (`rfl`) on the concrete model (`Optic` checks `.2` output + `bwd` without `Optic.reparam` unitors).
6. **`P2-6` (Panel B `P2-10`, carried R1 `P2-5` + `P2-6`):** `pcwsc_fwd_benign_invariant` / `pcwsc_two_layer_*` (`Ground0ParaOptic.lean:1583-1652`) permit `g = 0` (`RECEIPT.md:27` notes this), `pcwsc_bwd_param_benign_orth` holds by construction of `matNullProj`, `pcwsc_gd_preserves_benign_fwd` does not require `horth`, and `gd_quadratic_strict_descent` (`L1331-1339`) contracts scaled `r'/d`.
7. **`P2-7` (Carried R1 `P2-7` + `P2-8`):** `org_feedback_preserves_inv` (`Ground0PolyTr.lean:1699-1705`) tracks `Inv ∘ fst` on `S` leaving the latched `Fin f.nPos` coordinate unconstrained, and `org_unit_recovers_polyHom_rl` (`L1753-1755`) proves equivalence via `orgUnitToPolyHom` projection.
8. **`P2-8` (Panel B `P2-6..P2-8`):** Minor `verify_para_polytr.py` defensive polish: `main()` (`L1137`) discards `parser.parse_args(argv)` and sets `"overall_pass": True` (`L1122`) literally after `check_cond`s pass; `verify_obstruction_duality` (`L1067-1070`) hardcodes a 2-row `delta_w` / `[0, 0]` and raises `ERR_NULLSPACE_FULL_RANK_IMPOSSIBLE` for `m >= k_dim`; `tree_curry` (`L659-673`) relies on the valid-hom loop invariant for `p_dir_cnt` and `hom_idx[f_key]` lookup.
9. **`P2-9` (Panels A `P2-2` + B `P2-9`):** `SHA256SUMS` covers the `10` core study files (excluding `GROUND0_PARA_POLYTR_RECEIPT.md` in `scratch/` and `SHA256SUMS` itself; Panel A `P2-2` noted RO non-execution of `lake build`/`sha256sum`, which host checks independently verified).

---

## 5. Final Sign-Off Disposition

- **Verdict:** **`BLINDED_PASS` (`P0: 0 | P1: 0 | P2: 9`)**
- **Verified Clean Baseline:** `335/335` literal `[]` Pure-`Init` Lean `4.36.0` theorems (`146` `Ground0ParaOptic` + `104` `Ground0PolyTr` + `85` `Ground0PCWSCFunctor`), `lake build RC=0` (`13` jobs, `0` warnings), `4/4` `leanchecker --fresh RC=0` (`3m19s`), `0` Mathlib/AGPL deps (`"packages": []`), `SHA256SUMS` `10/10 OK` (`6529f276`), `3x -I` bit-exact Python verifier (`b3b45a6b`, `1,824 B`) + `12/12x3` tests (`9` R5 negative controls), `aletheia audit-check PASS`, `PYCACHE=0`, `0 .lake/`, `0` `/home/<user>` literals, and **`SNAP_GONE=1`**.
