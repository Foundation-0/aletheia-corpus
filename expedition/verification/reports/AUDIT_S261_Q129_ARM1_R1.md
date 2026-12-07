# Blinded External Audit Report — Track S261 / EXP-Q129 Arm 1 (Round 1)

- **Target:** `track-s261-transverse-interpretability/arm1_smooth_dag_theory/` + `PREREG_Q129.md` + `PRIOR_ART_AND_GAP_AUDIT_Q129.md`
- **Audit Round:** `R1` (Independent Blinded External Audit, `SOP-11`)
- **Timestamp (UTC):** `2026-12-02T12:29:12Z`
- **Auditor Harness / Model:** `muse` / `muse-wonder-full-1.0` (invoked via `ext_worker_run.py --cli muse --model muse-wonder-full-1.0 --scope pure-lean --timeout 1200`, `rc=0`, `elapsed=298.2s`, `8` model calls, `29` read-only tool calls: `22 read_file + 7 search`, `0` shell/write/workflow calls, read-only isolated snapshot `chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`, 100% blinded prompt with `0` model/vendor/tier/CLI names)
- **Audit Verdict:** **`CONDITIONAL`** (`P0: 0 | P1: 1 | P2: 5`)

## 1. Audited Snapshot SHA-256 Manifest (14 Files)

| File | SHA-256 |
| :--- | :--- |
| `PREREG_Q129.md` | `6bde60c6e17cd03fa931ae68c4a3d83d4daf5486a6bfb2636e43e8b9e30b0d55` |
| `PRIOR_ART_AND_GAP_AUDIT_Q129.md` | `d808ca3bb43ca40b9ecb4627f09f6b9ba730d643e8213b815bca1d0c4ee8518c` |
| `arm1_smooth_dag_theory/STAGE1_REPORT.md` | `2687c63ee7120f71d168675f2ed86cf834fb42f940144c776ca26c6637ebad42` |
| `arm1_smooth_dag_theory/STAGE1_VERDICT.json` | `5c87c916240a92767ab64c7ab488e788a05f18b96d1778b631d47817803e027e` |
| `arm1_smooth_dag_theory/arm1_verify.py` | `03c3320505ae28705f4222d935e3b5f3cd13fdb67d36ba1fb5382bc863febe96` |
| `arm1_smooth_dag_theory/lean/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `arm1_smooth_dag_theory/lean/lakefile.toml` | `05976f7706e6237e3b893897157d45125a42bbb371254208a184bb18329099b0` |
| `arm1_smooth_dag_theory/lean/lake-manifest.json` | `dbc9eeb06927a1d32ef1804b7869a2141449b1d22ca9325fd500251479d8de0b` |
| `arm1_smooth_dag_theory/lean/TransverseDAG.lean` | `131f22f250a9116bc545f1f099f74b00d636dada7d85b00fe5dc24b225bdbbb9` |
| `arm1_smooth_dag_theory/lean/VerifyAxioms.lean` | `122c045530ffc1ad12aded3c466f58240ed1176571d3b3429da8950c7fcd376d` |
| `arm1_smooth_dag_theory/lean/TransverseDAG/FieldQ.lean` | `ec8e62f906a87e329a024420a9d88a4d033bbfb179020c89bbec61615e64a4bc` |
| `arm1_smooth_dag_theory/lean/TransverseDAG/DirectedDAGCumulant.lean` | `d39d40c45d5bf02c2d49ceadafddc75d074b9ca7016a04e732321cc16c891be5` |
| `arm1_smooth_dag_theory/lean/TransverseDAG/BilinearCurl.lean` | `ee5a48fb1f54fab5582eb503829f7c81fda4fc9fe149dda2df6e451c68bd6452` |
| `arm1_smooth_dag_theory/lean/TransverseDAG/GaugeObstructions.lean` | `42f66913d8f5f5e7a81f4ed721599722aa433c1ec83e628501b618c4491bdd51` |

## 2. Independent Router Local Execution Receipts

- **Workspace Hygiene (`arm1_smooth_dag_theory/`):** `LAKE=0`, `PYC=0`, `ELF=0`, `CRLF=0`, `SYMLINKS=0`.
- **Isolated Live Lean 4.36.0 Build & `#print axioms` Replay (fresh temporary copy):**
  - `lean --version`: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
  - `lake build`: **PASS** (`RC=0`, `Build completed successfully (12 jobs).`)
  - `lake-manifest.json`: `packages=[]`
  - `lake env lean VerifyAxioms.lean`: **PASS** (`RC=0`, `189` declarations printed: `149` zero-axiom, `6` `[propext]`, `34` `[propext, Quot.sound]`; **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.ofReduceNat`, `0` `Lean.trustCompiler`**).
- **`3x -I` R4 Parity (`arm1_verify.py --check`):**
  - `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`: **3/3 PASS** (`RC=0`), byte-for-byte identical output (`overall_stage1_pass=true`, `KG_1_1..KG_1_4=true`, `KG_1_5_in_script_hygiene=true`, `lean_decls=189`, `report_sha256=2687c63ee7120f71d168675f2ed86cf834fb42f940144c776ca26c6637ebad42`, `verdict_sha256=5c87c916240a92767ab64c7ab488e788a05f18b96d1778b631d47817803e027e`).
- **Tamper & R5 Test Suite (`python3 -I -B arm1_verify.py --test`):**
  - **PASS** (`RC=0`: `adversarial_tamper_controls_passed=11`, `scientific_r5_controls_passed=6`, `status=PASS`).
- **Deterministic Static & Safety Verifier (`aletheia audit-check`):**
  - `arm1_smooth_dag_theory/` with `--safety-scan --include-host-hygiene --strict-ancestors --lean-audit --allow-project-import TransverseDAG`: **PASS** (`files_scanned=12`, `lean_files_checked=6`, `lean_findings_count=0`, `safety_findings_count=0`, `leak_count=0`, `bare_assert_count=0`, `pycache_count=0`, `crlf_count=0`, `ancestor_permission_findings_count=0`).
- **Router Source Cross-Check of External Findings:**
  - Directly verified `[P1-1]` (`arm1_verify.py:103-127, 756-770, 833-879, 1001-1005`), `[P2-1]` (`arm1_verify.py:706-753`), `[P2-2]` (`arm1_verify.py:152-176, 197-222`), `[P2-3]` (`DirectedDAGCumulant.lean:269-346`, `BilinearCurl.lean:133-145, 242`, `GaugeObstructions.lean:266-273`), `[P2-4]` (`arm1_verify.py:1302-1312, 1773-1777, 2162-2166`, `GaugeObstructions.lean:407-412`), and `[P2-5]` (`arm1_verify.py:54-55, 2228, 2243`) against the source files.

---

## 3. Blinded External Auditor Report (`muse / muse-wonder-full-1.0`)

VERDICT: CONDITIONAL
P0: 0 | P1: 1 | P2: 5

Independent read-only source audit of all 14 manifest files completed. No P0 soundness break was found in the current tree: the Lean kernel proofs, exact-`Fraction` twin, and `Decimal(96)` FD cross-checks are mathematically sound and consistent with the supplied isolated execution receipts (Lean 4.36.0 build/axiom replay, 3x `--check` parity, `--test` 6+11, external `audit-check`). One P1 verifier-hardening defect (latent Lean-gate bypass, not exploited in the current tree) and five P2 defects require the conditional verdict.

## 1. Enumerated Defects

**P0: None.** No `sorry`/`Classical.choice`-dependent proof, vacuous core theorem, hidden `float` in exact/high-precision paths, or false `KG_1_*` pass was found in the audited sources.

### [P1-1] Lean declaration-extraction + forbidden-scan bypass hides whole declarations from axiom audit
- **Location:** `arm1_smooth_dag_theory/arm1_verify.py:103-127` (`FORBIDDEN_LEAN_TOKENS`, `FORBIDDEN_LEAN_LINE_PREFIXES`), `arm1_smooth_dag_theory/arm1_verify.py:756-770` (`extract_public_lean_decls`), `arm1_smooth_dag_theory/arm1_verify.py:833-879` (`static_audit_lean_tree` prefix/import/coverage logic), `arm1_smooth_dag_theory/arm1_verify.py:1001-1005` (live set equality).
- **Mechanism / evidence:** Extraction regex `^(?:structure|inductive|def|abbrev|theorem|lemma)\s+...` (`arm1_verify.py:760-762`) only matches unindented, unmodified declarations at column 0. All of the following compile in Lean 4.36 yet are invisible to extraction, absent from both sides of the `set(printed)==public_set` check (`arm1_verify.py:874-879`), and therefore never `#print axioms`-checked: `partial def`, `noncomputable def`, `private theorem/def`, `protected theorem/def`, same-line attribute `@[...] theorem`, and space-indented declarations. The forbidden lists compound this: `Classical`, `native_decide`, `partial`, `extern`, `implemented_by`, `noncomputable`, `private`, `protected` are not banned at all; `axiom` is only banned as the literal prefix `"axiom "` and imports only as `"import "`/`"import Mathlib"`, so tab forms (`axiom\tfoo`, `import\tMathlib`) evade both the prefix scan and the import whitelist (`arm1_verify.py:838-851`). Concrete bypass: adding `noncomputable def evil : Nat := Classical.choice ⟨0⟩` or `axiom<TAB>evil : False` to any module passes `static_audit_lean_tree`, `lake build`, and live coverage equality while introducing an unaudited axiom-dependent declaration. Related overstatement: auto-generated declarations (structure constructors/projections for `OrderedCharZeroField`/`QFrac`/`DirectedEdge`/`FiniteDAG`/`MlpNeuron`/`GatedNeuron`, `SPNeuralDAG` constructors/recursors) are likewise never extracted or printed, so "`189/189` public declarations" (`STAGE1_REPORT.md:28`, `VerifyAxioms.lean:4-5`) means 189/189 *regex-extracted explicit* declarations, not 100% of the Lean environment. The auto-generated subset is low-risk (kernel-generated, no independent proof content in this tree); the modifier/tab subset is the P1.
- **Current-tree impact:** None exploited. Search of `lean/` finds zero `partial`/`noncomputable`/`private`/`protected`/`native_decide`/`extern` code (hits are comments only, stripped before scanning), zero string literals, and all 189 explicit declarations at column 0; external `--lean-audit` receipt (0 findings) independently corroborates. The defect invalidates reliance on `arm1_verify.py` *alone* as a tamper-proof KG_1_1 gate, not the current artifacts.
- **Minimal fix:** Ban as tokens/prefixes in cleaned sources: `Classical`, `native_decide`, `partial`, `noncomputable`, `private`, `protected`, `extern`, `implemented_by`, `axiom` (word-boundary, whitespace-insensitive); normalize tabs before prefix checks; extend the decl regex to allow leading whitespace/attributes/modifiers *only to reject them*; add tamper tests T12–T14 for `noncomputable def`+`Classical`, tab-`axiom`, and indented `theorem`; reword coverage claims to "189 explicit declarations" or additionally `#print axioms` the generated `.mk`/projection/constructor names.

### [P2-1] `strip_lean_comments` latent lexer gaps (char/raw/interpolated strings, unterminated string)
- **Location:** `arm1_smooth_dag_theory/arm1_verify.py:706-753`.
- **Mechanism / evidence:** The stripper correctly handles nested `/- -/`, `--`, and `"`-strings with `\` escapes, but has no char-literal state (`'"'` toggles `in_str`), no raw-string (`r"..."`, where `\` is not an escape) or interpolated-string (`s!"...{...}..."`) handling, and never `require`s `in_str==False` at EOF (only `block_depth==0` at `arm1_verify.py:752`). Current Lean modules contain no string/char literals, so no present misparse; a future literal could desynchronize comment stripping and hide/show tokens incorrectly (fail-open for decl extraction, mostly fail-closed for token scan since string contents are preserved).
- **Minimal fix:** Add char-literal and raw/interpolated-string states (or reject `'`-char/raw/interpolated literals outright in this pure-`Init` tree) and `require(not in_str, ...)` at EOF; add lexer unit tampers.

### [P2-2] No ancestor-symlink walk in strict I/O; residual TOCTOU/durability gaps (mitigated)
- **Location:** `arm1_smooth_dag_theory/arm1_verify.py:152-176` (`read_regular_file_bytes`), `arm1_smooth_dag_theory/arm1_verify.py:197-222` (`atomic_write_lf_utf8`).
- **Mechanism / evidence:** Reads use `O_NOFOLLOW` on the final component only; there is no `O_DIRECTORY|O_NOFOLLOW` ancestor walk, so a symlinked ancestor directory is followed (partially mitigated by `Path(__file__).resolve()` at `arm1_verify.py:35`, in-script subtree symlink counts, and the external `--strict-ancestors` receipt). Pre/post `fstat` compares only `st_ino`+`st_size` (`arm1_verify.py:169-173`), missing same-size in-place mutation during read. `atomic_write_lf_utf8` unlinks a predictable `.{name}.tmp.{pid}` then `O_EXCL|O_NOFOLLOW`-creates it (fail-closed on race re-plant) but never `fsync`s the containing directory after `os.replace`.
- **Minimal fix:** Open ancestors with `O_DIRECTORY|O_NOFOLLOW` + `openat`-style walk (or `require` each ancestor `not is_symlink()` immediately before open and document the residual race); compare `st_mtime_ns`/`st_ctime_ns` too; `fsync` the directory fd after replace.

### [P2-3] Prose scope exceeds formal scope: `FiniteDAG` generality and stipulated Lean Jacobians/gradients
- **Location:** `PREREG_Q129.md:66` (KG_1_2 "arbitrary finite DAGs") vs `DirectedDAGCumulant.lean:269-346` (`FiniteDAG`/`SPNeuralDAG`), `BilinearCurl.lean:133-145` (`bilinearGateMap`/`bilinearGateJac`), `GaugeObstructions.lean:30-46,103-113,266-273` (`mlpJac`/`mlpHess`/`gatedBlockJac`/`projTensorGrad`).
- **Mechanism / evidence:** Parametric sign laws are proved for (a) arbitrary finite `List` distributions and (b) binary series-parallel `SPNeuralDAG`s by structural induction. `FiniteDAG` itself has no path enumeration, topology classifier, or `kappa2` definition beyond flattening `edgeDist` (`DirectedDAGCumulant.lean:283-284`); non-series-parallel DAGs and topology distinctions lost under edge-multiset flattening are covered only via the external List encoding, with `FiniteDAG` appearing parametrically nowhere and concretely only in two witnesses (`DirectedDAGCumulant.lean:561-576,593-594`). Separately, Lean Jacobians/Hessians/gradients are *stipulated* algebraic formulas: no theorem derives `bilinearGateJac` as the derivative of `bilinearGateMap` (only the 2nd cross-difference is proved, `BilinearCurl.lean:242`), and `projTensorGrad` is never proved to be the derivative of `projTensor`. This is inherent to pure-`Init` (no limits) and is bridged by independent Python FD checks (`analytic_glu_jac_split` vs FD, R5_6 true-RMSNorm FD), but report phrasing ("exact analytic Jacobian", "Euler annihilation `J(x)x=0`") should disclose the stipulation.
- **Minimal fix:** Reword KG_1_2/report scope to "arbitrary finite List path-conductance distributions + arbitrary-depth/width series-parallel DAGs, with `FiniteDAG` acyclicity witnesses"; add a directional-derivative lemma `D(bilinearGateMap)=bilinearGateJac·a` (pure algebra, no limits needed) and label `projTensorGrad` as the stipulated quotient-rule formula.

### [P2-4] Tautological/weak sub-checks reported alongside genuine cross-checks
- **Location:** `arm1_smooth_dag_theory/arm1_verify.py:1302-1312` (single-crossing), `arm1_smooth_dag_theory/arm1_verify.py:2162-2166` (`exact_q_twin`), `arm1_smooth_dag_theory/arm1_verify.py:1773-1777` (R5_1 `F2`), `GaugeObstructions.lean:407-412` (`radial_norm_composition_blindness`).
- **Mechanism / evidence:** (a) Single-crossing "formula err `4e-96`" compares `-2ln2·Phi_SP` against `2ln r(d)-2ln r(2d)` where both sides are built from the same `dec_ln_two_cosh` (`arm1_verify.py:572-582,1140-1145`) — an algebraic rearrangement testing only `Decimal` rounding, unlike the genuine `F1/F2`-vs-FD check at `arm1_verify.py:1178-1192`. (b) Verdict `exact_q_twin` zeros are hardcoded `_frac_str(Fraction(0))` literals, honest only because `build_s259_exact_8_hyperplane_twin` `require`s exact equality first (`arm1_verify.py:399,407,412,433`) — measured diffs are never emitted. (c) R5_1 `lin_f2_norm==0` is definitional (single-layer branch returns the zero-initialized `h2`, `arm1_verify.py:1113,1136`); its companion FD `D2/D3` checks are genuine. (d) Required "core theorem" `radial_norm_composition_blindness` assumes `N(αx)=N(x)` and concludes `g(N(αx))=g(N(x))` by one `rw` — correct but content-free congruence; the substantive content lives in `projTensor_radial_invariant`.
- **Minimal fix:** Label (a) as a rounding-consistency check or replace with an FD-in-`δ` evaluation of `E_delta` on the scalar probe; emit computed `Fraction` diffs for (b); drop the definitional `F2` leg or compute it by FD in `ε` for (c); demote (d) from the 22 core theorems to a corollary note.

### [P2-5] Precision prose inconsistency and dead constant
- **Location:** `arm1_smooth_dag_theory/arm1_verify.py:54-55` (`WORK_PREC=96`, `REPORT_PREC=80`), `arm1_smooth_dag_theory/arm1_verify.py:2228` (report template "`Decimal(80)` FD `<1e-25`") vs `arm1_smooth_dag_theory/arm1_verify.py:2243` ("`Decimal(96)`"), rendered at `STAGE1_REPORT.md:20,35`; cf. `PREREG_Q129.md:67` (`Decimal(prec=80)`, `err<1e-25`).
- **Mechanism / evidence:** All verification runs at `WORK_PREC=96` (search confirms every `localcontext` uses it; `REPORT_PREC` is never referenced again), with enforced thresholds `1e-26`–`1e-75`, strictly stronger than preregistered. The KG_1_3 table row nevertheless says `Decimal(80)`, contradicting §2's `Decimal(96)` in the same report. No unsoundness (96 > 80), only provenance confusion.
- **Minimal fix:** Delete `REPORT_PREC` or use it for formatting; change the KG_1_3 row to "`Decimal(96)` (prereg floor: 80) FD `<1e-25` (enforced `≤1e-26`)" and regenerate verdict/report parity.

## 2. Verification Matrix

### Lean 4.36 theorem-by-theorem (all 22 required core theorems present; premises satisfiable, conclusions non-vacuous unless noted)

| Theorem (`file:line`) | Content verified | Disposition |
|---|---|---|
| `series_kappa2_sign_law` (`DirectedDAGCumulant.lean:231`) | `-Var≤0`, strict under `hasNonDegenerateDev`; via `variance_nonneg:204`/`variance_pos_of_nondeg:211` (Steiner `centeredSqSum_expand:90`, `Var=E[X²]-E[X]²` `variance_eq_second_minus_sq_mean:131`) | Parametric, sound |
| `parallel_kappa2_sign_law` (`DirectedDAGCumulant.lean:241`) | Mirror `+Var≥0` | Parametric, sound |
| `spDAG_pure_series_kappa2_nonpos` (`DirectedDAGCumulant.lean:381`) | Structural induction over `SPNeuralDAG:288`; `pairMeanK2_nonpos:348` + `-Var` step | Sound; scope = series-parallel (P2-3) |
| `spDAG_pure_parallel_kappa2_nonneg` (`DirectedDAGCumulant.lean:407`) | Mirror induction; `pairMeanK2_nonneg:370` | Sound; scope as above |
| `spDAG_strict_series_vs_parallel_shift` (`DirectedDAGCumulant.lean:434`) | Strict `< mean <` under `w1,w2>0`, `κ1(d1)≠κ1(d2)` via `nondeg_of_two_distinct:251` | Non-vacuous, sound |
| `clone_split_cumulant_invariance` (`DirectedDAGCumulant.lean:473`) | 7-fold invariance `(w1+w2,x)↔(w1,x),(w2,x)` for arbitrary `tl` | Parametric, sound |
| `spDAG_clone_split_invariance` (`DirectedDAGCumulant.lean:512`) | Lift to flat `κ1/κ2` | Sound corollary |
| `directed_dag_cumulant_triple_witness` (`DirectedDAGCumulant.lean:582`) | `κ1=2` all; `κ2=(-1,0,+1)` strict; `FiniteDAG` edgeDist legs; proof by `variance_eq...` + kernel `Quot.sound rfl` arithmetic (`:611-619`) | Concrete computational witness (legitimate `rfl`, not parametric); sound |
| `scalar_potential_zero_curl` (`BilinearCurl.lean:89`) | Symmetric `H` ⇒ `jacCurl≡0` + bilinear form `≡0` in `Fin n` | Sound; near-definitional (symmetric ⇒ zero antisym. part) |
| `tied_mlp_residual_zero_curl` (`BilinearCurl.lean:121`) | Via `tiedMlpHessian_symm:109` list induction | Sound |
| `bilinearGate_curl_exact` (`BilinearCurl.lean:152`) | `(J-Jᵀ)ij=(v·x)(w∧u)ij+(u·x)(w∧v)ij` ∀`n` | Parametric identity, sound (stipulated `J`, P2-3) |
| `bilinearGate_curl_zero_of_collinear` (`BilinearCurl.lean:197`) | `u=αw,v=βw` ⇒ curl `0` (necessity) | Sound |
| `bilinearGate_curl_ne_zero_on_gate_hyperplane` (`BilinearCurl.lean:222`) | `u·x=0, v·x≠0, w∧u≠0` ⇒ curl `≠0` (sufficiency) | Non-vacuous, sound |
| `bilinearGate_crossDiff_exact` (`BilinearCurl.lean:242`) | Exact 2nd cross-difference `= ((u·a)(v·b)+(u·b)(v·a))w`, zero truncation | Strongest map↔Hessian link; sound |
| `swiglu_vs_tied_curl_witness_q` (`BilinearCurl.lean:372`) | `qField³`: untied curl `=+1≠0` vs tied `=0` | Concrete witness; sound |
| `neural_clone_splitting_gauge_obstruction` (`GaugeObstructions.lean:52`) | Output+Jac+Hess invariance ∀`x`, ∀`(σ,σ′,σ″)` | Parametric, sound (stipulated Jac/Hess) |
| `swiglu_value_rescaling_gauge_exact` (`GaugeObstructions.lean:133`) | `wUp→λwUp, wDown→λ⁻¹wDown` invariance ∀`σ, λ≠0` | Parametric, sound |
| `swiglu_gate_rescaling_breaks_gauge` (`GaugeObstructions.lean:180`) | Gate rescale breaks iff `σ(λz)≠λσ(z)` (+`wDown≠0, u·x≠0`) | Conditional, non-vacuous |
| `siluQuadCoreQ_nonhom_witness` (`GaugeObstructions.lean:220`) | `σ(2)=2 ≠ 3/2=2σ(1)` via `qrat_exact`+`omega` | Concrete witness; sound |
| `projTensor_radial_invariant` (`GaugeObstructions.lean:278`) | `P(αx)=P(x)` ∀`α≠0, ‖x‖²≠0` | Parametric, sound |
| `projTensor_euler_radial_annihilation` (`GaugeObstructions.lean:352`) | `Σm xm·∂mPij=0` ∀`n,x` (no `‖x‖²≠0` needed; inv-factor × zero sum) | Sound, stronger than docstring |
| `radial_norm_composition_blindness` (`GaugeObstructions.lean:407`) | `N(αx)=N(x)` ⇒ `g∘N` blind | Trivial congruence (P2-4) |

Supporting infrastructure verified: `OrderedCharZeroField` + 40 derived lemmas (`FieldQ.lean:9-276`, incl. `sq_nonneg`, `inv_pos_of_pos` by trichotomy — no hidden `0≠1` axiom, derived from `zero_lt_one`+`lt_irrefl`); constructive `QFrac/QRat/qField` (`FieldQ.lean:283-859`, `Quot` only ⇒ `propext`/`Quot.sound` ceiling matches receipts `149/6/34`); `finSum/dotProd/sqNorm` (`FieldQ.lean:866-1015`). Project hygiene: `lean-toolchain:1` = `leanprover/lean4:v4.36.0`, `lake-manifest.json:3` `packages=[]`, `lakefile.toml:1-7` no `require`/`leanOptions`, imports project-only (`TransverseDAG.lean:3-6`). No forbidden construct in cleaned code (search hits are comments only). `VerifyAxioms.lean:14-208` prints exactly the 189 extracted names (P1-1 caveat).

### Python check-by-check

| Check (`file:line`) | Independent cross-validation | Disposition |
|---|---|---|
| Exact twin `build_s259_exact_8_hyperplane_twin:377` | Pure `Fraction` matmul/inv; `W_eff`, 8-normal, non-collinearity, `L2_adv J(0)` all `require`-exact (`:399-433`); `_q:325` rejects non-`int` | Sound; verdict zeros hardcoded (P2-4) |
| DAG analytic `verify_dag_cumulant_analytic_decimal:1022` | `C(r)` closed forms FD-differentiated in `r` (5-pt) vs `C(2)=1, κ1=-2ln2, κ2/(ln2)²=(-1,0,1)` | Genuine; sound |
| Softplus homotopy `verify_softplus_beta_homotopy:1162` | Analytic `F1/F2` recursion (`:1107`) vs FD-in-`ε`; `η½` bisection (`:1148`); washout series vs closed `Φ_SP` at `η=1e-10`; β-sweep vs `-2ln2` pole + smooth-pole prediction | Genuine except single-crossing leg (P2-4) |
| Direct smooth `verify_direct_smooth_activations:1334` | `L2_adv` vs `L3` `J(0)/D²(0)` FD match; `D³` FD (`dec_fd_dir3:676`) vs closed `c1c2²·geom_core`; `β²`-spread over 4 β; ridge bend at exact `Ha∩Hb` point | Genuine Faà di Bruno separation; sound. `σ‴(0)=0` ⇒ `D³L2_adv≡0` correctly exploited |
| Gated `verify_swiglu_and_geglu_theory:1582` | `0/1/2`-order FD blindness; `D³(Fser-Fpar)` + Lie bracket FD vs `d2_g_exact` composition (`:1597-1621`); `Jgate+Jup` analytic (`:1546`) vs FD; commutator/curl at `x_eval≠0`; `β=1e-6` FD survival | Genuine; sound (see §3 for shared-`D³` algebra) |
| R5_1..R5_6 `run_r5_scientific_controls:1748` | Each executes real FD probes (linear collapse, β-washout, tied-gradient curl, clone split 0/1/2-order, value-vs-gate rescale, RMSNorm radial+Euler) with two-sided thresholds (break legs require `>0.1`) | Valid domain controls; R5_1 `F2` leg definitional (P2-4) |
| Tamper T1..T11 `run_test_mode:2356` | Real functions + exact error codes (`_expect_error:2318`): anchor SHA, `sorry`, coverage deletion, manifest packages, `.lake`, dup-key, `NaN`/`1e-999`, float-into-`_q`, static-mode honesty, bool→int drift, report-char drift | Valid, non-self-throwing; missing P1-1/P2-1 cases |
| Live Lean `run_live_lean_verification:902` | Isolated `/tmp` copy, MEM gate, `lake build`+`VerifyAxioms`, empty-stderr, anchored axiom-line regex, `⊆{propext,Quot.sound}` enforcement | Sound for extracted set (P1-1) |
| Parity `verify_verdict_and_report_parity:2331` + `build_stage1_verdict:2030` | `strict_json_eq` (exact-type, `-0.0`-aware) + canonical-byte + rendered-report equality; KGs computed from measured `Decimal`s (`:2064-2118`), zero hardcoded `True` (hardcoded axiom counts `0` at `:1016-1018` are logically forced by the subset check) | Sound |

## 3. Explicit Confirmations

- **Lean 4.36 non-vacuity: CONFIRMED (with P2-3/P2-4 scope notes).** Every core theorem's hypotheses are jointly satisfiable and witnessed inside the tree (rational DAG triple, 3D curl witness, `siluQuadCoreQ`); no contradictory premises, no `rfl`-only parametric claims (concrete `Quot.sound rfl` arithmetic is confined to concrete witnesses and kernel-checked). `FiniteDAG` proves acyclicity-by-construction plus two witnesses; parametric content is `List`+`SPNeuralDAG` as scoped in P2-3.
- **Python exact-Q / `Decimal(96)` soundness: CONFIRMED.** `float`/`math.*` occur only in strict-JSON handling (`arm1_verify.py:232-233,281,284`); exact paths are `Fraction`-only with runtime type guards, smooth/gated paths are `Decimal`-only (`dec_pi:457` Machin, `dec_erf:484` series/continued-fraction with guard digits, overflow-safe `dec_ln_two_cosh:572`). `SwiGLU`/`GeGLU` share `D³(Fser-Fpar)(0)` and its `β=1e-6` survival *non-vacuously*: at `x=0`, `G(0)=0, DG(0)=0`, and `D²G(0)` depends only on the common linear coefficient `σ(z)=z/2+O(βz²)`, so the ser−par `D³` (a pure `D²∘D²` composition, with per-block `D³G` cancelling) is exactly `β⁰` and family-identical, while curl/commutator at `x_eval≠0` correctly differ (`1.769/2.545` vs `2.023/2.437`) through full `σ,σ′`. `L2_par`/`L3_ser` 0th+1st+2nd matching at `x=0` is FD-verified, not assumed.
- **R5/tamper validity: CONFIRMED.** All six R5 controls probe the claimed boundary with genuine FD evaluations and fail-closed thresholds; all eleven tampers drive production code paths and assert exact error codes. No vacuous ranges or self-throwing controls (P2-4 legs noted).
- **Strict JSON / I/O integrity: CONFIRMED with P2-2.** Dup keys, `NaN/Inf`, `1e999` overflow (via `isfinite`), `1e-999` underflow (mantissa test, `arm1_verify.py:234-238`), overlong ints, `bool`/`int` conflation, and `-0.0`/`0.0` conflation are all rejected/distinguished; `PREREG`/`PRIOR_ART` SHAs are live-verified in every verdict build (`verify_prereg_anchors:2010`, called at `:2032`), hence in `--check`/`--generate`/`--test`(via T9). Final-component `O_NOFOLLOW`+`fstat` and `O_EXCL` atomic write are fail-closed; ancestor walk is the residual gap.
- **`N0` framing parity: CONFIRMED.** `novelty_tag:"N0"` (`STAGE1_VERDICT.json:179`), report lock wording (`STAGE1_REPORT.md:5`), baseline differentiation scoped to the proved twin/curl blindness (`STAGE1_REPORT.md:69-72`), and honest gate scoping (`KG_1_5_in_script_hygiene` + `gate_verification_scope.external_cli_gates_required`, `STAGE1_VERDICT.json:63-78`; "Overall Stage-1 *In-Script* Verdict", `STAGE1_REPORT.md:7`) all match `PREREG_Q129.md:5,65-69` and `PRIOR_ART_AND_GAP_AUDIT_Q129.md:5,90`. No `N1/N2` promotion is claimed; external `3x -I`/`audit-check` legs are correctly *not* folded into the in-script pass and are evidenced by the supplied receipts.

**Required for unconditional PASS:** fix [P1-1] (extraction/forbidden hardening + new tampers) and [P2-1]–[P2-5], regenerate `STAGE1_VERDICT.json`/`STAGE1_REPORT.md` under `--check` parity, and re-run the external receipt suite. No mathematical reproof is required.
