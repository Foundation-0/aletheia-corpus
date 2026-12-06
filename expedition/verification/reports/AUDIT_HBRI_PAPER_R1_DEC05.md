# Blinded 2-Arch Pre-Publication Peer Review — `hbri-platos-key` (`8d4fd93d`, R1)

- **Audit ID:** `AUDIT-HBRI-PAPER-R1`
- **Date (UTC):** `2026-12-05T21:08Z`
- **Auditor:** `council-hbri-paper` (`SOP-11` / `SOP-24` / `H4` STRICT Zero-Claude, Pareto Tier-P1, `$0.00` spend, targets read-only, `0` pushes / `0` remotes)
- **Staged Repository:** `$HOME/Projects/expedition/publish/hbri-platos-key/` (target `Foundation-0/hbri-platos-key`, `Apache-2.0`, commit `8d4fd93dc0e8c1b6cdb2c87ae6e0d3a21f8874fc`, `18` tracked files, `13,324` total lines, `dirty=0`, `remotes=0`)
- **Companion Stage Receipt (Read-Only):** `$HOME/Projects/expedition/scratch/HBRI_PAPER_STAGE_RECEIPT.md` (`sha256:aefa0d7d7777c42797187d353680d784d540ee0d996ca87696891b02fb43a0f4`)
- **Verdict:** **`FIX_REQUIRED`** (**`P0: 0 | P1: 3 | P2: 15`**)
  - **Formal/Empirical Core Sound (`P0 = 0`):** All `17/17` `SHA256SUMS`, Pure-`Init` Lean `4.36.0` (`353/353 []` theorems across `221 + 59 + 43 + 30`, `leanchecker --fresh PASS` on both modules, `0` compiler warnings, `0` external deps, `DOT_LAKE=0`), `3x` isolated Python exact-$\mathbb{Q}$ parity (`3d701da7...`, `8/8` gates, `24/24` negative controls, `9/9` unit tests, `PYCACHE=0`), LaTeX/BibTeX static syntax (`23/23` cited entries, `12/12` valid cross-refs, balanced braces/envs), `apros` composed research voice, and public hygiene (`0` leaked paths, `0` internal IDs, `0` secrets, `0` bare `assert`s, `WEIGHTS=0`, `ELF=0`) **PASS** cleanly.
  - **Held on `3` Fixable Pre-Publication `P1` Defects (`0` pushes executed):**
    1. `P1-1`: `README.md:22` omits recipient scoping on `"best Top-1 90.6%–100.0%"` right after `"all 6/6 Holm p = 0.0030"`, overstating the `2/6` `Qwen2.5-1.5B`-recipient directions (`28.1%` and `32.3%`).
    2. `P1-2`: `paper/references.bib:29,30,200,201` (and `PAPER.md:180-181`) contain malformed BibTeX `author = {Garcia, et al.}` / `{Gekhman, et al.}` AND an incorrect paper title on `garcia2026hebbian` (`arXiv:2607.10034` is titled *"MLPs are Hebbians: Constructing Efficient Fact-Storing MLPs for Transformers"*, not *"Associative Kernel Memory in Gated Feed-Forward Layers"*, plus `insideout2025` `"LLMs"` vs `"Large Language Models"`).
    3. `P1-3`: `python/verify_hbri_exact_q.py:2159-2163` contains a latent silent `PCA-3` substitution inside the `else:` branch of the `T2` `mKNN` baseline (`q_mknn = [s_pca3 * x for x in mat_vec_q(r_pca3, za_l2_vec)]`), while `GATE_3` (`:3802-3814`) does not fail closed on `mknn_selected_shallow_rate_q == 1`, violating `"zero silent fallbacks"`.
- **Snapshot Isolation:** Read-only snapshot staged at `$HOME/.cache/aletheia-snaps/hbri_paper_audit/r1/repo/` (`18` files `0444`, zero `.git`, zero host paths/CLI/model/tier tokens in `PROMPT_BLIND_REVIEW.md` `sha256:6461e2ce117aeab5c70f7ecafe66c9b838e7a4ce2f9829da`, `6,814` B), deleted + `rmdir`'d post-verdict (**`SNAP_GONE=1`**).

---

## 1. Host Independent Verification & Hygiene Matrix (`$0.00`, Untouched Read-Only)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **Checksum Manifest (`SHA256SUMS`)** | `sha256sum -c SHA256SUMS` inside read-only snapshot (`17` entries = all `18` tracked files minus `SHA256SUMS`) | **`PASS` (`17/17 OK`):** `SHA256SUMS` `sha256:2b4bdb28efe9f79c10d4ae1c5eae701d4e3b6aa5cc89d8423b4758032ef62c57` |
| **Pure-`Init` Lean `4.36.0` Kernel** | `python3 -I -B lean/check_axioms_strict.py lean` (isolated temp `lake build` + uncached `VerifyAxioms.lean` + `leanchecker --fresh`) | **`PASS` (`RC=0`):** `leanprover/lean4:v4.36.0`, `lake_manifest_external_packages: 0`, `0` warnings, **`353/353` zero-axiom `[]` theorems** (`HBRICore: 221`, `BalancedWhiteningAlignment: 59`, `CSRSparseEditSoundness: 43`, `BottleneckHolonomyObstruction: 30`), `one_to_one_verify_axioms_match: true`, `leanchecker --fresh PASS` on `HBRIIntertwiner` (`12915da8e7a4c7fe0462c671d5083929341d25c0e8baa90ad1c19f05299540ad`) & `VerifyAxioms` (`7d6857eb1b372f73f726c95fad96ba19a2bd66eea913dbda2fadb7ab4caaa73b`), `DOT_LAKE=0` |
| **Exact-$\mathbb{Q}$ Benchmark (`3x -I`)** | `python3 {-I -B, -I -O -B, -I -B -W error} python/verify_hbri_exact_q.py --check` | **`PASS` (`3/3`, `RC=0`):** bit-exact canonical JSON `sha256:3d701da7908b26362977f284a814369c94f7f6c099eea987c7d329c8711bd6cb` matching `python/benchmark_results.json`, `8/8` gates `True`, `24/24` negative controls `REJECTED_AS_EXPECTED`, `ast_purity: {asserts: 0, floats: 0, divs: 0, pows: 0, forbidden_calls: 0}` |
| **Exact-$\mathbb{Q}$ Unit Tests (`3x -I`)** | `python3 {-I -B, -I -O -B, -I -B -W error} python/test_hbri_exact_q.py -v` | **`PASS` (`3/3`, `9/9 OK` per run):** `6.768s`, `6.119s`, `4.990s`; `PYCACHE=0` |
| **LaTeX & BibTeX Static Check** | Static parser over `paper/main.tex` (`382` L) + `paper/references.bib` (`204` L) + `PAPER.md` (`196` L) | **`SYNTAX_PASS` (`NO_LOCAL_TEX_COMPILER`):** `pdflatex`/`tectonic`/`xelatex`/`lualatex`/`bibtex`/`latexmk` absent on host; `23/23` cited keys present (`0` missing, `0` unused), `21` labels / `12` unique cross-refs (`0` missing), `env_mismatch=[]`, `unclosed_envs=[]`, `brace_bal=0`, `1,444` even `$` delimiters; theorem-name cross-check `27/27` (`PAPER.md`) and `26/26` (`main.tex`) match `VerifyAxioms.lean` (`0` missing) |
| **`aletheia audit-check` + Hygiene Scan** | `python3 -B -m aletheia audit-check <repo> --safety-scan --include-host-hygiene --lean-audit --allow-project-import HBRIIntertwiner` + custom regex scan (`18/18` files) | **`PASS` (`RC=0`):** `18/18` files, `safety_findings_count: 0`, `leak_count: 0`, `bare_assert_count: 0`, `crlf_count: 0`, `lean_findings_count: 0`, `path_findings_count: 0`, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `DOT_LAKE=0`, `SYMLINKS=0`; custom regex scan confirmed `0` internal IDs (`Track *`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `P492–P494`, `#6xxx`, worker/model chatter, host paths, or secrets — only benign `MUSE` citation, CSR relation IDs `R0/R1/R2`, and `"C:\\Us"+"ers\\"` self-test literal) |
| **`apros` Prose Assessment** | Direct review of `README.md`, `PAPER.md`, `paper/main.tex` against composed research prose criteria | **`PASS` (with minor `P2` precision edits):** Direct mechanistic openings, causal subordination, authentic technical voice free of AI boilerplate/signposting/biographical leakage, explicit Tier 0/1/2 framing, and candid reporting of empirical falsifications |

---

## 2. Blinded Multi-Arch External Panel Provenance & Adjudication (`H4` Zero-Claude)

| Reviewer CLI | Model | Invocation & Telemetry | Raw Verdict | Host Adjudication |
|---|---|---|---|---|
| `hermes` **(Panel A)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --scope systems --timeout 540` (`route=PASS h4=PASS`), `440.8s`, `rc=0`, `22,189 B` / `275L` log `sha256:5f363181f8d137560dd7c2012dc774424fe7968945127ecaa42e3e51282b4d83` | **`FIX_REQUIRED`** (`P0: 0 \| P1: 3 \| P2: 13`) | **Upheld all `3/3` `P1`s (`P1-1..3`)** via direct source inspection (`README.md:22`, `references.bib:29,200`, `verify_hbri_exact_q.py:2159-2163,3802-3814`) and expanded `P1-2` via `search_web` after discovering `garcia2026hebbian` (`arXiv:2607.10034`) also carries a mismatched subtitle. **Upheld `12` full + `1` partial (`P2-5`: `90.2%` vs `90.3%` table mean upheld; *Plato's Key* `41%/55%/73%` shown accurate via web source)** of `13` `P2` items. |
| `vibe` **(Panel B)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --scope systems --timeout 480` (`route=PASS h4=PASS`), `76.6s`, `rc=0`, `6` assistant turns / `35` RO effects, `323,319 B` JSON `sha256:22b5a73e...`, `4,415 B` / `38L` critique `sha256:5f1d9dd19768bc2fc677c1a6b57d61c8024b40b621d53cf26c868a35372e5b54` | **`FIX_REQUIRED`** (`P0: 0 \| P1: 1 \| P2: 3`) | **REFUTED `P1`** (`vonneumann1937trace` venue): primary web verification confirmed John von Neumann (1937) *"Some Matrix-Inequalities and Metrization of Matric-Space"* WAS originally published in *Tomsk Univ. Rev.* (*Mitt. Forsch.-Inst. Math. Mech. Univ. Tomsk*), Vol. 1, pp. 286–300, NOT *Compositio Mathematica* Vol. 4. **Upheld all `3/3` `P2`s** (`et al.` BibTeX merged into `P1-2`, `"0 forbidden numeric imports"` -> `P2-14`, stale `hankel` key merged into `P2-4`). |
| **Host Council** | CPU + Lean `4.36.0` + Python `3.14` + Web | `17/17` `SHA256SUMS` + `check_axioms_strict.py` + `3x -I` `verify` & `test` + `audit-check` + citation web checks + targeted source slice verification (`SNAP_GONE=1`) | **`FIX_REQUIRED`** (`P0: 0 \| P1: 3 \| P2: 15`) | Added `garcia2026hebbian` / `insideout2025` verified titles & authors into `P1-2`, verified live 3-arch `LPW` `4/6` & `90.2%` provenance, and added `P2-15` (`PAPER.md` body citation parity + `main.tex` availability note). |

Full verbatim panel critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HBRI_PAPER_R1_CRITIQUES.md` (`sha256:50fb9afdbe2a0134aacf827712bf3269c5cb183e0d44c5bdef08b915e9739a0d`).

---

## 3. Blocking Pre-Publication Findings (`P0: 0 | P1: 3`)

### `P1-1` — `README.md:22`: Unscoped Top-1 Accuracy Range Overstates `2/6` Cross-Family Pairs
- **Evidence (`README.md:22` vs `PAPER.md:70-77`, `paper/main.tex:158-170`):**
  `README.md:22` summarizes live 3-architecture grafting as:
  > `cuts live full-prefix causal grafting KL by **+17.8%..+78.8%** (all 6/6 Holm p = 0.0030, best Top-1 90.6%–100.0%)`
  However, `PAPER.md:70-75` and `paper/main.tex:158-163` record `Best Top-1` across all `6` pairs as `32.3%` (`Gemma4 -> Qwen`), `90.6%` (`Qwen -> Gemma4`), `28.1%` (`Inkling -> Qwen`), `95.8%` (`Qwen -> Inkling`), `91.7%` (`Inkling -> Gemma4`), and `100.0%` (`Gemma4 -> Inkling`). Both `PAPER.md:77` and `paper/main.tex:170` explicitly qualify `90.6%–100.0%` as `into Gemma-4-E2B and Inkling-2-Mini`; `README.md:22` omits that recipient qualifier immediately after `all 6/6`.
- **Impact:** Misleads readers of the repository landing page into reading `90.6%–100.0%` as holding across all `6/6` directions when `2/6` pairs (`-> Qwen2.5-1.5B`) peak at `28.1%–32.3%`.
- **Fix:** Update `README.md:22` to state `best Top-1 90.6%–100.0% into Gemma-4-E2B / Inkling-2-Mini (28.1%–32.3% into Qwen2.5-1.5B)`.

### `P1-2` — `paper/references.bib:28-36, 199-204` & `PAPER.md:180-181`: Malformed `et al.` BibTeX Authors & Wrong `arXiv:2607.10034` Subtitle
- **Evidence (`paper/references.bib:28-36, 199-204`, `PAPER.md:180-181`, confirmed via web search):**
  1. `paper/references.bib:29` sets `author = {Garcia, et al.}` and `:200` sets `author = {Gekhman, et al.}`. BibTeX parses `"et al."` literally as a single author's given name (`README.md:40` advertises `"Complete BibTeX bibliography"`), dropping all coauthors (`PAPER.md:180-181` likewise prints `"Garcia, et al."` and `"Gekhman, et al."`).
  2. Primary arXiv verification of `arXiv:2607.10034` (`garcia2026hebbian`) confirms the true title is ***"MLPs are Hebbians: Constructing Efficient Fact-Storing MLPs for Transformers"*** by **Roberto Garcia, Jerry Liu, Ronny Junkins, Sabri Eyuboglu, Atri Rudra, and Christopher Ré** — whereas `paper/references.bib:30` prints a mismatched subtitle `{MLPs} are Hebbians: Associative Kernel Memory in Gated Feed-Forward Layers` (and `PAPER.md:180` omits the subtitle).
  3. Primary arXiv verification of `arXiv:2503.15299` (`insideout2025`) confirms the title is ***"Inside-Out: Hidden Factual Knowledge in LLMs"*** (vs `"Large Language Models"`) by **Zorik Gekhman, Eyal Ben David, Hadas Orgad, Eran Ofek, Yonatan Belinkov, Idan Szpektor, Jonathan Herzig, and Roi Reichart**.
- **Impact:** Factual title mismatch on a key prior-art citation (`garcia2026hebbian`) and malformed BibTeX author parsing in the LaTeX manuscript.
- **Fix:** Populate full verified author lists and exact titles for `garcia2026hebbian` and `insideout2025` in both `paper/references.bib` and `PAPER.md`.

### `P1-3` — `python/verify_hbri_exact_q.py:2159-2163, 3802-3814`: Silent `PCA-3` Substitution in `T2` `mKNN` Baseline
- **Evidence (`python/verify_hbri_exact_q.py:2159-2163, 3802-3814`):**
  Inside `run_suite_t2_multiseed_observability`:
  ```python
  if mknn_l1 > mknn_l2:
      patched_l1 = [s_l1_pk * x for x in mat_vec_q(r_l1_pk, za_l1_vec)]
      q_mknn = mat_vec_q(w_l1_to_l2_res, patched_l1)
  else:
      q_mknn = [s_pca3 * x for x in mat_vec_q(r_pca3, za_l2_vec)]
  ```
  While `mknn_selected_shallow_rate_q == "1"` holds for the frozen `15` seeds (`:2033-2034`), `GATE_3` (`:3802-3814`) does **not** assert `mknn_selected_shallow_rate_q == 1`, and the `else:` branch silently substitutes compressed `PCA-3` (`r_pca3, s_pca3`) without raising an error or distinguishing Layer-2 `mKNN` selection from `PCA-3`. This breaches the module docstring's `"zero silent fallbacks"` invariant (`verify_hbri_exact_q.py:6`, `BENCHMARK_SUMMARY.md:7`).
- **Impact:** Latent fail-closed violation: any perturbation where `mknn_l1 <= mknn_l2` silently conflates the `mKNN` arm with `PCA-3` instead of failing closed or running Layer-2 `fit_platos_key_q`.
- **Fix:** Require `mknn_selected_shallow_rate_q == Fraction(1, 1)` inside `GATE_3` (or raise `ProbeError("ERR_MKNN_LAYER_SELECTION", ...)` / use full Layer-2 `fit_platos_key_q` if `mknn_l1 <= mknn_l2`), re-run `verify_hbri_exact_q.py --check`, regenerate `benchmark_results.json` + `BENCHMARK_SUMMARY.md`, and refresh `SHA256SUMS`.

---

## 4. Non-Blocking Tracked `P2` Observations (`P2: 15`)

1. **`P2-1` (`PAPER.md:96`, `paper/main.tex:218` vs `lean/HBRIIntertwiner.lean:2827-2850`):** Item 2 of Theorem `T1_*` lists condition (ii) ($\operatorname{Im}(C_{\text{obs}}^\top) \perp \ker(C_{\text{obs}}) \cap \operatorname{Im}(\tilde{Z}_A)$), which is not an explicit hypothesis of `T1_hbri_eq_cca_full_read_support`; moreover, `T1_hbri_eq_cca_full_read_support` shares caller-supplied `(PA, PB, sig*, V_r, rhoInv)` between `hbriOperator` and `ccaOperator`, whereas end-to-end `topRBasis` selection is proved for diagonal `C_white` in `T1_parametric_2r_canonical_vs_varpca_separation` (`:3715`) and tested on `H_{16}` in `verify_hbri_exact_q.py`. Clarify the exact boundary in prose.
2. **`P2-2` (`README.md:23`, `paper/main.tex:50` vs `lean/HBRIIntertwiner.lean:2160-2164`):** `HBRIIntertwiner.lean` formalizes an abstract read-observability Gramian `OmegaB : QMat` coupled via `IsReadProjectorOf`, without modeling MLPs, Jacobians, or differentiation in Lean (`estimate_read_gramian_from_mlp_q` lives in Python). Qualify `"Certified in Lean 4.36.0"` accordingly.
3. **`P2-3` (`PAPER.md:123` vs `lean/HBRIIntertwiner.lean:5831-5884`):** Unlike `paper/main.tex:278` (which accurately marks `T3_arbitrary_cycle_zero_holonomy` as `"conditional cocycle induction"`), `PAPER.md:123` groups `T3_isometric_subspace_roundtrip_zero_holonomy`, `T3_cycle_ABA_faithful_zero_holonomy`, and `T3_arbitrary_cycle_zero_holonomy` under `"When r_hub >= r_true"`. Align `PAPER.md:123` with `main.tex:278` (`T3_cycle_ABA_*` and `T3_arbitrary_cycle_*` are conditional on per-leg fixed-coordinate assumptions).
4. **`P2-4` (`python/verify_hbri_exact_q.py:3889, 3906`, `python/benchmark_results.json:181`):** Residual key `"T3_csr_ladybug_hankel_bridge"` contains `"hankel"` despite zero Hankel matrices in code/prose. Rename to `"T3_csr_ladybug_bridge"` when refreshing JSON/checksums.
5. **`P2-5` (`README.md:22`, `PAPER.md:77`, `paper/main.tex:170`):** The six rounded 1-decimal closure numbers in Table `tab:live_graft` (`99.4, 97.6, 99.0, 95.9, 79.9, 69.8`) average to `90.27%` (`90.3%`), whereas the prose reports `mean 90.2%` from unrounded per-pair closures. Add a brief parenthetical `(from unrounded per-pair closures)` for reader arithmetic clarity. *(Note: Panel A's secondary query on Plato's Key `41%` vs `73%` of `55%` is faithfully quoted verbatim from Cheng et al., 2026.)*
6. **`P2-6` (`paper/main.tex:229`, `PAPER.md:107` vs `python/verify_hbri_exact_q.py:2104-2111`):** `main.tex:229` states `"All generative basis matrices are explicitly deleted before any estimator executes"`, whereas `verify_hbri_exact_q.py:2104-2111` deletes `p_true_b_internal`, `p_template_b`, and `q_b_l2` while keeping `q_a_l1`, `q_a_l2`, `q_b_l1`, `r_mix_a`, `u_fact_a`, `u_fact_a_rot` bound in local scope (never passed to estimators). Either `del` all generator arrays or narrow the wording to recipient internal bases.
7. **`P2-7` (`PAPER.md:147`, `paper/main.tex:323` vs `python/verify_hbri_exact_q.py:2894-2946`):** In Python `T3`, CSR's `0/21` unedited entity flips are measured on `{5 orgs, 8 cities, 8 dark entities}` (plus `0/5` 2-hop researchers), while dense $k=3$ `16/21` flips are measured on `V24` entities `3..23`. Distinguish those two 21-entity sets explicitly alongside the matched Lean `V24` witness (`0/21` vs `19/21` vs `21/21`).
8. **`P2-8` (`PAPER.md:78`, `paper/main.tex:171` vs `tab:live_graft`):** Prose explains the `4/6` `LPW` null failures via `0.9014–0.9037` recovery on `Qwen`-recipient pairs, which covers `2/6` rows in `tab:live_graft` (`Gemma4 -> Qwen`, `Inkling -> Qwen`) while `Qwen -> Gemma4` (`0.5044` vs `0.1255`) and `Qwen -> Inkling` (`0.5047` vs `0.1665`) show large point gaps yet also failed `Holm p < 0.01` / block-CI95 (`0.0346..0.0728`). Briefly explain the variance/block-CI behavior on `Qwen`-donor directions as well.
9. **`P2-9` (`README.md:37`):** `SHA256SUMS` comment says `"for all tracked files"`, whereas it contains `17` entries covering all `18` tracked files other than `SHA256SUMS` itself. Clarify to `"all other tracked files"`.
10. **`P2-10` (`paper/main.tex:154-165`):** `tab:live_graft` uses `11` unscaled columns (`@{}lrrrrrrrrrr@{}`), risking overfull `\hbox` at `1in` margins (uncompiled locally because no TeX compiler is installed). Verify under `pdflatex`/`tectonic` or wrap in `\resizebox{\textwidth}{!}{...}` / tighten `\tabcolsep`.
11. **`P2-11` (`PAPER.md:159`, `paper/main.tex:88`):** Tier 0 lists linear-probe XOR bounds (`<= 1/2` on $\mathbb{Q}^2$, `<= 3/4` on $\mathbb{Q}^3$) without citation (e.g., Minsky & Papert, 1969), and the positioning section lacks a brief contrast against generalized/regularized CCA and reduced-rank regression.
12. **`P2-12` (`README.md:13,45`):** Headline `"353/353 zero-axiom [] theorems"` bundles `221` foundational `Nat`/`Int`/`RatQ`/matrix lemmas (`HBRICore`) with `132` domain theorems (`59 + 43 + 30`). Mention the `132` domain + `221` core breakdown on `README.md` (already detailed in Appendix A).
13. **`P2-13` (`paper/main.tex:377`, `README.md:13` vs `python/verify_hbri_exact_q.py:3470,3487,3492`):** `"24/24 domain-valid negative controls"` includes `3` internal `tamper_*=True` detector checks alongside `21` malformed-input/guard controls; label the `3` explicitly as detector tamper controls.
14. **`P2-14` (`paper/main.tex:377` vs `python/verify_hbri_exact_q.py:56,59`):** `"0 forbidden numeric imports"` refers to `forbidden_imports` (`decimal, numpy, scipy, torch, cmath, statistics`) while `verify_hbri_exact_q.py` imports stdlib `math` (strictly `isqrt, gcd, lcm`) and `random`. Reword to `"0 forbidden numeric calls or floating-point/tensor imports"`.
15. **`P2-15` (Host parity & polish):** (a) `PAPER.md` lists `Hotelling (1936)` (`:187`) and `Vasileva (2026) *Recursive Self-Inflation*` (`:194`) in References without explicit in-body citations (`main.tex:112,331` cites both) and omits `(1978)` on `Gustavson` (`:138`); (b) `paper/main.tex` lacks an explicit data/code availability note separating the self-contained Lean + exact-$\mathbb{Q}$ artifacts from the external live 3-arch GPU diagnostics (`§2.2`); (c) `PAPER.md:126` / `main.tex:286` `"three non-coplanar 2D subspaces"` is cleaner as `"three distinct non-identical 2-planes in \mathbb{Q}^3"`; (d) add `-- SPDX-License-Identifier: Apache-2.0` headers to `lean/*.{lean,py}` matching `python/*.py`.

---

## 5. Claim-to-Artifact & Prior-Art Cross-Check Summary

| Area | Primary Claims | Verified Artifact Evidence | Status |
|---|---|---|---|
| **Tier 0 Prior Art** | Procrustes, $s_{\text{LS}}=\rho s_{\text{PK}}$, von Neumann ceiling, whitened Procrustes / CCA / `VecMap`, Kalman–Moore, XOR $\le 1/2, \le 3/4$ | Algebra sound; `vonneumann1937trace` (*Tomsk Univ. Rev.* Vol. 1, 1937) verified authentic; `T5` XOR bounds verified | **PASS** (cite XOR ref: `P2-11`) |
| **Live 3-Arch Diagnostics (`§2.2`)** | `Qwen2.5-1.5B` ($\kappa_{64}=950{,}828.8$, `92.02%`), `Gemma-4-E2B` (`83.0`), `Inkling-2-Mini` (`137.9`); closure `69.8%–99.4%`; KL `+17.8%..+78.8%` ($p=0.0030$); honest `4/6` LPW & criterion-3 fails | Internally consistent between `PAPER.md` and `main.tex` and clearly fenced as live external diagnostics (not re-executed here) | **`P1-1`** (`README.md:22` unscoped Top-1); `P2-5`, `P2-8`, `P2-15` |
| **Lean `4.36.0` (`353/353 []`)** | `HBRICore` (`221`), `BalancedWhiteningAlignment` (`59`), `CSRSparseEditSoundness` (`43`), `BottleneckHolonomyObstruction` (`30`) | `check_axioms_strict.py` `PASS`, `leanchecker --fresh PASS` on both modules, `27/27` (`PAPER.md`) & `26/26` (`main.tex`) theorem names present | **PASS** (`P2-1..3`, `P2-12` scope clarifications) |
| **Exact-$\mathbb{Q}$ `T1..T5` + `24` Neg + `9` Tests** | `0` vs `4`, `120/120` vs `<=2/120`, CSR `0/21`+`0/5`, `8/145`, `3984/145`, `2`, `0`, `1`, `54`, `8/325`, `1081517/3570125`, ramp `11/20` | `3x -I` bit-exact `3d701da7...`, `9/9 OK` x3, `8/8` gates, `24/24` negative controls | **`P1-3`** (latent mKNN `else:` PCA-3 fallback); `P2-4,6,7,13,14` |
| **Prior-Art Citations (`bib` + `PAPER.md`)** | *Plato's Key*, *Ladybug*, *ROSETTA* (`2610.12871v1`), *By Their Own Making* (`2611` v3), *RSInfer* (`2612.05815v1`), *MLPs are Hebbians*, *Inside-Out*, Vasileva | `23/23` `\citep` resolve; *ROSETTA* Thm 1/2, *By Their Own Making* Prop 1/LoRA, *RSInfer* `r1`/`r4`/TLC claims accurate | **`P1-2`** (`Garcia/Gekhman et al.` + wrong `2607.10034` title); `P2-15` |
| **Public Hygiene & `apros`** | Zero internal IDs, zero host paths, zero secrets, zero bare asserts, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `DOT_LAKE=0`, `17/17` `SHA256SUMS` | `aletheia audit-check PASS`, custom regex scan `0` hits, `apros` composed voice verified | **PASS** (`P2-9` `17/18` wording, `P2-10` TeX width) |

---

## 6. Sign-Off Disposition

**`FIX_REQUIRED` (`P0: 0 | P1: 3 | P2: 15`) — Hold `$0` push to `Foundation-0/hbri-platos-key` until `P1-1..P1-3` are resolved.**  
Recommended pre-push closure sequence:
1. Qualify `README.md:22` Top-1 accuracy range (`90.6%–100.0%` into `Gemma-4-E2B` / `Inkling-2-Mini`, `28.1%–32.3%` into `Qwen2.5-1.5B`) (`P1-1`).
2. Replace `Garcia, et al.` / `Gekhman, et al.` and the `arXiv:2607.10034` / `arXiv:2503.15299` titles with verified full author lists and exact titles in `paper/references.bib` and `PAPER.md` (`P1-2`).
3. Gate `mknn_selected_shallow_rate_q == 1` (or fail closed / run genuine Layer-2 `fit_platos_key_q` in the `else:` branch) in `python/verify_hbri_exact_q.py` (`P1-3`), optionally applying the `P2` wording/key cleanups (`P2-1..15`), then re-run `verify_hbri_exact_q.py --check`, `test_hbri_exact_q.py`, `check_axioms_strict.py`, and regenerate `SHA256SUMS` before a rapid R2 verification pass.
