# HBRI & Plato's Key R2 Pre-Publication Closure Receipt

- **Date (UTC):** `2026-12-05T21:21Z`
- **Role / Directive:** `hbri-paper-r2-fix` (`#6866`, `$HOME/Projects/expedition/scratch/BRIEF_hbri-paper-r2-fix.md`)
- **Source Audit Closed:** `$HOME/Projects/expedition/verification/reports/AUDIT_HBRI_PAPER_R1_DEC05.md` (`AUDIT-HBRI-PAPER-R1`, `P0: 0 | P1: 3 | P2: 15`)
- **Closure Status:** **`ALL_CLOSED_LOCAL_READY_FOR_R2`** (`3/3 P1 + 15/15 P2`, `$0.00` spend, **0 pushes / 0 remotes**)
- **Staged Repository:** `$HOME/Projects/expedition/publish/hbri-platos-key/` (target `Foundation-0/hbri-platos-key`, `Apache-2.0`)
- **Base Commit -> R2 Commit:** `8d4fd93dc0e8c1b6cdb2c87ae6e0d3a21f8874fc` -> **`a03a612b37db40934d54690edc8e4a06d2d02a39`** (`main`, `13` files changed, `+206/-94` lines, `18` tracked files, `dirty=0`, `remotes=0`)
- **`SHA256SUMS` SHA-256:** `5da8101355107c06dc7eb15ff141962500bb23d8b2086ee40fae328b93272219` (`17/17 OK`)

---

## 1. Closure Matrix (`3/3 P1` + `15/15 P2`)

### Blocking `P1` Findings (`3/3 CLOSED`)

| ID | Target | Fix Implemented | Status |
| :--- | :--- | :--- | :--- |
| **`P1-1`** | `README.md`, `PAPER.md`, `paper/main.tex` | Qualified live 3-arch Top-1 agreement explicitly on `README.md` (`90.6%–100.0%` into `Gemma-4-E2B` / `Inkling-2-Mini` and `28.1%–32.3%` into `Qwen2.5-1.5B`) and added matching `Qwen2.5-1.5B` recipient figures in `PAPER.md` and `paper/main.tex`. | **CLOSED** |
| **`P1-2`** | `paper/references.bib`, `PAPER.md` | Replaced malformed `{Garcia, et al.}` and `{Gekhman, et al.}` with full verified author lists (`Roberto Garcia ... Christopher Ré` and `Zorik Gekhman ... Roi Reichart`), corrected `garcia2026hebbian` (`arXiv:2607.10034`) title to *MLPs are Hebbians: Constructing Efficient Fact-Storing MLPs for Transformers*, updated `insideout2025` (`arXiv:2503.15299`) to `{LLMs}`, and expanded all `et al.` entries in `PAPER.md` References. | **CLOSED** |
| **`P1-3`** | `python/verify_hbri_exact_q.py`, `python/benchmark_spec.json`, `python/test_hbri_exact_q.py` | Eliminated the latent `else:` PCA-3 fallback inside `T2` `mKNN` by adding fail-closed `select_mknn_transfer_vector_q` raising `ProbeError("ERR_MKNN_LAYER_SELECTION", ...)` when `mknn_l1 <= mknn_l2`, requiring `mknn_l1 > mknn_l2` per seed and `mknn_selected_shallow_rate_q == Fraction(1, 1)` inside `GATE_3`, adding negative control #25 (`NEG_MKNN_NON_SHALLOW_FALLBACK`, `GATE_7_ALL_25_NEGATIVE_CONTROLS_REJECTED`), and adding unit test #10 (`test_mknn_layer_selection_fail_closed_no_pca3_fallback`). | **CLOSED** |

### Tracked `P2` Findings (`15/15 CLOSED`)

| ID | Summary of Closure | Status |
| :--- | :--- | :--- |
| **`P2-1`** | Clarified the exact `T1_hbri_eq_cca_full_read_support` / `T1_hbri_eq_cca_omega_eye` boundary (shared caller-supplied bases/factors under full read support) vs. end-to-end `topRBasis` selection proved for diagonal `C_white` in `T1_parametric_2r_canonical_vs_varpca_separation` and instantiated on $H_{16}$ (`PAPER.md`, `paper/main.tex`). | **CLOSED** |
| **`P2-2`** | Qualified Lean `4.36.0` `HBRI` certification as operating over abstract read Gramian `OmegaB : QMat` coupled via `IsReadProjectorOf`, while frozen MLP-Jacobian estimation (`estimate_read_gramian_from_mlp_q`) and `120`-swap separation live in exact-$\mathbb{Q}$ Python (`README.md`, `PAPER.md`, `paper/main.tex`). | **CLOSED** |
| **`P2-3`** | Aligned `PAPER.md` §4 with `paper/main.tex` and `lean/HBRIIntertwiner.lean`: separated left-isometric roundtrip (`T3_isometric_subspace_roundtrip_zero_holonomy`) from conditional per-leg fixed-coordinate cycle induction (`T3_cycle_ABA_faithful_zero_holonomy`, `T3_arbitrary_cycle_zero_holonomy`). | **CLOSED** |
| **`P2-4`** | Renamed suite key `T3_csr_ladybug_hankel_bridge` -> `T3_csr_ladybug_bridge` in `python/verify_hbri_exact_q.py` and regenerated `python/benchmark_results.json` and `python/BENCHMARK_SUMMARY.md` (`0` residual `hankel` references). | **CLOSED** |
| **`P2-5`** | Added `(from unrounded per-pair closures)` wherever `mean 90.2%` (`90.248%` unrounded vs `90.27%` rounded 1-decimal table mean) appears in `README.md`, `PAPER.md`, and `paper/main.tex`. | **CLOSED** |
| **`P2-6`** | Explicitly deleted all remaining generator basis/latent arrays (`q_a_l1`, `q_b_l1`, `q_a_l2`, `q_b_l2`, `r_mix_a`, `u_fact_a`, `u_fact_a_rot`, `u_nuis_a`, `ch_a1`, `ch_b1`, `ch_a2`, `ch_b2`, `test_fact`) alongside `p_true_b_internal` and `p_template_b` in `verify_hbri_exact_q.py` before any estimator runs. | **CLOSED** |
| **`P2-7`** | Explicitly distinguished the two `21`-entity sets in Python Suite `T3` (`21` CSR-routed unedited entities [`5` orgs + `8` cities + `8` dark-memory entities] + `5` unedited 2-hop researchers vs `21` unedited $V_{24}$ test entities `3..23` for dense $k=3$) alongside the matched Lean $V_{24}$ witness (`0/21` vs `19/21` vs `21/21`) in `README.md`, `PAPER.md`, and `paper/main.tex`. | **CLOSED** |
| **`P2-8`** | Expanded the `4/6` `Qwen` `LPW` null failure explanation across `README.md`, `PAPER.md`, and `paper/main.tex` to cover both `Qwen`-recipient pairs (small gaps `+0.0253`/`+0.0301`, block-CI straddling `0`, Holm $p = 0.0728, 0.0346$) and `Qwen`-donor pairs (large gaps `+0.3789`/`+0.3382` with positive block-CI lower bounds `+0.0662`/`+0.0435`, yet wide cross-depth null variance inflating HAC SE to `0.2289`/`0.2167`, Holm $p = 0.0586, 0.0680$). | **CLOSED** |
| **`P2-9`** | Updated `README.md` layout comment on `SHA256SUMS` to `# Sorted SHA-256 checksums for all other tracked files (17 entries)`. | **CLOSED** |
| **`P2-10`** | Added `\usepackage{graphicx}` and wrapped the 11-column `tab:live_graft` tabular inside `\resizebox{\textwidth}{!}{...}` with `\setlength{\tabcolsep}{3.5pt}` in `paper/main.tex`. | **CLOSED** |
| **`P2-11`** | Added verified BibTeX/Markdown citations for Minsky & Papert (1969) on Tier 0 linear-probe XOR bounds (`<= 1/2`, `<= 3/4`) and positioned `HBRI` against regularised/canonical-ridge CCA (Vinod, 1976) and reduced-rank regression (Izenman, 1975) in `PAPER.md`, `paper/main.tex`, `paper/references.bib`, and `README.md`. | **CLOSED** |
| **`P2-12`** | Disclosed the `353/353` Lean breakdown explicitly as `132` domain theorems (`59 + 43 + 30`) + `221` constructive `HBRICore` lemmas in `README.md`, `PAPER.md`, and `paper/main.tex`. | **CLOSED** |
| **`P2-13`** | Separated the `25/25` fail-closed negative controls explicitly into `22` malformed-input/guard controls + `3` internal `tamper_*=True` detector checks (`hub cocycle tamper`, `SpMM tamper`, `square-root residual tamper`) across `README.md`, `PAPER.md`, `paper/main.tex`, `verify_hbri_exact_q.py`, and `BENCHMARK_SUMMARY.md`. | **CLOSED** |
| **`P2-14`** | Reworded `"0 forbidden numeric imports"` to `"0 forbidden numeric calls or floating-point/tensor imports"` (clarifying stdlib `math` is restricted to exact integer `isqrt`/`gcd`/`lcm` and `random` to deterministic integer permutations) in `paper/main.tex` and `verify_hbri_exact_q.py`. | **CLOSED** |
| **`P2-15`** | (a) Added missing in-body citations in `PAPER.md` for `Hotelling (1936)`, `Vasileva (2026, Recursive Self-Inflation)`, and `(1978)` on `Gustavson` (`0` uncited refs); (b) added `\paragraph{Code and data availability.}` in `paper/main.tex` separating self-contained CPU Lean/exact-$\mathbb{Q}$ artifacts from external live GPU diagnostics; (c) replaced `"three non-coplanar 2D subspaces"` with `"three distinct non-identical 2-planes in \mathbb{Q}^3"` (`PAPER.md`, `paper/main.tex`, `verify_hbri_exact_q.py`); (d) added `-- SPDX-License-Identifier: Apache-2.0` to `lean/HBRIIntertwiner.lean` (`6,815` lines, synced in `main.tex`) and `lean/VerifyAxioms.lean` and `# SPDX-License-Identifier: Apache-2.0` to `lean/check_axioms_strict.py`. | **CLOSED** |

---

## 2. Full R2 Re-Verification Matrix (`0` Regressions)

| Gate | Command / Scope | Observed Result |
| :--- | :--- | :--- |
| **Pure-`Init` Lean `4.36.0` Kernel** | `python3 -I -B lean/check_axioms_strict.py lean` (isolated temp `lake build`, uncached `VerifyAxioms.lean`, `lake env leanchecker --fresh` on both modules) | **`PASS` (`RC=0`):** `leanprover/lean4:v4.36.0`, `lake_manifest_external_packages: 0`, `forbidden_axiom_count: 0`, **`353/353` zero-axiom `[]` theorems** (`HBRICore: 221`, `BalancedWhiteningAlignment: 59`, `CSRSparseEditSoundness: 43`, `BottleneckHolonomyObstruction: 30`), `one_to_one_verify_axioms_match: true`, `leanchecker --fresh PASS` on `HBRIIntertwiner` (`38afca61...`) & `VerifyAxioms` (`7d6857eb...`), `DOT_LAKE=0`. |
| **Exact-$\mathbb{Q}$ Benchmark (`3x -I`)** | `python3 {-I -B, -I -O -B, -I -B -W error} python/verify_hbri_exact_q.py --check` | **`PASS` (`3/3`, `RC=0`):** bit-exact canonical JSON `sha256:a8e3d71c67019a32575161fd3e52c7dad5ac0db4bfe5ffefe2588216fc0cd827` matching `python/benchmark_results.json` (`payload_sha256: f356be17...`), `8/8` gates `True`, `25/25` negative controls `REJECTED_AS_EXPECTED`, `ast_purity: {asserts: 0, floats: 0, divs: 0, pows: 0, forbidden_calls: 0}`. |
| **Exact-$\mathbb{Q}$ Unit Tests (`3x -I`)** | `python3 {-I -B, -I -O -B, -I -B -W error} python/test_hbri_exact_q.py -v` | **`PASS` (`3/3`, `10/10 OK` per run):** `35.532s`, `5.891s`, `6.967s`; `PYCACHE=0`. |
| **LaTeX & BibTeX Static Check** | Static parser over `paper/main.tex` (`388` L) + `paper/references.bib` (`231` L) + `PAPER.md` (`203` L) | **`SYNTAX_PASS` (`NO_LOCAL_TEX_COMPILER`):** `26/26` cited BibTeX entries (`0` missing, `0` unused, `0` malformed `et al.`), `21` labels / `13` unique cross-refs (`0` missing), `env_mismatch=[]`, `unclosed=[]`, `brace_bal=0`, `1,548` even `$` delimiters, `26/26` `main.tex` theorem refs in `VerifyAxioms.lean`, `0` uncited `PAPER.md` references. |
| **Checksum Manifest (`SHA256SUMS`)** | `sha256sum -c SHA256SUMS` (`LC_ALL=C` sorted, `17` entries) | **`PASS` (`17/17 OK`):** `SHA256SUMS` `sha256:5da8101355107c06dc7eb15ff141962500bb23d8b2086ee40fae328b93272219`. |
| **`aletheia audit-check` + Hygiene** | `python3 -B -m aletheia audit-check . --safety-scan --include-host-hygiene --lean-audit --allow-project-import HBRIIntertwiner` + custom regex/binary scan | **`PASS` (`RC=0`):** `18/18` files (`3` `.py`, `3` `.json`, `2` `.lean`), `safety_findings=0`, `leak_count=0`, `bare_assert_count=0`, `crlf_count=0`, `lean_findings=0`, `path_findings=0`, `INTERNAL_ID_HITS=0`, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `DOT_LAKE=0`, `SYMLINKS=0`, `dirty=0`, `remotes=0`. |

---

## 3. R2 Staged File Manifest (`18` Files Tracked in `a03a612`)

| File | SHA-256 |
| :--- | :--- |
| `.gitignore` | `8216657b823b56a6235fad8397cfd847f40617f9cd8e6ffa38361786c3be64b2` |
| `LICENSE` | `88ccd9f827668d45de0ef2b65a0b1c9393e9ef8e2ca5f967f018dbafb60f744e` |
| `PAPER.md` | `60f8d24a8ce2159fe9d1aa3ae397fc4edcca54fad2e115abe0f51937d28d1872` |
| `README.md` | `01b3783730f6830450c68a411ac2068ae9eaed03a1ff0d2f8cb49f60b219996e` |
| `SHA256SUMS` | `5da8101355107c06dc7eb15ff141962500bb23d8b2086ee40fae328b93272219` |
| `lean/HBRIIntertwiner.lean` | `9bd45e2285599d4f93e615ab3a57ab4c32371d2d972754134249bb840f34482f` |
| `lean/VerifyAxioms.lean` | `c32b3a2bd37725b55d87f477a209b4ac75cc5439e3ed5e7cb5e80f379341dff8` |
| `lean/check_axioms_strict.py` | `139db9e01b861a9c2c8ff0f7ea651df5b45da98e0bffe9e0a5d05d4d1623997d` |
| `lean/lake-manifest.json` | `45adf13f8bfa1bcc89fc0799ec6705eb70dff89420362a6c6f45cb7a3879c80f` |
| `lean/lakefile.toml` | `ff609ea167930901ecad3a5a1be4de6a1d394618c58d00ee56a92ef15427246c` |
| `lean/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `paper/main.tex` | `6b542494bb2c2b09bac02ef0cbed29cbd21127ffa6b8ed93c258143339c15c2a` |
| `paper/references.bib` | `8fd3ae52f358f1e660751b7c2fb8421bafff6fcc49babfab3505f0cb07c212fc` |
| `python/BENCHMARK_SUMMARY.md` | `f1041971aea67a8ea3fc3744d1f17b432881275c15cce9d7561439912a7a9f00` |
| `python/benchmark_results.json` | `a8e3d71c67019a32575161fd3e52c7dad5ac0db4bfe5ffefe2588216fc0cd827` |
| `python/benchmark_spec.json` | `c49fee84927b1a972e0fd8046c0209e1da52926d055c9e4785f1425c3da57edd` |
| `python/test_hbri_exact_q.py` | `4c4008fcd056dc9e3dd1c2b7f1118a04b1d9731b4e700bd2c38c76aaeae5abea` |
| `python/verify_hbri_exact_q.py` | `b70dfc52945a2cca553074b563237026c63b810854e9899dbba0c9eef37ff145` |
