# HBRI & Plato's Key Standalone Publication Stage Receipt

- **Date (UTC):** `2026-12-05T20:52Z`
- **Role / Directive:** `hbri-paper-draft` (`#6839`, `$HOME/Projects/expedition/scratch/BRIEF_hbri-paper-draft.md`)
- **Stage Status:** **`LOCAL_STAGE_PASS`** (`$0.00` live spend; **0 pushes / 0 remotes / 0 GitHub or HF uploads** — ready for blinded council review)
- **Staged Repository:** `$HOME/Projects/expedition/publish/hbri-platos-key/` (target public repo: `Foundation-0/hbri-platos-key`, `Apache-2.0` `LICENSE`)
- **Git Commit (`git rev-parse HEAD`):** `8d4fd93dc0e8c1b6cdb2c87ae6e0d3a21f8874fc` (`main`, 1 clean root commit, `18` tracked files, `+13,349` lines, `dirty=0`, `remotes=0`)
- **Companion Upstream PR Leads Note:** `$HOME/Projects/expedition/scratch/PLATO_PORTALS_UPSTREAM_LEADS.md` (`6` lines, `aletheia audit-check --safety-scan --include-host-hygiene PASS`)

---

## 1. Verification Matrix

| Gate | Command / Scope | Observed Verdict & Exact Digests |
| :--- | :--- | :--- |
| **Lean `4.36.0` Formal Kernel** | `python3 -I -B lean/check_axioms_strict.py lean` (isolated clean `lake build`, uncached `VerifyAxioms.lean`, `lake env leanchecker --fresh` on both modules) | **`PASS` (`RC=0`):** `leanprover/lean4:v4.36.0`, `0` external Lake packages, `0` compiler warnings, **`353/353` zero-axiom `[]` theorems** (`HBRICore: 221`, `BalancedWhiteningAlignment: 59`, `CSRSparseEditSoundness: 43`, `BottleneckHolonomyObstruction: 30`), `one_to_one_verify_axioms_match=true`, `leanchecker --fresh` **`PASS`** (`HBRIIntertwiner` & `VerifyAxioms`), bit-exact `.olean` hashes (`HBRIIntertwiner.olean` `12915da8...`, `VerifyAxioms.olean` `7d6857eb...`), **`DOT_LAKE=0`**. *(Note: Lean `4.36.0` `lake build` has no `-j` flag; `README.md` uses `lake build` and `check_axioms_strict.py` runs sequential build of the 2-module package.)* |
| **Python Exact-$\mathbb{Q}$ Benchmark (`3x -I`)** | `python3 {-I -B, -I -O -B, -I -B -W error} python/verify_hbri_exact_q.py --check` | **`PASS` (`3/3`, `RC=0`):** bit-exact canonical JSON `sha256:3d701da7908b26362977f284a814369c94f7f6c099eea987c7d329c8711bd6cb`, `8/8` verification gates `True`, `24/24` fail-closed negative controls `REJECTED_AS_EXPECTED`, `5/5` exact-$\mathbb{Q}$ suites (`T1..T5`) verified bit-identical to Stage-1 R3 blinded-PASS witness, AST purity (`asserts=0, floats=0, divs=0, pows=0, forbidden_calls=0`), peak RSS `<= 256 MiB`. |
| **Python Unit Tests (`3x -I`)** | `python3 {-I -B, -I -O -B, -I -B -W error} python/test_hbri_exact_q.py -v` | **`PASS` (`3/3`, `9/9 OK` per run):** `6.805s`, `5.618s`, `6.004s`; `0` bare asserts, `PYCACHE=0`. |
| **LaTeX & BibTeX Verification** | Static syntax, delimiter, environment, label/ref, escape, & BibTeX coverage audit on `paper/main.tex` (`382` L) + `paper/references.bib` (`204` L) | **`SYNTAX_PASS` (`NO_LOCAL_TEX_COMPILER`):** `pdflatex`, `tectonic`, `xelatex`, `lualatex`, `bibtex`, `latexmk` are not installed on this host (no `paper/main.pdf` generated). Static verification passed: balanced environments & braces, `23/23` cited BibTeX entries (`0` missing, `0` unused), `21` labels with `12/12` valid cross-refs, `1,444` even `$` delimiters, `0` unescaped `_`/`%`/`#` in prose or `\texttt`. |
| **Public Hygiene & `audit-check`** | `aletheia audit-check . --safety-scan --include-host-hygiene --lean-audit --allow-project-import HBRIIntertwiner` + strict internal-ID grep + binary scan | **`PASS` (`RC=0`):** `18/18` files scanned (`3` `.py`, `3` `.json`, `2` `.lean`), `safety_findings=0`, `leak_count=0`, `bare_assert_count=0`, `crlf_count=0`, `lean_findings=0`, `lean_notices=0`, `path_findings=0`, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `DOT_LAKE=0`, `SYMLINKS=0`, strict internal-ID grep `0` hits (`Track *`, `EXP-*`, `KG*`, `SOP-*`, `CS-*`, `AUDIT-*`, `P492..P494`, `R5`, `#6xxx`, host paths, worker/model routing chatter). |
| **Checksum Manifest (`SHA256SUMS`)** | `sha256sum -c SHA256SUMS` (sorted `LC_ALL=C`) | **`PASS` (`17/17 OK`):** `SHA256SUMS` `sha256:2b4bdb28efe9f79c10d4ae1c5eae701d4e3b6aa5cc89d8423b4758032ef62c57`. |

---

## 2. Prose Voice (`apros`) & Scientific Scope Checklist

- **`apros` Composed Research Prose (`SOP-24`):** `README.md`, `PAPER.md`, and `paper/main.tex` follow `apros` composed research register (opening directly on the core mechanistic proposition, dense causal prose without generic filler or self-narrating signposts, economical uncertainty framing, zero leaked biography from skill examples).
- **Four Core Mechanisms Covered with Exact Citations:**
  1. **Spectral Anisotropy & Whitened Procrustes + Live 3-Arch Diagnostics:** `Qwen2.5-1.5B` ($\kappa_{64}=950{,}828.8$, `92.02%` Top-1) $\leftrightarrow$ `Gemma-4-E2B` ($\kappa_{64}=83.0$) $\leftrightarrow$ `Inkling-2-Mini` ($\kappa_{64}=137.9$); `69.8%–99.4%` (`mean 90.2%`) Ridge NMSE closure, `+17.8%..+78.8%` full-prefix causal grafting KL reduction (Holm $p=0.0030$), plus honest reporting of both failed held-out transfer criteria (`4/6` `LayerPermW` null failures on `Qwen` pairs + `<80%` closure on `Gemma4 <-> Inkling`, and `0` passing bridge-free causal depth predictors).
  2. **Read-Observability `HBRI` vs. Unweighted Geometry:** Exact `T_HBRI == T_CCA` boundary (`0` vs `4` variance-PCA on $\Omega=I_4, r=2$) and `120/120` vs `<= 2/120` (`mKNN` `2/120`, `PCA-3` `0/120`, `CCA-3` `0/120`, misspecified-$\Omega$ `0/120`) separation, explicitly resolving `ROSETTA` (`arXiv:2610.12871v1`) Theorem 1's free $\mathrm{SO}(K-r)$ null-space gauge fibre & Theorem 2's $\|\boldsymbol{z}_\perp\|$ wall and *By Their Own Making* (`alphaXiv:2611`) Proposition 1's correlated read-null nuisance gap.
  3. **Constructive Bottleneck Holonomy Obstruction ($\forall d_{\text{hub}} < d_{\text{true}}$):** Fraction-free constructive Gaussian elimination (`findIntKernel`/`findRatKernel`, `30/30 []`), `6->4->6` rectangular bottleneck (`8/145`, `3984/145`, `2`, `0`, `1`, `54`), and certified $\mathrm{SO}(2)$ polar 3-plane Grassmannian loop holonomy (`8/325 > 0`, projector loop `1,081,517/3,570,125`).
  4. **Copy-on-Write CSR Zero-Spillover vs. Dense Parametric Spillover:** Parametric Lean `4.36.0` non-interference & Gustavson 2-hop soundness (`43/43 []`), `0/21` CSR vs `19/21` linear / `21/21` quadratic gated-MLP spillover on $V_{24}$ (`0/21` + `0/5` vs `16/21` in causal `T3`), positioning against *Ladybug*/*Latentpedia*, *By Their Own Making*'s `OrthogonalExpandingLoRALinear` shared-entity key overlap, and *RSInfer*'s (`arXiv:2612.05815v1`) `live` (`r1`) / fixed-address `state` (`r4`) serving taxonomy & bounded TLC TLA+ models.
- **Honest Novelty Separation (`Tier 0 / Tier 1 / Tier 2`):** Classical whitening/Procrustes/OLS algebra (Tier 0) and mechanised Lean + exact-$\mathbb{Q}$ + live 3-arch diagnostics (Tier 1) are cleanly separated from the conditional Zero-Donor CSR $\to$ `HBRI` $\to$ 1-Slot Neutral Placeholder Memory Bus (Tier 2, explicitly marked untested at production scale with `+5 pp` / `+10 pp` / `+20 pp` pre-registered falsification thresholds).

---

## 3. Exact Staged File Manifest (`18` Files Tracked in `8d4fd93`)

| File | SHA-256 |
| :--- | :--- |
| `.gitignore` | `8216657b823b56a6235fad8397cfd847f40617f9cd8e6ffa38361786c3be64b2` |
| `LICENSE` | `88ccd9f827668d45de0ef2b65a0b1c9393e9ef8e2ca5f967f018dbafb60f744e` |
| `PAPER.md` | `fbe7e4733d3b074c7fb5809d11b9d7820b140df22622ce63e68f10087357f550` |
| `README.md` | `4dd19c08e5e4ab9784b91c88cb0fa96d4f25e3428d8967ec62c837c78bffae96` |
| `SHA256SUMS` | `2b4bdb28efe9f79c10d4ae1c5eae701d4e3b6aa5cc89d8423b4758032ef62c57` |
| `lean/HBRIIntertwiner.lean` | `f8be7df119ea8e122b7b42e3057905422b392ce4970a1d6a58ee766a77768f88` |
| `lean/VerifyAxioms.lean` | `a3e679524ab196ca162fa7a71d77f3eeae0ded5bcc274bf5fdcfb9cd194c283d` |
| `lean/check_axioms_strict.py` | `43636d5a71239d6142608f24377079bc31d494796a7920ce50495d22dfd2a75d` |
| `lean/lake-manifest.json` | `45adf13f8bfa1bcc89fc0799ec6705eb70dff89420362a6c6f45cb7a3879c80f` |
| `lean/lakefile.toml` | `ff609ea167930901ecad3a5a1be4de6a1d394618c58d00ee56a92ef15427246c` |
| `lean/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `paper/main.tex` | `8b6975d4a19dd620530a0929a0962a219e2e06d9c2786d8a7bea9ff806950a73` |
| `paper/references.bib` | `9aad602085c01fc7713d1f700e0c5fc1b2f2be0e101806353ad66bd2ade50723` |
| `python/BENCHMARK_SUMMARY.md` | `c3a87c59978d8744165c142b8a356b94a075a196e078278dab4a554269ea4b58` |
| `python/benchmark_results.json` | `3d701da7908b26362977f284a814369c94f7f6c099eea987c7d329c8711bd6cb` |
| `python/benchmark_spec.json` | `14dfef624212457625bf80f84cf84a72f53d28e5119383174b192f19f38e7720` |
| `python/test_hbri_exact_q.py` | `e31cb609c96db42afda933dd18f50667f8805e55f7af3f064fc15cdf9dc22c12` |
| `python/verify_hbri_exact_q.py` | `6cb617b4a103e140344b7bce0d59e3c20bd95011dc3a0d91759084cb5c44f03a` |
