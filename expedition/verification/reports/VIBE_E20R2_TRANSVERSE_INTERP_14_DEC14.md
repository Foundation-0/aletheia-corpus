# Blinded Adversarial Re-Audit Report — `Moissanite-Labs/transverse-interp#14` (`VIBE-E20r2`)

- **Target PR:** [`Moissanite-Labs/transverse-interp#14`](https://github.com/Moissanite-Labs/transverse-interp/pull/14) (`feat/sleep-consolidation-alphaxiv-paper`, `papers/sleep-consolidation-resolvent/` + `.github/workflows/build-sleep-paper-pdf.yml`)
- **Audited Commit:** `1c047f0579fac3cda0a03a89cff9218995a2d36c` (`state=OPEN`, `mergeable=MERGEABLE`, `mergeStateStatus=CLEAN`, base `main@d7fb9806f7619b390f92f0e1871b1a29399cbac7`, `8` added files, `2,259` additions, `0` deletions; supersedes prior `VIBE-E20` commit `7e79835fb3a30507aa1406495070c84a21c67b46`)
- **Audit Date (UTC):** `2026-12-14`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`--model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --max-turns 35 --time-limit 360 --output text`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` bash executed [1 attempted `file_system.bash` denied cleanly by RO tool policy], 100% blinded prompt with `0` model/vendor/tier/CLI/internal-ID hints; `rc=0`, `184.4s`, `steps=9`, `718,881` input / `617,984` cached / `15,483` output tokens, `8/8` snapshot files read)
- **Snapshot Lifecycle:** Exported exact `1c047f0579fac3cda0a03a89cff9218995a2d36c` PR files (`8/8`) into `$HOME/.cache/aletheia-snaps/ti14_r2_audit/` (`chmod -R a-w`); cleaned up (`chmod -R u+w`, `rm -rf`, `rmdir` parent) and verified deleted post-verdict.
- **Live GitHub CI (`gh pr checks 14 --repo Moissanite-Labs/transverse-interp`):** **10/10 GREEN** (`0` failing, `0` pending, `0` skipped, `0` cancelled) — `CodeQL`, `CodeQL/Analyze (actions)`, `CodeQL/Analyze (python)`, `Transverse Interp Verification CI` (`empirical-arms-cpu-verify`, `hygiene-and-theory-python` `3.11`/`3.12`/`3.13`, `lean436-formal-kernel`, `paper-assets-verify`), and `Sleep Consolidation Paper PDF Build` (`verify-and-build-pdf`, run `49183525360`, `conclusion=success`).
- **Compiled CI PDF Artifact:** `sleep-consolidation-resolvent.pdf` (artifact ID `16704429986`, `769,590` B zip / `787,697` B raw PDF, `26` pages, A4 `595.276 x 841.89 pts`, `pdfTeX-1.40.28`, `CreationDate=Thu Jan 1 00:00:00 1970 UTC`, PDF `sha256=57c9c0120136f994f8c20f963d13f2dcf4fdf8e98db057b0a9ab0395cd1e3560`, zip `sha256=2fda2f78d95dab6f02c00bfd7629938483eab0ddef2bbae5c8b683f6104da905`, `expired=false`).

---

## 1. Verdict & Resolution of Prior Blockers (`B1–B6`)

- **OVERALL VERDICT:** **`PASS_WITH_NITS`** (**`0` blockers** — blinded `vibe/mistral-large-4-0` returned **`PASS_WITH_NITS` / `READY` / `0 blockers`**, corroborated by independent offline mechanical verification and CI log `49183525360` audit; **0** security, secret, host-path, AI-vendor, internal-tag, or `WC_PRIV` leaks).
- **AlphaXiv Submission Readiness:** **`READY`** — all `6/6` prior blockers (`B1–B6`) and all `11/11` prior nits from `VIBE-E20` are cleanly resolved, and the deterministic 26-page CI PDF compiles with `0` table overflows and max `Overfull \hbox = 3.58624pt < 15.0pt`.

| Prior ID | Resolution Status | Verified Evidence at `1c047f0579fa` |
| :---: | :---: | :--- |
| **B1** (PDF table overflow) | **RESOLVED** | All `9/9` tables migrated to `\begin{tabularx}{\textwidth}` (`\footnotesize` / `\scriptsize` + custom `P`/`L` wrapping columns). CI run `49183525360` shows **`0` table overflows** and only `1` `Overfull \hbox` across all 26 pages (`3.58624pt` at display eq. `main.tex:321`, well `< 15.0pt`), fail-closed via `verify_paper.py --check-log main.log --max-overfull-pt 15.0`. |
| **B2** (Undefined $d_1, d_2$) | **RESOLVED** | `main.tex:296-300` & `PAPER_DRAFT.md:90-94` state exact inverse identity $R - S = R H_{\mathrm{off}} S$, $[R,S]=0 \iff [H_{\mathrm{blk}}, H_{\mathrm{off}}]=0$, and explicitly define cleared integer adjugates $\widetilde{R}(H_{\mathrm{blk}}+aI) = d_1 I$, $(H+aI)\widetilde{S} = d_2 I$ ($d_1, d_2 \in \mathbb{Z}\setminus\{0\}$) obeying $d_2\widetilde{R} - d_1\widetilde{S} = \widetilde{R}H_{\mathrm{off}}\widetilde{S}$ and $[H_{\mathrm{blk}}, H_{\mathrm{off}}]\widetilde{R}\widetilde{S} = (H_{\mathrm{blk}}+aI)(H+aI)[\widetilde{R},\widetilde{S}]$ (reducing to $R-S=RH_{\mathrm{off}}S$ at $d_1=d_2=1$). |
| **B3** (Pending GPU contradiction) | **RESOLVED** | `0` `[Pending` / `[Future work` draft markers. Consistent `3/7` live-GPU validated (`USWS`, *Drosophila* Schmitt, Torpor) vs `4/7` explicitly deferred (`Microsleeps`, `Cephalopod AS/QS`, `Cnidarian MoE bond-Laplacian`, `Sleep-budget duty cycles`) across Intro (`L62`), §5 (`L258`), Table 1 (`L262-276`), §7 (`L647`), §8 (`L653`), `PAPER_DRAFT.md` (`L24, 86-98, 185-187`), and `EVIDENCE_LEDGER.md` (`L29`). |
| **B4** (`Inkling` `12 x 3 = 48`) | **RESOLVED** | Explicitly decomposed across `main.tex:479, 501`, `PAPER_DRAFT.md:139`, and `EVIDENCE_LEDGER.md:23` as `24` physical layers = `6` prelude + `12`-layer recurrent core $\times 3$ passes + `6` postlude = `48` logical routed steps (`6 + 36 + 6 = 48`). |
| **B5** (Incomplete BibTeX) | **RESOLVED** | `71/71` BibTeX entries complete (`0` missing title/author/year/venue, `0` placeholder authors, `0` unescaped special chars, `0` BibTeX warnings/errors in CI `.blg`, `71/71` unique keys cited in `main.tex`, `40` DOIs). |
| **B6** (`N0` leak + 9,684-char abstract) | **RESOLVED** | `0` occurrences of `N0`/`N1`/`N2`/internal tags across `8/8` PR files (`Prior art` used cleanly). Abstract condensed to **`1,831` chars** (`189` words) in `main.tex:42` and **`1,704` chars** in `PAPER_DRAFT.md:7` — both strictly `<= 1,920` chars (enforced by `verify_paper.py`). |

### Prior `VIBE-E20` Non-Blocking Nits (`11/11` Resolved)

- **Gauss–Seidel closure (`main.tex:282`):** Explicitly defines $h_{11}, h_{22} > 0$, $h_{12}$ ($h_{11}h_{22}>h_{12}^2$), $h_{11}x_{j+1} = -h_{12}y_j$, $h_{22}y_{j+1} = -h_{12}x_{j+1} \implies (h_{11}h_{22})^m y_m = (h_{12}^2)^m y_0$ (verified exact).
- **Family-3 `thm:pac_glymphatic` (`main.tex:120-125`):** Explicitly states $K \in \mathbb{Z}_{>0}$, integers $0 < p < q$, $x_0 \in [0, L)$, and $(p+1)(q-p) \ge p+1 > p$.
- **Duty-cycle boundary (`main.tex:315-322`):** Piecewise excess gives both interior $\frac{\kappa}{\eta}(\eta-\eta_*)^2 \ge 0$ ($wd \le c\kappa$) and saturated boundary $\frac{1-\eta}{c\eta}(wd - c\kappa\eta) > 0$ ($wd > c\kappa, \eta \in (0,1)$) — both verified exact.
- **Quadratic form $Q_H$ (`main.tex:325-329`):** Explicitly defines $Q_H(v) := v^\top H v$ with $w = w_\parallel + u$.
- **Locally defined shorthand (`main.tex:245, 247-250, 303`):** $a$-normalised objective $\mathcal{L}_\lambda$, ridge leverage $\ell_i(\lambda)$, $P_{\lambda,ij}^2$, $L^{(\lambda)}_{ij}$, and cleared bond-Laplacian $(B, r, k, R, d, P, L^c)$ all defined locally and verified algebraically exact.
- **`README.md:19-24` theorem/mutant totals:** Explicitly separates `480` core sleep corpus (`300/300` mutants) + `264` companion flat-rotation study (`168/168` mutants) = `744` theorems / `468/468` mutants combined.
- **Section 6 title (`main.tex:333`):** Updated to *Empirical Validation Across Five Transformer Architectures*.
- **Nanbeige cross-part run drift (`main.tex:437-438`, `PAPER_DRAFT.md:135`):** Explicitly documented (`batch_size=1` vs `4` for `5/16` vs `6/16`; FP32 Cholesky vs FP16 cached residual for `wt_safe_1`).
- **British spelling (`apros`):** `0` `-ize` words across all four prose files (`main.tex`, `PAPER_DRAFT.md`, `EVIDENCE_LEDGER.md`, `README.md`).
- **CI pinning & verifier hardening:** All `3/3` Actions pinned to 40-char commit SHAs (`checkout@11d596...`, `setup-python@a26af6...`, `upload-artifact@ea165f...`), `timeout-minutes: 25`, `verify_paper.py` checks workflow SHA pins, abstract caps, BibTeX completeness, `N0/N1/N2`, draft markers, `.log` overfull threshold, and `.blg` warnings.
- **Qwen4 denominator & rounding (`main.tex:526, 528, 536, 539`):** Denominator KLD `0.04584 -> 0.57640` (`12.57x` / `12.6x`) and exact `-55.76%` (`-55.8%`, `1.0234 -> 0.4528`) stated explicitly.

---

## 2. Independent Mechanical Reproduction (Offline CPU + CI Run `49183525360`)

Executed on a clean writable temporary copy (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, local RAM `<200 MiB`):

- **`SHA256SUMS` Integrity:** `sha256sum -c SHA256SUMS` passed `6/6` (`EVIDENCE_LEDGER.md`, `PAPER_DRAFT.md`, `README.md`, `main.tex`, `references.bib`, `verify_paper.py`).
- **3-Mode Isolated Verifier Parity (R4):** `verify_paper.py --check-sha` produced byte-identical `PASS` across `-I -B`, `-I -O -B`, and `-I -B -W error` (`files_checked=6`, `workflow_checked=true`, `sha256_checked=6`, `abstract_tex_chars=1831`, `abstract_md_chars=1704`, `bib_complete_entries=71`, `bib_keys=71`, `unique_cites=71`, `cite_tokens=135`, `labels=28`, `refs=30`, `failures=[]`).
- **AST & Hygiene Audit (`8/8` PR files):**
  - `0` bare `assert` statements in `verify_paper.py`.
  - Balanced LaTeX `\begin`/`\end` environments; `71/71` `\cite` keys matched against `references.bib`; `30/30` `\ref` targets matched against `28` `\label`s.
  - `0` host paths (`/home/`, `/Users/`), `0` secrets/tokens, `0` `N0`/`N1`/`N2`/`Track S*`/`EXP-*`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`LPI-*`/`#45xx`/`aletheia`/`swarm` strings, `0` AI/model/vendor/CLI names, `0` `WC_PRIV` / White Circle strings, `0` `[Pending`/`[Future work`/`TODO`/`TBD`/`FIXME` draft markers.
- **CI `pdflatex` + `bibtex` Log Audit (Run `49183525360`):**
  - `bibtex main` (`plain.bst`): `0` warnings, `0` errors.
  - Final `pdflatex` pass: `Output written on main.pdf (26 pages, 787697 bytes)`, `0` undefined references/citations, `0` unresolved `??` markers in `pdftotext` output.
  - `Overfull \hbox`: **`0` table overflows (`0/9`)**; only `1` total `Overfull \hbox` in the entire 26-page PDF (`3.58624pt` at `main.tex:321`, well below the `15.0pt` gate; `verify_paper.py --check-log main.log --check-blg main.blg --max-overfull-pt 15.0` returned `PASS`).

---

## 3. Remaining Non-Blocking Nits (Optional Polish — None Block AlphaXiv Upload)

| Severity | Source | Location | Finding & Optional Touch-Up |
| :---: | :---: | :--- | :--- |
| **minor** | Mech | `PAPER_DRAFT.md:95` | **Companion Markdown draft only (`main.tex:303` is exact):** Defines un-cleared orthogonal projector $P := K^{1/2}B(B^\top K B)^+ B^\top K^{1/2}$ ($\operatorname{rank}(B)=r$) alongside $\operatorname{tr}(P) = dr$ (conflating `bi0#5`'s cleared denominator $d$ with a "$d$-dimensional spring network"; for un-cleared $P$, $\operatorname{tr}(P) = r$). Align `PAPER_DRAFT.md:95` to `main.tex:303`'s cleared-denominator statement if editing later. Does not affect `main.tex` or compiled PDF. |
| **minor** | Blinded | `PAPER_DRAFT.md:56` | Quotes Frobenius contraction as `0.7837x -> 0.5575x` (4-decimal slice from `t95/g0.50` to `t90/g0.00`), whereas `main.tex:390` lists the full 5-step 3-decimal sequence `0.880 -> 0.784 -> 0.720 -> 0.697 -> 0.557`. Optional precision alignment (`0.880x -> 0.557x`). |
| **info** | Blinded | `main.tex:423` (`tab:part2`) | Table cell `"-34.90% (3.39x)"` combines KLD percentage drop with PPL reduction factor (`467.26 / 137.77 = 3.392x`); explained cleanly in prose (`L432`), slightly terse in-table. |
| **info** | Blinded | `main.tex:42` (abstract) | `KLD = 1.849` rounds body value `1.8492` (`3` decimal places in abstract vs `4` in body; harmless). |

---

## 4. Mathematical Rigor & Cross-Document Parity Summary

- **Blinded Reviewer Theorem Verification (`15/15 PASS`):** Independent re-derivation by `vibe/mistral-large-4-0` confirmed exactness across Families 1–4 (`Thm 3.1`–`3.4`), `Prop 4.1` (AM–GM), `Thm 4.2` (variational square completion + PSD $2\times 2$ Schur complement), §4.5 three-way resolvent unification (`WT-NREM` / `PC-WSC` / `Caelis` Faddeev–LeVerrier, ridge Foster leverage & PSD bond-Laplacian, $SU(2)$ Schmitt–Cayley), all seven comparative operators (`USWS` Schur/Gauss–Seidel/collision bounds, microsleep $T_*$, cephalopod $R-S=RH_{\mathrm{off}}S$ + cleared adjugates, cnidarian Foster/bond-Laplacian, *Drosophila* Schmitt dwell, piecewise duty cycle $\eta_*$, torpor $Q_H$ active-replay necessity), and all empirical scope boundaries.
- **Independent Algebraic Verification:** Re-verified exactness of the cleared commutator $[H_{\mathrm{blk}}, H_{\mathrm{off}}]\widetilde{R}\widetilde{S} = (H_{\mathrm{blk}}+aI)(H+aI)[\widetilde{R},\widetilde{S}]$, grounded ridge sensitivity $2x^\top L^{(\lambda)} x$, cleared bond-Laplacian $2x^\top L^c x$, dual Schur block $\mathcal{N}$, and piecewise duty-cycle excess $C(\eta) - C(\eta_*)$ in `main.tex`.
- **Numerical & Cross-Document Parity:** `100%` consistent across abstract, prose, all `9` LaTeX tables, `PAPER_DRAFT.md`, `EVIDENCE_LEDGER.md`, `README.md`, and `references.bib` (`106+140+234=480`, `112+100+88=300`, `480+264=744`, `300+168=468`, `6+12x3+6=48`, `3/7` live vs `4/7` deferred, and all KLD/PPL/chatter/stall/cliff/energy ratios recomputed within stated precision).
