# Blinded Adversarial Audit Report — `Moissanite-Labs/transverse-interp#14` (`VIBE-E20`)

- **Target PR:** [`Moissanite-Labs/transverse-interp#14`](https://github.com/Moissanite-Labs/transverse-interp/pull/14) (`feat/sleep-consolidation-alphaxiv-paper`, `papers/sleep-consolidation-resolvent/` + `.github/workflows/build-sleep-paper-pdf.yml`)
- **Audited Commit:** `7e79835fb3a30507aa1406495070c84a21c67b46` (`state=OPEN`, `mergeable=MERGEABLE`, base `main@d7fb9806f7619b390f92f0e1871b1a29399cbac7`, `8` added files, `1,812` additions, `0` deletions)
- **Audit Date (UTC):** `2026-12-13`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`--model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --max-turns 35 --time-limit 360 --output text`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, 0 bash [1 attempted `file_system.bash` denied cleanly by RO tool policy], 100% blinded prompt with 0 model/vendor/tier/CLI/internal-ID hints; `rc=0`, `122s`, `steps=5`, `489,882` input / `349,184` cached / `12,799` output tokens, `9/9` snapshot files read)
- **Snapshot Lifecycle:** Exported exact `7e79835fb3a30507aa1406495070c84a21c67b46` PR files + `PR14_DIFF_AGAINST_MAIN.patch` into `$HOME/.cache/aletheia-snaps/ti14_audit/` (`chmod -R a-w`); cleaned up (`chmod -R u+w`, `rm -rf`) and verified deleted post-verdict.
- **Live GitHub CI (`gh pr checks 14 --repo Moissanite-Labs/transverse-interp`):** **10/10 GREEN** (`0` failing, `0` pending, `0` skipped, `0` cancelled) — `CodeQL`, `CodeQL/Analyze (actions)`, `CodeQL/Analyze (python)`, `Transverse Interp Verification CI` (`empirical-arms-cpu-verify`, `hygiene-and-theory-python` `3.11`/`3.12`/`3.13`, `lean436-formal-kernel`, `paper-assets-verify`), and `Sleep Consolidation Paper PDF Build` (`verify-and-build-pdf`, run `49179288181`, `conclusion=success`).
- **Compiled CI PDF Artifact:** `sleep-consolidation-resolvent.pdf` (artifact ID `16703466937`, `596,844` B zip / `608,028` B raw PDF, `25` pages, A4 `595.276 x 841.89 pts`, `pdfTeX-1.40.28`, `CreationDate=1970-01-01`, `sha256=90729d5e09f479b9697f78fc6c7269d6763591c0de241b40f51716baaa29ebb5`, `created_at=2026-12-13T23:33:16Z`).

---

## 1. Verdict & Blockers

- **OVERALL VERDICT:** **`NEEDS_CHANGES`** (**6 blockers** for AlphaXiv camera-ready submission: `3` flagged independently by blinded `vibe/mistral-large-4-0` + `3` confirmed by independent CI-log/BibTeX/mechanical audit; **0** security, secret, host-path, AI-vendor, or `WC_PRIV` leaks; mathematical core and `48/48` recomputed headline arithmetic checks are sound).
- **AlphaXiv Readiness:** **`NOT_READY_YET`** — must fix Blockers B1–B6 before public preprint submission (the rendered 25-page CI PDF currently clips right-hand columns off the page on 8 of 9 tables, contains an undefined cleared-denominator equation, contradicts itself on pending GPU tests, asserts `12 x 3 = 48`, omits `title` fields on 26/71 BibTeX entries, leaks internal tag `N0`, and has a 9,684-character abstract).

| ID | Source | Location | Blocker Summary & Required Fix |
| :---: | :---: | :--- | :--- |
| **B1** | Blinded (info) + Mech (CI log) | `main.tex:262-611` (CI run `49179288181`) | **Severe PDF table overflow & physical right-edge clipping:** All `9/9` tables exceed A4 text width (`451.28 pt`, `1 in` = `72 pt` right margin); **`8/9` overflow by `115.37 pt` to `253.70 pt` (`1.60–3.52 in`)**, physically clipping right columns off the page in `sleep-consolidation-resolvent.pdf`. **Fix:** Switch wide tables to `tabularx` (`\textwidth` with wrapping `X`/`p{...}` columns) + `\footnotesize` (or `\resizebox{\textwidth}{!}`) and add an `Overfull \hbox` threshold gate to `verify_paper.py`. |
| **B2** | Blinded + Mech | `main.tex:292-295`, `PAPER_DRAFT.md:91` | **Undefined cleared-denominator scalars in cephalopod resolvent equation:** Defines actual inverses $R = (H_{\mathrm{blk}}+aI)^{-1}$ and $S = (H+aI)^{-1}$, then writes $d_2 R - d_1 S = R H_{\mathrm{off}} S$ without ever defining $d_1, d_2$ (artifact leaked from cleared-denominator Lean adjugates). For actual inverses, the exact identity is $R - S = R H_{\mathrm{off}} S$ ($d_1 = d_2 = 1$). **Fix:** Replace with $R - S = R H_{\mathrm{off}} S$ (sign verified exact) or state the cleared-denominator adjugate statement explicitly. |
| **B3** | Blinded + Mech | `main.tex:255, 266-272, 299, 624-626, 631`; `PAPER_DRAFT.md:87, 92, 179`; `EVIDENCE_LEDGER.md:29` | **Direct internal contradiction on pending comparative GPU evaluations:** `main.tex:255` and `PAPER_DRAFT.md:87` state *"live GPU evaluations of these comparative operators remain [Pending live experiment]"*, directly contradicting Table 1 (`L266, 270, 272`) and §§6.5–6.10 (which already report live GPU runs for USWS, *Drosophila* Schmitt, and Torpor). Moreover, Table 1 (`L267, 268, 271`) + `L299` mark **4** operators untested (Microsleeps, Cephalopod AS/QS, Cnidarian bond-Laplacian, Sleep-budget extremes), while §7 (`L624-626`) and §8 (`L631`) list only **2** (microsleeps $T_*$ and MoE bond-Laplacian). **Fix:** Remove the blanket pending sentence and align §5, Table 1, §7, §8, `PAPER_DRAFT.md`, and `EVIDENCE_LEDGER.md` on the exact pending subset. |
| **B4** | Blinded + Mech | `main.tex:463, 484`; `PAPER_DRAFT.md:133` | **Architecture arithmetic error (`Inkling-2-Mini`):** Writes `"12L core × 3 passes = 48 logical steps"` alongside `"24/24 layers"`, whereas $12 \times 3 = 36 \ne 48$ (inherited shorthand from `siliquant#169` PR prose). **Fix:** State the exact layer-to-step decomposition explicitly (e.g., prelude + looped core passes + postlude summing to `48` over `24` physical layers) so the manuscript never asserts `12 × 3 = 48`. |
| **B5** | Mech + Blinded (partial) | `references.bib:62, 72, 224-251, 293-447` | **Incomplete / placeholder BibTeX bibliography:** **`26/71` entries** (`L293-447`, the entire comparative-biology reference block) are `@misc` entries **completely missing `title` fields**; `drq2026reconstruction` (`L62`), `dmo2026mixture` (`L72`), and `diaz2026...` use placeholder author strings (`{DRQ Authors}`, `{DMO Authors}`, `{Diaz Cisternas}`); `kanter1987associative` (`L224`), `lande1983measurement` (`L247`), and `aguillon2026cnidarian` (`L371`) omit journal/venue/DOI/URL. **Fix:** Populate full verified titles, authors, venues, and DOIs/URLs across all 71 entries. |
| **B6** | Mech + Blinded (info) | `main.tex:36-40, 269`; `PAPER_DRAFT.md:7-9, 80`; `EVIDENCE_LEDGER.md:18-20` | **Undefined internal novelty tag `N0` + oversized abstract:** Internal novelty tag `N0` appears `6` times (`main.tex:269` `N0 \cite{elmeligy2026bond}`, `PAPER_DRAFT.md:80`, `EVIDENCE_LEDGER.md:18-20`) without definition. Abstract (`main.tex:36-40`) is **1,126 words / 9,684 characters** (~1.5 pages; >5× over arXiv/AlphaXiv's 1,920-character metadata ceiling). **Fix:** Replace `N0` with plain prose (`Prior art`) and condense the abstract to ~220–280 words (`<=1,850` chars). |

---

## 2. Independent Mechanical Reproduction (Offline CPU + CI PDF Log Inspection)

Executed on a clean writable temporary copy (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, local RAM `<200 MiB`):

- **`SHA256SUMS` Integrity:** `sha256sum -c SHA256SUMS` passed `6/6` (`EVIDENCE_LEDGER.md`, `PAPER_DRAFT.md`, `README.md`, `main.tex`, `references.bib`, `verify_paper.py`).
- **3-Mode Isolated Verifier Parity (R4):** `verify_paper.py --check-sha` produced byte-identical `PASS` across `-I -B`, `-I -O -B`, and `-I -B -W error` (`files_checked=6`, `sha256_checked=6`, `bib_keys=71`, `unique_cites=71`, `cite_tokens=132`, `labels=28`, `refs=24`, `failures=[]`).
- **AST & Hygiene Audit (`8/8` PR files):**
  - `0` bare `assert` statements in `verify_paper.py`.
  - Balanced LaTeX `\begin`/`\end` environments; `71/71` `\cite` keys matched against `references.bib`; `24/24` `\ref` targets matched against `28` `\label`s.
  - `0` host paths (`/home/`, `/Users/`), `0` secrets/tokens, `0` `Track S*`/`EXP-*`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`LPI-*`/`#457xxx`/`swarm`/`aletheia` strings, `0` AI/model/vendor/CLI names, `0` `WC_PRIV` / White Circle strings.
  - Detected leak: `N0` internal tag (`6` occurrences, B6) and stale draft markers (`[Pending live experiment]`, `[Pending]`, `[Future work]`, B3).
- **CI `pdflatex` Log Audit (`run 49179288181`, A4 text width `451.28 pt`, `72 pt` right margin):**

| Element | `main.tex` Lines | `Overfull \hbox` | Exceeds Page Edge? |
| :--- | :---: | :---: | :---: |
| Table 1 (`tab:comparative`) | `262–275` | `+182.70 pt` (`+2.54 in`) | **YES (clipped)** |
| Table 2 (`tab:pilot`) | `348–374` | `+115.37 pt` (`+1.60 in`) | **YES (clipped)** |
| Table 3 (`tab:part2`) | `396–415` | `+226.18 pt` (`+3.14 in`) | **YES (clipped)** |
| Table 4 (`tab:part2b`) | `435–450` | `+188.83 pt` (`+2.62 in`) | **YES (clipped)** |
| Table 5 (`tab:inkling`) | `470–481` | `+242.49 pt` (`+3.37 in`) | **YES (clipped)** |
| Table 6 (`tab:qwen4`) | `499–514` | `+253.70 pt` (`+3.52 in`) | **YES (clipped)** |
| Table 7 (`tab:goedel`) | `534–547` | `+121.61 pt` (`+1.69 in`) | **YES (clipped)** |
| Table 8 (`tab:gemma`) | `567–581` | `+252.15 pt` (`+3.50 in`) | **YES (clipped)** |
| Table 9 (`tab:siliqwen`) | `601–611` | `+57.26 pt` (`+0.80 in`) | Margin spillover |
| Prose lines | `216–217`, `335–336`, `557` | `+5.12`, `+21.52`, `+30.49 pt` | Minor margin spill |

---

## 3. Non-Blocking Nits & Technical Issues

| Severity | Source | Location | Finding & Suggested Fix |
| :---: | :---: | :--- | :--- |
| **major** | Blinded | `main.tex:278` | **Undefined Gauss–Seidel closure variables:** Writes `(ac)^m y_m = (b^2)^m y_0` without defining `a, c, y_m`, and `a, b` collide with Family-1 scaling factors (`thm:shy`) and block matrices `A, B, C`. Define variables explicitly or omit the formula. |
| **minor** | Blinded + Mech | `main.tex:117-121` | **Missing hypotheses in Family-3 (`thm:pac_glymphatic`):** Claim that unbuffered awake drift exceeds $L$ by step $p+1$ implicitly requires $x_0 \ge 0$ and integrality $p, q \in \mathbb{Z}_{>0}$ (or $(p+1)(q-p)>p$). Also `K` in `Kr\cdot I_r` is undefined locally prior to §3.4. |
| **minor** | Mech | `main.tex:311-312` | **Boundary caveat on duty-cycle excess:** $C(\eta)-C(\eta_*) = \frac{\kappa}{\eta}(\eta-\eta_*)^2$ holds in the interior regime $\sqrt{wd/(c\kappa)} \le 1$, not at the clamped boundary $\eta_* = 1$. State the interior hypothesis explicitly. |
| **minor** | Blinded | `main.tex:320` | **Undefined quadratic form symbol:** $Q_{H_{\mathrm{true}}}(t)$ uses undefined `Q` and reuses `t`; define $Q_H(x) := x^\top H x$. |
| **minor** | Mech | `main.tex:242, 246, 299` | **Locally undefined shorthand symbols:** `L242` ($\ge \|\Delta\|_F^2$) requires specifying the $a$-normalized objective $\lambda\operatorname{tr}(\dots)+\|W'-\gamma W\|_F^2$; `L246` uses $P_{\lambda,ij}, L^{(\lambda)}$ without local definition (algebraic identity itself verified exact); `L299` uses $\operatorname{tr}(P)=dr, \operatorname{rank}(B), L^c, P_{ij}$ without defining $d, r, B, P, L^c$. |
| **minor** | Mech | `README.md:19-23` | **Sum mismatch in theorem/mutant breakdown:** Header states `480` Lean theorems / `300/300` mutants, while the 4 nested bullets (`bi0#4`, `bi0#5`, `continuum#59`, `math0#102`) sum to `744` theorems (`106+140+234+264`) and `468` mutants (`112+100+88+168`). Clarify `480` core sleep corpus + `264` companion `math0#102`. |
| **minor** | Mech | `main.tex:325` | **Narrow Section 6 title:** Heading reads *"Empirical Pilot on a Looped Transformer (Nanbeige4.3-3B)"* even though §§6.6–6.10 evaluate four additional architectures (`Inkling-2-Mini`, `Qwen4-35B-A3B`, `Goedel-Prover-V2-8B`, `Gemma-4-26B-A4B`, `SiliQwen-4-35B-A3B-v3`). |
| **minor** | Blinded + Mech | `main.tex:361, 405, 455` | **Unexplained cross-part run-to-run drift (`Nanbeige4.3-3B`):** 4-bit RTN prompt count is `5/16` (Table 2, Part 1) vs `6/16` (Table 3, Part 2); `wt_safe_1` BF16 KLD is `0.04752` (Table 3) vs `0.0503` (§6.5); 4-bit RTN is `0.45929`/`0.47453` vs `0.4583`/`0.4748`. Add a 1-sentence note explaining separate evaluation runs/harness deltas. |
| **minor** | Mech | `main.tex:37, 39, 66, 189, 206, 299, 341, 463, 560` | **`apros` British/American spelling drift:** Mixes British (`formalise` L37, `analyses` L66) with American (`formalizes` L299, `minimizer` L39/189, `normalized` L206, `summarizes` L341/463, `generalize` L560). Standardise consistently to British English per `apros`. |
| **minor** | Blinded + Mech | `.github/workflows/build-sleep-paper-pdf.yml:23, 24, 86`; `verify_paper.py` | **CI pinning & verifier coverage gaps:** GitHub Actions use mutable major tags (`@v4`/`@v5`), `apt-get` TeX Live packages are unpinned, and `timeout-minutes: 15` is tight for a cold TeX install. `verify_paper.py` omits `Overfull \hbox`, `.github/workflows/*.yml`, `N0`, and `[Pending` checks; `--check-sha` is opt-in (passed in CI). |
| **info** | Mech | `main.tex:508, 510, 518, 521` | **Omitted denominator & rounding nit (`Qwen4`):** `REM(2.00)` `12.6x` (`KLD 0.5764`) omits the denominator KLD (unlike the other 4 models); `(0.453 - 1.023) / 1.023 = -55.72%` is reported as `-55.8%` (rounding from unrounded values — state precision). |

---

## 4. Mathematical Rigor & Exact-Operator Parity Audit

Both the blinded reviewer and independent algebraic re-derivation confirmed the core mathematical structure is sound:

| Operator Family / Theorem | Independent Verdict | Exact Check Notes |
| :--- | :---: | :--- |
| Thm 3.1 (NREM-SHY protected downscaling / uniform-shrinkage obstruction) | **PASS** | `(b^2 - a^2)||u||^2`, `(a - b)^2 t^T H t` exact. |
| Thm 3.2 (REM anti-Hebbian window `1/2 < p/q < 2`, overdose cliff, `+3pn^2/(8q)` gap) | **PASS** | Margin signs match stability window; remark properly scopes to fixed-point stability. |
| Thm 3.3 (PAC `1:r:r^2` + pulsatile ceiling `L = pd/(q-p)`) | **PASS (w/ nit)** | Ceiling exact; step `p+1` claim needs explicit `x_0 >= 0` & integrality hypotheses (`L117-121`). |
| Thm 3.4 (Woodbury–Tikhonov push-through `G(t)`, `a = n/t`, `phi(0)=0`, `phi(n)=n`) | **PASS** | All three forms and spectral multiplier verified algebraically. |
| Prop 4.1 (AM–GM ceiling `(1-gamma)^2 a / 4`, equality iff `lambda = a`) | **PASS** | Verified exact. |
| Thm 4.2 (Variational square completion & PSD `2x2` Schur complement `aH(H+aI)^{-1}`) | **PASS** | Gradient, cross-term cancellation, and Schur identity verified. |
| §4.5 (`WT-NREM === PC-WSC === Caelis` resolvent identity; bond-Laplacian PSD; Faddeev–LeVerrier) | **PASS (w/ nit)** | Exact for `lambda = 1/a`; `2 x^T L^(lambda) x >= 0` verified exact; define `P_(lambda,ij), L^(lambda)` locally (`L246`). |
| USWS Fiedler / collision `P(k,E) = k(k-1)/(E(E-1))` (`7/8160`, `7/2032`) | **PASS (w/ major nit)** | Collision arithmetic exact (`7/8160 < 0.00086`, `7/2032 < 0.00345`); Gauss–Seidel closure (`L278`) has undefined `a, c, y_m`. |
| Microsleep `T_* = sqrt(beta/alpha)` & excess identity | **PASS** | Verified exact. |
| Cephalopod AS/QS resolvent discrepancy (`L292-295`) | **BLOCKER (B2)** | Sign exact for `R - S = R H_off S`, but `d_1, d_2` undefined. |
| Duty-cycle `eta_*` & excess identity (`L311-312`) | **PASS (w/ nit)** | Exact in interior regime `sqrt(wd/(c*kappa)) <= 1`; state boundary caveat. |
| *Drosophila* Schmitt dwell bound & Torpor necessity (`L318-320`) | **PASS (w/ nit)** | Active-curvature dominance `||t||^2 (1-gamma)^2 lambda^2 (lambda+2a)/(lambda+a)^2` verified exact; define `Q_H(x)`. |

---

## 5. Numerical & Cross-Document Parity Summary

- **48/48 arithmetic recomputations passed** within rounding tolerance across prose, all 9 tables, `PAPER_DRAFT.md`, and `EVIDENCE_LEDGER.md`, including theorem/mutant totals (`106+140+234=480`, `112+100+88=300`, `246`/`212`), KLD/PPL ratios (`-53.23%`, `6.11x`, `37x`, `-3.21%`, `-34.90%`, `3.39x`, `11.01x`, `19.2408x`, `73.9x`, `14.3x`, `12.6x`, `12.49x`, `7.77x`), null gaps (`-42.41%`/`-68.93%`), FWHT diversity & suppression (`-66.7%`, `-83.33%`, `-72.22%`, `-93.75%`), Triton speedup (`2.23x`), USWS collision bounds (`7/8160`, `7/2032`), NVML energy (`79,068.1 J = 21.96337 Wh`, `0.102942 J/tok`), expert counts (`36x256=9,216`, `4x256=1,024`), and verdict sums (`4/2/3`, `6/1/4/4`, `7/3/4`).
- **Remaining discrepancies** are fully captured in **B3** (pending experiment contradiction), **B4** (`12x3=48`), `README.md:19-23` (`480` vs `744`), `Nanbeige4.3-3B` cross-part run drift (`L361/405/455`), and `Qwen4` `-55.8%` vs `-55.72%` (`L510/521`).

---

## 6. Publication Readiness, `apros` Prose Hygiene & CI Security

- **Scope Honesty & Separation of Proof vs Empirics:** Strong. Formal Lean theorems are clearly bounded from empirical GPU ablations; negative/falsified outcomes (REM surrogate–oracle dissociation, FWHT diversity collapse, quarantined timeouts, `NO_GO` release, deferred PGD) are stated transparently without hype.
- **`apros` External Prose Check:** Clean voice — direct propositions, dense causal linkage, honest uncertainty, zero stock LLM intros or generic hype. Only remaining polish items are standardising British spelling (`formalise`/`minimiser`/`normalised`/`summarises`/`generalise`), trimming the 9,684-char abstract (B6), and removing internal/draft markers (`N0`, `[Pending live experiment]`, B3/B6).
- **CI Workflow Security (`.github/workflows/build-sleep-paper-pdf.yml`):** Sound structure (`permissions: contents: read`, path-scoped triggers, no secrets, deterministic `SOURCE_DATE_EPOCH=0` + `TZ=UTC`, 3-mode `verify_paper.py --check-sha`, fail-closed log/blg/`??`/page-count checks, `if-no-files-found: error`). Pinning Actions to commit SHAs and adding an `Overfull \hbox` gate in `verify_paper.py` will close the remaining hardening gaps.
