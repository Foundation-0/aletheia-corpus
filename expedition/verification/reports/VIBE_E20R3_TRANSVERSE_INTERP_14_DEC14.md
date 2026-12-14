# Blinded Adversarial Re-Audit Report — `Moissanite-Labs/transverse-interp#14` (`VIBE-E20r3`)

- **Target PR:** [`Moissanite-Labs/transverse-interp#14`](https://github.com/Moissanite-Labs/transverse-interp/pull/14) (`feat/sleep-consolidation-alphaxiv-paper`, `papers/sleep-consolidation-resolvent/` + `.github/workflows/build-sleep-paper-pdf.yml`)
- **Audited Commit:** `ea62fa81de93c1738980e8e91d549ded6d6beeee` (`state=OPEN`, `mergeable=MERGEABLE`, `mergeStateStatus=CLEAN`, base `main@d7fb9806f7619b390f92f0e1871b1a29399cbac7`, `8` added files, `2,272` additions, `0` deletions; `2` commits ahead of prior `VIBE-E20r2` commit `1c047f0579fac3cda0a03a89cff9218995a2d36c`: `f162c1300b47` prose/parity rewrite and `ea62fa81de93` overfull-hbox clearance)
- **Audit Date (UTC):** `2026-12-14`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`vibe 3.2.1`, `--model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --max-turns 35 --time-limit 360 --output text`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` bash attempted/executed, 100% blinded prompt with `0` model/vendor/tier/CLI/internal-ID/style-corpus hints; `VIBE_RC=0`, `79.4s`, `steps=3`, `148,207` input / `60,416` cached / `7,786` output tokens, `8/8` snapshot files read completely across `9` `file_system.read_file` calls)
- **Snapshot Lifecycle:** Exported exact `ea62fa81de93c1738980e8e91d549ded6d6beeee` PR files (`8/8`) into `$HOME/.cache/aletheia-snaps/ti14_r3_audit/` (`chmod -R a-w`); cleaned up (`chmod -R u+w`, `rm -rf`, `rmdir` parent) and verified deleted post-verdict.
- **Live GitHub CI (`gh pr checks 14 --repo Moissanite-Labs/transverse-interp`):** **10/10 GREEN** (`0` failing, `0` pending, `0` skipped, `0` cancelled) — `CodeQL`, `CodeQL/Analyze (actions)`, `CodeQL/Analyze (python)`, `Transverse Interp Verification CI` (`6` jobs), and `Sleep Consolidation Paper PDF Build` (`verify-and-build-pdf`, run `49190017899`, `conclusion=success`).
- **Compiled CI PDF Artifact:** `sleep-consolidation-resolvent.pdf` (artifact ID `16706834464`, `747,004` B zip / `764,343` B raw PDF, `26` pages, A4 `595.276 x 841.89 pts`, `pdfTeX-1.40.28`, `CreationDate=Thu Jan 1 00:00:00 1970 UTC`, PDF `sha256=0773df4f2c4b886b6d12c522002cc349923628145c4b6b3b3b424e7b4de62928`, zip `sha256=a68b5ba0405ac8eeee3602ffdc271f7f85583e71f8be7dfb916c4d9d1ff9f31f`, `expired=false`, `0` `??` in `pdftotext`).

---

## 1. Verdict & Zero-Regression Summary Post Prose Rewrite

- **OVERALL VERDICT:** **`PASS_WITH_NITS`** (**`0` blockers** — blinded `vibe/mistral-large-4-0` returned **`PASS_WITH_NITS` / `0` blockers / `READY`**, corroborated by independent offline mechanical verification, CI run `49190017899` log inspection, and PDF artifact `16706834464` hash/`pdftotext` checks; **ZERO mathematical, numerical, citation, or hygiene regressions** from the full `apros` prose rewrite).
- **AlphaXiv Submission Readiness:** **`READY`** — every prior `VIBE-E20r2` nit (`4/4`) is now resolved, layout achieved **`0` Overfull `\hbox` (`max_overfull_pt = 0.0`)** across all 26 pages (down from `3.58624pt`), and the manuscript prose passed blinded evaluation as publication-grade.

### Resolution of All 4 Prior `VIBE-E20r2` Nits & Layout Tightening

| Prior `VIBE-E20r2` Item | Resolution Status at `ea62fa81de93` | Verified Evidence |
| :--- | :---: | :--- |
| `PAPER_DRAFT.md:95` `tr(P)=dr` convention | **RESOLVED** | `PAPER_DRAFT.md:95` now matches `main.tex:303` verbatim: cleared inverse $(B^\top \operatorname{diag}(k) B)R = d I_r$ ($d \in \mathbb{Z}\setminus\{0\}$), cleared projector $P := \operatorname{diag}(k) B R B^\top$, cleared trace $\operatorname{tr}(P) = dr$ (equivalently $\sum_b f_b = \operatorname{rank}(B)$ after dividing by $d$). |
| `PAPER_DRAFT.md:56` Frobenius norm slice | **RESOLVED** | Aligned to `main.tex:390`: full 5-step sequence `0.880x -> 0.784x -> 0.720x -> 0.697x -> 0.557x` paired with `global_max_abs` `1.4141 -> 1.6016 -> 1.8125 -> 2.0312 -> 2.2969`. |
| `main.tex:422` (`tab:part2`) `3.39x` clarity | **RESOLVED** | Cell updated to `\mathbf{-34.90\%} ($3.39\times$ PPL)`, explicitly distinguishing KLD reduction from PPL reduction factor. |
| `main.tex:42` abstract `1.849` vs `1.8492` | **RESOLVED** | Abstract in `main.tex:42` and `PAPER_DRAFT.md:7` now both match body/table/README/ledger at exact `1.8492`. |
| `main.tex:321` `Overfull \hbox = 3.58624pt` | **RESOLVED** | Section 8 & duty-cycle equation (`main.tex:314-321`) reformatted; CI run `49190017899` reports **`NONE (0 Overfull hbox warnings)`** and **`max_overfull_pt = 0.0`**. |

---

## 2. Independent Mechanical Verification (Offline CPU + CI Run `49190017899` + Artifact `16706834464`)

Executed on a clean writable snapshot before read-only lock (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, local RAM `<200 MiB`):

- **`SHA256SUMS` Integrity:** `sha256sum -c SHA256SUMS` passed `6/6` (`EVIDENCE_LEDGER.md`, `PAPER_DRAFT.md`, `README.md`, `main.tex`, `references.bib`, `verify_paper.py`).
- **3-Mode Isolated Verifier Parity (R4):** `verify_paper.py --check-sha` produced byte-identical `PASS` (`rc=0`, `stderr_len=0`) across `-I -B`, `-I -O -B`, and `-I -B -W error`:
  - `files_checked=6`, `workflow_checked=true`, `sha256_checked=6`, `failures=[]`.
  - `abstract_tex_chars=1776` (`<= 1,920`), `abstract_md_chars=1657` (`<= 1,920`).
  - `bib_complete_entries=71`, `bib_keys=71`, `unique_cites=71`, `cite_tokens=135`, `labels=28`, `refs=31`.
- **AST & Hygiene Audit (`8/8` PR files):**
  - `0` bare `assert` statements in `verify_paper.py`.
  - `0` non-LaTeX/non-`size` `-ize` spellings across all `4` prose files (`main.tex`, `PAPER_DRAFT.md`, `README.md`, `EVIDENCE_LEDGER.md`).
  - `0` host paths (`/home/`, `/Users/`), `0` secrets/tokens (only regex definitions inside `verify_paper.py:28-29`), `0` `N0`/`N1`/`N2`/`Track S*`/`EXP-*`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`LPI-*`/`#45xx`/`aletheia`/`swarm` strings, `0` AI/model/vendor/CLI names, `0` `WC_PRIV`/White Circle strings, `0` `[Pending`/`[Future work`/`TODO`/`TBD`/`FIXME` draft markers.
- **CI `pdflatex` + `bibtex` Log Audit (Run `49190017899`) & Downloaded Artifact `16706834464`:**
  - `bibtex main` (`plain.bst`): `0` warnings, `0` errors.
  - Final `pdflatex` pass (`3/3`): `Output written on main.pdf (26 pages, 764343 bytes)`, `0` undefined citations/references.
  - `Overfull \hbox`: **`0` warnings (`overfull_count=0`, `max_overfull_pt=0.0`)** across all 26 pages and all `9/9` `tabularx{\textwidth}` tables.
  - Downloaded artifact `16706834464` independently verified: zip `sha256=a68b5ba0405ac8eeee3602ffdc271f7f85583e71f8be7dfb916c4d9d1ff9f31f`, raw PDF `sha256=0773df4f2c4b886b6d12c522002cc349923628145c4b6b3b3b424e7b4de62928` (exact match to CI log), `26` pages A4, `0` unresolved `??` markers in `pdftotext`.

---

## 3. Blinded External Audit Summary (`vibe/mistral-large-4-0`)

- **Files Read (`8/8` Complete):** `main.tex` (`661L`, read in two slices `1-458` + `458-661`), `PAPER_DRAFT.md` (`198L`), `README.md` (`62L`), `EVIDENCE_LEDGER.md` (`29L`), `references.bib` (`742L`, `71` entries), `verify_paper.py` (`480L`), `SHA256SUMS` (`6L`), `.github/workflows/build-sleep-paper-pdf.yml` (`94L`).
- **Mathematical & Numerical Parity (`18/18` Checklist Items PASS):**
  - Independent re-derivation confirmed exactness of $R - S = R H_{\mathrm{off}} S$, $[R, S] = 0 \iff [H_{\mathrm{blk}}, H_{\mathrm{off}}] = 0$, cleared adjugates $d_2\widetilde{R} - d_1\widetilde{S} = \widetilde{R}H_{\mathrm{off}}\widetilde{S}$, cleared bond-Laplacian trace $\operatorname{tr}(P) = dr$ across both `main.tex` and `PAPER_DRAFT.md`, Frobenius contraction `0.880 -> 0.784 -> 0.720 -> 0.697 -> 0.557` + max-abs ringing `1.4141 -> 2.2969`, layer decomposition `6 + 12 x 3 + 6 = 48` logical (`24` physical), `3/7` live-GPU vs `4/7` deferred comparative operators, theorem/mutant totals (`106+140+234=480`, `+264=744`; `112+100+88=300`, `+168=468`), exact `1.8492` BF16 KLD parity, AM–GM ceiling $\lambda(1-F)^2 \le (1-\gamma)^2 a/4$, variational square completion (`thm:variational`), Schur complement $aH(H+aI)^{-1}$, Woodbury push-through `G(t)` & $\varphi(\lambda)-n$, pulsatile ceiling $L=pd/(q-p)$ + breach at $k=p+1$, duty cycle $\eta_* = \min(1, \sqrt{wd/(c\kappa)})$, REM window $1/2 < p/q < 2$, derived empirical ratios (`11.01x`, `73.9x`, `19.2408x`, `12.57x`, `-53.23%`, `-34.90%`, `-3.21%`, `37.0x`, `6.11x`, `3.39x`, `7/8160`, `7/2032`), and all `9/9` `tabularx` tables.
- **Prose Quality, Evidentiary Honesty & Reversible Analogies (`PASS`):**
  - Evaluated as publication-grade: direct, technically exact, free of hype/filler, consistent British spelling.
  - Strong evidentiary honesty: falsified gates, partial results, unrun/quarantined stages, deferred PGD gates, and the `1/2` white-box PGD bypass stated plainly alongside verified wins; formal proofs strictly separated from live GPU measurements.
  - Reversible analogies: biological mechanisms stripped to bare operators with explicit two-directional scope caveats and zero unsupported biological-equivalence claims.

---

## 4. Remaining Non-Blocking Nits (Ledger-Only Optional Polish — Zero Impact on `main.tex` or PDF)

| Severity | Location | Blinded Finding & Verified Clarification |
| :---: | :--- | :--- |
| **minor** | `EVIDENCE_LEDGER.md:19` | States "`140/140` theorems, `[]` axioms, `66,557` constants, `100/100` mutants, C11 `204.37 Mops/s`, `246` combined w/ `bi0#4`". The number `246` is combined **theorems** (`106 + 140 = 246`), not combined mutants (`112 + 100 = 212`, stated cleanly in `PAPER_DRAFT.md`), but omitting the noun "theorems" right after "`100/100` mutants" invites misreading. Optional touch-up: write "`246` combined theorems w/ `bi0#4` (`212/212` mutants)". Does not affect headline `300/300`, `main.tex`, or PDF. |
| **minor** | `EVIDENCE_LEDGER.md:16` | Uses unexpanded shorthand `D3Amp 1.295x -> 1.080x` (where `main.tex:388` writes `mean loop-2/loop-1 amplification` and `PAPER_DRAFT.md:111` writes `loop amp`), which the blinded reviewer naturally flagged as a possible typo for `DreamAmp`. Optional touch-up: replace `D3Amp` with `loop amp`. Does not affect `main.tex` or PDF. |
| **info** | `main.tex:42` / `verify_paper.py` | Blinded RO reviewer could not execute Python to count abstract chars directly, noting `verify_paper.py` enforces `<= 1,920`. Independently verified offline and in CI: `1,776` chars (`main.tex`) and `1,657` chars (`PAPER_DRAFT.md`), comfortably below `1,920`. |
