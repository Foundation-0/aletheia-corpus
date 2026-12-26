# FINDINGS — `VIBE-E20r2` (`Moissanite-Labs/transverse-interp#14`)

- **Target:** `Moissanite-Labs/transverse-interp#14` @ `1c047f0579fac3cda0a03a89cff9218995a2d36c` (`feat/sleep-consolidation-alphaxiv-paper`)
- **Verdict:** **`PASS_WITH_NITS`** | **Blockers:** **`0`** | **AlphaXiv Readiness:** **`READY`**
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, `rc=0`, `184.4s`, `steps=9`, `8/8` snapshot files read, `0` bash executed, 100% blinded prompt)
- **Live CI & PDF:** `10/10` CI GREEN; run `49183525360` (`verify-and-build-pdf` `success`), artifact `16704429986` (`sleep-consolidation-resolvent.pdf`, `26` pages, `787,697` B raw / `769,590` B zip, `sha256=57c9c0120136f994f8c20f963d13f2dcf4fdf8e98db057b0a9ab0395cd1e3560`, `CreationDate=1970-01-01`).
- **Prior Blockers `B1–B6` (6/6 Resolved):**
  - `B1`: `9/9` tables on `tabularx{\textwidth}`; `0` table overflows; single `Overfull \hbox = 3.58624pt < 15.0pt` (`main.tex:321`).
  - `B2`: Exact $R - S = R H_{\mathrm{off}} S$ + explicitly defined cleared adjugates $(d_1, d_2, \widetilde{R}, \widetilde{S})$ (`main.tex:296-300`).
  - `B3`: Exact `3/7` live vs `4/7` deferred across all sections/tables/docs; `0` `[Pending]` markers.
  - `B4`: `Inkling-2-Mini` `6 + 12x3 + 6 = 48` logical steps over `24` physical layers (`main.tex:479, 501`).
  - `B5`: `71/71` complete BibTeX entries (`0` missing titles/authors/venues, `0` `.blg` warnings, `71/71` cited).
  - `B6`: `0` `N0`/internal/host/secret/vendor/`WC_PRIV` leaks; abstract `1,831` chars (`main.tex`) / `1,704` chars (`PAPER_DRAFT.md`) `<= 1,920`.
- **Mechanical Parity:** `SHA256SUMS` `6/6 OK`; 3-mode R4 `verify_paper.py --check-sha` byte-identical `PASS` (`0` bare `assert`s, `workflow_checked=true`, `3/3` Actions SHA-pinned); `0` `-ize` spelling drift; `480 + 264 = 744` theorems & `300 + 168 = 468` mutants consistent.
- **Non-Blocking Nits (Optional, 0 Impact on PDF):** `PAPER_DRAFT.md:95` conflates un-cleared projector $P$ with cleared $\operatorname{tr}(P)=dr$ (`main.tex:303` is exact); `PAPER_DRAFT.md:56` Frobenius `0.7837x->0.5575x` vs `main.tex:390` 3-decimal `0.880->0.557`; Table 3 `(-34.90% (3.39x))` terse; abstract `1.849` vs `1.8492`.
- **Snapshot Cleanup:** `$HOME/.cache/aletheia-snaps/ti14_r2_audit/` and parent deleted & verified gone.
- **Full Report:** `verification/reports/VIBE_E20R2_TRANSVERSE_INTERP_14_DEC14.md`
