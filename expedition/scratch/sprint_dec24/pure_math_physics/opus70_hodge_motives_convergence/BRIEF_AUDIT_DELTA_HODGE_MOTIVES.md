# Independent Blinded Delta Re-Audit — Hodge Theory & Motives Bridge (12 P1 + 6 P2 Closure)

## Role & Rules
You are an independent adversarial mathematical & code auditor conducting a **delta re-audit** of a revised pure-mathematics study bundle.
- Read-only snapshot directory (DO NOT modify any file inside):
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hodge_motives_bridge_delta_audit`
- Prior audit report (`PASS_WITH_FIXES | P0: 0 | P1: 12 | P2: 6`, read-only):
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hodge_motives_bridge_delta_prior_verdict.md`
- Author's item-by-item repair summary (read-only):
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hodge_motives_bridge_delta_repair_summary.md`
- Write your complete verdict ONLY to:
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hodge_motives_bridge_delta_audit_verdict.md`
- Any scratch replay or adversarial mutation scripts MUST be placed in `/tmp` and deleted before finishing.
- Pure CPU only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).

## Mandatory Audit Checklist
1. **Snapshot Integrity & R4 Replay:**
   - Verify `sha256sum -c SHA256SUMS.txt` (6/6 OK) BEFORE and AFTER your tests.
   - Replay `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 4` inside the read-only snapshot (confirm exit 0, 139/139 checks, 197/197 killed mutants, 0 survivors, 0 misattributed, 0 exception-only, 3 interpreter modes byte-identical, 0 `__pycache__`).
2. **Audit ALL 12 Prior P1 Items (`P1-01` .. `P1-12`) + ALL 6 Prior P2 Items (`P2-01` .. `P2-06`):**
   Verify every single item independently — do NOT trust the repair summary! Specifically scrutinize:
   - **`P1-01` (Fibre bound & quantifiers):** Check `MANUSCRIPT.md` Steps 1-5 and numerical test section + `STUDY_REPORT.md` — is the larger-degree sign, étale cover $\tilde{X}$, bound $24$ on fibre/primitive generator, and $24|\ell(\pi^* f_1)|$ exact with zero quantifier slip?
   - **`P1-02` (Unit vectors in Theorem 6):** Are unit vectors explicitly required in Theorem 6 in both `MANUSCRIPT.md` and `STUDY_REPORT.md`?
   - **`P1-03` (SDP dual scope & self-contained all-degree certificate):** Independently check the newly added proof of Lemma 2 / all-degree bivariate polynomial feasibility in `MANUSCRIPT.md` AND the new `feasible` group (10 checks) in `verify_hodge_motives_bridge.py`! Is the program precisely defined, are discontinuous kernels properly excluded, and does the exact rational polynomial certificate genuinely prove feasibility for ALL degrees $k \ge 1$?
   - **`P1-04` & `P1-11` (Gap count, Appendix A arithmetic provenance & 27-entry table check):** Independently check the new Appendix A derivations (including $d = 30 \implies \le 74$ lines!) and the new `parity`/`table` verifier checks! Test whether perturbing multiple table entries by `±1` in a `/tmp` copy is genuinely caught!
   - **`P1-05`, `P1-06`, `P1-07`, `P1-08`, `P1-09`:** Independently check finite transport quantifier, zero base-value hypothesis + self-contained proof, similitude hypothesis in both branches, Nikolenko-Semenov-Zainoulline Thm 1.1 restriction on Rost decomposition, and narrowed why-peel wording.
   - **`P1-10`, `P1-11`, `P1-12` (3 prior mutation survivors):** Independently reproduce those 3 exact edits on a `/tmp` copy of `verify_hodge_motives_bridge.py` AND invent **at least 6 NEW adversarial mutations** targeting the newly added code (`feasible`, `parity`, `table`, Hessian finite-diff, exponential group law) to verify there are ZERO subtle survivors in the newly added code!
   - **`P2-01` .. `P2-06`:** Verify descent/cover refs (GPR Remark 12.5, LOP 2.1 & 2.2(ii)), `-D^2 log |N|` & `N > 0` orientation, Theorem 5 cyclic slot & octonion basis reproducibility, `W^j = W_{-j}` convention, Looijenga-Lunts novelty calibration, and unified dependency status table.
3. **Regression & Clean-Room Check:**
   - Check that no new mathematical error, hidden assumption, float contamination, bare `assert`, path leak, or internal tracking ID was introduced during the repair.

## Verdict Format
First two lines of `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hodge_motives_bridge_delta_audit_verdict.md` MUST be:
```
VERDICT: PASS | PASS_WITH_FIXES | FAIL
P0: <int> | P1: <int> | P2: <int>
```
Followed by:
- Concise item-by-item closure table covering `P1-01..P1-12` and `P2-01..P2-06` (`CLOSED` or `OPEN` + brief verification note).
- Independent scrutiny of the newly added Appendix A, Lemma 2 all-degree certificate, and `>= 6` fresh adversarial mutations on the new code.
- Any remaining P0/P1/P2 findings with exact file:line citations.
- Confirmation that the read-only snapshot remained 100% untouched (`sha256sum -c` OK before & after) and all `/tmp` scratch files were deleted.
