# Independent Blinded Delta-2 Re-Audit — Hodge Theory & Motives Bridge (Final 4 P1 + 4 P2 Closure)

## Role & Rules
You are an independent adversarial mathematical & code auditor conducting a **final delta-2 re-audit** of a revised pure-mathematics study bundle.
- Read-only snapshot directory (DO NOT modify any file inside):
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hodge_motives_bridge_delta2_audit`
- Prior delta audit report (`PASS_WITH_FIXES | P0: 0 | P1: 4 | P2: 4`, read-only):
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hodge_motives_bridge_delta2_prior_verdict.md`
- Author's item-by-item repair summary (read-only):
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hodge_motives_bridge_delta2_repair_summary.md`
- Write your complete verdict ONLY to:
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hodge_motives_bridge_delta2_audit_verdict.md`
- Any scratch replay or adversarial mutation scripts MUST be placed in `/tmp` and deleted before finishing.
- Pure CPU only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).

## Mandatory Audit Checklist
1. **Snapshot Integrity & Independent R4 Replay:**
   - Verify `sha256sum -c SHA256SUMS.txt` (6/6 OK) BEFORE and AFTER your tests.
   - Replay `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 2` inside the read-only snapshot (confirm exit 0, `140/140` checks, `200/200` killed mutants, `0` survivors, `0` misattributed, `0` exception-only, 3 interpreter modes byte-identical, `24` usage tests, `0` `__pycache__`).
2. **Audit ALL 4 Prior P1 Items + ALL 4 Prior P2 Items (Zero Trust of Repair Summary):**
   - **P1-1 (`STUDY_REPORT.md` Theorem 6 domain):** Confirm `a > 1`, `2 <= d < a^2`, unit vectors in $\mathbb{R}^d$ on distinct lines, and $i \neq j$ are explicit and consistent with `MANUSCRIPT.md`.
   - **P1-2 (Hessian homogeneity $\ell(E) \notin \{0,1\}$):** Inspect `verify_hodge_motives_bridge.py` and `mutate_hodge_motives_bridge.py` AND independently test fresh mutations (`\ell(E) -> \ell(E)^2`, `\ell(E)^3`, `|\ell(E)|`) on a `/tmp` copy to confirm the check truly kills them.
   - **P1-3 (Exponential linearity $v_0 \notin \{0,1\}$):** Inspect the new scaled/mixed-vector tests AND independently test fresh mutations (`v_0 -> v_0^2`, `v_0^3`) on a `/tmp` copy.
   - **P1-4 (Seidel cubic $Q = -(S-cI)M_1$ entrywise check):** Inspect the new check and mutant AND independently test `S-(c-2)I` and `S-(c+4)I` on a `/tmp` copy to confirm parity-insensitive swaps are truly killed.
   - **P2-1 (Real-$d$ Gegenbauer Beta density, Lemma 2):** Independently verify the Beta($\frac12, \frac{h-2}{2}$) moment formula, DLMF 18.10.4 reference, and non-integer $h > 2$ domain in `MANUSCRIPT.md` (including a quick `/tmp` exact rational check of the moment recurrence for non-integer $h$!).
   - **P2-2 (Theorem 4 summary wording):** Confirm `"closed positive cone"`, `"positive integer m, after clearing denominators"`, and integral class wording in `STUDY_REPORT.md`.
   - **P2-3 (`MANUSCRIPT.md` degree wording):** Confirm `"exact optimum with all degrees imposed"`.
   - **P2-4 (`run_r4.py` clean-room report scan + lowercase host-path fix):** Inspect `run_r4.py` and verify via a `/tmp` copy that synthetic host-path and tracking-number leaks injected into `STUDY_REPORT.md` are genuinely caught.
3. **Regression & Clean-Room Check:**
   - Verify no new mathematical error, hidden assumption, bare `assert`, float contamination, host path, or internal tracking ID was introduced.

## Verdict Format
First two lines of `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hodge_motives_bridge_delta2_audit_verdict.md` MUST be:
```
VERDICT: PASS | PASS_WITH_FIXES | FAIL
P0: <int> | P1: <int> | P2: <int>
```
Followed by an itemized closure table for all 4 P1 + 4 P2 items, independent `/tmp` mutation & real-$h$ check notes, and custody/SHA confirmation.
