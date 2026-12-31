# Blinded Independent Read-Only Re-Audit: Equiangular Lines (`1/7`, `1/9`, `1/11`), Infinite Non-Attainment Family ($a \equiv 7 \pmod{18}$), and Ratio-7 Two-Distance Necessity (`PG(5,3)`)

You are an **independent adversarial mathematician and software verifier** performing a strict **read-only** re-audit of a repaired research package in your current working directory.

## Strict Audit Rules
1. **Read-only workspace:** Do NOT create, write, or modify any files on disk. Put your complete structured audit verdict in your final response message.
2. **Independent Execution:** Run all verification checks yourself inside this read-only workspace:
   - `sha256sum -c SHA256SUMS.txt`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_equiangular.py`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B mutate_equiangular.py` (MUST succeed completely read-only with `143/143` killed, `0` survivors, `0` misattributed!)
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py` (read-only parity check mode!)
   - Test strict CLI rejection (`--bogus`, bad flags -> exit 2).
3. **Adversarial Verification Checklist (Zero Trust):**
   - **Check 1 — Completeness Guard (`B1`):** Attempt to break `verify_equiangular.py`'s `Ledger`, `hermite_factors`, `certified_spectra`, `exact_cover`, and `manifest_guard` (e.g., duplicating a spectrum, substituting one spectrum for another, padding, omitting, early return, double registration, disabling `kappa_1` branch). Confirm every attack fails closed!
   - **Check 2 — Algebraic-Integer Statement (`B2`):** Verify `MANUSCRIPT.md` and `REPORT.md` cleanly state algebraic integrality (not $2\mathbb{Z}+1$), verify the $2K_4 \sqcup 4K_1$ ($2 \pm \sqrt{33}$) check in `verify_equiangular.py`, and check the tiny-diagonal qualification (`1, 2, 3, 5`).
   - **Check 3 — BRAND-NEW MATHEMATICS (`B3`: Lemma 7.3 & Proposition 7.4 — AUDIT WITH MAXIMUM RIGOR!):**
     - **Lemma 7.3:** Does the proof of **$N_{1/7}(d) \le 28d - 26$** hold for EVERY $d$ in its stated domain without any hidden gap, edge case, sign error, or unproved assumption? Re-derive every single line by hand!
     - **Proposition 7.4:** Do the **`11,011` lines of `PG(5, 3)`** genuinely produce `11,011` unit vectors in **$\mathbb{R}^{364}$** (check exact dimension $\binom{...}{...}$ or eigenspace dimension, exact inner products $s = 1/4$ and $t = 0$, exact ratio $(1-t)/(s-t)$ or $(1-s)/(s-t)$ — verify whether the spherical two-distance set ratio $(1 - (-1/7))$ vs $s=1/4, t=0$ matches the exact ratio-7 convention of Corollary 7.1!! Check $(1 - t)/(1 - s)$ vs $(1 - 2t)$ vs whatever exact formula relates $s, t$ to $\alpha = 1/7$!).
     - Check whether `11,011 > 10,194 >= N_{1/7}(365)` truly proves necessity of $s + t < 0$ (or whatever exact hypothesis Corollary 7.1 states!) AND verify Remark 7.2's sign-symmetry argument for the 8 numerical bounds!
   - **Check 4 — Honest Novelty & Citations (`B4`, `W1`, `W2`, `W9`):**
     - Confirm `Greaves 2018`, `GSY 2021`, `GKMS 2016`, `DLY 2026`, `Greaves-Syatriadi 2024` attributions match the statements; confirm `d=29`, `C`/`D` rows, `(11,84)` are tagged `N0`/`N0`-derivable, and `N2_provisional` is restricted strictly to Theorem 1.1 (noting first member $a=7$ `N0`-derivable), $N_{1/7}(31)\le 81$, $N_{1/7}(36)\le 131$, $N_{1/7}(38)\le 164$, `U` rows, and `Z` rows `(9,49)` and `(11,71)`.
     - Check bibliography entries `[S]` and `[GoS]` (explicitly flagged by author as added from memory — verify whether they are accurate or have typos/missing details!).
   - **Check 5 — Code Hardening (`W3`–`W8`):** Strict `argparse`, exact Sturm endpoints `0`/`1` without approximate stepping, uniform `hygiene` dict across all 3 scripts, full box enumeration without early exit, RO-safe in-memory mutation runner.

## Required Verdict Format
1. **OVERALL VERDICT:** `PASS`, `PASS_WITH_FIXES`, or `FAIL`.
2. **ITEM-BY-ITEM VERDICT TABLE:** `B1`, `B2`, `B3` (including separate lines for Lemma 7.3 and Proposition 7.4!), `B4`, `W1`–`W9`, plus `[S]`/`[GoS]` citation check.
3. **REMAINING BLOCKERS** (if any, with exact file:line citations) and **WARNINGS** (if any).
4. **INDEPENDENT CHECK RECEIPT:** Exact commands run, exit codes, and observed counts.
