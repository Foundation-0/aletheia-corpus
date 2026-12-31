# Surgical Audit Repair Strike (`CLAUDE-OPUS-65B`): Equiangular Lines at Prescribed Angles & Infinite Family $a \equiv 7 \pmod{18}$

## Context
Your package in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus65_equiangular_2dist` just completed a full independent zero-shared-code adversarial audit recorded in **`AUDIT_OPUS65_VERDICT.md`** (in your working directory).

**Every core mathematical theorem and numerical bound survived 100% independent verification** (Theorem 1.1 infinite family, Lemma 2.3 & factor lists, structural obstruction proofs, all 15 angle-`1/7` improvements, explicit 18-line construction $N_{1/7}(14)=18$, all 18 additional-angle improvements, and Corollary 7.1 itself). Four release-blocking defects (`B1`–`B4`) and nine hardening items (`W1`–`W9`) were flagged.

## Mandatory Repair Checklist (Fix EVERY Blocker `B1`–`B4` AND EVERY Warning `W1`–`W9`)
Read **`AUDIT_OPUS65_VERDICT.md`** carefully in full before editing, and fix every single item completely:

1. **`B1` — Completeness Guard Against Duplicated/Omitted Headline Spectra:**
   - Tighten `verify_equiangular.py` so every headline computational proof enforces strict **uniqueness** (deduplicated canonical spectrum keys — rejecting any duplicated entry!) AND verifies complete coverage against the exact generated spectrum set (zero omitted spectra, zero duplicated padding).
   - Add dedicated negative/regression mutants in `mutate_equiangular.py` that duplicate a spectrum to replace an omitted one, and confirm the guard kills them cleanly!
2. **`B2` — Fix False Lattice Assertion in Report (`OPUS65_EQUIANGULAR_2DIST_REPORT.md`):**
   - Replace the false claim at line 33 that integrality puts Seidel eigenvalues on $2\mathbb{Z}+1$ for even order (counterexample: $2K_4 \sqcup 4K_1$ has eigenvalues $2 \pm \sqrt{33}$). State accurately, matching Lemma 2.1 in `MANUSCRIPT.md`, that the shifted eigenvalues are **algebraic integers** for even order and the product over exceptional roots supplies the integrality obstruction.
   - Qualify the tiny-diagonal heuristic (several examples have odd diagonal `5`, not only `1, 2, 3`).
3. **`B3` — Fix Corollary 7.1 Sign-Necessity Justification (`MANUSCRIPT.md`, `verify_equiangular.py`, `mutate_equiangular.py`):**
   - Keep proved Corollary 7.1 intact, and replace the invalid simplex edge-midpoint necessity argument with a mathematically valid necessity witness (fully verified in `verify_equiangular.py` with exact `int`/`Fraction` arithmetic, plus updated mutant in `mutate_equiangular.py`!) OR prove the sharp scope boundary rigorously without any invalid example.
4. **`B4` (`B4.1`–`B4.4`) — Honest Novelty Reclassification & Full Prior-Art Attribution (`MANUSCRIPT.md` & `OPUS65_EQUIANGULAR_2DIST_REPORT.md`):**
   - Follow §2.4 (`B4.1`–`B4.4`) and §4 (Novelty and prior-art disposition table) of `AUDIT_OPUS65_VERDICT.md` thoroughly:
     - Cite **Greaves 2018** (Lemma 4.5, Corollary 4.6, Corollary 2.8) and **Greaves–Syatriadi–Yatsyna 2021** (Lemmas 2.7–2.8 & Section 3) explicitly.
     - Frame Theorem 5.2 as a generalization/reformulation of Greaves's cubic parity obstruction; reclassify `d = 29` and the cubic-trace / `C` / `D` rows at `1/9` and `1/11` as `N0`-derivable (noting separately where specific numerical values were not found in print).
     - Reclassify Theorem 4.3 as `N0`-derivable (self-contained alternative proof alongside Greaves 2018 Cor. 2.8).
     - Reclassify `(11, 84)` Z-row as `N0` (already excluded by the earlier result cited in `B4.3`).
     - Credit the existing tensor construction for the 18-line system $N_{1/7}(14)=18$ (`B4.4`), noting honestly that first explicit publication at `1/7` remains uncertain.
     - Retain **`N2_provisional`** cleanly on the genuinely surviving frontier claims: **Theorem 1.1 infinite family** ($a \equiv 7 \pmod{18}$, first member $a=7$ `N0`-derivable), **dimensions `31, 36, 38`** at angle `1/7`, **additional-angle `U` rows**, and **`Z` rows at `(9, 49)` and `(11, 71)`**.
5. **`W1`–`W9` — Full Hardening Sweep:**
   - Fix `W1` (accurate attribution for earlier `d = 18` upper bound) and `W2` (precise statement of open dimensions).
   - Fix `W3` (strict CLI argument validation in `verify_equiangular.py`, `mutate_equiangular.py`, and `run_r4.py`: reject unknown flags cleanly with nonzero exit; never silently overwrite `R4_RECEIPT.json` on unrecognized flags).
   - Fix `W4` (eliminate approximate endpoints in exact root checks — pure exact rational Sturm/sign/interval arithmetic!).
   - Fix `W5` (strengthen AST source lint across all `.py` files with uniform hygiene dict; eliminate any tautological arithmetic check).
   - Fix `W6` & `W7` (document enumeration completeness & separate controls/external data boundaries clearly).
   - Fix `W8` (**read-only-safe mutation runner!** Make `mutate_equiangular.py` execute mutations purely in-memory via `subprocess.run([sys.executable, "-I", "-B", "-c", ...])` or `compile`/`exec` with zero reliance on writable temp directories so it runs cleanly even inside a strict read-only sandbox!).
   - Fix `W9` (all minor statement and reference issues listed in `AUDIT_OPUS65_VERDICT.md`).

## Verification & Delivery Requirements
- Zero floats, zero complex literals, zero bare `assert`s, zero `/` true-division across ALL Python files (`int`, `fractions.Fraction`, `math.isqrt` only).
- Run `python3 -I -B verify_equiangular.py` and `python3 -I -B verify_equiangular.py --json` (`0` failed, `0` stderr).
- Run `python3 -I -B mutate_equiangular.py` (`100%` killed, `0` survivors, `0` misattributed, works WITHOUT needing a writable `/tmp` or writable CWD!).
- Run `python3 -I -B run_r4.py` and then `python3 -I -B run_r4.py --check` (`3x R4` across `-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout & JSON, empty stderr, zero `__pycache__`).
- Regenerate `SHA256SUMS.txt` covering `MANUSCRIPT.md`, `OPUS65_EQUIANGULAR_2DIST_REPORT.md`, `verify_equiangular.py`, `mutate_equiangular.py`, `run_r4.py`, `R4_RECEIPT.json` and verify `sha256sum -c SHA256SUMS.txt` RC=0.
- Write concise repair receipt **`OPUS65B_REPAIR_REPORT.md`** summarizing each `B1`–`B4` and `W1`–`W9` fix with exact `file:line` pointers and final verification digests.
