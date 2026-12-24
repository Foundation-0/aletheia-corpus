# Fast Finish (`GI-1`): Run/Complete `audit_prop85_stage1.py` & Summarize `arXiv:2611.01399v2` Prop 7.2

`arxiv_v2.txt` (388 KB) is ALREADY downloaded in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_gi_exclude/`! Check if `audit_prop85_stage1.py` already exists too (`ls -la`).
Move fast (<120s total):
1. If `audit_prop85_stage1.py` already exists, run it under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (fix any small error if needed); if not, write a crisp, exact, zero-bare-assert `audit_prop85_stage1.py` testing:
   - Check 1: $B_{3,1} \cong B_{1,3}$, $B_{3,1} \not\cong B_{2,2}$, equal degree sequences, $K_4$-subdivision-free.
   - Check 2: Exact Prop 8.5 overgroup-descent algorithm ($R = S_b > J > \Theta$, occupied parts, restart invariant) vs 0-shared-code exact $b!$ brute force on adversarial boundary-coset multisets for $b \in \{2, 3, 4\}$ (report exact pass count / any counterexample + max descent depth vs $\lfloor\log_2(b!)\rfloor$).
   - Check 3: Prop B.6 finite-field incidence-moment compression spot-check over small coprime primes.
   Write `STAGE1_GI_VERDICT.json`.
2. Inspect `arxiv_v2.txt` around `Proposition 7.2` (grep `-n -C 25 "7.2\|Proposition 7"` — DO NOT read the whole 388 KB file!) to verify its EXACT theorem statement, hypotheses, and whether `Graph-Isomorphism-Exclude`'s $h = n+1 \implies 2^{O(\log^2 n)}$ general-GI step is sound, conditional, or gapped!
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_gi_exclude/SUMMARY_GI_STAGE1.md` (`<=30 lines`): R4 verdicts for Checks 1–3, exact findings on `Prop 8.5` & `Prop B.6`, exact verdict on `arXiv:2611.01399v2` Prop 7.2, and overall status (`VERIFIED` / `GAPPED` / `FALSIFIED`).
