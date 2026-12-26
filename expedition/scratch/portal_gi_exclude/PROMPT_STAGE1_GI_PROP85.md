# Stage-1 Falsification Strike (`GI-1`): Exact Python Audit of `Prop 8.5` Overgroup Descent & `arXiv:2611.01399v2` Prop 7.2

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_gi_exclude/REPORT_GI_EXCLUDE.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_gi_exclude/main.txt` (specifically Prop 8.5, Prop B.6, Lem 9.1, and any reference to `arXiv:2611.01399v2` / $B_{r,s}$).

## Exact Deliverables (`R4` parity: `-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s!)
1. **Exact Python Verification Script (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_gi_exclude/audit_prop85_stage1.py`):**
   - **Check 1 ($B_{r,s}$ $K_4$-subdivision-free witnesses):** Construct $B_{3,1}, B_{1,3}, B_{2,2}$ explicitly; verify via exact brute-force permutation search (0 external solver assumptions!) that $B_{3,1} \cong B_{1,3}$, $B_{3,1} \not\cong B_{2,2}$, all have identical degree sequences, and none contains a $K_4$-subdivision.
   - **Check 2 (Load-Bearing `Prop 8.5` Coset-Multiset Overgroup Descent vs Exact Brute Force at $b \le 4$):**
     * Implement the EXACT overgroup-descent algorithm of Prop 8.5 on $b \in \{2, 3, 4\}$ points (occupied-part refinement, subgroup chain $R = S_b > J > \Theta$, restart-from-original-list invariant, and witness/Aut-generator output) strictly faithful to `main.txt`.
     * Test against an independent 0-shared-code exact brute-force oracle over ALL $b!$ permutations across adversarial families of boundary-labeling coset multisets (including non-Abelian stabilizers $A_4, D_4, S_3, V_4$, repeated cosets, empty-intersection non-isomorphic pairs, and near-collisions).
     * **Kill gate:** ANY single mismatch between Prop 8.5's exact stated mechanism and brute-force coset-multiset isomorphism falsifies (or identifies an exact missing guard/hypothesis in) Prop 8.5! If 0 mismatches across exhaustive/adversarial suites, verify the exact step count vs $\lfloor\log_2(b!)\rfloor$ bound and check whether any hidden edge case breaks the descent termination!
   - **Check 3 (Prop B.6 Incidence-Moment Compression Spot-Check):** Test exact finite-field moment compression over small coprime primes $(p_1, p_2)$ on colliding vs non-colliding integer multisets (check if characteristic collisions can occur when primes aren't bounded as claimed!).
   - Run under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (all exit 0!) and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_gi_exclude/STAGE1_GI_VERDICT.json`.
2. **Direct Public Inspection of `arXiv:2611.01399v2` (Hajiaghayi–JafariRaviz, Prop 7.2):**
   - Fetch `https://arxiv.org/abs/2611.01399` and `https://arxiv.org/html/2611.01399v2` (or PDF text via `pdftotext` if public & no CAPTCHA!) to verify what Prop 7.2 ACTUALLY proves, its hypotheses, and whether `Graph-Isomorphism-Exclude`'s $h = n+1 \implies 2^{O(\log^2 n)}$ general-GI dependency is sound, circular, or conditional on an unproved/gapped lemma!
3. **Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_gi_exclude/SUMMARY_GI_STAGE1.md` (`<=30 lines`):**
   - Exact R4 pass counts for Checks 1–3, any counterexample/gap found in Prop 8.5 or Prop B.6, exact forensic verdict on `arXiv:2611.01399v2` Prop 7.2, and honest `VERIFIED` / `GAPPED` / `FALSIFIED` status.
