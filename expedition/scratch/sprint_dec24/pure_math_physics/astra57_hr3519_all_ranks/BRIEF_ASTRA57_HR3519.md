# Frontier Pure-Mathematics Strike: Huang–Rao Question 5.1 (`1337isnot1337/solved-conjectures#3519`) — Rank $k=4$, All-Ranks Proof or Counterexample, and Exact Certified Package

## Problem Statement (Exact)
Huang–Rao Question 5.1 (gap-of-three intersecting $k$-uniform hypergraphs, `1337isnot1337/solved-conjectures#3519`):
> For every $k \ge 2$ and every $n \ge 2k + 3$, does every intersecting family $\mathcal{F} \subseteq \binom{[n]}{k}$ satisfy
> $$d_{k+2}(\mathcal{F}) \le \binom{n-2}{k-2},$$
> where $d_1(\mathcal{F}) \ge d_2(\mathcal{F}) \ge \dots \ge d_n(\mathcal{F})$ are the sorted vertex degrees of $\mathcal{F}$? (Equivalently, at most $k+1$ vertices have degree strictly exceeding $D(n,k) := \binom{n-2}{k-2}$.)

Read first (already cached locally — DO NOT re-fetch):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hr3519_sources/HR3494_PROOF.md` (exact prior proof for $k=3$ / gap-of-two / context from `#3494`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus55_huang_rao_3519/PROOF_K2_K3.md` (complete hand proof for $k=2, n\ge 4$ and $k=3, n\ge 9$, plus exact threshold $n_0(3)=8$)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus55_huang_rao_3519/explore/c_out/` (`orb_4_11.txt .. orb_4_22.txt`: all `feasible=0` across `156` orbits; `junta_k3_all.txt`: `feasible=0` across `34` orbits; `ls_out/cal_5_12_1.5.txt`: explicit `k=5, n=12` gap-of-two counterexample with `d_7 = 125 > 120 = C(10,3)`!)

Work ONLY inside your dedicated working directory:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra57_hr3519_all_ranks/`

**STRICT RESOURCE DISCIPLINE:**
- CPU only (`CUDA_VISIBLE_DEVICES=""`).
- NEVER spawn more than **3 parallel worker processes**, NEVER leave detached background processes (`&` without `wait` / trap cleanup), and kill any helper process before exiting!

---

## Three-Phase Scientific Attack (Push for Genuine `N1`/`N2` Resolution!)

### Phase 1 · Test Whether Conjecture #3519 Is FALSE for Large $k$ (Counterexample Hunt First!)
Before trying to prove an all-ranks statement, attack it adversarially!
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus55_huang_rao_3519/explore/ls_out/cal_5_12_1.5.txt` (`k=5, n=12`, gap-of-two, `d_7 = 125 > 120`) and understand its exact algebraic/junta structure!
2. Generalize that exact construction (and test symmetric/cyclic/junta/projective-plane/Fano/Steiner/Frankl-Kupavskii/majority-on-core families $\mathcal{F} = \{A \in \binom{[n]}{k} : |A \cap S| \ge r\}$ or weighted threshold families on a core $S$ of size $s$) for **ALL $k \ge 4$ and $n = 2k + 3$** (and $n = 2k + 2, 2k + 3, 2k + 4, \dots$)!
   - Specifically test: for a core $S$ of size $m = k + 2$ (or $k+3, \dots, 2k-1$) with an intersecting core family $\mathcal{G}$ (e.g., majority $|A \cap S| \ge \lceil (m+1)/2 \rceil$, weighted majority, projective plane $\mathrm{PG}(2,q)$, Erdős–Ko–Rado / Frankl families, or `cal_5_12` lifted to $k=5,6,7,8,9,10,\dots$), compute exact vertex degrees $d_v(\mathcal{F})$ on $S$ in closed binomial form vs $\binom{n-2}{k-2}$ at $n = 2k + 3$!
   - **WAIT — CHECK MAJORITY ON CORE $S$ OF SIZE $2r-1$!** For example, if $S = [2r-1]$ and $\mathcal{F} = \{A \in \binom{[n]}{k} : |A \cap S| \ge r\}$, then $\mathcal{F}$ is ALWAYS intersecting, EVERY vertex in $S$ has the SAME degree $d_S(n,k,r) = \sum_{j=r}^{\min(k,2r-1)} \binom{2r-2}{j-1} \binom{n-2r+1}{k-j}$, and there are $2r-1$ such vertices! If $2r - 1 \ge k + 2$ AND $d_S(n,k,r) > \binom{n-2}{k-2}$ at $n = 2k + 3$, **THAT WOULD BE AN INSTANT ONE-LINE DISPROOF OF HUANG–RAO QUESTION 5.1 FOR LARGE $k$!!** Check $r = 4, 5, 6, \dots$ AND non-uniform / two-layer / projective-plane / asymmetric junta cores immediately!!
   - If you find ANY exact counterexample at $n \ge 2k + 3$: verify it 100% in exact integer arithmetic (`int` only, checking intersecting property, $k$-uniformity, $|V| = n \ge 2k+3$, and $d_{k+2}(\mathcal{F}) > \binom{n-2}{k-2}$), determine the **exact smallest $(k, n)$** AND asymptotic threshold $n_0(k)$ where Question 5.1 fails, and check if it resolves `#3519` completely in the negative!

### Phase 2 · If No Counterexample Exists at $n \ge 2k+3$, Push Exact Proofs for $k = 2, 3, 4$ (All $n$) and All Ranks!
1. **Verify and tighten $k = 2$ (all $n \ge 4$) and $k = 3$ (all $n \ge 8$):** Check every step of `PROOF_K2_K3.md` for hidden gaps, and verify $n = 8$ via exact pure-stdlib Python branch-and-bound.
2. **Prove $k = 4$ for ALL $n \ge 11$ (exact threshold $n_0(4)$!):**
   - Look closely at why `orb_4_11.txt .. orb_4_22.txt` had only `156` orbits and `feasible = 0` with node count stabilizing at `~191k`!
   - By shifting on $[n] \setminus T$ (where $|T| = k + 2 = 6$), every family $\mathcal{F}$ reduces to an intersecting antichain/kernel $\mathcal{T}$ on a bounded core, OR a **finite family of symbolic polynomial-in-$n$ orbit degree bounds**!
   - Can you prove $k = 4$ for **ALL $n \ge 11$** (not just $11 \le n \le 22$, ALL $n \in \mathbb{N}, n \ge 11$!) by combining a finite exact kernel/junta/shifting threshold $N_4$ (proven analytically for all $n \ge N_4$, e.g. via the `k`-cover / Hilton–Milner / Frankl–Kupavskii diversity bound!) with an exact zero-float finite certificate covering $11 \le n < N_4$?
3. **Push All-Ranks Proof (`k >= 2`, `n >= 2k + 3`, or exact threshold $n \ge n_0(k)$):**
   - Check whether **covering number $\tau(\mathcal{F})$ + diversity / Frankl (1987) / Kupavskii–Zakharov / shifting on $[n] \setminus T$ + Katona / Kruskal–Katona / shadow inequalities** yields an unconditional theorem for ALL $k \ge 2$ above an explicit $n_0(k)$ (e.g., $n \ge C k$ or $n \ge 2k + 3$)!
   - Also check the **exact gap-of-two threshold** (certifying `cal_5_12` or the smallest $k$ where $n = 2k + 2$ fails, and characterizing $n_0(k)$ for $k = 2, 3, 4, 5$).

### Phase 3 · Complete Zero-Float Self-Auditing Verification Package & Report
Whatever the true mathematical outcome is (complete disproof at $n \ge 2k+3$, complete all-ranks proof, OR complete unconditional proof for $k=2, 3, 4$ + all-ranks threshold theorem + exact gap-of-two counterexample witness), build a pristine, publication-grade verification package inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra57_hr3519_all_ranks/`:
1. `CLAIMS_SPEC.md` (standalone specification of every mathematical claim, lemma, counterexample, or finite check).
2. `verify_hr3519.py` (pure-stdlib Python, `int`/`fractions.Fraction` ONLY, zero floats, zero `/` true division, zero bare `assert`s, self-AST audit, pinned manifest/checksums, deterministic stdout).
3. `independent_recheck.py` (zero-shared-code independent verifier written strictly from `CLAIMS_SPEC.md`!).
4. `mutate_hr3519.py` (adversarial mutation harness hitting **100% kill rate**, `0` survivors, `0` crashes across BOTH verifiers).
5. `run_r4.py` / `R4.json` (`3x R4` parity: `-I -B`, `-I -O -B`, `-I -B -W error`, `9/9` exit 0, `0` stderr, byte-identical stdout digests, read-only directory verification).
6. `SHA256SUMS` covering all release files.
7. `PRIOR_ART_HR3519.md` (honest Law-4 prior-art check of Huang–Rao 2024, `#3494`, `#3519`, Frankl–Kupavskii, Hilton–Milner, etc.).
8. `ASTRA57_HR3519_REPORT.md` (complete, self-contained, honest report with exact theorem/counterexample statements, proofs, verification tables, and Law-4 novelty tag `N0`/`N1_provisional`).

Ensure all helper processes exit cleanly before completion.
