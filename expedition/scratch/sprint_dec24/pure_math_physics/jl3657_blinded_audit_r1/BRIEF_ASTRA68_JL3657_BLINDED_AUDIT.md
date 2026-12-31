# Blinded Referee Audit: Generic $d$-Rigidity of Complete Multipartite Graphs $K_{n_1,\dots,n_k}$ (Problem `#3657`)

## Role & Protocol
You are an independent, adversarial mathematical referee conducting a **blinded audit** of a read-only candidate submission at:
`$HOME/.cache/aletheia-snaps/jl3657_jung_lew_blinded_r1/`
Write all your working files, clean-room code, and final verdict inside:
`$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/jl3657_blinded_audit_r1/`
Do NOT modify anything inside the read-only snapshot. CPU-only (`CUDA_VISIBLE_DEVICES=""`).

## Audit Mandate (Adversarial Verification — Zero Shared Code!)
The submission claims `PARTIAL_SHARP_CLASSIFICATION` of generic $d$-rigidity for complete multipartite graphs $K_{n_1,\dots,n_k}$:
- Hand proofs for all $d \ge 2$: Gale/stress identity (Prop. 1), Maxwell & pairwise necessary conditions (Lemma P), two non-pairwise obstructions (overlap Lemma O, reducible-quadric Gale self-stress Lemma Q), Raymond-merging / Bolker-Roth sufficiency above $N \ge h(d)$ (Theorem A).
- Computer-assisted complete classification for all $2 \le d \le 8$ (`91,977` window tuples): after coning away singleton parts, $K$ is $d$-rigid iff Maxwell holds, every pairwise condition holds, and $(d', t) \neq (8, \{10, 6, 4\})$ (Theorem B).
- Explicit flexible counterexamples beyond $d = 8$ via Lemma Q: $K_{12,6,5}$ ($d=9$), $K_{15,7,5}$ ($d=10$), $K_{13,7,7}$ ($d=11$), and $K_{21,8,6}, K_{15,6,6,2}$ ($d=12$).

Perform an **exhaustive, adversarial, 0-shared-code referee audit**:
1. **Proof & Mathematical Soundness Audit (`SUBMISSION_REPORT.md`):**
   - Check EVERY proof step line by line (Prop. 1 Gale/stress identity, Coning & singleton reduction, Lemma P pairwise conditions, Lemma O overlap bound, Lemma Q reducible-quadric self-stress, Lemma R4 Raymond merging, Theorem A finite-window reduction, Theorem B completeness for $2 \le d \le 8$).
   - Look actively for subtle edge cases: degenerate part sizes ($n_i = 1$, $k = 1$, $k = 2$, $N \le d+1$, $d = 2$ with $h(2) = 7$ vs $\binom{4}{2} = 6$), generic-position vs *every*-configuration claims in Lemma Q, rank vs affine span hypotheses, boundary cases of Bolker-Roth / Whiteley / Raymond merging, and whether `window` enumeration misses ANY tuple with all parts $\ge 2$ and $N < h(d)$!
   - Check whether the exact claim about `K_{10,6,4}` being the **unique** exception for $2 \le d \le 8$ holds without ANY loophole!
   - Check prior-art & Law-4 novelty tags against `prior_art_sources/` (especially `jung_lew.txt`, `bolker_roth_1980.txt`, `arxiv_1011.3208.txt`, `arxiv_2105.01389.txt`, `arxiv_0909.3802.txt`, `arxiv_2311.14451.txt`, `arxiv_2511.00298.txt`, and note the missing full texts of Raymond 1984 / Whiteley 1984). Flag any overclaim or misattributed citation!
2. **Independent 0-Shared-Code Computational Recheck (`review/referee_recheck.py`):**
   - Write your OWN standalone Python script (`stdlib` `int`/`Fraction`/exact finite-field modular rank + exact rational lift, ZERO code copied from the snapshot, ZERO floats, ZERO bare `assert`s!) that independently verifies:
     a. **Exact primal rigidity matrix rank over $\mathbb{Q}$ (exact rational Gaussian elimination / Bareiss, NOT just mod-$p$, or exact $\mathbb{Q}$ check on critical & boundary witnesses!)** for:
        - **$K_{10,6,4}$ in $\mathbb{R}^8$:** verify BOTH (i) the explicit reducible-quadric Gale self-stress witnesses flexibility at EVERY generic point AND (ii) direct exact-rational rigidity matrix $R_8(p)$ rank at multiple independent explicit rational configurations $p \in \mathbb{Q}^{20 \times 8}$ is strictly $< 8 \cdot 20 - \binom{9}{2} = 124$ (exact kernel dimension / self-stress space dimension!), AND verify $K_{10,6,4}$ passes Maxwell AND every pairwise condition!
        - **All five $d \ge 9$ counterexamples** ($K_{12,6,5}$ at $d=9$, $K_{15,7,5}$ at $d=10$, $K_{13,7,7}$ at $d=11$, $K_{21,8,6}$ and $K_{15,6,6,2}$ at $d=12$): verify Maxwell, all pairwise conditions, Lemma Q self-stress, AND exact rigidity rank deficit!
        - **Full independent window enumeration & certificate verification for ALL $2 \le d \le 8$** (verify the exact tuple counts `2, 9, 78, 503, 2744, 14386, 74255` = `91,977` from scratch, verify the merge/0-extension/base-witness induction independently, and verify random/boundary/hardest primal rigid graphs like $K_{8,7,2,2}$ at $d=8$ directly by exact-$\mathbb{Q}$ or multi-prime exact rigidity matrix rank!).
        - **Bonus check:** Are there any smaller/other $d = 9$ exceptions besides $K_{12,6,5}$? (Check if $K_{12,6,5}$ is unique or one of several at $d=9$, just as a diagnostic sanity check on the report's phrasing!)
   - Also execute the snapshot's own `verify_jung_lew_3657.py`, `independent_recheck.py`, and `mutate_jung_lew_3657.py` in `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`) from the read-only snapshot (with `PYTHONDONTWRITEBYTECODE=1`) and confirm `0` bare `assert`s via AST walk!
   - Run your own `review/referee_recheck.py` in `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` stderr, byte-identical stdout).
3. **Deliverable:**
   Write `BLINDED_AUDIT_VERDICT.md` inside `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/jl3657_blinded_audit_r1/` with:
   - Clear headline verdict: `PASS`, `PASS_WITH_FIXES`, or `FAIL`
   - Complete proof-by-proof audit table (Prop. 1, Lemma P, Lemma O, Lemma Q, Lemma R4, Theorem A, Theorem B, $d \ge 9$ counterexamples, Law-4 novelty/prior-art)
   - Blocking defects (`B1..Bk`, if any) vs minor nits (`N1..Nm`)
   - Exact numerical & `3x R4` receipts from both the snapshot scripts and `review/referee_recheck.py`.
