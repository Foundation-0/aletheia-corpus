# Worker Brief — Door 12 (Unlock #5 Stage-1 Pre-Audit · Pure Math / Algebraic Geometry · ZERO Lean / ZERO GPU): Ruthless Line-by-Line Audit & Counterexample Hunt on Jihao Liu (`arXiv:2612.0205`) §10–12 Exceptional-Group Langlands ($G_2, F_4, E_6, E_7, E_8$) — The 3 Unresolved Nonseparated / ULA Sheaf Obligations

**Environment & Hygiene Rules (STRICT):**
- **PURE MATHEMATICS ONLY. ZERO ML/RL/LLM/inference/quantization content.**
- CPU-only: `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`. **ZERO GPU use, ZERO Lean builds (`lake build` / `lean`), ZERO repo clones.**
- Work strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door12_liu_exceptional_sheaf_audit/`.
- Any Python exact-$\mathbb{Q}$ verification script MUST be stdlib-only (`fractions.Fraction`, `int`, ZERO floats, ZERO bare `assert`s) and pass R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout + SHA-256).

---

## Context (Read Bounded T⁰ Source Excerpts First)
Read the relevant sections of:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_dissection_jihaoliu/raw/2612.0205_fulltext.txt` (read verbatim §2.3, §10, §11, §12 — especially equation `(10.11)`, `[HS23, Thm 4.1]` ULA usage, and the $\mathrm{van}_f$/`gys` commutation argument on colliding diagonals $D^m$ for exceptional groups $G_2, F_4, E_6, E_7, E_8$!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/NEON_ROUND3B_BEDROCK_PEEL_AND_PROFOUND_UNLOCKS.md` (Section 2 C3 & Section 4 Unlock #5)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door5_axiomatic_forward/OPUS56_AXIOMATIC_SHTUKA_FIRST_FORWARD_THEORY.md` (Section 2.6 comparison with Liu `2612.0205`)

**Why This Matters (Law-3 Adversarial Tomography on Today's SECOND Langlands Breakthrough):**
On Dec 29, 2026, two Langlands breakthroughs hit simultaneously: `constantterm/gln` ($\mathrm{GL}_n$ over number fields) and Jihao Liu's `arXiv:2612.0205` (extending Langlands / Hecke-eigensheaf / excursion technology to **exceptional groups $G_2, F_4, E_6, E_7, E_8$** over function fields via a diagonal Gysin scalar $e(\Phi)$ — where our Neon exact-$\mathbb{Q}$ audit already certified $e(\Phi)$ for all 13 root systems, e.g. $e(G_2) = 28{,}252{,}663{,}971{,}840{,}000$, AND confirmed $p \mid e(\Phi)$ invertibility in $\mathbb{Q}_\ell^\times$!).
HOWEVER, our Neon C3 audit explicitly flagged **THREE UNRESOLVED LOAD-BEARING SHEAF OBLIGATIONS** inside Liu's §2.3(iii) & §10–12 proof:
1. **Obligation O1 — Nonseparated Algebraic-Space Chern-Class Vanishing `(10.11)`:** Does the vanishing of the relevant localized Chern class / diagonal Gysin error term on a *nonseparated* algebraic space (where the diagonal $\Delta: X \to X \times X$ is NOT a closed immersion — e.g. the affine line with a doubled origin!) actually hold as stated in `(10.11)`, or does nonseparatedness introduce a **non-vanishing ghost / boundary component** supported on the nonseparated locus?
2. **Obligation O2 — `[HS23, Thm 4.1]` ULA Extension to Nonseparated Artin Stacks & Formal Direct Sums:** Does Hansen–Scholze (`[HS23, Thm 4.1]`) genuinely extend without extra separatedness / quasi-compactness / finiteness hypotheses to the nonseparated Artin stacks and infinite/formal direct sums of sheaves invoked by Liu in §10–12? If not, what is the exact missing hypothesis or concrete counterexample (e.g. a locally finite vs infinite formal direct sum of ULA sheaves failing to be ULA or failing base-change compatibility)?
3. **Obligation O3 — Commutation of Vanishing Cycles $\mathrm{van}_f$ and Gysin Morphism $\mathrm{gys}$ on Colliding Diagonals $D^m$:** In §10–12, Liu commutes nearby/vanishing cycles (or specialization) with the Gysin pushforward along the colliding diagonal $X_{\mathrm{diag}}^+ \subset D^m$ (for $m = |\Phi|$, e.g. $m = 12$ for $G_2$). Check EVERY transversality / smooth-pair / microsupport hypothesis required for $\mathrm{van}_f \circ \mathrm{gys} = \mathrm{gys} \circ \mathrm{van}_f$! Does colliding multiple legs ($m \ge 3$) create a **non-normal-crossing / non-transverse singularity** where the microsupport fails to be non-characteristic, or does Liu's specific factorization / $X_{\mathrm{diag}}^+$ stratification cleanly sidestep it?

---

## Required Work (Steelman First — Law 2 — Then Adversarial Counterexample Hunt — Law 3!)
1. **Verbatim Line-by-Line Extraction of §2.3(iii) and §10–12 of `2612.0205_fulltext.txt`:**
   - Cite exact line numbers, lemma/proposition/equation numbers, and exact hypotheses stated by Liu for each of O1, O2, O3.
   - Check whether Liu ALREADY proves or cites a Lemma earlier in `2612.0205` discharging part of O1/O2/O3 (never hallucinate a gap that the author actually proved!).
2. **Deep Mathematical Audit of Each Obligation (O1, O2, O3):**
   - For EACH of O1, O2, O3, classify strictly as:
     - `PROVED_IN_PAPER` (exact proof/citation located and verified sound),
     - `GAP_REPAIRABLE` (missing hypothesis/step explicitly identified, WITH the exact complete mathematical repair proof!),
     - `GENUINE_OBSTRUCTION_OR_COUNTEREXAMPLE` (concrete counterexample proving the claimed lemma is FALSE as stated, PLUS the sharpest possible corrected hypothesis needed to rescue Theorem 1.2 for $G_2..E_8$!).
3. **Exact-$\mathbb{Q}$ Combinatorial / Finite-Sheaf Toy Oracle (`verify_door12_liu_sheaf_models.py`, R4 3/3):**
   - Build a clean, zero-float, zero-bare-assert exact-$\mathbb{Q}$ Python oracle testing concrete finite/algebraic models of O1, O2, O3:
     - **Model 1 (Nonseparated Line with Doubled Origin $\mathbb{A}^1_{0,0'}$):** Compute the exact Grothendieck ring / constructible sheaf stalk & compactly-supported cohomology / diagonal intersection class of $\Delta(\mathbb{A}^1_{0,0'}) \subset \mathbb{A}^1_{0,0'} \times \mathbb{A}^1_{0,0'}$ (showing explicitly the extra off-diagonal closure points $(0, 0')$ and $(0', 0)$ where $\Delta$ fails to be closed, and testing whether Liu's localized Chern / Gysin formula vanishes or picks up a boundary term on $(0, 0')$!).
     - **Model 2 (Diagonal Collision Stratification for $A_1, A_2, B_2, G_2$):** Compute exact root-hyperplane / braid-arrangement intersection lattice invariants, Euler characteristics, and exact $e(\Phi)$ factorizations for $A_1, A_2, B_2, G_2$ (and verify how $e(\Phi)$ arises from the localized top Chern class / equivariant Euler class of the normal bundle of $X_{\mathrm{diag}}^+$ — checking whether every factor in $e(G_2) = 28{,}252{,}663{,}971{,}840{,}000$ matches the exact root-product formula!).
     - **Model 3 (Formal Direct Sum / Base-Change Counterexample Test for O2):** Explicitly check exact finite-dimensional vs unbounded-degree constructible complexes / infinite direct sum base-change commuting failure ($R\mathrm{Hom}(\bigoplus_n F_n, G) \neq \bigoplus_n R\mathrm{Hom}(F_n, G)$ vs $\prod_n$, and ULA reflexivity failure on infinite sums!).
4. **Exact Cross-Bridge Check (Law 5 — `2612.0205` × `constantterm/gln` × Door 9 $G_2$):**
   - State cleanly in 1 tight table which exact operator from Liu §10–12 (if O1–O3 pass or repair!) is the missing ingredient for extending `ShtukaOf` / Door 9's $G_2$ 3-form rigidity to colliding-leg $G_2$-shtukas, AND what remains fundamentally blocked by function-field vs number-field geometry!

## Deliverable
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door12_liu_exceptional_sheaf_audit/verify_door12_liu_sheaf_models.py` (R4 3/3 byte-identical, `0` floats, `0` bare `assert`s) + `VERIFICATION.txt`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door12_liu_exceptional_sheaf_audit/DOOR12_LIU_2612_0205_SHEAF_AUDIT_REPORT.md` ending with `# VERDICT: DOOR12_LIU_SHEAF_AUDIT_CERTIFIED`.
