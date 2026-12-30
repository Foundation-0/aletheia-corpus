ALETHEIA-SCOPE: pure-lean

# Axiomatic Shtuka-First Bedrock: Bridging Alpoge's Shtuka0f / ShtukaCondition and Scholze's Shtukas over Spec(Z) (Jugendtraum Footnote 6)

## Scope and Rules
- Pure arithmetic geometry, homological algebra, lattice geometry, and pure-`Init` Lean 4.37.1 formalization ONLY.
- Strict honesty (no smuggling, no vocabulary-level analogies, no claiming unproven equivalences). Separate exact finite/categorical theorems from conjectural or conditional bridges, and explicitly certify any obstructions separating candidate structures.
- **Mandatory Incremental Execution Cadence:** Work in tight inspect -> derive -> write -> verify loops. Within the first 4 minutes, inspect the verbatim source texts below and write a crisp plan to `WORKING_NOTES.md`. Never spend more than 2 minutes thinking without executing a verification script or updating disk files.

## Primary Sources (Read-Only Pure-Math Snapshot)
Located in `$HOME/.cache/aletheia-snaps/shtuka_jugendtraum_puresrc/`:
1. `Jugendtraum.txt` — Peter Scholze, *"Shtukas over Spec(Z): Ein Jugendtraum"* (Winter 2026/27 lecture notes, verbatim text, SHA-256 `6d7e95ab...` for source PDF). Focus in particular on **Footnote 6**, the condensed/analytic stack over $\mathrm{Spec}\,\mathbb{Z}$, quaternionic/odd-grade descent data, and the modification-at-legs geometry.
2. `mit_gln_full_text.txt` and `readme_constantterm_gln.md` — Verbatim texts of the `ShtukaCondition` (jet filtrations on $D = (k^n)^\vee$, relative position multiset $\mathrm{pos}(P, Q) = \biguplus \{j-i\}^{[m_{ij}]}$, dilation-as-Frobenius at legs $0 < a_1 < \dots < a_m$) and `Shtuka0f` (7-axiom ultrafilter Gaussian tensor lattice family $Z : \mathbb{R} \to \prod_{n,t} \mathrm{Flag}_W(A/\ell^n A)$, where Axiom 1 Low Height + Axiom 5 Frobenius Shortness force Axiom 6 Uniqueness, while Axioms 4 and 7 give Frobenius transport and trace duality).
3. Also inspect our prior exact formalizations in `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door34_rank2_shtukaof_overtake/` and `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door50_higher_rank_shtuka_functoriality/` (if present, read-only) so every theorem here is strictly NEW and builds past earlier work!

## Core Research Problem (Reverse-Engineered Axiomatic Bedrock)
Instead of treating `ShtukaCondition` and the 7-axiom `Shtuka0f` as endpoints of a long proof, **take their bare axioms (especially Axiom 1 Low Height + Axiom 5 Frobenius Shortness -> Axiom 6 Uniqueness, and Dilation-Localized Relative-Position Jumps `pos(T(mu/t), T(mu)) = lambda_i`) as the STARTING BEDROCK AXIOMS**, and answer two concrete mathematical questions:

### Question 1: Exact Separation and Bridge with Scholze's `Jugendtraum` (Footnote 6 Open Link)
Scholze remarked on December 29 that the precise relationship between Alpoge's definitions (`ShtukaCondition` / `Shtuka0f`) and Scholze's proposed shtukas over $\mathrm{Spec}\,\mathbb{Z}$ (Footnote 6 of `Jugendtraum`) remains unclear.
- Extract the EXACT mathematical objects on both sides from the verbatim texts (zero guessing, cite exact section/page/line numbers in `Jugendtraum.txt` and `mit_gln_full_text.txt`).
- Decompose the candidate bridge into its sharp structural layers:
  * **Layer S1 (Generic Lattice Comparison / Ultrafilter Rigidity):** What exact structural invariant does `Axiom 1 + Axiom 5 => Axiom 6` actually determine?
  * **Layer S2 (Signed Intersection / Relative Position Multiset $\mathrm{pos}(P,Q)$ vs Cartier/Leg Modifications):** Does `ShtukaCondition`'s dilation-induced jump multiset $\lambda_i$ satisfy exact additivity, Bruhat/Birkhoff-Grothendieck compatibility, and determinant/degree conservation matching a modification of a vector bundle / filtered $\varphi$-module at a leg? Where is the EXACT obstruction (e.g., non-commutativity of two filtrations, absence of a global Cartier divisor / Frobenius lift over $\mathbb{Z}$, odd-grade quaternionic twist at the real place $\infty$)?
  * **Layer S3 (Real-Place / Quaternionic Descent vs Dilation Subgroup $\mathcal{T} \le \mathbb{R}_{>0}^\times$):** In `Jugendtraum.txt`, Scholze uses real/quaternionic structures at $\infty$ (twistor $\mathbb{P}^1_{\mathbb{R}}$, Weil group $W_{\mathbb{R}}$). Compare this rigorously against `ShtukaCondition`'s dense multiplicative subgroup $\mathcal{T} \le \mathbb{R}_{>0}^\times$ acting on jet filtrations. Prove an exact functorial comparison theorem on a concrete non-trivial class (e.g. rank-2 and rank-3 piecewise-constant / finite-leg jet filtrations or filtered lattices) AND prove an explicit, sharp **minimal obstruction theorem** pinpointing the exact algebraic data missing from `ShtukaCondition` / `Shtuka0f` to recover a Scholze shtuka over $\mathrm{Spec}\,\mathbb{Z}$ (and conversely, what minimal extra axiom closes the bridge!).

### Question 2: Axiomatic Bedrock Consequences (What Flows Forward from Low-Height + Frobenius-Shortness + Leg-Modifications?)
Starting directly from the bare axioms (stripped to finite-rank exact linear algebra, filtrations, lattices, and exact $\mathbb{Q}/\mathbb{Z}$ arithmetic):
1. **Exact Classification / Moduli & Obstruction Theorems for `ShtukaCondition`:**
   - Prove exact structural laws on the relative position multiset $\mathrm{pos}(P, Q)$ (exact symmetry $\mathrm{pos}(Q, P) = -\mathrm{pos}(P, Q)$, exact sum identity $\sum_{i,j} (j-i) m_{ij} = \sum_{j \ge 1} \dim Q^j - \sum_{i \ge 1} \dim P^i$, triangle/subadditivity or Hall-Littlewood/Horn-type compatibility bounds across composed dilations $\mu \to \mu/t_1 \to \mu/(t_1 t_2)$, and the **leg-balance theorem**: because $T$ is trivial outside a compact interval, prove the exact global sum rule $\sum_{r=1}^m \sum \lambda_r = 0$ and characterize the minimal leg configurations in rank $n = 2, 3, 4$!).
   - Prove a sharp **rigidity / uniqueness theorem** for a finite-rank axiomatic abstraction of Axiom 1 (low-height) + Axiom 5 (Frobenius/operator shortness) + Axiom 7 (trace duality): specifically, prove that ANY lattice/filtration satisfying a height bound and boundedness of a generating set of endomorphisms under a nondegenerate trace pairing is uniquely pinned up to bounded-index / generic equivalence, AND give an explicit minimal counterexample when either Axiom 1 OR Axiom 5 is weakened!
2. **Exact Arithmetic Tensor Complexity Connection (User Request #74):**
   - Identify from `mit_gln_full_text.txt` the exact lower bound in arithmetic tensor complexity / Gaussian tensor geometry used to construct the absolute shtuka, strip it to its bare operator inequality, and prove a concrete, checkable exact-rational theorem (and sharp counterexample to naive sharpenings) on finite-rank tensors/filtrations.

## Verification & Deliverables (Strictly in CWD `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/shtuka_jugendtraum_bedrock/`)
1. **Independent Exact Python Verifier (`verify_shtuka_bedrock.py`):**
   - Zero-float (`int` and `fractions.Fraction` ONLY), zero bare `assert`s.
   - Exhaustively tests finite-field and $\mathbb{Q}$-vector-space realizations of jet filtrations (ranks $n = 2, 3, 4$), relative positions $\mathrm{pos}(P,Q)$, multi-leg dilation histories, leg-balance conservation, Horn/triangle bounds, trace-duality rigidity, the minimal counterexamples where Axiom 1 or Axiom 5 fails, and the explicit S1/S2/S3 comparison/obstruction witnesses!
   - `>= 30` adversarial mutations (`100%` rejected).
   - `3x` R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with byte-identical stdout SHA-256 and 0 stderr bytes.
2. **Pure-`Init` Lean 4.37.1 Formalization (`ShtukaJugendtraumBedrock.lean`):**
   - Imports ONLY `Init` (ZERO `Mathlib`, ZERO `sorry`, ZERO `axiom`).
   - Formalize the core exact theorems: jet filtration relative position multiset / dimension matrix identities, antisymmetry $\mathrm{pos}(Q,P) = -\mathrm{pos}(P,Q)$, exact sum-of-shifts = difference of filtration degrees, leg-balance telescoping theorem ($\sum_r \mathrm{deg}(\lambda_r) = 0$), finite-rank low-height + shortness rigidity & trace-duality theorems, and the exact algebraic obstruction separating S1/S2/S3!
   - Compile & verify under `flock "$HOME/.cache/aletheia-pools/lean.lock"` and `systemd-run --user --scope -p MemoryMax=8G` with `lake build` + `lake env leanchecker --fresh` (NEVER run `leanchecker --help` or `--version`!). Save receipt in `lean_receipt.txt`.
3. **Final Report (`SHTUKA_JUGENDTRAUM_REPORT.md`) + `SHA256SUMS`:**
   - Include verbatim line-cited quotes from `Jugendtraum.txt` (esp. Footnote 6) and `mit_gln_full_text.txt`, exact theorems, explicit minimal obstructions and counterexamples, exact Python & Lean verification receipts, and honest scope limits.
- **NO git commits, pushes, or GitHub writes.**
