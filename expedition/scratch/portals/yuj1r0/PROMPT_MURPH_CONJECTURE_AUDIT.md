# Deep Proof-Theoretic & Formal Audit of `yuj1r0/murph-conjecture` (`LPI-204`, Laws 2/3/4/5 + SOP-27)

## Target Portal (Already Cloned Read-Only)
- Local clone: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/yuj1r0/murph-conjecture` (do NOT modify the upstream clone! Put any new Lean/Python test scripts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/yuj1r0/murph_audit/`).
- Also inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/yuj1r0/sop10_repos.json` briefly to note any cross-links to `dao42` or `integer-mult-bounds`.

## Mission (Steelman First, Then Adversarial Proof-Theoretic & Lean Tomography!)
Read EVERY Lean file and the full TeX/Markdown paper in `scratch/portals/yuj1r0/murph-conjecture` cleanly:
1. **Exact Definition Extraction (`Own-Terms-First`):**
   - Extract the verbatim Lean definition of `MurphConjecture` and every supporting structure (`Q`, soundness, poly-time, `U_{B,Q}`, `D_{B,Q}`, `Prov`, pair-vs-joint proof length) AND compare it line-by-line against the TeX paper's Conjecture 6.2 ($\Psi_B$).
2. **Steelman Before Falsifying (`Law 2`):**
   - What is the strongest intended mathematical content of $\Psi_B$? Why does the author claim $\Psi_B \implies \mathrm{NP} \neq \mathrm{coNP}$ and that Gödel II prevents proving $\Psi_B$ in ZFC while allowing refutation in ZFC?
3. **Adversarial Tomography (`Law 3` — Check ALL 4 Failure Modes!):**
   - **(a) Quantifier / Checker-Choice Collapse:** In $\forall$ sound poly-time checker $Q: D_{B,Q} \land \mathrm{Prov}_{U_{B,Q}}(\ulcorner D_{B,Q}\urcorner)$, what exact admissibility/completeness constraints are placed on $Q$ (in TeX AND in Lean)? Does an empty checker $Q_\emptyset$, a tautology-subset checker, or a checker $Q$ that accepts ONLY proofs of one of the pair-systems directly REFUTE $D_{B,Q}$ (and hence refute $\Psi_B$)?
   - **(b) Gödel / Löb / Consistency Self-Reference Obstruction:** Does $\mathrm{Prov}_{U_{B,Q}}(\ulcorner D_{B,Q}\urcorner)$ collapse via Löb's theorem / Gödel II if $U_{B,Q}$ is consistent (or if $Q$ encodes a weak/inconsistent-free system)? Does $D_{B,Q}$ actually imply $\mathrm{Con}(U_{B,Q})$ or $\mathrm{NP} \neq \mathrm{coNP}$, or is there a gap?
   - **(c) Lean-vs-TeX Fidelity Gap:** Does the Lean `Prop` `MurphConjecture` faithfully capture the TeX statement, or is `MurphConjecture` trivially provable/refutable as a Lean `Prop` right now (e.g., via an explicit counterexample witness in Lean 4)?
   - **(d) If a Concrete Refutation Exists in Lean:** Test and compile a standalone Lean 4 refutation (or exact counterexample witness) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/yuj1r0/murph_audit/`! If NO refutation exists because the definitions truly guard against (a)–(c), state honestly (`Law 4`) what the true sharpest obstruction / open gap is!
4. **SOP-27 Recursive "Why?" Peel:**
   - Strip $\Psi_B$ to its bare proof-complexity operator (`Stage A -> B`): how does pair-vs-joint proof-length separation relate to classical Cook–Reckhow p-simulation, Krajíček feasible interpolation, and optimal proof systems (Krajíček–Pudlák / Messner)? Is $\Psi_B$ equivalent to / stronger than "no optimal propositional proof system exists" (and does it connect to our `VP≠VNP` / `math0` proof-complexity work)?

Write a crisp `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/yuj1r0/RECEIPT_MURPH_CONJECTURE_AUDIT.md` with:
- Exact verdict (`REFUTED_IN_LEAN` / `REFUTED_IN_TEX_AND_LEAN` / `LEAN_DEF_GAP` / `GENUINE_OPEN_CONJECTURE_EQ_OPTIMAL_PROOF_SYS`),
- Exact verbatim counterexample or minimal missing hypothesis,
- Lean verification status (if any counterexample/theorem compiled),
- Concrete recommendation on whether to file an issue/PR or cross-pollinate into `Foundation-0/math0`.
