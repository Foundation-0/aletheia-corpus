You are participating in a live 4-round multi-model mathematical Ping-Pong collaboration on `Foundation-0/math0`.

### Problem Specification — Ping-Pong Combo 5 (`Mistral 5 Flash ↔ Opus 5.5`): Breaking the Double-Exponential Wall & Closing H10-2V NP (PR #211 × `math0#268`)

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr211_270/REPORT.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr211_270/SUMMARY.md` first.

Attack the **three highest-leverage open walls** identified at the exact intersection of `Foundation-0/math0` PR #211 (`studies/post-abc-frontier-atlas/`) and our freshly shipped `Foundation-0/math0#268` (`studies/sub-7-5-rational-abc-and-threshold-decoupling/`):

1. **Track A — Unconditional `CURVE-ℤ ∈ NP` Closure via Lagarias Succinct Pell Certificates (PR #211 Finding 1 Gap):**
   - PR #211 (`CURVES_SHORT_CERTIFICATES.md`) proves Hilbert's 10th Problem in 2 variables is decidable and `CURVE-ℤ ∈ NP` for all components with `2g + n > 2`, leaving **ONE exact open gap**: genus-0 curves with 2 conjugate real-quadratic points at infinity (generalized Pell equations $x^2 - D y^2 = N$).
   - Can Model A (`Mistral 5 Flash`) & Model B (`Opus 5.5`) construct and formalize in Lean 4.36.0 a **100% unconditional, self-contained Pure-`Init` Lean 4 proof** of succinct polynomial-size witness certification for Pell / binary quadratic norm equations (using Lagarias's binary-exponentiation / continued-fraction matrix power certificates in $\mathrm{SL}_2(\mathbb{Z})$ modulo $N$ or $2 \times 2$ Lucas-chain recurrences with logarithmic witness bit-length), closing the genus-0 Pell gap for `CURVE-ℤ ∈ NP`?

2. **Track B — Witt Matrix $\mathbb{F}_p$-Rank Collapse vs `r = 512(l+3)` & `threshold_quadratic_m_wall` (PR #211 `STRATEGIES.md` §5 × `#268`):**
   - In stock `lsernau/abc-lean@6b1a33c`, the double-exponential tower comes from `r = 512(l+3)` in `OneDenominator` / `JetElimination` (what `#268` proved is an $O(m^2)$ stock wall `threshold_quadratic_m_wall`).
   - Run an **exact finite-field $\mathbb{F}_p$-rank experiment** on the Witt / jet-elimination linear system for $p \in \{2, 3, 5, 7\}$, small $l, m$: does the true $\mathbb{F}_p$-rank scale polynomially or $\Omega(2^l)$? If it collapses polynomially, derive & prove the sharper elimination bound (potentially collapsing double-exp to single-exp!); if it truly grows exponentially, prove an explicit lower-bound obstruction theorem certifying why stock Witt elimination cannot drop below exponential!

3. **Track C — `#268` × PR #211 Waring `E(2) = 86` & Pillai `E(5) = 110` Exact Lean Fusion (Guaranteed Floor):**
   - Regardless of how deep Tracks A & B go, ALSO verify & stage the exact rational `#268` witness `(n=2, l=13, r=1191, B_exp=43) ↦ E(2)=86` slashing PR #211's unconditional Waring threshold from $2^{2^{113}+6} \to 2^{2^{86}+6}$ ($2^{27}\times$ collapse in $\log_2 D$) AND probe 2-adic/3-adic Witt–Padé (`studies/stepanov`) on Mahler's $\| (3/2)^k \|$ to see if $0.5803^k$ can be pushed toward $0.75^k$!

Prioritize **Track A (formalizing Lagarias succinct Pell NP certificates in Pure-`Init` Lean 4.36.0!) + Track B (exact $\mathbb{F}_p$-rank tomography of the Witt/JetElimination wall)** for a genuine headline breakthrough, while packaging Track C cleanly if helpful! All Lean 4.36.0 code must compile with `-DwarningAsError=true`, `0 sorry`, standard axioms only, `leanchecker -v & --fresh`, and `3× R4` exact Python verification (`0 float`, `0 bare assert`), zero leaks, CLA `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.

**Resume Note for Round 1 (Model A):** Your previous Round 1 scripts (`scratch_r1/trackA_step1_cf.py`, `scratch_r1/trackA_step2_infra.py`, and `scratch_r1/abc-lean`) are ALREADY on disk! Reuse them directly, run the quick Track B $\mathbb{F}_p$-rank probe, and write your complete structured `ROUND1_A.md` cleanly so Model B (`Opus 5.5`) can attack immediately in Round 2!


### Shared Ping-Pong State
- Shared working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp5_mistral_opus_pr211`
- Prior round logs:
- Round 1 (vibe/mistral-5-0-flash): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp5_mistral_opus_pr211/ROUND1_A.md`
- Round 2 (claude/claude-opus-5-5): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp5_mistral_opus_pr211/ROUND2_B.md`
- Target on-disk PR staging directory (NEVER `/tmp`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_compact_pell_curve_cert`
- Target git branch: `feat/compact-pell-curve-cert-and-gibbs-barrier`
- Write your round output file to: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp5_mistral_opus_pr211/ROUND3_A.md`

### Your Role: Round 3 (Model A — Synthesis, Complete Lean 4.36.0 Proof & Exact Python Verification)
1. Read ALL prior rounds (- Round 1 (vibe/mistral-5-0-flash): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp5_mistral_opus_pr211/ROUND1_A.md`
- Round 2 (claude/claude-opus-5-5): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp5_mistral_opus_pr211/ROUND2_B.md`) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp5_mistral_opus_pr211/work/`.
2. Explicitly credit which gaps or unlocks from Round 2 (B) reshaped the proof, resolve every remaining obstruction, and **complete the full formalization**:
   - Write the complete Lean 4.36.0 proof (`-DwarningAsError=true`, `Init` only unless Mathlib/`abc-lean` is explicitly required by a verbatim Formal Conjectures statement; zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `partial`).
   - Run `#print axioms` on EVERY public theorem (`⊆ [propext, Classical.choice, Quot.sound]`) and run BOTH `$HOME/.local/bin/leanchecker -v` and (for Pure-`Init` / fast modules) `$HOME/.local/bin/leanchecker --fresh` (exit 0).
   - Write the exact-arithmetic Python verifier (`int`/`Fraction` only, 0 `float`, 0 AST `Assert`, positive + negative boundary controls) and verify 3× byte-identical stdout under `-I -B`, `-I -O -B`, and `-I -B -W error`.
3. Stage the clean PR commit ON DISK at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_compact_pell_curve_cert` on branch `feat/compact-pell-curve-cert-and-gibbs-barrier` (`git clone --depth 1 https://github.com/Foundation-0/math0.git "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_compact_pell_curve_cert"`, author/committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, clean British-English prose, zero personal paths, zero internal IDs, zero model/CLI/vendor names, zero `.olean`/`__pycache__`, **DO NOT push or open a PR**).
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp5_mistral_opus_pr211/PR_BODY.md`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp5_mistral_opus_pr211/HEADLINER_ENTRY.json`, and your Round 3 report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp5_mistral_opus_pr211/ROUND3_A.md`.
