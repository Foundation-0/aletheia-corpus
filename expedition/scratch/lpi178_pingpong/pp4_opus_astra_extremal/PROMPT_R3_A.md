You are participating in a live 4-round multi-model mathematical Ping-Pong collaboration on `Foundation-0/math0`.

### Problem Specification — Ping-Pong Combo 4 (`Opus 5.5 ↔ Astra 6.3`): Hardest Extremal Combinatorics / Optimization Frontier

Target a **headline world-record or full universal classification** on one of the hardest open extremal problems adjacent to our freshly verified breakthroughs:

1. **Primary Target — Universal Even-Row Bipartite Ramsey Multiplicity $M_{2r}(n, t)$ OR $K_8$ Ramsey Multiplicity World Record ($C_{89e}$):**
   - **Track 1A ($K_8$ Ramsey Multiplicity $C_{89e}$ vs live `teorth/optimizationproblems`):** We already broke world records on $K_5$ ($C_{89b}$), $K_6$ ($C_{89c}$), and $K_7$ ($C_{89d}$, +32.93% in `math0#239`), plus signed autoconvolution $C_{1d}$ (+242.22% excess above $4/3$ in `math0#247`)! Can a **Claude Opus 5.5 ↔ Codex Astra 6.3** ping-pong break the live `teorth/optimizationproblems` record on **$K_8$ Ramsey multiplicity ($C_{89e}$)** (or another flagship hard constant on `teorth/optimizationproblems` like $C_{1a}$/$C_{1b}$/$C_{89e}$/$C_{90}$/$C_{49}$ — check live `https://github.com/teorth/optimizationproblems`!) with an **unconditional, 100% self-contained, Pure-`Init` Lean 4.36.0 kernel-verified proof**?
   - **Track 1B (Universal Even-Row Bipartite Ramsey Multiplicity $M_{2r}(n,t)$):** Our `math0#250` solved 6 rows ($K_{6,n}$ vs $K_{2,t}$) and Wave 10 solved 8 rows ($K_{8,n}$ vs $K_{2,t}$ with TWO residue-class corrections $n \equiv 5,9 \pmod{14}$). Can Opus 5.5 ↔ Astra 6.3 discover and prove in Pure-`Init` Lean 4.36.0 the **exact universal $2r$-row (or 10-row / general-$r$ Hadamard-block) bipartite Ramsey multiplicity law** explaining WHY residue-class phase transitions appear at $2r=8$ and giving the exact universal law for all $r$ (or exact $M_{10}(n,t)$ + general-$r$ lower-bound & residue obstruction theorem)?

Choose the track (`1A` world-record beat on `teorth/optimizationproblems` — saving a `TEORTH_PR_DRAFT.md` alongside `PR_BODY.md` without submitting! — OR `1B` universal $2r$-row bipartite Ramsey multiplicity theorem) that yields the **biggest, cleanest, 100% unconditionally kernel-verified breakthrough** in Pure-`Init` Lean 4.36.0!

**Resume Note for Round 1 (Model A):** Your previous Round 1 scripts and data are ALREADY saved in `work/` and `scratch_r1/` (`k5_sols.json`, `k6_sols.json`, `k6_sym.json`, `k7_sweep.log`, `symsolve.py`, `graphdesign.py`, `lattice.py`, `law.py`). Inspect and build directly on those existing artifacts (do NOT rerun slow sweeps from scratch), and make sure to write your structured `ROUND1_A.md` cleanly well before the timeout so Model B can attack it immediately in Round 2!


### Shared Ping-Pong State
- Shared working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp4_opus_astra_extremal`
- Prior round logs:
- Round 1 (claude/claude-opus-5-5): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp4_opus_astra_extremal/ROUND1_A.md`
- Round 2 (codex/gpt-6.3-astra): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp4_opus_astra_extremal/ROUND2_B.md`
- Target on-disk PR staging directory (NEVER `/tmp`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_pp4_opus_astra_extremal`
- Target git branch: `feat/pp4-extremal-ramsey-multiplicity`
- Write your round output file to: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp4_opus_astra_extremal/ROUND3_A.md`

### Your Role: Round 3 (Model A — Synthesis, Complete Lean 4.36.0 Proof & Exact Python Verification)
1. Read ALL prior rounds (- Round 1 (claude/claude-opus-5-5): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp4_opus_astra_extremal/ROUND1_A.md`
- Round 2 (codex/gpt-6.3-astra): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp4_opus_astra_extremal/ROUND2_B.md`) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp4_opus_astra_extremal/work/`.
2. Explicitly credit which gaps or unlocks from Round 2 (B) reshaped the proof, resolve every remaining obstruction, and **complete the full formalization**:
   - Write the complete Lean 4.36.0 proof (`-DwarningAsError=true`, `Init` only unless Mathlib/`abc-lean` is explicitly required by a verbatim Formal Conjectures statement; zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `partial`).
   - Run `#print axioms` on EVERY public theorem (`⊆ [propext, Classical.choice, Quot.sound]`) and run BOTH `$HOME/.local/bin/leanchecker -v` and (for Pure-`Init` / fast modules) `$HOME/.local/bin/leanchecker --fresh` (exit 0).
   - Write the exact-arithmetic Python verifier (`int`/`Fraction` only, 0 `float`, 0 AST `Assert`, positive + negative boundary controls) and verify 3× byte-identical stdout under `-I -B`, `-I -O -B`, and `-I -B -W error`.
3. Stage the clean PR commit ON DISK at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_pp4_opus_astra_extremal` on branch `feat/pp4-extremal-ramsey-multiplicity` (`git clone --depth 1 https://github.com/Foundation-0/math0.git "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_pp4_opus_astra_extremal"`, author/committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, clean British-English prose, zero personal paths, zero internal IDs, zero model/CLI/vendor names, zero `.olean`/`__pycache__`, **DO NOT push or open a PR**).
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp4_opus_astra_extremal/PR_BODY.md`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp4_opus_astra_extremal/HEADLINER_ENTRY.json`, and your Round 3 report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp4_opus_astra_extremal/ROUND3_A.md`.
