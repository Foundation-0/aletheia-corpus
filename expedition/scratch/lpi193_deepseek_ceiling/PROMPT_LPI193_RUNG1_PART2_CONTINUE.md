# LPI-193 DeepSeek Frontier Ceiling Ladder — Rung 1 Part 2 (Continuation of `VP!=VNP` 3-CNF -> HC + Char-2 + BSS 4/3)

Part 1 hit CommandCode's 80-turn cap (`rc=8`) after already writing **1,001 lines** of Pure-`Init` Lean 4.36.0 in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/pkg/VPVNP/Bounded3CNF.lean`!

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi193_deepseek_ceiling/PROMPT_LPI193_RUNG1_VPVNP_LEAN.md` for the full mathematical specification, inspect what already compiles in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/pkg/` (especially the tail of `VPVNP/Bounded3CNF.lean`), and **finish cleanly well within 80 turns!**

## Execution Strategy (Budget-Conscious — Finish in ~35–55 Turns!)
1. **Check & Finish `VPVNP/Bounded3CNF.lean`:** Run `PATH="$HOME/.elan/bin:$PATH" lake build` inside `pkg/` first to see exact errors (likely only the last lemma `sumOver_ext` / final theorem at the tail of `Bounded3CNF.lean`!). Fix cleanly with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `set_option`.
2. **Write Concise, High-Power Remaining Modules (Keep each modular & crisp!):**
   - `VPVNP/Char2Preservation.lean`: Characteristic-2 ($2 = 0$, `Bool` / `ZMod 2` / `Int` mod 2) preservation of the weighted $\le 3$-occurrence 3-CNF $\to$ directed Hamiltonian-cycle $p$-projection (no division by 2 anywhere in the gadget weights or cycle-sum bijection — exact algebraic theorem!).
   - `VPVNP/BSSExponentWall.lean`: Exact-$\mathbb{Q}$ / integer-quantified theorem on the BSS $4/3$ exponent-transport wall (formalizing how Anthropic's `Paper.thm_approx` $a = 1/1600^2$ exponent transport produces $4/3$, why any affine exponent-transport rule preserves or obstructs below $4/3$, AND explicit exact rational separation/witnesses — quantified, NOT vacuous `decide`!).
   - Update `VPVNP.lean` umbrella import.
3. **Exact-$\mathbb{Q}$ Companion Verifier (`3x R4`):**
   - Write a crisp exact-$\mathbb{Z}/\mathbb{Q}$ Python verifier (`0` floats, `0` bare `assert`s) testing small $\le 3$-occurrence 3-CNF instances $\to$ explicit directed Hamiltonian-cycle graph polynomial evaluation (matching both over $\mathbb{Z}$ AND over $\mathbb{F}_2$, verifying exact cycle-weight conservation and non-vacuity!).
   - Run `3× R4` (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B`, `-I -O -B`, `-I -B -W error`) and confirm identical stdout SHA-256!
4. **Full Verification & Staging in `math0`:**
   - Run `PATH="$HOME/.elan/bin:$PATH" lake build --wfail` (0 errors, 0 warnings).
   - Run `$HOME/.local/bin/leanchecker --fresh` on EVERY compiled module (`RC=0`).
   - Run `#print axioms` on EVERY theorem (ONLY `propext`, `Classical.choice`, `Quot.sound` or none!).
   - Check leak scan `rg -n '/home/|Co-Authored-By|sorry|admit|axiom |native_decide|set_option|LPI-|EXP-|SOP-'` (`RG_EXIT=1`!).
   - Stage cleanly in a fresh clone of `Foundation-0/math0` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/repo` on branch `feat/vpvnp-3cnf-hc-p-projection-and-bss-wall` (under `studies/vpvnp-3cnf-hc-p-projection/`), commit with `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (ZERO `Co-Authored-By`, do NOT push yet!).
5. **Receipt (`<=30L`):**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_RUNG1_VPVNP.md` with branch, commit SHA, module list & theorem counts, `lake build --wfail` + `leanchecker --fresh` + `#print axioms`, `3x R4` SHA-256, `RG_EXIT=1`, and honest scope summary (what is proved in Lean vs what remains open in `VP != VNP`).
