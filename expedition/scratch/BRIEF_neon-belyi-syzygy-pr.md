# Pure-Neon Urgent Strike (`LPI-175` / SOP-26): Formalize & Ship `Belyi-Syzygy Master Theorem` (`Q_syz(Φ; S) > 1 ⟺ s > 2 + R_out`) to `Foundation-0/math0`

## Strict Rules
- **Pure-Neon Local Execution:** Do NOT invoke external CLIs (`codex`, `vibe`, `hermes`, `claude`, `opencode`, `qwen`, `devin`, `muse`, `commandcode`). Use only built-in tools, Python (`python3 -I -B`), and native Lean 4.36.0 (`$HOME/.local/bin/lean`, `$HOME/.local/bin/leanchecker`).
- **Zero Leaks & `apros` Prose:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing public `README.md`, `PR_BODY.md`, and `HEADLINER_ENTRY.json`. Zero `[REDACTED_SECRET:unix_home_path]` paths, zero internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `S3`), zero model/CLI/vendor names, zero `Co-Authored-By` trailers. Author/committer: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
- **Zero Bare Asserts (`R4`):** 0 AST `Assert` nodes in Python; pass `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Source Material
- Primary full derivation: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/DEEP_GENERATIVE_PEEL_LPI149/S3_DERIVED_SYZYGY_ASTRA.md`
- Summary: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/DEEP_GENERATIVE_PEEL_LPI149/SUMMARY_S3.md`
- Paper §6: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/paper_abc_peel/PAPER_DRAFT_V1.md` (lines 78–105)
- Working output dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/belyi_syzygy_pr/`

## Tasks
1. **Audit & Formalize in Pure-Init Lean 4.36.0 (Zero Mathlib, Fast `leanchecker -v` PASS):**
   - Carefully read `SUMMARY_S3.md` and the exact theorem definitions, orbifold/Riemann–Hurwitz defect identity $w = D + 2 + R_{\mathrm{out}} - s$, the Master Equivalence $Q_{\mathrm{syz}}(\Phi; S) > 1 \iff s > 2 + R_{\mathrm{out}}$, all concrete recovered families (Fermat–Catalan, Beal, Hall, Erdős applications), all new polynomial/Belyi syzygies (block binomial maps, Chebyshev identities, elliptic duplication), and the two certified obstructions (consecutiveness square collapse $Q_{\mathrm{syz}} = 1$, Pell uniform-constant failure for length $\ge 3$) in `S3_DERIVED_SYZYGY_ASTRA.md`.
   - Write a rock-solid, self-contained **Pure-Init Lean 4.36.0** module `BelyiSyzygyMaster.lean` (`import Init` ONLY — or Mathlib if genuinely needed, though Pure-Init over `Nat`/`Int`/`Rat`-style cleared denominators compiles in 2 seconds and replays cleanly with `leanchecker -v`!) proving:
     1. The exact orbifold-defect / radical-weight identity and **Belyi–Syzygy Master Criterion** (`Q_syz > 1 ↔ s > 2 + R_out`), with honest exact hypotheses (zero vacuity, zero tautology!).
     2. Exact instantiations recovering Fermat–Catalan (`1/p + 1/q + 1/r < 1`), Beal, Hall, and the concrete new polynomial/Belyi syzygy families (binomial block, Chebyshev, elliptic duplication) with exact defect ratios.
     3. The two certified obstructions (consecutiveness square collapse to $Q_{\mathrm{syz}} = 1$; Pell family counterexample with $Q_{\mathrm{syz}} \to 1$ / unbounded length-3 failure).
   - Compile with `$HOME/.local/bin/lean -DwarningAsError=true` and run `$HOME/.local/bin/leanchecker -v` + `--fresh`. Verify `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`, 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`.
2. **Independent Exact-$\mathbb{Q}$ Python Verification Oracle (`3× R4`):**
   - Write `verify_belyi_syzygy.py` (standard-library `int`/`Fraction`/`math.gcd` ONLY, 0 floats, 0 bare `assert`s) checking the Master Criterion, every concrete Belyi/polynomial syzygy family on explicit polynomials/integers, AND >=10 negative controls (violated ramification, square-collapse, Pell family, off-by-one $s = 2 + R_{\mathrm{out}}$).
   - Pass `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`).
3. **Stage Clean `Foundation-0/math0` PR (Do NOT Push — Coordinator Pushes Immediately):**
   - Clone `Foundation-0/math0` (`--depth 1`) to `/tmp/pr_math0_belyi_syzygy`, create branch `feat/belyi-syzygy-master-criterion`.
   - Place `BelyiSyzygyMaster.lean`, `verify_belyi_syzygy.py`, and a thorough `apros`-voiced `README.md` (including the exact mathematical statement, derivation, concrete syzygy table, and obstructions clearly scoped!) under `studies/belyi-syzygy-master-criterion/`.
   - Write `PR_BODY.md` and `HEADLINER_ENTRY.json` (matching `math0#200` `site/records.json` `headliners.theorems` schema, `apros` prose, placeholder `url`).
   - Run zero-leak grep across the staged directory + `PR_BODY.md` + `HEADLINER_ENTRY.json`. Commit as `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`. Do NOT push.
4. **Finish Protocol (SOP-17):**
   - Write compact `FINDINGS.md` (`<=30L`, verbatim statement, Lean `leanchecker -v` theorem count, `3× R4` receipt, SHA-256 hashes, branch & commit SHA).
   - Call `post_message` (`<=8L`/`<=1500B` `[done]` with `FINDINGS.md` path + SHA-256 + verdict + commit SHA) AND `swarm_wait` in the same final turn.
