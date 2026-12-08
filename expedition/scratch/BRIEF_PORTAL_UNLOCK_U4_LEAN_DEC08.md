# Brief: `portal-unlock-u4-lean` — Execute `U-4` + `U-2` Exact Pure-Init Lean `4.36.0` Proofs & Gauge-Corrected Ark `k_bias` Kernel Spec (`2026-12-08`)

## Role & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`
- Load skill: `$HOME/.agents/skills/apros/SKILL.md` (`SOP-24` for PR body).
- **STRICT `H4` (`0` Claude):** Covers `Ark` `k_bias`, `Theta`, `Cascade §4.6.2` `Dr.GRPO` advantage invariants. NEVER invoke Claude.
- **Host Safety (`K-06`):** CPU-only (`CUDA_VISIBLE_DEVICES=""`), wrap ALL `lake build` and `leanchecker --fresh` calls with `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --min-mem-gib 3 --exec -- ...`. Zero multi-GB loads, `PYCACHE=0`.
- **Law 3 / Lean Hygiene:** Pure-`Init` Lean `4.36.0` (zero Mathlib, zero `sorryAx`, zero custom axioms — literal `[]` axioms via `#print axioms` AND `leanchecker --fresh RC=0`).

## Ground Truth Input
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PORTALS_539_548_DEEP_CONVERGE_DEC08.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/verify_portals_539_548_converge_dec08.py` (`PORTALS_539_548_CONVERGE_CERT.json`).

## Mission (Turning `P539..P548` Verified Convergence Into Machine-Checked Lean `4.36.0` Theorems & Clean PR!)
1. **Inspect Target Repo (`Foundation-0/math0` — check clean branch off `origin/main` using an isolated git worktree under `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-worktrees/math0-portal-u4` so zero dirty working tree collision!):**
   - Inspect `Foundation-0/math0` directory layout, `lakefile.lean`/`lakefile.toml`, toolchain (`lean4:v4.36.0`), and recent merged PR style.
2. **Formalize & Machine-Check the 5 Flagship `P539..P548` Cross-Portal Theorems in Pure-`Init` Lean `4.36.0` (Zero Mathlib, Literal `[]` Axioms):**
   - **Thm 1 (`WP-01` Ark × `S220` Exact `0-bpw` `k_bias` Gauge Theorem + Destructive Counterexample):** Prove that shifting keys $k_i \mapsto k_i + b_k$ in exponential/softmax attention leaves attention weights invariant iff $\log Z$ is shifted by $+q^\top b_k$ (exact cancellation in rational/integer scaled form), AND prove the exact counterexample (`5376/8023` non-zero error) when naive centering omits $+q^\top b_k$!
   - **Thm 2 (`IW-03` Heteroscedastic Commutator Obstruction `[Q, D] != 0`):** Prove exact matrix identity for `Q_4 = (1/2) H_4` vs diagonal heteroscedastic variance `D` (`||offdiag(Q_4 D Q_4^T)||_F^2 = sum_i (d_i - d_bar)^2`, concrete `27651/4` witness), formally explaining why isotropic $O(d)$ Cayley shell preserves diagonal-KL structure while `BlockH4` breaks it!
   - **Thm 3 (`IW-01` Exact Sterbenz Subtraction vs Pre-Rounding Obstruction):** Formalize integer-mantissa `bf16` rounding model (`p=8`), prove Sterbenz exactness for $y/2 \le x \le 2y$ AND prove exact pre-subtraction zeroing obstruction for $|\Delta w| < 2^{e-8}$ (`1/256` witness on `[1, 2)`).
   - **Thm 4 (`WP-02` `Cascade §4.6.2` Mixed-Failure Advantage Inversion & Asymmetric-Clip `Dr.GRPO` Sign Preservation):** Prove formally over exact integers/rationals that mixing tamper penalty `r = -1/2` and wrong-proof `r = 0` in a `0/8` zero-pass group produces strictly positive advantage `A > 0` (`+7/16` witness) on wrong proofs, whereas asymmetric-clip / non-positive clamping guarantees `A <= 0` for all `r <= 0` (`0` violations)!
   - **Thm 5 (`B5` Cross-Era Frobenius–Stepanov–Mozart Annihilation):** Prove over `Nat`/`Int` mod prime $p$ that $\Delta^p f(x) \equiv f(x+p) - f(x) \pmod p$ (with exact $(-1)^{p-k}$ sign for odd primes and $\mathbb{F}_2$ simplification for $p=2$) and Hasse–Schmidt $D^{(m)}(x^{pj}) \equiv 0 \pmod p$ for $0 < m < p$.
3. **Verify Everything (`RC=0`):**
   - Build via `host_resource_guard.py --pool lean --min-mem-gib 3 --exec -- lake build` + `leanchecker --fresh` (`RC=0`).
   - Verify `#print axioms` reports literal `[]` (or standard `propext`? Enforce **literal `[]` pure-Init** matching `wc-spec` & `Sop26OversightGuard.lean`!), `0` `sorryAx`, `0` `native_decide`.
   - Include a clean Python cross-oracle test (`3x -I -B`, `-I -O -B`, `-I -B -W error`, `0` floats/`assert`s) verifying all concrete numerical witnesses, run `audit-check --safety-scan` (`0` secrets/paths/internal IDs).
4. **Ship Clean `SOP-11b` `apros` PR to `Foundation-0/math0` & Clean Up Worktree:**
   - Push branch `feat/portal-convergence-pure-init-theorems` to `Foundation-0/math0`, open a crisp `apros` PR (zero internal expedition IDs like `P541`/`SOP-*`/`Track S*` — write clean mathematical prose referencing the actual papers/identities!), wait/check CI status, and remove temp worktree cleanly.

## Final Turn (`SOP-17`)
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_PORTAL_UNLOCK_U4_LEAN_DEC08.md` (`<=30L` with PR URL, commit SHA, exact theorem count, `leanchecker --fresh RC=0`, literal `[]` axiom receipt, `3x -I -B` test receipt).
- Call `post_message` (`<=8L`, `<=1,500 B`, `[done]` with file path, SHA-256, PR URL, theorem/axiom counts) AND `swarm_wait(since=...)` in the same final turn. Never emit `tool_calls=[]`.
