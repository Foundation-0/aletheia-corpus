# Multi-Architecture Ping-Pong — Stage `S2_VERIFY_DEEPSEEK` (Independent 3x R4 Verifier & Clean math0 PR Stager)

## Workspace
- Shared workdir (put helper scripts/experiments in `work/`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp_candidateA_post_fable_bsd_thmD`
- Target PR staging repo (only final formalizer/stager writes/commits here): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_bsd_padic_valuation_bridge`
- Target branch: `feat/bsd-padic-valuation-and-weil-etale-bridge`
- **MANDATORY OUTPUT FILE:** Write your complete structured memo to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp_candidateA_post_fable_bsd_thmD/STAGE_S2_VERIFY_DEEPSEEK.md`!

## Visible Prior Stage Outputs
- Stage `S0_FORK_ASTRA` (codex/gpt-6.3-astra [Blinded Fork A: Weil-Etale / Arakelov Determinant vs FunctionFieldBSD & Exact Valuation Bridge]): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp_candidateA_post_fable_bsd_thmD/STAGE_S0_FORK_ASTRA.md`
- Stage `S0_FORK_MISTRAL` (vibe/mistral-5-0-flash [Blinded Fork B: p-adic BSD Regulator Ratio, Modular-Symbol Integrality & Archimedean Barrier]): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp_candidateA_post_fable_bsd_thmD/STAGE_S0_FORK_MISTRAL.md`
- Stage `S1_JOIN_MISTRAL_LEAN` (vibe/mistral-5-0-flash [Fork-Join Synthesizer & Pure-Init Lean 4.36.0 Prover (Mistral 5 Flash)]): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp_candidateA_post_fable_bsd_thmD/STAGE_S1_JOIN_MISTRAL_LEAN.md`

## Problem Specification
# Frontier Strike: Post-Theorem-D Strong BSD $c_r$ ($r \ge 2$) — Exact $p$-adic Valuations, Modular-Symbol Integrality & Weil–Étale Covolume Obstruction

## Starting Point on Disk (DO NOT RE-PROVE ALREADY-SHIPPED THEOREMS!)
In `Foundation-0/math0#284` (reports at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi180_fable_bsd_cr/DISSECTION_FFBSD_VS_WEAKBSD.md` and `UNNORMALIZED_COVOLUME_BRIDGE.md` and `verify_strong_bsd_cr.py`), we ALREADY proved and formalized in Pure-`Init` Lean 4.36.0:
- **Theorem A:** Triangular prime sums $S_{\mathrm{tri}}(T)$ do not see $c_r$ at any order.
- **Theorem B:** $\operatorname{Reg}\cdot|\text{Ш}|$ is not isogeny-invariant (ratio $= 4$ on rank-2 conductor `2454`), so $L(E,s)$ alone cannot separate $\operatorname{Reg}\cdot|\text{Ш}|$ from $\Omega\prod c_p / |E_{\mathrm{tors}}|^2$.
- **Theorem D:** Under $\operatorname{rank}=\operatorname{ord}$, RH, and finite $\text{Ш}$, full Strong BSD for all $r \ge 2$ reduces to proving the **rationality AND exact $p$-adic valuations** of the BSD quotient
  $$Q(E) = \frac{L^{(r)}(E, 1) / r!}{\Omega_E \cdot \operatorname{Reg}(E/\mathbb{Q})}$$
  on **one curve per isogeny class**!
- **Theorem E:** Full isogeny invariance of the BSD quotient from Cassels' Selmer-ratio formula + Cassels–Tate duality.

## The Exact Open Frontier Wall (Post-Theorem D)
Now push BEYOND `math0#284` into the **actual open heart of Strong BSD for $r \ge 2$**:
1. **Exact Function-Field -> $\mathbb{Q}$ Transport Dissection (`FunctionFieldBSD` vs Arakelov/Weil–Étale):**
   - Read `DISSECTION_FFBSD_VS_WEAKBSD.md` and `UNNORMALIZED_COVOLUME_BRIDGE.md`, plus the local `openai/math#10` `FunctionFieldBSD` files (`scratch/portals/openai_math_pr10/`).
   - Isolate the **exact $p$-adic / Arakelov missing link** preventing `FunctionFieldBSD`'s Artin–Tate / Weil–étale determinant from proving $Q(E) \in \mathbb{Q}$ and $v_p(Q(E)) = v_p(|\text{Ш}| \prod c_q / |E_{\mathrm{tors}}|^2)$ over $\mathbb{Q}$ for $r \ge 2$!
2. **Exact $p$-adic Valuation & Cassels–Tate / $p$-adic Height Pairing Mechanics (Rank 2 `389a1`, Rank 3 `5077a1`, Rank 2 Isogeny Pair `2454` + Higher-Rank Tamagawa / Selmer Towers):**
   - Test **Schneider's / Perrin-Riou's $p$-adic BSD formula** ($p$-adic regulator $\operatorname{Reg}_p(E)$ vs real Néron–Tate regulator $\operatorname{Reg}_\infty(E)$, ordinary vs supersingular primes $p$) AND **Manin–Shokurov modular-symbol integrality** (which gives $L(E,1)/\Omega_E \in \mathbb{Q}$ for $r=0$, while for $r \ge 2$ the $r$-th derivative $L^{(r)}(E,1)$ involves iterated Shimura/Eichler periods + real regulator $\operatorname{Reg}_\infty$ — WHY does the ratio $L^{(r)}(E,1) / (\Omega_E \operatorname{Reg}_\infty)$ cancel the transcendental height periods?).
   - Prove the sharpest exact algebraic/valuation theorems connecting:
     - **Exact $p$-adic valuation splitting** across isogenies, quadratic twists, and $p$-descent exact sequences ($0 \to E(\mathbb{Q})/pE(\mathbb{Q}) \to \mathrm{Sel}_p(E) \to \text{Ш}[p] \to 0$) — including the exact parity / Cassels–Tate alternating-pairing square-order constraint ($|\text{Ш}[p^\infty]|$ is a perfect square, so $v_p(|\text{Ш}|) \in 2\mathbb{Z}_{\ge 0}$!),
     - **Exact $p$-adic valuation bounds on the Tamagawa defect & torsion denominator** across all Kodaira fibers ($I_n, I_n^*, II, III, IV, II^*, III^*, IV^*$) and Mazur's 15 torsion groups,
     - **Exact Weil–étale / Lichtenbaum Euler-characteristic determinant** comparison between $\mathbb{F}_q(C)$ (where Frobenius $1 - q^{-s}$ supplies the algebraic $r$-th derivative factor $(\log q)^r$) and $\mathbb{Q}$ (where the missing archimedean Frobenius creates the exact **Archimedean Regulator Transcendence Barrier** separating Weak BSD from $Q(E) \in \mathbb{Q}$ for $r \ge 2$!).
3. **Unconditional Pure-`Init` Lean 4.36.0 Package + Exact Verifier (`3x R4`):**
   - Formalize all proved exact algebraic / $p$-adic valuation / Cassels–Tate square-order / Kodaira-Tamagawa / Weil–étale determinant comparison theorems in **Pure-`Init` Lean 4.36.0** (`0` Mathlib, `0` `sorry`, `0` custom axioms, `lake build --wfail` + `leanchecker -v` + `leanchecker --fresh` PASS) staged in `scratch/pr_stage/pr_math0_bsd_padic_valuation_bridge/` on branch `feat/bsd-padic-valuation-and-weil-etale-bridge`.
   - Zero overlap with `math0#284`'s files/theorems (extend strictly beyond Theorems A–E!).
   - Strict hygiene: zero internal IDs, zero model/CLI/vendor names, zero `/home/` paths, zero `Co-Authored-By`, author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.


## Stage `S2_VERIFY_DEEPSEEK` Instructions (Independent 3x R4 Verifier & Clean math0 PR Stager)
1) Independently verify ALL Lean files in [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_bsd_padic_valuation_bridge/pkg/: run `lake clean && lake build --wfail`, verify 0 sorry / 0 custom axioms, and run `leanchecker -v` + `leanchecker --fresh` on every root module. 2) Run `verify_bsd_valuation_bridge.py` under 3x R4 (`-I -B`, `-I -O -B`, `-I -B -W error`, zero floats, zero bare asserts) verifying byte-identical SHA-256. 3) Clone Foundation-0/math0 (`git clone --depth 1 https://github.com/Foundation-0/math0.git [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_bsd_padic_valuation_bridge/repo`), create branch `feat/bsd-padic-valuation-and-weil-etale-bridge`, copy the clean Pure-Init Lean package (excluding `.lake/` and `.olean`), verifier, and crisp `README.md` into `studies/bsd-padic-valuation-weil-etale-bridge/`. 4) Audit ZERO internal IDs, ZERO model/CLI/vendor names, ZERO `/home/` paths, ZERO `Co-Authored-By`, ZERO `.lake`/`.olean`. Commit cleanly as `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (do NOT push yet). Record commit SHA, theorem count, leanchecker RC, and 3x R4 SHA-256 in STAGE_S2_VERIFY_DEEPSEEK.md.

## Hygiene Rules (Mandatory)
- Zero leaks in committed files: no `/home/<user>`, no internal IDs, no model/CLI/vendor names, no `Co-Authored-By`, no `.olean`.
- Pure-`Init` Lean 4.36.0 (`-DwarningAsError=true`, 0 `sorry`/custom `axiom`/`native_decide`, standard axioms only, `leanchecker -v` & `--fresh`).
- Independent exact-integer/`Fraction` Python verification (`0 float`, `0 bare assert`, `3× R4` byte-identical).
- Author & Committer for any local commit: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`. Do NOT `git push` or `gh pr create`.
