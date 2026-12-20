# Multi-Architecture Ping-Pong — Stage `V4_MISTRAL_LEAN` (Rapid Volley 3 — Pure-Init Lean 4.36.0 Formalization (Mistral 5 Flash))

## Workspace
- Shared workdir (put helper scripts/experiments in `work/`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp_rapid_volley_hessenberg_drop`
- Target PR staging repo (only final formalizer/stager writes/commits here): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_rapid_volley_hessenberg_drop`
- Target branch: `feat/hessenberg-exponent-split-and-torus-drop`
- **MANDATORY OUTPUT FILE:** Write your complete structured memo to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp_rapid_volley_hessenberg_drop/STAGE_V4_MISTRAL_LEAN.md`!

## Visible Prior Stage Outputs
- Stage `V1_MISTRAL_ATTACK` (vibe/mistral-5-0-flash [Rapid Volley 1 — Proof Strategy & All-m R=2 Attack (Mistral 5 Flash)]): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp_rapid_volley_hessenberg_drop/STAGE_V1_MISTRAL_ATTACK.md`
- Stage `V2_DEEPSEEK_FALSIFY` (hermes/deepseek/deepseek-v4.1-flash-1214 [Rapid Computational Falsifier (DeepSeek v4.1 Flash 1214)]): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp_rapid_volley_hessenberg_drop/STAGE_V2_DEEPSEEK_FALSIFY.md`
- Stage `V3_ASTRA_PROOF` (codex/gpt-6.3-astra [Rapid Volley 2 — Pure-Math Proof Closure (Astra 6.3)]): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp_rapid_volley_hessenberg_drop/STAGE_V3_ASTRA_PROOF.md`

## Problem Specification
### Problem Specification — Rapid-Volley Ping-Pong (`Mistral 5 Flash <-> Astra 6.3` interleaved with `DeepSeek v4.1 Flash 1214` Fast Falsifier)

**Target:** Complete Formalization & All-$(R, m)$ Resolution of the **Hessenberg Tilted Lattice, Abelian Group-Exponent Split & Post-Tiling Torus Drop Theorem** (Layer-7 breakthroughs from `Foundation-0/math0#270` `PEELING.md`).

#### Reference Artifacts Already Verified on Disk (791 Exact Checks PASS)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr211_270/pr270_peeling/REPORT_PEELING.md` and `verify_peeling_deeper.py` first!

#### Exact Theorems & Open Frontier to Attack
1. **Guaranteed Headline Theorem 1 — Hessenberg Tilted Lattice & Abelian Group-Exponent Split (`∀ R ≥ 1, ∀ m ≥ 2`):**
   - Formalize in Pure-`Init` Lean 4.36.0 the $(R+1)\times(R+1)$ lower-Hessenberg Toeplitz lattice $M_m^{(R)}$ with $(M_m^{(R)})_{i,j} = 1$ ($j=i+1$), $(-1)^{i-j} m^{R-(i-j)}$ ($j \le i$), $0$ ($j > i+1$):
     - Exact determinant $\det(M_m^{(R)}) = (m^{R+1}+1)^R$ via bidiagonal reduction $E$,
     - Exact $\ell_\infty$ minimum $\lambda_1^{(\infty)}(\Lambda_m^{(R)}) = m^R$ (zero drop, zero Hajós columns — refuting the Hajós-slack conjecture!),
     - Cyclic quotient $\mathbb{Z}^{R+1}/\Lambda_m^{(R)} \cong C_{(m^{R+1}+1)^R}$ via $\operatorname{adj}(M_m^{(R)})_{0,R} = (-1)^R$, proving the **infinite rank-1 cyclic peak family** $D_{m^R}(C_{(m^{R+1}+1)^R}) = R + 2$ ($\forall R \ge 1, m \ge 2$),
     - Exact group-exponent obstruction proving $(m^{R+1}+1) M_m^{(R)-1} \notin \mathbb{Z}^{(R+1)\times(R+1)}$ for all $R \ge 2$ (explaining why $R=1$ has no drop while $R\ge 2$ splits cyclic vs torus!).
2. **Frontier Breakthrough Target 2 — Unconditional Proof (or Exact Classification) of the Post-Tiling Torus Drop $\mu(m^{R+1}+1, R, R+1) < m^R$ for ALL $R \ge 2, m \ge 2$:**
   - Already proved unconditionally for $m=2, \forall R \ge 2$ (pigeonhole $R+1 < 2^R$) and verified computationally for $R=2, m=2..15$ + $R=3, m=2..4$ ($n=257$ prime!).
   - **Goal for the Rapid Volley:** Crack the **unconditional proof for $R=2, \forall m \ge 2$** (using $m^3+1 = (m+1)(m^2-m+1)$, divisor ceiling + lattice geometry!) AND push toward **ALL $R \ge 2, m \ge 2$** (using the fast `DeepSeek v4.1 Flash 1214` falsifier between volleys to test every candidate inequality/witness across $R=2..5, m=2..25$!).
3. **Bonus Exact Formalization Target 3 — Radical-Free Rational Sturm Stability for $d$-Lens Floquet Cells (`R5 Q5`):**
   - If clean and fast, include a Pure-`Init` Lean 4 module certifying the exact cubic Bernstein-failing stable witness $T(s)=1-5s+6s^2-2s^3$ and the radical-free rational Sturm criterion for $d$-lens $SL_2(\mathbb{Z})$ cells!

All Lean 4.36.0 code must be Pure-`Init` (`-DwarningAsError=true`, `0 sorry`/custom `axiom`/`native_decide`, standard axioms only, `leanchecker -v & --fresh`), paired with independent `3× R4` exact integer/`Fraction` Python verification (`0 float`, `0 bare assert`), zero leaks, CLA `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.


## Stage `V4_MISTRAL_LEAN` Instructions (Rapid Volley 3 — Pure-Init Lean 4.36.0 Formalization (Mistral 5 Flash))
Formalize ALL Astra-certified theorems from STAGE_V3_ASTRA_PROOF.md in Pure-Init Lean 4.36.0 inside work/lean_study/ (-DwarningAsError=true, 0 sorry/admit/custom axiom/native_decide, CheckAxioms.lean <= [propext, Classical.choice, Quot.sound], leanchecker -v AND --fresh PASS on every module!). Write exact build/checker receipts to STAGE_V4_MISTRAL_LEAN.md.

## Hygiene Rules (Mandatory)
- Zero leaks in committed files: no `/home/<user>`, no internal IDs, no model/CLI/vendor names, no `Co-Authored-By`, no `.olean`.
- Pure-`Init` Lean 4.36.0 (`-DwarningAsError=true`, 0 `sorry`/custom `axiom`/`native_decide`, standard axioms only, `leanchecker -v` & `--fresh`).
- Independent exact-integer/`Fraction` Python verification (`0 float`, `0 bare assert`, `3× R4` byte-identical).
- Author & Committer for any local commit: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`. Do NOT `git push` or `gh pr create`.
