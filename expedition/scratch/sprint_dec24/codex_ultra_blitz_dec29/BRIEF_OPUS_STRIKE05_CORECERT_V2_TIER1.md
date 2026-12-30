# Frontier Pure-Math & Formal-Verification Ping-Pong Strike 5 (`CoreCertKernel v2`): Lean 4.37.1 Engines `K-9..K-12`, Quotient-Blindness (`D1`/`D2`), Non-Abelian Hook Contraction, `F_4` Hermitian Theorem & Tier-1 Headlines

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike05_corecert_v2_tier1`

## Mathematical & Formal-Verification Objective (Pure Formal Algebra, Coding Theory, Spectral/Analysis Bounds & Quantum Error Correction Theory)
Read:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/meta08_universal_pure_init_lean_kernel/CoreCertKernel.lean` (8 universal pure-`Init` algebraic engines, 64 theorems, 10 `<10`-line domain apps).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/NEON_CONVERGENCE_WEAVE_MASTER.md` (specifically the `CoreCertKernel` 4 missing engines `K-9..K-12`, the `F_4` Hermitian theorem $x\sigma(x)=1 \iff q \in \{2,3,4\}$, and `READY-1`/`READY-3`).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/NEON_RECURSIVE_WHYPEEL_BEDROCK.md` (specifically `QuotientBlindness` `D1`/`D2`, the non-Abelian hook-contraction / truncated suffix commutator $m_c$ breaking the `672`-qubit cyclic-product floor, and `OPUS-2`/`OPUS-3`).
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/meta01_universal_positivity_dual/META01_UNIVERSAL_POSITIVITY_DUAL_REPORT.md` (Landau $34.48812211044 \le W_* < 34.488145977$ & strengthened infinite-family subspace bounds).

**Your Mission (Pure-`Init` Lean 4.37.1 Library Upgrade + Non-Abelian Hook Theorem):**
Build **`CoreCertKernelV2.lean`** (`import Init` ONLY, Lean `4.37.1`, `-DwarningAsError=true`, `0` `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, verified under `leanchecker --fresh`, peak RAM `< 1.5 GiB` via reflective sharding if needed!) extending `CoreCertKernel` with FOUR new universal engines + concrete Tier-1 formal proofs:
1. **Engine `K-9` (`QuotientBlindness` `D1`/`D2` + Non-Abelian Hook-Contraction & Truncated Suffix Commutator $m_c$)**:
   - Formalize the exact general Quotient-Blindness dichotomy (`D1` Ghost Fiber vs `D2` Target-Splitting Collision Pair) as a reusable pure-`Init` theorem.
   - Derive and formally prove the **exact non-Abelian lifted / balanced-product hook-contraction criterion** (using truncated suffix commutators $m_c$, $\mathbb{Z}_{\ge 0}$-valued fault multiplicities $\mathcal{F}_\pi(z)$, and exact set-sum $C_q$) showing precisely how non-Abelian / metacyclic lifts preserve $d_{\text{circ}} = d$ below the `672`-qubit separate-axis cyclic-product barrier — INCLUDING the concrete `[[4,2,2]]` `D2` collision pair ($K_\pi=0$ for both, $m_2: 1 \text{ vs } 0$, $d_{\text{circ}}: 2 \text{ vs } 1$)!
2. **Engine `K-10` (Multilinear Rank / Flattening & Lazy Exact Carry-Envelope DAG Soundness)**:
   - Reusable pure-`Init` soundness engine certifying exact integer modular-carry envelopes across layered linear/butterfly DAGs without intermediate overflow (covering both NTT/Barrett carry caps and exact linear/bilinear circuits).
3. **Engine `K-11` (Exact $\mathbb{F}_4$ Hermitian Theorem + Quadratic Lattice Cut Soundness)**:
   - Formally prove in pure-`Init` Lean 4.37.1 that for finite fields $\mathbb{F}_q$ with involution $\sigma$, $x \cdot \sigma(x) = 1$ for all $x \in \mathbb{F}_q^\times$ holds **iff** $q \in \{2, 3, 4\}$ (with explicit counterexample at $q=5$), AND prove the exact **$\mathbb{F}_4$ Hermitian linear-code Farkas residue inequalities** $N_r \le \frac{3M}{4}$, $N_r \le \frac{5M}{8}$, and $N_r \le (\frac{1}{2} + 2^{-m-1})M$!
   - Also formally prove the **Tier-1 Landau global lower-bound certificate** ($W_* \ge 34.48812211044$ from `META-01` / `Door 73` exact rational Fejér-Riesz/positivity data) AND the exact strengthened subspace infinite-family inequality!
4. **Engine `K-12` (Projection Commutator & Exact Rational Quartic Pinsker Inequality)**:
   - Reusable pure-`Init` engine certifying exact rational projection-commutator bounds and finite-support quartic Pinsker / reverse-conditional contraction inequalities (connecting directly to `META-05` & `Foundation-0/continuum#102/#104`).
5. **Verification & Receipt**:
   - Write an exact standalone Python verification + mutation suite (`verify_corecert_v2_exact.py`, zero floats, zero bare asserts, `>= 100` mutations rejected), passing 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`, saved to `R4.txt`).
   - Compile and kernel-check via:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh CoreCertKernelV2'`
   - Write `OPUS_STRIKE05_REPORT.md` documenting every engine, exact theorem count, peak RSS, R4 parity, mutation count, and `SHA256SUMS`.
