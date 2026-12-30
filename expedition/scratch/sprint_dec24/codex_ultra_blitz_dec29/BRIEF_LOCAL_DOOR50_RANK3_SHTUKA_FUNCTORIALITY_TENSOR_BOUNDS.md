# Local ULTRA Frontier Brief: Door 50 — Higher-Rank `ShtukaOf` Integral Functoriality (`Sym^m`, `GL_3`, `GL_4`, Rankin-Selberg) & Quantitative Arithmetic Tensor-Complexity Uniqueness Bounds

**Mode:** Frontier Pure Mathematics & Arithmetic Geometry (`SOP-28` Tangential Aperture). CPU-only (`CUDA_VISIBLE_DEVICES=""`). DO NOT invoke `lake` or `lean` (write pure-`Init` Lean `v4.37.1` source verified syntactically and algebraically by exact Python oracles; compilation runs separately under `--pool lean`).

## Context & Existing Verified Foundations (READ FIRST — DO NOT DUPLICATE!)
1. Inspect local `Door 34` (already shipped in `Foundation-0/math0#456`):
   - `../door34_rank2_shtukaof_overtake/DOOR34_RANK2_SHTUKAOF_OVERTAKE_REPORT.md`
   - `../door34_rank2_shtukaof_overtake/SHTUKA.md`
   - `../door34_rank2_shtukaof_overtake/TENSOR34.md`
   - `../door34_rank2_shtukaof_overtake/Rank2IntegralComparison.lean`
   - `../door34_rank2_shtukaof_overtake/DividedPowerRepair.lean`
2. Inspect local `constantterm/gln` portal cache (MIT copy):
   - `../../portals_dec29_gln_pnp/OPUS56_GLN_SEMANTIC_AUDIT_REPORT.md`
   - `../../portals_dec29_gln_pnp/SOP27_WHY_PEEL_GLN_PORTALS.md`
   - Search `../..` for the local MIT copy of `Challenge.lean` (`constantterm/gln`) referenced in `Door 34`.

## Mission (3 Interlocking Exact Pillars — Zero Smuggling, Zero Fluff, Exact Proofs Only)

### Pillar 1 — Higher-Rank Integral Comparison & Exact Torsion Obstructions Inside `ShtukaOf`
`Door 34` proved the rank-2 symmetric-vs-divided-square integral comparison (`D = diag(1,2,1), N = diag(2,1,2), DN = ND = 2I`, `Bdd` exponent invariance across all 7 fields of `ShtukaOf`). Now lift this systematically to **general higher-rank Langlands functoriality representations over $R = \mathbb{Z}, \mathbb{Z}_\ell, \mathbb{Z}/\ell^n$**:
1. **General Symmetric Power $\mathrm{Sym}^m : GL_2 \to GL_{m+1}$ for ALL $m \ge 1$** (explicitly certified for $m = 2, 3, 4, 5, 6$ plus closed-form general-$m$ theorem):
   - Construct the exact integral intertwining diagonal/bimodule pair $(D_m, N_m)$ between the symmetric power $\mathrm{Sym}^m(V)$ and the divided power $\Gamma^m(V)$ (and its trace-kernel / Weyl-module dual), compute the exact **Smith Normal Form (SNF)** invariant factors (`lcm`/`gcd`/binomial divisors $\binom{m}{j}$ and $m!$), exact determinant $\det(g^{\otimes m}|_{\mathrm{Sym}^m}) = (\det g)^{m(m+1)/2}$, and exact prime-$\ell$ modular splitting threshold ($\ell \le m$ vs $\ell > m$).
   - Prove the exact **$\ell$-adic `Bdd` exponent transport theorem** inside `ShtukaOf`: quantify the exact finite-exponent loss/shift (zero for $\ell > m$, exact $v_\ell(\binom{m}{j})$ or $v_\ell(m!)$ bounded shift for $\ell \le m$, and why `Bdd` in `ShtukaOf` absorbs every fixed finite shift under $\log m_i = o_{\mathcal{U}}(U_i)$ while preserving Axiom 1–7!).
2. **Genuine Rank-3 & Rank-4 Functorial Lifts (Beyond $GL_2$!):**
   - **Adjoint lift $\mathrm{Ad} : GL_r \to GL_{r^2-1}$** (`r = 2, 3, 4`, general $r$): exact integral comparison between the trace-zero kernel $\mathfrak{sl}_r(R) = \ker(\mathrm{tr}: M_r(R) \to R)$ and the scalar-quotient $\mathfrak{pgl}_r(R) = M_r(R) / R \cdot I_r$, proving the exact intertwining identity $D_{\mathrm{Ad}} N_{\mathrm{Ad}} = r \cdot I$ (the $r$-torsion obstruction at primes $\ell \mid r$, generalizing $2I$ at $r=2$!).
   - **Rank-3 Symmetric Square $\mathrm{Sym}^2 : GL_3 \to GL_6$** and **Exterior Square $\Lambda^2 : GL_4 \to GL_6$** (with exact Pfaffian / $\mathrm{GSp}_4 \leftrightarrow \mathrm{GSO}_6$ quadratic form invariants over $\mathbb{Z}$!) and **Rankin-Selberg Tensor Product $GL_2 \times GL_2 \to GL_4$** (and $GL_2 \times GL_3 \to GL_6$): compute exact integer intertwining pairs, exact SNF, exact trace-duality (Axiom 7!) preservation/obstruction over $\mathbb{Z}/\ell^n$, and exact `Bdd` transport formulas.

### Pillar 2 — Exact Quantitative Arithmetic Tensor-Complexity Lower Bounds & Sharp Axiom-Independence Counterexamples for `ShtukaOf`
Address the exact mathematical bedrock of `ShtukaOf` (Axioms 1–7 in `Challenge.lean`):
1. **Exact Tensor-Complexity Lower Bound Behind Uniqueness (Axiom 6 from Axioms 1 + 5):**
   - Isolate and prove the exact finite-scale arithmetic tensor-complexity inequality connecting low height $\mathrm{ht}(Y_i) \le s_i \sqrt{U_i}/m_i$, Frobenius shortness $\rho(F) \in_{\theta a} Y$, and tensor-product / Hadamard-power amplification of endomorphism lattices in $A = \mathbb{Z}_\ell[\rho(G_K)] \subseteq \mathrm{End}_{\mathbb{Q}_\ell}(V)$ for rank $r = 2, 3, \dots, n$.
   - Prove the exact finite-scale effective uniqueness bound (what explicit finite cutoff $U_0(r, \theta, \Delta)$ and tensor/multiplicative degree $k(r)$ forces two candidate lattices $Y, B$ to have bounded Banach-Mazur / $\ell$-adic index, before passing to the ultrafilter!).
2. **Sharp Minimal Axiom-Independence / Threshold Counterexamples (Law 3 Adversarial Stress Test):**
   - Construct explicit, exact-arithmetic minimal counterexamples (checked in exact `int`/`fractions.Fraction`) proving sharpness of the thresholds:
     (a) What happens if Axiom 1 height exponent $\sqrt{U_i}$ is relaxed or if Frobenius shortness $\theta a$ is dropped? (Explicit non-equivalent phantom lattice family $B \not\sim_{\mathrm{gen}} Y$.)
     (b) What happens to Axiom 7 trace duality $\tau(zx)$ at $\ell \mid r$ when the integral comparison map $\mathfrak{sl}_r \to \mathfrak{pgl}_r$ degenerates modulo $\ell$? (Explicit mod-$\ell$ counterexample for $r=2,3,4$ showing exact failure of naive self-duality and exact repair via dual-lattice shift.)
     (c) Exact tensor-rank / border-rank obstruction separating abelian / split-torus lattices from non-abelian $GL_3$ / $GL_4$ adjoint algebras (building cleanly beyond Door 34's 4D Hamilton vs $\Delta_4$ ladder separation!).

### Pillar 3 — Pure-`Init` Lean `v4.37.1` Theorem Suite + Zero-Shared-Code R4 Exact Python Verifier
1. Write a clean, completely self-contained **pure-`Init` Lean `v4.37.1`** file `HigherRankShtukaComparison.lean` (ONLY `import Init`; **ZERO** `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `partial`, `Mathlib`, `Std`; include exact `lakefile.toml` and `lean-toolchain` `leanprover/lean4:v4.37.1` so the separate `--pool lean` compiler compiles it with zero edits!).
   - Formalize the exact integral intertwining identities, determinant/composition laws, SNF torsion divisibility (`D N = c I`), $\mathfrak{sl}_r \leftrightarrow \mathfrak{pgl}_r$ exact sequences for $r=2,3,4$ and general $r$, $\mathrm{Sym}^3$ / $\mathrm{Sym}^4$ over arbitrary commutative rings (explicit polynomial matrix identities via `ring`/pure-`Init` algebraic lemmas — remember pure `Init` has NO `ring` tactic! Use explicit `Int`/`Nat` algebraic lemmas, `omega`, `simp`, `decide` on concrete identities, and structural proofs — inspect `../door34_rank2_shtukaof_overtake/Rank2IntegralComparison.lean` and `../door43_laver_inverse_limit/LaverInverseLimitCert.lean` to match our proven 0-repair pure-`Init` style!).
   - Mark Lean header honestly as `uncompiled_source` (do NOT run `lake` here).
2. Write a zero-shared-code exact Python verifier `verify_door50_exact.py` (`int`, `fractions.Fraction`, exact matrix arithmetic, zero floats, zero bare `assert`s!) and run **R4 3-mode parity**:
   - `python3 -I -B verify_door50_exact.py`
   - `python3 -I -O -B verify_door50_exact.py`
   - `python3 -I -B -W error verify_door50_exact.py`
   Confirm byte-identical stdout, exit `0`, and save to `R4.txt` + `SHA256SUMS`.

## Deliverables (in current working directory)
- `DOOR50_HIGHER_RANK_SHTUKA_REPORT.md` (required `--expect` output; Law-4 `N0`/`N1`/`N2` novelty tags with explicit prior-art check vs `Door 34`, `constantterm/gln`, classical modular representation theory / Weyl modules; clean prose — zero em dashes, zero host paths)
- `HigherRankShtukaComparison.lean`, `lakefile.toml`, `lean-toolchain`
- `verify_door50_exact.py`, `R4.txt`, `SHA256SUMS`, plus any structured JSON/CSV theorem certificates.
