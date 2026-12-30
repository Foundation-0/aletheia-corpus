# Door 15 — 3-Step Biextension Heights, Archimedean Product-Formula Completion & The `DerivedShtukaOf` Axiom System

**Scope:** Pure mathematics only (`--scope pure-lean`). ZERO ML/RL/LLM/quant/inference/WSP content. ZERO Lean builds (`lake` is held by other workers — write exact-$\mathbb{Q}$ Python stdlib oracle with `fractions.Fraction`, ZERO floats, ZERO bare `assert`s, R4 3/3 byte-identical, plus optional concise Lean 4 signature blueprint clearly marked uncompiled!).

## Grounding Inputs (Read-Only, Bounded Slices)
- Door 10A (`EXT_BLINDNESS_THRESHOLD_CERTIFIED`):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door10a_ext_blindness_cure/DOOR10A_EXT_BLINDNESS_CURE_OR_NOGO_REPORT.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door10a_ext_blindness_cure/verify_door10a_ext_shtuka.py`
- Door 6 (Scholze `Jugendtraum.pdf` Bridge & Kramers Parity):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door6_scholze_bridge/DOOR6_SCHOLZE_BRIDGE_AND_KRAMERS_REPORT.md`
- Door 9 (LogDet rigidity, Lorentzian obstruction & Compact $G_2$):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door9_logdet_g2_unification/DOOR9_LOGDET_G2_UNIFICATION_REPORT.md`
- Door 10B (125 Lean-certified theorems on `ShtukaCondition` & block-parabolic `Ext`-blindness):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door10b_classification_ext_lean/DOOR10B_CLASSIFICATION_AND_EXT_BLINDNESS_REPORT.md`

## Output Directory
Write ALL new artifacts inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door15_biextension_derived_shtuka/`

## Three Frontier Pure-Mathematics Questions (Apply Truth Classes T1–T4 Rigorously; Falsify Ruthlessly Where False!)

### Question 1 — 3-Step Biextensions / Heisenberg-Massey Extensions in the Bruhat–Tits Building of $\mathrm{GL}_3$ & $\mathrm{GL}_4$
Door 10A proved that 2-step extensions (`Kummer`, `Selmer` $E_P$) yield a Bruhat–Tits half-ray with unique canonical apex $T_b$ whose rigidified coordinate recovers $\ell$-divisibility and $\hat{h}(P)/\hat{h}(P_0) = n^2$, **never $\hat{h}(P_0)$ itself**, because canonical heights live in **3-step (biextension / Massey) data**.
1. Construct explicit, exact-$\mathbb{Q}$ / $\mathbb{Z}_\ell$ finite models of 3-step unipotent-plus-torus biextensions (the $3\times 3$ Heisenberg-type Kummer–Massey extension with graded pieces $\mathbb{Z}_\ell(2) \oplus \mathbb{Z}_\ell(1) \oplus \mathbb{Z}_\ell$, and the $4\times 4$ elliptic biextension $E_{P,Q}$ with graded pieces $\mathbb{Z}_\ell(1) \oplus V_\ell E \oplus \mathbb{Z}_\ell$ where the top-right corner carries the local splitting / Mazur–Tate $\sigma$-datum).
2. Compute explicitly (exact `fractions.Fraction` / integer arithmetic on Bruhat–Tits vertices in $\mathcal{B}(\mathrm{PGL}_3(\mathbb{Q}_\ell))$ and $\mathcal{B}(\mathrm{PGL}_4(\mathbb{Q}_\ell))$!) the fixed lattice complex $\operatorname{Fix}(H)$:
   - What is the **exact geometry of $\operatorname{Fix}(H)$** for (i) split, (ii) non-split 2-step with trivial 3-step corner, and (iii) nontrivial 3-step biextension? (Does it collapse to a bounded polytope / unique canonical apex / closed chamber / quarter-apartment? Does the corner parameter $h_\ell$ shift an apex coordinate independently of the 2-step divisors $c_1, c_2$?)
   - **Critical test (falsify if false!):** Under $\mathbb{Z}_\ell^\times$-unit scaling AND diagonal automorphism gauges on the 3 graded pieces, **does a single $\ell$-adic 3-step lattice apex actually read out the local $\ell$-adic height pairing $\langle P, Q \rangle_\ell$**, OR does gauge freedom STILL wash out the corner unless you fix a **global/integral splitting** (and if so, compute the EXACT gauge-invariant modulus that survives!)?

### Question 2 — Archimedean Product-Formula Completion: Can Adding Place $\infty$ Recover $\hat{h}(P_0)$?
In Door 10A, at every finite prime $\ell$, rescaling $c \mapsto \lambda c$ shifted $k_0(\ell) = -v_\ell(c)$ by $-v_\ell(\lambda)$.
- **Test the PI/Coordinator Product-Formula Hypothesis ruthlessly:**
  - Suppose we pair the finite-prime Bruhat–Tits data at ALL finite primes $\ell$ with ONE **Archimedean metric / Green's function datum at $\infty$** (e.g., Door 6's odd-grade quaternionic / twistor-$\mathbb{P}^1$ metric, or Door 9's LogDet/Hermitian norm on the 3-step biextension over $\mathbb{R}/\mathbb{C}$), coupled by the **Artin–Whaples product formula** $\sum_v \log|\lambda|_v = 0$.
  - **Does the product formula cancel $\lambda$ and recover the true global Néron–Tate canonical height $\hat{h}(P_0)$** (via the global Arakelov degree of the biextension metric $\widehat{\deg}(\mathcal{B}_{P,P})$), **OR** does Door 10A's **Archimedean Kempf–Ness non-attainment obstruction** (non-split Archimedean extensions have *no* minimizer for the LogDet/Kempf–Ness functional!) **block** extracting a canonical Archimedean metric without an additional datum (e.g., the **Hodge splitting / real Deligne–Beilinson cohomology / canonical Néron–Green function**)?
  - Compute explicit exact-$\mathbb{Q}$ / symbolic toy checks (including an explicit rank-1 elliptic curve rational point $P \in E(\mathbb{Q})$ or explicit multiplicative $\mathbb{G}_m$-biextension toy!) distinguishing **exactly** what the product formula cancels vs. what still requires the Hodge/Green splitting!

### Question 3 — The Minimal `DerivedShtukaOf` Axiom System & Exact Comparison to Scholze `Jugendtraum.pdf` Expectation 8.1
Synthesize Doors 5, 6, 9, 10A, 10B, and Questions 1–2 above into a **concrete, falsifiable, minimal 5–6 axiom proposal** for **`DerivedShtukaOf`** (replacing single-lattice `ShtukaOf` with an integral 2-term/3-term perfect complex + Archimedean Green/Hodge datum + shifted Cartier/Tate duality $E \mapsto E^\vee(1)[1]$):
1. State EVERY axiom cleanly (no hand-waving), prove **backward compatibility** (on irreducible representations with $\operatorname{End}_G(V)$ a division algebra, it reduces cleanly to `ShtukaOf`'s canonical lattice/rigidity!), and check **axiom independence** via explicit countermodels!
2. Construct a sharp side-by-side table mapping EVERY axiom of `DerivedShtukaOf` to **Scholze `Jugendtraum.pdf` Expectation 8.1** (`RHom(RΓ_c E, 𝔾_m) ≃ RΓ(E^∨⊗L)[1]`, twistor-$\mathbb{P}^1$ at $\infty$, collision diagonal / leg fusion), explicitly marking what is NOW bridged (`T4`) vs. what remains genuinely open (`OPEN`)!

## Verification & Deliverables
1. `verify_door15_biextension_derived_shtuka.py` (stdlib Python, `fractions.Fraction`/`int` only, ZERO floats, ZERO bare `assert`s, R4 3/3 byte-identical under `-I -B`, `-I -O -B`, `-I -B -W error`, plus `verify.sh` with AST lint).
2. `DOOR15_BIEXTENSION_HEIGHTS_AND_DERIVED_SHTUKA_REPORT.md` with crisp top verdict table (T1–T4 tagged), exact theorems/counterexamples for Questions 1–3, honest limits section, R4 3/3 receipt + SHA-256, and final verdict line `# VERDICT: DOOR15_BIEXTENSION_DERIVED_SHTUKA_CERTIFIED` (or `# VERDICT: DOOR15_OBSTRUCTION_CERTIFIED` if Question 2 refutes product-formula recovery!).
