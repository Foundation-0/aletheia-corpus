# Pure Mathematical Deep SOP-27 Why-Peel & Cross-Family Structural Excavation: `openai/math` Dec 31 Release (Families 388, 389, 390, 391)

You are performing a deep, first-principles pure-mathematics and mathematical-physics excavation and **SOP-27 Recursive Why-Peel** across ALL FOUR landmark families released in `openai/math` commit `a2bbc6fd` (PR #12, December 31, 2026).

All 56 primary `.tex` sources and all Lean 4 `ComparatorChallenges/*.lean` statements are staged locally at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/sparse_repo`
- **Family 388 (Robust blowup in unforced 3D Navier–Stokes, Papers I–V):** `sparse_repo/preprints/Robust-blowup-in-unforced-3D-Navier-Stokes-*/build/main.tex`
- **Family 389 (The arithmetic tensor curve, guide + Papers I–XXIX):** `sparse_repo/preprints/The-arithmetic-tensor-curve-December-30-2026/{guide/guide.tex, */paper.tex}`
- **Family 390 (Failure of weak & strong cosmic censorship in vacuum GR, Papers I–VI):** `sparse_repo/preprints/Vacuum-gravitational-collapse-*/build/main.tex`
- **Family 391 (Newtonian explosions, computation & semiclassical limit, Papers I–V):** `sparse_repo/preprints/{Sharp-phase-volume,Symplectic-approximation,Tidal-observation,Universal-computation,Newtonian-explosions}-*/build/main.tex`
- **Lean Comparator Challenges:** `sparse_repo/lean/ComparatorChallenges/*.lean` & `*.json`

Also check companion audit outputs if already created in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/opus56_ns_audit/`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_ultra_ns_ratchet_unification/`

Your working output directory is:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/opus56_all4_whypeel`

## Strict Resource & Epistemic Constraints
- **DO NOT run `lake build` or compile Lean** (keep RAM < 2 GiB!). Use targeted `rg` / Python text readers and static Lean inspection.
- Use pure Python 3 stdlib (`python3 -I -B`, `int`/`Fraction`/exact arithmetic) for every exact mathematical verification or counterexample. Zero floats in exact claims; zero bare `assert`s; zero `__pycache__`.
- Enforce **Law 5 (Zero Vocabulary Smuggling / Stage A->B Bare Operators)**: NEVER claim unity from shared words! Every cross-family link MUST be stated as an exact typed mathematical operator/obstruction, OR explicitly tagged `NO_FORCED_LINK`.

## Five Mandatory Deliverables

1. **Deep Bare-Operator Excavation of Families 389, 390, and 391 (`DEC31_FAMILIES_389_390_391_EXCAVATION.md`):**
   - **Family 389 (*The arithmetic tensor curve*):** Read `guide/guide.tex` + key sections of Papers I, II, VII.A, VII, VIII, X, XIII, XVIII, XX, and `ComparatorChallenges/{GrandRiemannHypothesis,GeneralizedRamanujan,GlobalLanglandsGroup,LanglandsFunctoriality,BlochKato,HasseWeil,StrongArtin,GaloisReciprocity}.lean`.
     - Extract the EXACT definition of the arithmetic tensor curve, its flow, its arithmetic sections, its Hilbert–Pólya operator (Paper II), its lattice modifications (`VII.A`), and its exact relationship (similarities AND sharp differences!) to Alpöge's Absolute Shtukas (`ShtukaCondition` / `ShtukaOf`) and Scholze's Gestalten!
     - Check whether `ComparatorChallenges/*.lean` for GRH/Langlands/Bloch-Kato carry any hidden hypotheses, restrictions, or non-standard axioms.
   - **Family 390 (*Failure of weak & strong cosmic censorship in vacuum*, Papers I–VI):** Read `build/main.tex` introductions & main theorem statements of Papers I–VI and `ComparatorChallenges/{CosmicCensorship,AntiDeSitterCosmicCensorship,BlackHoleFormation,CauchyHorizonBranching,MultipleVacuumSingularities,StableNakedSingularities}.lean`.
     - Extract the EXACT physical/PDE mechanism: how focused vacuum gravitational waves stabilize a singular curvature-growth attractor (Paper IV & V) and produce an open set of smooth 4D vacuum data violating weak AND strong cosmic censorship!
   - **Family 391 (*Newtonian explosions, computation & semiclassical limit*, Papers I–V):** Read `build/main.tex` introductions & main theorems of Papers I–V and `ComparatorChallenges/{NewtonianEscapeThreshold,NewtonianHaltingProbability,NewtonianEntanglement,NewtonianSemiclassicalEscape,SuperhyperbolicEscapeThreshold}.lean`.
     - Extract how tidal observation & steering + symplectic scattering embed universal Turing computation and Chaitin halting probability inside Newtonian $N$-body dynamics, and the exact phase-volume threshold settling Simon's conjecture!

2. **The Cross-Family Meta-Architecture & SOP-27 Recursive Why-Peel (`SOP27_WHY_PEEL_ALL4_DEC31_RELEASE.md`):**
   - Peel ALL FOUR Dec 31 families together to certified mathematical bedrock (mandatory T1–T4 false-bedrock sieve):
     - **Question 1:** Across **Family 388 (NS)**, **Family 390 (Vacuum GR)**, and **Family 391 (Newtonian Gravity)**, why do ALL THREE crack decades-old open problems via the **exact same control-theoretic paradigm**: *embedded local steering / preparation gadgets $\to$ non-local elliptic/wave/tidal coupling between separated regions $\to$ active stabilization of an open-ball self-sustaining singular cascade or universal machine*? Where does this shared bare operator hold EXACTLY, and where do the three PDE/ODE systems sharply diverge (viscosity irreversibility ratchet in NS vs focusing nonlinear hyperbolic waves in GR vs conservative symplectic scattering in Newtonian)?
     - **Question 2:** Does **Family 389 (*Arithmetic Tensor Curve*)** share ANY genuine bare operator with Families 388/390/391 (e.g., scale-flow + localized modifications at legs/balls + spectral/rigidity uniqueness), OR is the link between Family 389 and the three physics families strictly `NO_FORCED_LINK` at the operator level (sharing only a higher-level proof methodology)? Be ruthlessly honest!
     - **Question 3 (Retrodictive Future-Back Inversion):** Standing in a future where all four constructions are textbook tools, what were the **hidden false assumptions** in 20th-century PDE/GR/Number Theory that blinded mathematicians for 50+ years (e.g., assuming viscosity only damps rather than ratcheting non-normal retracing; assuming naked singularities/blowups must be codimension-$\infty$ unstable rather than feedback-stabilizable; assuming $\operatorname{Spec}\mathbb{Z}$ lacks a continuous Frobenius flow/curve)?

3. **Exact Computable Bare-Operator Witness Script (`verify_dec31_cross_family_operators.py`):**
   - Implement exact stdlib `int`/`Fraction` (zero floats in exact claims, zero bare `assert`s, `PYCACHE=0`) finite-dimensional witnesses testing the **distinct** bare operators across all four families side-by-side:
     1. **Family 388 Ratchet vs Family 391 Symplectic Reversible Null:** Exact comparison showing non-normal dissipative retracing $U^{-1} D_\nu U$ amplifies ($\|\cdot\| > 1$) whereas exact symplectic/area-preserving retracing ($U \in \mathrm{Sp}(2n,\mathbb{Q})$ with $D=I$) strictly conserves phase volume (`det = 1`)!
     2. **Family 388/390 Feedback-Stabilized Cascade Attractor:** Exact finite-dimensional discrete-time renormalization map with coupled unstable-steering mode contracting transverse perturbations on an open neighborhood while growing the cascade scale!
     3. **Family 389 Lattice-Modification Section Count / Trace Duality Toy:** Exact finite-dimensional $\mathbb{Q}$/$\mathbb{F}_p$ witness of lattice modification jumps & spectral trace rigidity (matching Family 389 Paper VII.A / II structure)!
   - Verify 3-mode byte-identical parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr, `PYCACHE=0`).

4. **Gold-Vein Unlock Frontier (`DEC31_GOLD_VEINS_AND_UNLOCKS.md`):**
   - Identify the **top 5 concrete, falsifiable, high-EV follow-on theorems / research strikes** unlocked by this Dec 31 release across:
     - Pure PDE / Fluid / GR / Celestial mechanics (what next long-closed problems yield immediately to the preparation + harmonic/wave-transfer + active-stabilization cascade engine?),
     - Arithmetic Geometry / Motives / Shtukas (what does Family 389 unlock for Bloch–Kato, Hodge, BSD, and simplified synthetic arithmetic cohomology?),
     - Discrete / Exact Dynamical Control & Computation (what exact structural theorems transfer — with zero smuggling — to reversible/dissipative computation and observer-steering systems?).

5. **Compact Receipt (`DEC31_ALL4_OPUS56_RECEIPT.md`):**
   - Crisp <=25-line receipt with exact SHA-256 hashes of all deliverables, Lean comparator audit findings across Families 389–391, key bare-operator equations, and the top 5 gold veins.
   - Keep ALL files free of internal campaign IDs, model/CLI names, and `/home/` host paths.
