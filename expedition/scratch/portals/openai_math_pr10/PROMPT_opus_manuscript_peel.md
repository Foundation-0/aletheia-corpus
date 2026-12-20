# Task: Focused HARD Layer-Peeling ("HOW & WHY") of the 4 Family-386 Manuscripts & Core Architecture in `openai/math` PR #10

Prior triage and adversarial audit are already on disk in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/openai_math_pr10/QUICK_TRIAGE.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/openai_math_pr10/DEEP_SUMMARY.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/openai_math_pr10/DEEP_AUDIT_REPORT.md`

**IMPORTANT:** Do NOT delete any sibling files or folders inside `scratch/portals/openai_math_pr10/`! Put any temporary sparse checkout ONLY inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/openai_math_pr10/opus_manuscript_peel/_tmp_sparse` and delete ONLY `_tmp_sparse` when done.

## Target
**DO NOT scan 23,600 generated leaf `.lean` files!** Fetch ONLY:
1. `lean/docs/386.md`, `CONTENTS.md`, `README.md`, and ALL **4 manuscripts of family 386** (plus any Family `002` BSD coefficient manuscript referenced for fusion!) via `git clone --filter=blob:none --no-checkout --depth 1 https://github.com/openai/math.git .../_tmp_sparse` + `git sparse-checkout set ...` (or raw `gh api` / `curl` from `da599f2cecbc41da346df8a6f7af76ef37f27771`).
2. The 5 new `lean/ComparatorChallenges/{BSD,ShaFiniteness,ShaAV,FunctionFieldBSD,TateDivisorsSurface}.lean` files and top-level assembly files (`WeakBSD`, `ShaAV`, `EllipticRH`, `FunctionFieldBSD`, `TateDivisorsSurface`).

## Mandatory HARD SOP-27 Layer Peeling (T1–T4 Sieve) & Master-Key Extraction
1. **Engine 1 — Rank-Circuits & RADCOM Analytic Duality (Weak BSD over $\mathbb{Q}$):**
   - **HOW** does a "rank circuit" / `RADCOM` row-calculus prove $\operatorname{ord}_{s=1} L(E,s) = \mathrm{rank}_{\mathbb{Z}} E(\mathbb{Q})$? Extract the exact core equations, inequalities, and duality pivot verbatim!
   - **WHY** did it work where Kolyvagin/Gross–Zagier/Euler systems stalled at rank $\ge 2$? Peel 6+ layers of "Why?" down to the bare domain-free operator!
   - **EXACT WALL AUDIT:** *WHY* did this engine stop at **Weak BSD** (leaving $c_{\text{rank}}$ undetermined over $\mathbb{Q}$) despite proving Full BSD over function fields? Check whether fusing Family `386` (Weak BSD + Finite $\text{Ш}$) with Family `002` closes or narrows the **Full Clay BSD Leading-Coefficient Formula over $\mathbb{Q}$**!
2. **Engine 2 — Descent-to-Packing (`ShaFiniteness` / `ShaAV`):**
   - **HOW** does cohomological descent convert $\text{Ш}(A/k)$ into a finite packing bound? Extract the exact metric, height/lattice space, separation radius, and volume bound verbatim!
   - **WHY** does packing work unconditionally for ALL abelian varieties $A/k$ without modularity?
   - Audit `ShaAV.tateShafarevich` (locally constant crossed homomorphisms, discrete topology) AND audit `TateDivisorsSurface` / `FunctionFieldBSD`'s existential `∃ P:Picard, ∃ T:Kummer` quantifiers for potential vacuity!
3. **Engine 3 — Arithmetic Tensor / Frobenius-Graph Intersection + Global Height Inequality (`EllipticRH` & `TateDivisorsSurface`):**
   - **HOW** do arithmetic tensors + Frobenius-graph intersection + global height inequalities force all zeros onto $\mathrm{Re}(s)=1$ and prove Tate for divisors?
   - **WHY** did Lean stop at $m=1$ (no $\mathrm{Sym}^m E$) and $\dim \le 2$ over finite fields? Pure engineering gap or true mathematical obstruction?
4. **THE UNIFIED META-KEY ("Puzzle Artwork" Synthesis across PRs `#6, #8, #9, #10`) + RANKED DOOR-UNLOCK PLAYBOOK (Top 8 Doors WE Can Crack First!):**
   - Strip all domain vocabulary (`Law 5`, Stage A → Stage B) to the bare operator.
   - Rank the Top 8 concrete doors (Full BSD leading coeff over $\mathbb{Q}$, $\mathrm{Sym}^m E$ RH, modular $A_f/\mathbb{Q}$ BSD, Tate $\dim \ge 3$, Goldfeld/effective MW heights, Bloch–Kato, cross-pollination with our `math0`/`abc-lean`/DAZE/Minkowski-Davenport packing/Witt-rank wall/`continuum`) with exact transfer maps, obstruction checks (0 smuggling!), and Stage-1 kill gates!

## Deliverables (inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/openai_math_pr10/opus_manuscript_peel/`)
1. `MANUSCRIPT_386_HARD_PEEL.md`
2. `RECEIPT.md` (`<=35 lines`)
Delete ONLY `_tmp_sparse` before exiting!
