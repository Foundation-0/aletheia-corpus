# Pure-Neon Verification & Lean Formalization Upgrade Brief: Planar 9-Well Riesz & $2^d$ Cross-Polytope Minima (`cloud3`)

You are a Pure-Neon (`gemini-4-neon-xhigh`) mathematical verifier, SOP-27 prover, and PR stager.

## Source Files to Inspect
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud3_lattice_riesz_geometry/PART1_LEAN.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud3_lattice_riesz_geometry/PART2_PYTHON.md`

## Core Tasks
1. **Verify the Pure-`Init` Lean 4.36.0 Riesz Certificates (`NineWells` + Cross-Polytope $2^d$ Minima):**
   - Extract the Lean 4.36.0 file(s) from `PART1_LEAN.md`.
   - Compile with Lean 4.36.0 (`-DwarningAsError=true`), verify `leanchecker -v` and `leanchecker --fresh`, check `#print axioms` (`⊆ [propext, Classical.choice, Quot.sound]`, zero `sorry`, zero custom `axiom`).
2. **SOP-27 Why-Peel + Upgrade:**
   - Perform a targeted SOP-27 peel on BOTH parts:
     (a) Planar 7-charge 9-well inverse-square certificate ($\nabla^2(V/2) \succ (191/200)I$ on 9 disjoint balls) + $(1-y)(1+y)^b = 1$ isotropy & cubic splitting $0 < c_1/(3c_3) < 1$ + asymptotic $M_{2,s}(N) \ge 2N - O_s(\sqrt{N})$.
     (b) Centrally charged cross-polytope ($2d+1$ sites in $\mathbb{R}^d$) yielding $2^d$ minima ($s > d-2$), total equilibria $2(3^d - 1 - d)$, interior onset $3k < d+2$, and octahedral rational witness $q = 1342/1820523$ at $(\pm 1/12, \pm 1/12, \pm 1/12)$.
   - If any of the general dimensional identities ($3k < d+2$ onset criterion, equilibrium count $2(3^d - 1 - d)$, or general-$d$ cross-polytope positivity / sign-change certificates) can be added as clean Pure-`Init` Lean 4.36.0 theorems alongside the 9-well and octahedral certificates, add them and re-verify with `leanchecker -v` & `--fresh`!
3. **Exact Python Verification Oracle (`3x R4`):**
   - Extract/upgrade the exact rational/integer Python oracle (`0` bare `assert`s, `0` floats, positive + negative controls).
   - Run 3× R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).
4. **Stage Clean `apros` PR Locally on `Foundation-0/math0` (DO NOT PUSH):**
   - Clone `https://github.com/Foundation-0/math0.git` (`--depth 1`) to `/tmp/pr_math0_riesz_nine_wells_cross_polytope`.
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for external prose voice.
   - Branch: `feat/riesz-nine-wells-and-cross-polytope-minima`, author/committer: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
   - Place cleanly under `studies/riesz-nine-wells-cross-polytope/`.
   - Zero forbidden leaks: ZERO `[REDACTED_SECRET:unix_home_path]`, ZERO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `cloud*`, `neon-*`, `duo-*`), ZERO model/CLI/vendor names, ZERO `Co-Authored-By`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud3_lattice_riesz_geometry/verified/{PR_BODY.md,HEADLINER_ENTRY.json,FINDINGS.md}`.
   - Validate `HEADLINER_ENTRY.json` against `build_site.check_records` if available.
5. **Final Turn:**
   - Call `post_message` (`<=8L`, `<=1500 B`) starting with `@coordinator [done]` reporting exact Lean theorem count, axiom status, SHA-256 hashes, staged path/branch/commit, `PR_BODY.md` path, and `LPI174_ESCALATE: YES/NO` (e.g., unrestricted planar optimality $M_{2,s}(N)$ vs $2N-5$ or sharper asymptotic constant!), then call `swarm_wait`.
