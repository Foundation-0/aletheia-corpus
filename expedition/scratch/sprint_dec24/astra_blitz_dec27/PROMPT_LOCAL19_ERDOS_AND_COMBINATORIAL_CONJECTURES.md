# Wave-4 Local Frontier Strike #19: Open Extremal / Combinatorial Conjecture Resolution (Erdős Problems, Formal Conjectures, or Live Combinatorial Tables) + `Init`-Only Lean 4.37.1

Working directory for all outputs:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local19_open_conjecture_resolution/`

## Environment & Strict Safety Rules
- Local GPU is PAUSED: keep `CUDA_VISIBLE_DEVICES=""` and `OMP_NUM_THREADS=2` for every command. Never use PyTorch or GPU.
- Use `g++ -O3 -march=native` / SAT / exact branch-and-bound / algebraic constructions + `python3 -I -B` exact `int`/`fractions.Fraction` oracles.
- **CRITICAL LEAN 4.37.1 RAM-BOMB PREVENTION:**
  - Use ONLY `import Init` (NO Mathlib!).
  - **NEVER** run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>`.
  - ALWAYS verify compiled Lean modules ONLY via:
    `lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh <ModuleName>`
  - Confirm `#print axioms` shows ZERO non-standard axioms (ideally completely empty `[]`!).

## Mission
Discover and formally certify at least ONE genuine, high-impact `N2` mathematical breakthrough (open conjecture disproof/resolution, strict infinite-family threshold sharpening, OR multiple strict improvements on a live canonical mathematical table NOT already covered by our prior Wave-1..3 strikes).

**Already sealed (DO NOT duplicate):**
- qLDPC CSS codes (`cloud1`, `local3`, `local11`, `local16`)
- Zarankiewicz Table 4 (`local7`) & Sadhu Conj 9.1 (`cloud2`, `local12`)
- Generalized Golomb / $B_2[g]$ (`local10`) & Disjoint Golomb `H(9,13)` (`cloud10`)
- Brouwer `A(37..43, 8, 7)` (`local9`) & `A(n,d,w)` sweep (`local17`, `local18`)
- Erdős 338 restricted addition (`local4`), OpenAI Papers 7 & 8 (`local1`, `local8`), Golden Return Grids (`local5`), 4-point XOR convolution (`local6`), Fast MatMul (`local13`), Spherical Codes (`local14`), Small Ramsey / La Jolla Coverings (`local15`).

**Fresh High-Yield Unexplored Target Arenas (survey live sources first, then commit hard to the sharpest `N2` crack):**
1. **Open Erdős Problems (`https://www.erdosproblems.com` / `google-deepmind/formal-conjectures` / `1337isnot1337/solved-conjectures`):**
   - Scan currently **OPEN** problems with finite counterexample, constructive infinite family, or exact extremal threshold structure (e.g., additive combinatorics, Sidon / $B_h$ / difference bases, extremal graph/hypergraph Turán numbers, unit distances / discrete geometry, covering systems, Erdős–Szekeres / happy ending / convex polygons, Schur / Rado / rainbow numbers, Egyptian fractions / divisor sums, prime-gap / arithmetic-progression avoidance).
   - Check live status carefully (`erdosproblems.com` + arXiv / recent commits) so we NEVER re-prove an already-solved problem!
2. **High-Impact Live Discrete-Math Tables NOT Yet Touched:**
   - **Van der Waerden numbers $W(k; r)$ / Green–Tao / Moser / Stanley sequences / Salem–Spencer $r_3(N)$** (strict lower-bound witness beating published table!), OR
   - **Schur numbers $S(r)$ / Weak Schur $WS(r)$ / Folkman numbers / Hypergraph Ramsey $R_3(s,t)$**, OR
   - **Mutually Orthogonal Latin Squares (MOLS) / Orthogonal Arrays / Difference Triangle Sets / Optical Orthogonal Codes / Costas Arrays / Tusnády / Packing Designs $D(v, k, t)$** (Dan Gordon's live repository `https://www.dmgordon.org/`), OR
   - **Extremal $C_4$-free / $C_6$-free / $K_{s,t}$-free graphs (Garnick–Kwong–Lazebnik / Exoo / McKay live tables)** — exact finite extremal graphs or infinite algebraic families beating published maximum edge counts!

## Verification & Deliverable Standards
- Every claimed theorem/disproof/record MUST be checked against live published status (save clean `.txt`/`.json` citation snapshot — NO `.html`!), verified by TWO independent exact zero-shared-code oracles (`C++` + `python3 -I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s), AND formalized in `Init`-only Lean 4.37.1 (`lake build --wfail` + `lake env "$HOME/.local/bin/leanchecker" --fresh <ModuleName>`).
- Package cleanly inside:
  `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local19_open_conjecture_resolution/deliverable/`
  with `README.md`, `lean/`, `scripts/`, `data/`, `evidence/`, and `SHA256SUMS` (delete `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html` BEFORE running `sha256sum`, then verify `sha256sum -c SHA256SUMS`).
- Verify external writing gate: `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" deliverable/README.md --dupes --strict` (`0` failures, `0` warnings; zero internal IDs, zero host paths, zero vendor/model names, zero em-dashes).
- Write a concise receipt (<=45 lines) to:
  `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local19_open_conjecture_resolution/ASTRA_LOCAL19_RECEIPT.md`.
