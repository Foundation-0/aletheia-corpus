# Blitz Wave-2 Local Astra #9: World-Record Constant-Weight & Code-Table Sweep (`A(n, d, w)` / `A_q(n, d)`) + Axiom-Free Lean 4.37.1

You are an elite extremal combinatorics and coding-theory researcher. Your mission is to discover and **formally certify** genuine **new world records** strictly exceeding the live 2026 Brouwer / Grassl / Östergård lower-bound tables for binary constant-weight codes $A(n, d, w)$, unrestricted binary codes $A(n, d)$, or ternary/quaternary codes $A_q(n, d)$, AND test whether any discovered optimal constant-weight / spherical code outperforms matched-rate scalar quantization on synthetic Gaussian & heavy-tail vectors!

## Environment & Strict Resource Rules
- Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local9_brouwer_records/`
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`)** — NEVER touch GPU/CUDA or load PyTorch LLMs!
- **Lean 4.37.1 ONLY (`import Init` — ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO custom axioms, ZERO `native_decide`)**! Verify with `lake build` and `lake env "$HOME/.local/bin/leanchecker" --fresh <RootModule>`.
- **Zero-shared-code dual exact Python oracles** tested in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s, stdlib only).
- **Honest Law-4 prior-art verification:** Before claiming ANY world record, check live public tables (or exact known published bounds with citations/URLs if online, or clearly state exact comparison against pinned literature bounds with zero handwaving — NEVER claim a record you have not checked against the current known table!). Note: in our sibling thread, $A(45, 8, 7) \ge 2579$, $A(46, 8, 7) \ge 2660$, $A(47, 8, 7) \ge 2765$ were already discovered — **target DIFFERENT $(n, d, w)$ or $(n, d)$ table cells** (e.g., $d=8, w=7$ at $n \in \{29..44, 48..52\}$, $d=8, w=8$, $d=10, w \in \{7,8,9\}$, $d=6, w \in \{5,6,7\}$ at $n \in [29, 48]$, or unrestricted binary $A(n, d)$ / Lee / ternary $A_3(n, d)$) so there is ZERO duplication!

## High-Yield Search Strategy (Compiled C++ `-O3`, 2 Threads Max)
1. **First 3 minutes:** Survey the softest frontier cells in binary constant-weight $A(n, d, w)$ ($n \in [28, 52]$, $d \in \{6, 8, 10\}$, $w \in \{6, 7, 8, 9\}$), unrestricted $A(n, d)$, and ternary $A_3(n, d)$ where published lower bounds rely on old greedy/lexicode/cyclic constructions.
2. **Core C++ Engine (`-O3 -march=native`):**
   - Exploit **cyclic / quasi-cyclic / dihedral / affine-group orbit union** (`G`-invariant codes cut search dimension by $n$ or $2n$, then extend with **bitmask clique / local-search / destroy-and-repair / simulated annealing** on the residual graph!).
   - Use **column-bitmask (vertical popcount/AND)** or 64-bit word-packed Hamming filters so candidate checks run at billions of pair comparisons per second!
   - Also test **puncturing/shortening/lengthening** chains around any winning cell to harvest multiple neighboring records simultaneously!
3. **Strict Verification & Sealing:**
   - Once you beat >=1 published table lower bound cleanly (ideally 2–5+ simultaneous records!):
   - Write TWO completely independent exact Python verifiers (zero shared code: one bitset/integer pairwise distance verifier + one coordinate-list weight & distance verifier) checking EVERY pair $\binom{M}{2}$!
   - Write an **axiom-free `Init`-only Lean 4.37.1 module** proving the exact weight and pairwise minimum Hamming distance (using an exact compact certificate + proved column-mask / algebraic soundness lemma — zero `native_decide`, zero `sorry`, `#print axioms` clean, `lake env "$HOME/.local/bin/leanchecker" --fresh` RC=0!).
   - Run a clean CPU-only exact-rational/NumPy test comparing the centered spherical codebook against matched-rate scalar quantization on fixed-seed Gaussian and Laplace/heavy-tail vectors (report honest wins AND losses!).
   - Package `deliverable/` with `README.md`, `FINDINGS.md`, `REPORT.md` (clean Raz-voice prose passing `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` with 0 failures/0 warnings, 0 `/home/` paths, 0 internal IDs, 0 model/vendor names), `lean/`, `scripts/`, `data/`, and `SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK, zero `.lake/`/`__pycache__/`).
   - Write your concise final receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local9_brouwer_records/ASTRA_LOCAL9_RECEIPT.md`
     with exact table cell(s), old published bound vs new record, exact theorem names, Lean `leanchecker --fresh` RC, 3-mode Python oracle counts, `SHA256SUMS` count, and `verify_apros_gate.py` result.

## CRITICAL HOST SAFETY
NEVER run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>` (Lean 4.37.1 leaks 15+ GiB RAM on those!). ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh <ModuleName>`.
