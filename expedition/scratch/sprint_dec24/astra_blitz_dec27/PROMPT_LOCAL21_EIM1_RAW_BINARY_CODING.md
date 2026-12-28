# Wave-5 Local Frontier Strike #21: EIM-1 Bare-Chip Raw Binary / Signal Timing Algebra & Pulse-Register Coding Theory + `Init`-Only Lean 4.37.1

Working directory for all outputs:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local21_eim1_raw_binary_timing/`

## Environment & Strict Safety Rules
- Local GPU is PAUSED: keep `CUDA_VISIBLE_DEVICES=""` and `OMP_NUM_THREADS=2` for every command. Never use PyTorch or GPU.
- Use `g++ -O3 -march=native` / `python3 -I -B` (exact `int` / `fractions.Fraction`) for all computations.
- **CRITICAL LEAN 4.37.1 RAM-BOMB PREVENTION:**
  - Use ONLY `import Init` (NO Mathlib!).
  - **NEVER** run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>`.
  - ALWAYS verify compiled Lean modules ONLY via:
    `lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh <ModuleName>`
  - Confirm `#print axioms` shows ZERO non-standard axioms (only standard Lean axioms or empty `[]`).

## Mission (Directly Answering the PI's Bare-Chip Raw Binary / Signal Timing Question)
Investigate our existing EIM-1 primary research artifacts in:
- `$HOME/Projects/expedition/scratch/sprint_dec24/retro_eim1/ASTRA_STAGE1B_BEYOND_CORPUS.md`
- `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local5_golden_braid_theorem/deliverable/FINDINGS.md`
- `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/CLOUD7_EIM1_RAW_BINARY.log` (check summary hints ONLY — re-derive and prove EVERY theorem independently from scratch!)

**Core Mathematical & Hardware-Coding Question:**
In the EIM-1 timing artifacts (dot-based event register, bronze dial / golden-angle phyllotaxis wheel, double-buffered fetch-write sonogram, Hume clock, nonzero-beat burst rate $R_B = \log_2 \lambda_B$ where $M = I + 2A + \dots + B A^{B-1}$, and Lear $C^\perp$ parity check), treat a dot as an electrical pulse (`1`) and an empty slot as zero voltage (`0`):
1. **Exact Information-Theoretic Capacity & Run-Length / Constrained-Channel Optimality:**
   - Formally derive and prove the exact Shannon capacity, exact finite-length codeword counts, exact prefix/state-splitting encoder/decoder, and exact energy-per-bit (Hamming weight per bit / pulse-density efficiency!) of the EIM-1 pulse-timing constrained systems vs standard $(d, k)$-RLL, Manchester, 8b/10b, and Fibonacci/Zeckendorf pulse codes!
   - Identify WHERE (exact operating regime: pulse energy cost vs clock-slot cost, jitter tolerance, asynchronous self-clocking, burst-error detection) an EIM-1-derived raw binary/pulse signaling code achieves a **PROVABLE exact dominance** (and honestly state the exact obstruction/dominance boundary where standard binary / RLL wins!).
2. **Braided Error-Control + Self-Clocking Pulse-Register Architecture:**
   - Combine the constrained pulse-timing register (`R_2 = log_2(3 + 2\sqrt{2})`, golden-ratio Fibonacci carry theorem with sharp minimum Hamming distance $n/2$ at even lengths, and Lear-type tensor-product parity codes $C^\perp$) into an exact, zero-division, finite-state hardware-encodable raw-binary signaling & error-detection/correction protocol!
   - Prove exact rate, exact minimum Hamming/burst/jitter distance, exact pulse-energy budget, and exact finite-length optimality or sharp achievability/converse bounds (both exact rational arithmetic and `Init`-only Lean 4.37.1 kernel-checked theorems!).
3. **Honest Novelty & Scope Accounting:**
   - Clearly distinguish classical constrained-channel / $(d,k)$-RLL / Kautz-Fibonacci results (`N0`) from any genuinely new exact finite-length constructions, joint pulse-energy/self-clocking/error-detection trade-offs, or sharp converse theorems (`N1`/`N2`). Zero numerology, zero vocabulary smuggling!

## Verification & Deliverable Standards
- Dual independent zero-shared-code stdlib-only Python oracles (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s, zero float literals, plus tamper-rejection tests) verifying all exact codeword counts, matrix spectral/characteristic identities, encoder/decoder round-trips, minimum Hamming/jitter distances, and pulse-energy bounds.
- `Init`-only Lean 4.37.1 formalization (`lake build --wfail` + `lake env "$HOME/.local/bin/leanchecker" --fresh <ModuleName>` exit 0, standard axioms only).
- Clean deliverable package inside:
  `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local21_eim1_raw_binary_timing/deliverable/`
  (`README.md`, `FINDINGS.md`, `REPORT.md`, Lean files, Python oracles, data, `SHA256SUMS` verified `sha256sum -c SHA256SUMS` after deleting `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`).
- Pass `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <md_file> --dupes --strict` (`0` failures, `0` warnings; zero internal IDs, zero host paths, zero vendor/model names, zero em-dashes).
- Write a concise receipt (<=45 lines) to:
  `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local21_eim1_raw_binary_timing/ASTRA_LOCAL21_RECEIPT.md`.
