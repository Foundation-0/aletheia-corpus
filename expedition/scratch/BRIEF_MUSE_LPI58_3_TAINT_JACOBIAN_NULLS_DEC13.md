SINGLE agent; 0 workflow tools. Do NOT use network commands (`git fetch`, `git push`, `gh`, `curl`, `pip`); work 100% offline inside the pre-cloned repository `/tmp/work_lpi58_3_transverse`.

# Assignment: Visual-to-Router Taint Non-Interference, Jacobian Seam Bounds & Spectrum-Matched Nulls
Target repo (local clone): `/tmp/work_lpi58_3_transverse` (`Moissanite-Labs/transverse-interp`).
Create branch `feat/visual-taint-jacobian-nulls` off `HEAD`, and build a self-contained study directory `visual-taint-jacobian-nulls/` (matching existing top-level study folders in this repo; do NOT modify unrelated files or workflows).

## Scientific Core (Exact Operators, Zero Fluff)
Build and verify three tightly coupled exact modules addressing zero-weight high-frequency visual control-plane hijacking in multimodal ViT + recurrent/MoE models:
1. **Capability-Typed Control/Data Taint Automaton (`taint_automaton`):**
   - Formalize a finite-state machine with typed input tokens (`TRUSTED_CTRL` vs `UNTRUSTED_DATA`), disjoint state registers `(S_ctrl, S_data)`, and a capability-gated output plane `Cap(S_ctrl, req)`.
   - Prove exact **Non-Interference**: under `write_ctrl(UNTRUSTED_DATA) = 0` and capability guard independence of `S_data`, arbitrary untrusted visual payloads (`V_adv`) cause `0` capability escalation (`Delta_Cap = 0`) across all tested trajectories while preserving `100%` data-plane fidelity (`read_data(S_data)`).
   - Construct and verify exact **Minimal Counterexamples (Necessity)**: relaxing either write-plane isolation OR guard independence yields an explicit 1-token untrusted witness flipping capability `0 -> 1`.
2. **Visual-to-Router Jacobian & Patch-Seam Sensitivity Audit (`jacobian_seam`):**
   - Exact integer/rational (`int` / `fractions.Fraction`) 2D discrete Walsh-Hadamard / Haar high-frequency (`<4 px`) and `16x16` patch-seam sensitivity operator `J_VR` on an `8x8` or `16x16` exact toy patch-grid (with exact integer arithmetic — zero float rounding ambiguity).
   - Compare raw unguarded high-frequency seam-aligned perturbation vs (i) `2x2` integer box-filter, (ii) patch-seam attenuation / boundary-sink suppression, and (iii) exact squared-norm radial clipping (`||x||_2^2 <= R^2`). Prove exact rational upper bounds on worst-case router logit perturbation `Delta_logit` and exact amplification ratio reduction.
3. **Quotient-Safe Spectrum-Matched & Patch-Shuffled Null Suite (`null_tomography`):**
   - Build an exact deterministic suite comparing a structured boundary-sink + seam-aligned visual payload against THREE controls:
     (a) **Naive flat-gray null** (demonstrating how gray null confounds raw high-frequency energy with genuine seam/sink alignment — producing inflated false discrimination!),
     (b) **Exact 2D Walsh-Hadamard spectrum-matched sign-flipped null** (preserving exact per-frequency energy spectrum while destroying spatial sink localization),
     (c) **Exact patch-shuffled null** (preserving within-patch energy while destroying cross-patch `[0,0]`/`[N-1,N-1]` boundary-sink geometry).
   - Prove exact rational energy conservation (`sum x^2` identical across signal, spectrum-matched null, and patch-shuffled null!) and show cleanly how quotient-safe nulls isolate true structural alignment rather than raw variance.

## Mandatory 4-Language Independent Verification
1. **Exact Python (`visual-taint-jacobian-nulls/verify.py`):**
   - Pure stdlib (`int`, `fractions.Fraction`, `hashlib`, `json`, `sys`); ZERO bare `assert` statements (use explicit `if not ...: raise RuntimeError(...)`); ZERO external dependencies.
   - Generate deterministic `certificate.json` (with exact SHA-256) and run a self-contained adversarial mutation suite killing `>= 64` forged/mutated certificates across `>= 6` tamper classes (`0` false accepts).
   - Must produce byte-identical stdout across:
     - `python3 -I -B verify.py`
     - `python3 -I -O -B verify.py`
     - `python3 -I -B -W error verify.py`
2. **Independent Zero-Shared-Code C11 Verifier (`visual-taint-jacobian-nulls/verify.c`):**
   - Must independently recompute all exact integer/rational automaton transitions, Walsh-Hadamard energy conservation checks, Jacobian seam bounds, and null comparisons directly from first principles (NO hardcoded summary literals or stub shortcuts!).
   - Compile and pass cleanly with BOTH:
     - `cc -std=c11 -O3 -Wall -Wextra -Werror -pedantic verify.c -o /tmp/verify_taint_o3` (benchmark throughput!)
     - `cc -std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic verify.c -o /tmp/verify_taint_asan`
   - Do NOT commit compiled binaries or `__pycache__`! Remove `/tmp/verify_taint_*` or keep binaries outside git.
3. **Pure-`Init` Lean 4 Proofs (`visual-taint-jacobian-nulls/lean/`):**
   - Check system Lean version (`lean --version`, expect `4.36.0`) and set `lean-toolchain` accordingly.
   - Pure `Init` ONLY (ZERO Mathlib, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO `Decidable.em` / `Classical.choice` — every theorem must have literal `[]` axiom list via `#print axioms`!).
   - Prove `>= 28` non-trivial theorems covering: (a) taint automaton non-interference over arbitrary untrusted sequences, (b) necessity counterexamples (1-token capability flip when isolation or guard fails), (c) exact `2x2` box-filter Nyquist annihilation (`(+1,-1) -> 0`) and Cauchy-Schwarz / rational norm contraction bounds, (d) exact Walsh-Hadamard / patch-permutation energy invariance (`sum x^2` preserved under sign-flip and permutation).
   - Run `lake build` and `leanchecker --fresh` (check `which leanchecker` or `$HOME/.local/bin/leanchecker`) with `RC=0` and record peak RSS.
4. **Public Documentation (`visual-taint-jacobian-nulls/README.md`):**
   - Concise, direct, technical prose with exact equations, tables, reproduction commands, and honest scope limits (what toy exact models prove vs what requires live VLM weight evaluation).
   - Hygiene STRICT: ZERO internal IDs (`LPI-*`, `EXP-*`, `SOP-*`, `Track S*`, `AUDIT-*`), ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO AI/model names, ZERO secrets.

## Offline Git Bundle Handoff & Findings (MANDATORY)
1. Ensure `git status` in `/tmp/work_lpi58_3_transverse` is clean with ONLY files inside `visual-taint-jacobian-nulls/` committed to branch `feat/visual-taint-jacobian-nulls` (no `.lake/` build artifacts, no `.pyc`, no compiled binaries — add `.lake/` to `visual-taint-jacobian-nulls/lean/.gitignore`!).
2. Create an offline git bundle:
   `git -C /tmp/work_lpi58_3_transverse bundle create [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/transverse-visual-taint-jacobian-nulls.bundle HEAD~1..HEAD` (or `main..feat/visual-taint-jacobian-nulls` covering all commits on the branch).
3. Verify bundle cleanly: `git bundle verify [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/transverse-visual-taint-jacobian-nulls.bundle`.
4. Write a concise `<=28L` findings receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_MUSE_LPI58_3_TAINT_JACOBIAN_DEC13.md` containing: branch name, HEAD SHA, bundle path + SHA-256, exact Lean theorem count + `[]` axiom check + `leanchecker --fresh` RSS, C11 throughput + ASan/UBSan pass, Python 3-mode parity + mutant kill count, key numerical findings, and exact scope caveats.
