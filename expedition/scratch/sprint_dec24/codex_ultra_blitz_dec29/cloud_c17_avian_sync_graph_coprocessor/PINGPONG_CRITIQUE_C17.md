# PINGPONG_CRITIQUE_C17 — Adversarial Review of Cloud C17 (Avian Spin-Wave Formation Turns & Deterministic Graph Coprocessor)

Reviewer: independent local verification pass, 2026-12-29. Scope: `CLOUD_C17_REPORT.md` only, plus local reads of `meta04_inference_compute_grand_braid/` and `Moissanite-Labs/kernels`. Everything below distinguishes what I reproduced from what I only read.

## 1. What I independently reproduced

- **Extraction fidelity.** The Python block and the Lean block in the report were re-extracted with `awk` and diffed against my standalone files: byte-identical (`PY_IDENTICAL`, `LEAN_IDENTICAL`).
- **3x R4 Python verification.** Ran `c17.py` under `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python` (Python 3.12.16, NumPy 2.5.5) with `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`:
  - `-I -B`: RC=0
  - `-I -O -B`: RC=0
  - `-I -B -W error`: RC=0
  - All three stdout streams SHA-256 identical: `4783a1e53c8a44472ed98844f3a1b3a7fae140d7c653dbc377e3dbbeb86e9f25`. All stderr empty.
  - Output matches the report's "Observed output" block exactly, including `Q ok, killed W H L reach S5 DAG 10 10 10 10 10 10 60/60`, the ring table (257 sites: 30,818 heat rounds vs 256 wave rounds), and all four benchmark rows.
  - Note: the report claims Python 3.12.14 / NumPy 2.3.5; I ran 3.12.16 / 2.5.5. Byte-identical output across two NumPy minor versions is evidence *for* the determinism claim, not against it, but the exact claimed environment was not reproduced.
- **Lean 4.37.1.** Toolchain `leanprover/lean4:v4.37.1` (commit `6be762c4573d467cf3159beda61a8e74cc269a36`, matching the report). Guarded `lake build && lake env leanchecker --fresh` runs completed RC=0 for both the local module (`C17`) and the exact staged bytes (`AvianFormationTurns`), after retrying through heavy parallel-worker pool contention. A guarded `#print axioms` audit reports all eight theorems depend on no axioms, and static grep finds 0 matches for `sorry|admit|axiom|native_decide|unsafe`. The report's RC=0 / zero-axiom claim is independently confirmed, with the conditional-scope caveat in §3.

## 2. Adversarial findings on the Python evidence

1. **"60/60 mutations rejected" is partly an invariant-violation count, not a wrong-answer count.** `verify()` accepts a kill when *either* an invariant fails *or* the output mismatches (`valid()` returns False on invariant violation; `graph(t,a,i)!=y` on mismatch). For deployment this is fail-closed and fine, but the headline "60/60" should not be read as "60/60 wrong answers caught by output comparison alone."
2. **The G column (768/768 everywhere) measures execution conditional on correct typing, not routing.** The report says this itself ("It does not measure natural-language routing"). Any downstream citation of "768/768" must carry that qualifier or it becomes marketing.
3. **The wave readout does not beat RoPE.** LW−R paired deltas are `[-15..+1]` across tasks and LW lost pooled reachability, S5 and DAG. The report's own headline ("Universal strict dominance is false") is correct and must travel with any summary. The honest result is: exact typed execution wins; wave transport is optional and sometimes harmful.
4. **Neural evidence is small-scale.** Width-16 single block, 200 Adam updates, 3 seeds. The LW−R differences are within noise of each other at this scale. No scaling claim survives contact with these numbers.
5. **The cycle-theorem separation is real and reproduced.** `turns()` confirms the exact consensus count (n−1 rounds) against the diffusion count (⌈log(.01)/log(cos²(π/n))⌉, e.g. 30,818 at n=257) and the closed-form check `t == ceil(...)` passes inside the script. This is the strongest empirical claim in the report and it held byte-identical across my three runs.

## 3. Adversarial findings on the Lean evidence

1. **The eight theorems are conditional on an assumed `Domain` structure.** `Domain R` bundles associativity, a swap identity, distributivity and cancellation as *hypotheses* (`variable (D : Domain R)`). The file proves implications from those laws; it does not instantiate them for ℝ or ℚ. "Zero axioms" is true of the proofs given the hypothesis, but the hypothesis itself is the entire mathematical content. Downstream readers should say "eight theorems proved from stated scalar laws," not "eight theorems about the real wave equation."
2. **`sound` is the load-bearing theorem for the coprocessor** (decode-after-edge commutes with semantic application, inducted along `Path`). It is proved. The group-labeled-graph loop test (Pᵥ⁻¹gᵤᵥPᵤ) is described in prose §2 but **not** formalized in the Lean file. Treat the loop-telescoping claim as argued, not proved.
3. **Analytic content is explicitly out of scope of the file** (the report says so): limits, the attention bound E, and all empirical claims live in the prose arguments, not in Lean.

## 4. Hook into META-04 (`576/576` exact graph queries)

I read `meta04_inference_compute_grand_braid/META04_INFERENCE_COMPUTE_GRAND_BRAID_REPORT.md` and `verify_meta04_exact.py` locally.

- **Same contract, different scale.** META-04's 576/576 is exhaustive typed directed reachability on three vertices (64 graphs x 9 ordered endpoint pairs) checked against an independent transitive closure. C17's `reach` task is width-three layered graphs with frontier BFS (`graph()` in `c17.py`), and my run reproduced `G = 768/768` on it. The two studies validate the same execution contract at different sizes; C17's induction-on-rounds correctness argument is exactly the argument META-04 relies on for its zero-error transfer.
- **META-04's quantization finding is a direct warning for C17's architecture.** META-04 reports signed-word accuracy falling from 576/576 to 165/576 when *transport alone* was quantized (projection-only quantization retained 576/576). C17's own failure audit says the same thing in different words: "Signed radial gain can amplify reverse traffic." Concrete consequence for the graft protocol: the deterministic coprocessor's exact registers and the wave transport buffers must live on separate precision paths, and any quantization of the transport path must be treated as a correctness bug for typed queries, not an accuracy tradeoff. C17's report supports this; the two reports independently converge on it.
- **Boundary:** META-04's 576/576 covers three-vertex graphs; C17's reach task covers width-3 layered graphs of depth 10. Neither covers the other's exact distribution. Claiming a joint "verified reachability" story requires running both verifiers on a shared generator, which neither report does.

## 5. Hook into Moissanite-Labs/{kernels, holosphere, weft-loom}

- **kernels (read locally, `experiments/unified-cuda-metal-spheremap-v4-kernels/README.md`).** The signed-attention convention there matches C17's `T(d) = e^{(-β²+iω)d}` exactly: per-plane beta and omega, `t = (i−j)/unit`, key rotated by `ωt` and scaled by `exp(−β²t)`, lag reversal inverts the gain, values stay in their original frame, score is query dot transported key over √D. Two concrete hooks:
  1. The kernels host caps `β² × max|lag| ≤ 60`. That is an engineering cap on exactly the amplification factor `κ(G) = exp(β² · position span)` that C17 derives as the Euclidean amplification bound for wave-state transport. C17 gives the theory; the kernels cap is the same quantity in production. Any weft-loom/kernels consumer of the wave readout should inherit a documented cap of this form, and C17's "bound that product" advice is the requirement, not a suggestion.
  2. C17's strict positional result (unscaled score `Re(z^d)` for `z=(4+3i)/10` gives margin ≥ 0.15 at lag 1) and its no-uniform-margin theorem for fixed RoPE frequencies apply directly to any loxo-rel vs RoPE comparison in kernels. The theorem says the RoPE class cannot have a length-uniform predecessor margin; the loxo class can. That is a falsifiable differentiator between the two encodings the kernels repo ships.
- **weft-loom (reference pinned in the report at commit `072482ba…`, `studies/avian-operator-ml-transfer/AVIAN_ML_SYNTHESIS_REPORT.md`).** I could **not** read this file locally: the local checkout at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/repos/weft-loom` does not contain the `avian-operator-ml-transfer` study. The wave-recurrence hook is therefore assessed from the C17 report alone: the centered recurrence `(1+b/2)u_{t+1} = (2−x)u_t − (1−b/2)u_{t−1}` with stability margins `x`, `4−x`, `b` is a concrete guard a weft-loom implementation must enforce per mode, and C17's `x = 4` endpoint (alternating linear growth) is the failure mode to test against. **Unverified reference; treat the pin as claimed, not checked.**
- **holosphere.** No local `Moissanite-Labs/holosphere` checkout exists (only `kernels` and `diffusion` under `[REDACTED_SECRET:unix_home_path]/Projects/Moissanite-Labs/`); holosphere material appears only in expedition publish staging dirs, which I did not audit for this critique. **Any holosphere hook in the C17 report is unverified by me.**

## 6. Overall verdict

- Reproduced: extraction fidelity, 3x R4 byte-identical Python runs, 60/60 mutation rejections, full benchmark table, ring separation numbers, guarded Lean 4.37.1 build + leanchecker replay on both the local module and the exact staged bytes (RC=0), and zero axiom dependencies for all eight theorems.
- Strongest claims: exact typed execution (conditional on correct typing), the Θ(n) vs Θ(n²) cycle separation, the signed-kernel positional margin theorem.
- Weakest claims: any suggestion the wave readout helps accuracy (the report's own numbers refute it), the group-loop telescoping claim (prose only), and any holosphere/weft-loom integration claim (references not locally verifiable).
- The report's own framing ("Build the verified graph path first. Keep wave transport optional.") is the correct summary and survives my adversarial pass intact.
