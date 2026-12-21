# W18-A2: incomplete feasibility probe

**Status: INCOMPLETE.** E2 has not been implemented or run; E3 has only been sampled on the first 128-column block of layer 27's down projection. There are no held-out NLL, perplexity, KL, top-1 agreement, arithmetic accuracy or margin results. There is no basis for an empirical branch-sensitivity or out-of-sample clipping verdict, and no full-pass runtime measurement. The results JSON and script explicitly identify this limited scope.

The diagnostic loads Base and Instruct sequentially from the pinned model snapshots, converts their weights to FP32, and uses six deterministic CPU threads. It quantizes the first column block with group size 128, signed symmetric absmax RTN with `qmax = 2**(bits-1)-1`, and one common alpha for the whole block. It computes the FP32 full-vocabulary Gram `E.T @ E`, and the gain-weighted Gram `diag(gamma) @ E.T @ E @ diag(gamma)` without vocabulary subsampling. For each candidate alpha it evaluates the Frobenius and the two full-Gram quadratic objectives for that block. These are floating-point evaluations of the specified full-Gram surrogate, not measured KL divergence. The selection is per-block, not independent per-row/group, and activation-weighted calibration is absent.

| Model | Bits | Frobenius best alpha | Raw E best alpha | Gain EΓ best alpha |
|---|---:|---:|---:|---:|
| Base | 2 | 0.65 | 0.65 | 0.65 |
| Base | 3 | 0.70 | 0.70 | 0.65 |
| Instruct | 2 | 0.65 | 0.65 | 0.65 |
| Instruct | 3 | 0.70 | 0.65 | 0.65 |

Full objective vectors are in the JSON. This one block is not representative evidence about the complete matrix or downstream behavior.

## T1–T4 false-bedrock sieve

| T1 proposition | T2 variation / witness | T3 discriminator | T4 verdict |
|---|---|---|---|
| An equal-budget Gate/Value allocation improves held-out performance | No model allocations evaluated | Missing late and full-network controls and held-out measurements | `OPEN_BOUNDARY` |
| Gain-weighted clipping improves held-out performance over raw E and Frobenius | One block has different surrogate minima at 3 bits | Full quantized model and held-out comparisons missing | `OPEN_BOUNDARY` |
| Positive diagonal Gram weighting changes the independently selected per-row/group clip | Each candidate's squared error for one row/group is multiplied by the same positive row weight | A positive constant preserves the argmin; zero weights tie all candidates | `FALSE_BEDROCK_SUSPECT` for an independent-selector improvement claim |
| Full Gram can be computed in under 0.5 seconds on this host | First run: Base 4.238 s, Instruct 4.535 s | Actual full-vocabulary FP32 matrix product with six threads; one observed run | `FALSE_BEDROCK_SUSPECT` for this setup, not a proof about other implementations or hardware |

The inherited arithmetic generator has 36 ADD and 35 SUB examples per format, so its exact D/W panel contains 142 prompts, not 144. No substitution or expansion has been made. Also, an exact full-Gram weight-space objective does not incorporate the input-dependent RMSNorm denominator and is therefore a surrogate for actual logit or KL change.

The first guarded run measured 0.064 s for the Base gate tensor and 0.051 s for the Instruct gate tensor using the diagnostic vectorized 3-bit quantizer. Three guarded CPU runs (`--min-mem-gib 12 --timeout-seconds 360`, no GPU-idle requirement) with `-I -B`, `-I -O -B`, and `-I -B -W error` produced identical **partial** JSON SHA-256 `84a60dbc56ceb8f24011c1c6065fdbb56710f88fe518ec18fb6843d817809860`. Timings are excluded from the JSON. This parity says nothing about the unimplemented full experiment.
