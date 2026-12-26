## What this adds

A research note and a standard-library CPU verifier that read the current NanoGPT speedrun algorithm as bare operators and match them against the operators in `silitrain`, `quant` and `interp`. It does not touch the root README.

- `research/nanogpt-speedrun-operator-map/README.md` -- operator map, exact matches, honest obstructions, a T1-T4 ledger, and three falsifiable Stage-1 experiments.
- `research/nanogpt-speedrun-operator-map/verify_speedrun_operators.py` -- four deterministic checks, no third-party imports, no assert statements, byte-identical under `-I -B`, `-I -O -B` and `-I -B -W error`.

## Operator matches worth reviewing

- **Spectral conditioning.** The speedrun's six-map quintic cascade is a polynomial `p(A)` in a PSD Gram operator. `double_gs_qr_basis` is the indicator projector `Q Q^T` on the kept eigenspace, and the PC-WSC family is a Tikhonov resolvent `(G + lambda I)^-1` with Woodbury for the low-rank case. Same eigenbasis, different scalar calculus: a degree-d polynomial cannot equal a resolvent at more than d+1 spectral points. The cascade also preserves the null space exactly, matching the covariant nullspace guard.
- **Value-residual readout.** An affine residual injection is exactly the winner-interval path `h(t) = h0 + t u` through an RMSNorm readout; the verifier checks the affine numerator and quadratic denominator exactly over the rationals, the interval winner sets, and the persisting endpoint winner. Obstructions: the logit softcap (monotone, so winners survive but tie points move), MUDD's state-dependent gates, and value embeddings entering V rather than the residual.
- **Activation geometry.** Squared-ReLU has a PSD Jacobian diagonal, so the gate-switch source of negative feedback is exactly zero; SwiGLU's SiLU gate is sign-indefinite. The tail comparison is reported honestly: the SiLU gate is lighter-tailed than squared-ReLU, the full SwiGLU product is not.
- **Lattices and precision.** A16/PIWL, FP8 delayed amax and the bf16 mantissa split are one family: a lattice quantizer with a residual memory. Error feedback bounds the residual by half a step; a stale scale accumulates error without it.

## Verification

Run from the repository root:

```
python3 -I -B research/nanogpt-speedrun-operator-map/verify_speedrun_operators.py
python3 -I -O -B research/nanogpt-speedrun-operator-map/verify_speedrun_operators.py
python3 -I -B -W error research/nanogpt-speedrun-operator-map/verify_speedrun_operators.py
```

All three outputs are byte-identical (`SPEEDRUN_OPERATOR_CHECKS=4`, `ALL_CHECKS_PASS=1`).

## Stage-1 experiments proposed for train

1. Value-residual skip under prefix hoisting: cached-source gates must stay exact; a live-suffix gate is the obstruction.
2. Riccati-Cayley against sign-gated decay at matched contraction: exit cosine is the readout, 0.01 is the kill gate.
3. A16/PIWL error feedback against delayed-scale quantization at 4 bits: 1.5x vs round-to-nearest and 1.2x vs delayed amax are the targets, 0.8 error ratio is the kill gate.

## Provenance and limits

Public text and code only; no model weights were downloaded, read or modified. The speedrun sources are the modded-nanogpt checkout, Prime Intellect's speedrun frontier page, and Epoch AI's public record-time CSV. Operator matches are algebraic, not empirical transfers; each experiment carries a kill gate.

The value-brake readout work is described in our paper: https://www.alphaxiv.org/abs/2612.value-brake-bit-allocation-qwen25

Related repositories: https://github.com/Moissanite-Labs/train, https://github.com/Moissanite-Labs/quant, https://github.com/Moissanite-Labs/interp
