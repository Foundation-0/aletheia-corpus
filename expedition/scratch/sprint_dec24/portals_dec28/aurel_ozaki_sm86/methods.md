## How to read the measurements

The RTX 3080 Laptop has 8 GiB. Synthetic inputs share a seed, shape and RMS of 0.1. The stress case multiplies every 64th column by 40 and replaces alternate rows with near copies plus 0.0001 times the original row. This combines anisotropy and near dependence. The Gaussian control leaves both out. The gate concerns forward error on these products, without a solve or a measured condition number.

Each warp handles a 16 by 8 tile. Four warps cover adjacent output columns. The split rounds to half and stores 2¹¹ times the remaining error in another half. Oz2 uses the two products HH and LH, with the low activation plane on the left. Oz3 adds HL. Both reset the main FP32 MMA sum every 64 inputs, add the pieces in FP32 and fold the correction back with one FMA. Oz3Long leaves the main sum live across K.

The weight split is offline. Each timed split call includes splitting the activation. HalfFloat uses preconverted half operands and FP32 compute and output. HGEMM calls the half-output API. TF32 requests fast TF32 through GemmEx. Library dispatch can choose other arithmetic. SGEMM uses FP32. All errors compare against FP64 products of the supplied inputs. Values of M below 16 still execute a full split tile.

Relative L2 divides the error norm by the reference norm. ULP counts ordered FP32 bit steps from the nearest FP32 reference with signed zeros merged. A sign change near zero can cross billions of representable values. The maximum gives no typical error estimate.

Occupancy uses the CUDA residency API for the independent kernels. Oz2, Oz3 and Oz3Long use 38, 40 and 42 registers, no shared memory and 12, 12 and 10 resident blocks.

Each grid cell has one timed window of at least 320 ms after warmup. The wall clock includes batches, synchronisation and polling. Useful operations equal 2MNK. The split products do extra work. GEMM arms run in seeded random order.

The model arms run in fixed order. Three 800 ms windows replay a single cached Qwen position, including the head and argmax. The resulting token rates describe repeated steps at that position.

The Qwen adaptive codec uses 34 bytes per group of 64 weights. It can choose scalar or polar codes with optional rotation. Each projection retains floor(N/50) output rows of the FP16 residual. Tail ranks by squared reconstruction error and norm ranks by squared original weight norm. Both apply the residual before rounding to half. NF4 is a base-rate comparison. Norm matches the augmented byte count.

The Qwen quality test follows the original eight 512-token contexts including the next label at each boundary. KL averages the full FP16 teacher distribution against each candidate. The layer test uses actual activations and reconstructed weights in double precision.

The synthetic pair uses the same Gaussian activations and base weights. The heavy variant multiplies 0.2% of weights in expectation by 80. Both weight matrices have RMS 0.02 before half conversion.

The Dory run uses packed weights and the original BF16 matrix. It applies the residual after the base BF16 output and includes input conversion and output rounding. The norm and error criteria select whole output channels. Packed byte counts include row indices. They measure storage and logical weight traffic. Hardware DRAM transactions were unavailable.

## What the spatial test measures

Each square predicts the sign of the sum of independent Gaussian values at Chebyshev distance exactly two. Each seed uses 4,096 training and 2,048 held-out boards. A 64 by 153 by 64 ReLU network sees the same board. All models use 240 Adam updates at 0.004, batches of 128 and straight-through quantisation with one half scale per weight tensor. Evaluation decodes signed bytes into float.

The wave embeds a scalar in 200 channels and starts with zero velocity. Four independent pairs of 200 by 12 and 12 by 200 factors produce the force. Each site averages along eight rays with weights 0.25 raised to distance minus one, normalised by row.

Each simultaneous step adds half the old velocity to position and adds the force to 0.55 times velocity. The undamped arm uses 1. The readout projects the final sum of both states.

A fixed permutation conjugates the ray matrix for each null run and preserves its spectrum. Only learned bytes and scales enter the count. Fixed geometry, optimiser and activations are excluded. Both wave and dense models have no biases. Linearity permits training on propagated basis vectors. The direct calculation agrees within 0.000004 on the tested rows.

At four steps the spatial map lies in the span of I, G and G². A force enters velocity one step before it can affect position again. For each output, span.py projects the target row onto those three basis rows.

Under isotropic Gaussian input, sign agreement is one minus their angle divided by π. Allowing different coefficients per site gives the upper bound 80.80224%. A larger channel rank cannot remove this restriction.

The typed graph reference solves the geometry exactly. Its two-hop endpoints minus the one-hop endpoints and the source give the right ring for all 4,096 ordered pairs. This supplies the mask only. It has no learned parameter budget and receives no neural accuracy score.
