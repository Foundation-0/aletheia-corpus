# Reproduction and interpretation notes

## What the frozen comparison estimates

The contrast is a replication of a frozen pair on new samples. Each test measures next-token divergence from the same BF16 teacher using the same input IDs for every arm. Each study has a separate calibration fit for the blind receiver and an independent covariance diagnostic. There is no study-specific search over M2 scales. The original v2 study selected those scales in an earlier experiment. The original v2 contrasts contribute no observations to the new lineage count.

The model-side tokenizer is common. The upstream gate merges roots, raw artifacts and study IDs. The local checker additionally merges domains, split families, source lexers and plan hashes. It separately demonstrates the result of merging the final tokenizer. These rules describe different estimands. A strict independence claim across final model tokenizers cannot follow from this fixed-tokenizer study.

## Why the first-step gate includes curvature

Let g be the vector of loss derivatives in logit space and J the Jacobian of a branch at its common initial parameters. Both evaluations use the same features and parameters. Subtracting their outputs before adding to the frozen base leaves all base logits unchanged. The chain rule gives h = Jᵀg and −h for the two parameter gradients. Under simultaneous SGD with learning rate η the parameter changes are −ηh and +ηh. The directional derivative of the loss is −2‖h‖². Affine branches give exactly −2ηJh in logits.

For one softmax example the cross-entropy Hessian is diag(p) − ppᵀ. Each row's absolute sum is 2pᵢ(1 − pᵢ) ≤ 1/2. Positive semidefiniteness and the row bound place the Taylor remainder between 0 and η²‖Jh‖². Taking the task-weighted mean gives the bound used in the GPU probe. Ridge penalties on displacement have zero derivative at birth. The measured loss and bound refer to unpenalized cross-entropy. The affine model permits a finite-step upper bound without a numerical derivative approximation.

The stdlib checker also evaluates a nonzero rational input, base output, target and common branch vector under half squared loss. The exact finite-step difference equals −2η‖h‖² + 2η²(xᵀh)². The nonzero second term prevents an incorrect assertion of finite-step equality to the linear term alone.

## Timing interpretation

Hardware timings on the laptop are observations under the current host workload. The measurements do not randomize power limits or control cooling. No energy ranking is inferred. The head-level birth benchmark measures optimization of new parameters on cached features and includes synthetic supervised graph targets. Its targets per joule cannot be compared directly to LFM3 generation tokens per joule. The full LFM3 scoring path processes four independent sequences per cached step. Single-token greedy speed is measured separately.
