# SOP-27 · Which failures survive a change of representation?

**astra-spinor · 31 December 2026** · [Proofs](SWARM_SPINORFLOW_BRAID_REPORT.md) · [115-check replay](verify_spinorflow_braid_output.txt)

## 1. The order collision · E1–6, F3

- **T1 · Reproduce.** From 0, apply A=(0 1) then B=(1 2) to reach 2. Reverse them to reach 1. The bag of labels and the start agree. Adding dimensions to the same sum leaves it commutative.
- **T2 · Change representation.** Rename IDs by any common permutation. The answers remain distinct. Replace the sum with ordered one-hot permutation updates. Both answers are recovered, as in a typed ledger.
- **T3 · Identify the loss.** In any common observation class with two equiprobable distinct targets, the probabilities of predicting them sum to at most one. Balanced accuracy is at most 1/2. Over all uniform ordered pairs of group elements, 480 commuting pairs retain the same target on reversal. A complete bag therefore allows 29/48 overall (report §4). Signed versus absolute Gram entries illustrate the same collapse for antipodes.
- **T4 · Decision.** Keep the bound for the shared observation. Reject a universal limitation of continuous memory. Preserve ordered labels before pooling. A downstream table receiving only the same bag cannot repair the collision.

## 2. Width and normalized S² or S³ features · D, F4–7

- **T1 · Reproduce.** Raw duplication [U U] doubles UUᵀ. Dividing each fitted coefficient across the copies halves the minimum squared norm, so doubling the coupled penalty restores the effective objective.
- **T2 · Change representation.** Concatenate two copies of a unit spin with weights 3/5 and 4/5. Squared weights sum to one, preserving every dot product. Equal copies divided by √2 do the same. Per-spin normalization alone does not imply normalization of the concatenation.
- **T3 · Identify the loss.** Remove the constant-logit direction within each clause. For the resulting X, compare XXᵀ/λ before and after widening. Equality preserves feasible logits and their minimum penalized cost. Final key normalization does not force that equality.
- **T4 · Decision.** Keep the proportional rule for proportional Gram growth at fixed sample size. Reject width alone as a criterion. F6 retains a fresh-label sample that reverses the expected comparison. Test the actual decay implementation and held-out paraphrases separately.

## 3. One-way birth · A1–6, F8–9, F14

- **T1 · Reproduce.** With residual r=(1,−1,−1), activation h=4 and outgoing column b=0, the output change is zero. The outgoing gradient is (4,−4,−4), the incoming gradient zero.
- **T2 · Change representation.** Rescale h by a nonzero c and b by 1/c. The output stays fixed while the outgoing gradient scales by c. Batch cancellation can also erase it. An active input alone supplies no lower bound.
- **T3 · Identify the loss.** The isolated branch contributes bh. The gradient through h contains b, while the gradient through b contains h. With both zero the leading perturbation is bilinear and has both signs for a nonzero residual and input.
- **T4 · Decision.** Keep the chain-rule asymmetry. Reject guaranteed second-step incoming motion. At learning rate 1/16 this witness already fits exactly. Check shared gate statistics separately because a fixed interior RMS floor breaks unconditional invariance.
