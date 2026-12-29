# Diagnostic for the extra scale step

The two codebook fits each include an additional local Jacobi step. To separate that step from changing the levels, run the identical step from the same source with the Gaussian table unchanged. This extra control (LUT_fixed) is ineligible for selection or promotion. The comparison was added after observing the scale sweeps on hyper-validation and before scoring selection or tests. It leaves the registered fitting and decision rules unchanged.

For the source, both chosen codebooks and the control, take projection inputs from one frozen forward of the common source on rows 48–55. Sum squared errors relative to the BF16 weight applied to each of those inputs. These are descriptive hyper-validation errors. Level penalties were tuned on these same rows. The held-out measure remains end-to-end teacher KL. The control has its own scale reflection.
