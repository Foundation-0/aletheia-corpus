### Local SwiGLU sign versus downstream sign

Let s and t be the SiLU gate outputs at x and y using their actual separate RMSNorms, b and c the corresponding up-projection values and D the down projection. The two finite terms average the two orders of replacing the endpoints.

- Value contributes D[((s + t)/2) ⊙ (c − b)].
- Gate contributes D[((b + c)/2) ⊙ (t − s)].

Their sum is MLP(y) − MLP(x). Project each onto a with denominator ‖a‖² to get gᵥ and gᵍ. A value-only intervention subtracts 1[g < 0] gᵥ a and the gate-only intervention uses gᵍ instead. These retain signed components on opposition sites. Each run recomputes its own mask. Their **downstream** effects need not add. Local q never has a positive coefficient by definition. The sign relevant to correct prediction must be measured downstream.

The unit for local signs is a native prefix position × layer × prompt. Each row covers four positions at all 28 or 24 layers. Pooling weights each occurrence, including shared prefix nodes. “q · contrast” projects the local write onto the raw unembedding difference true minus 1, without propagating to the readout. The final two columns instead measure the live deletion at the readout. The seven prompts are selected by Q’s outcome and reused unchanged on B and I.
