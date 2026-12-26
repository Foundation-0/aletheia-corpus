# W18-A2 receipt — INCOMPLETE feasibility only
- E2: NOT RUN; held-out KL/PPL and arithmetic accuracy/margins unavailable.
- E3: only L27 first 128-column block, common alpha, full-Gram surrogate; held-out KL/PPL unavailable.
- Best alpha, 2-bit, FROB/raw E/gain EΓ: Base 0.65/0.65/0.65; Instruct 0.65/0.65/0.65.
- Best alpha, 3-bit, FROB/raw E/gain EΓ: Base 0.70/0.70/0.65; Instruct 0.70/0.65/0.65.
- T4 E2 allocation and E3 out-of-sample claims: `OPEN_BOUNDARY`.
- T4 positive diagonal weighting changes independent row/group argmin: `FALSE_BEDROCK_SUSPECT`.
- T4 full-vocabulary FP32 Gram <0.5 s on this setup: `FALSE_BEDROCK_SUSPECT`; observed B 4.238 s, I 4.535 s.
- Reference arithmetic panel: 142, not 144 prompts; no changes made.
- 3× guarded R4 **partial probe only** SHA-256: `84a60dbc56ceb8f24011c1c6065fdbb56710f88fe518ec18fb6843d817809860`.
