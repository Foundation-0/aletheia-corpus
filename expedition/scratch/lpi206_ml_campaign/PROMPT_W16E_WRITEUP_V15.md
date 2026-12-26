# Task W16-E: Single-Pass Exploratory Writeup V15 (For Raz — NO Verification/Review Loops)

Extend `scratch/lpi206_ml_campaign/EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V14.md` into:
`scratch/lpi206_ml_campaign/EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V15.md`

## Rules from Raz (LPI-208, LPI-209, LPI-211)
- **Single-pass writeup for Raz's own reading and curiosity** — NO verification/review loops, NO pruning of Chapters 1-20!
- Keep Chapters 1–20 byte-identical to V14 (update header/TOC/Executive Snapshot to V15, replace/extend Ch. 21 Synthesis & Roadmap into Ch. 23, and insert new **Chapter 21** and **Chapter 22** + V15 Honest Ledger Addendum!).
- Use exact numbers verbatim from the receipts/reports below (ZERO invented metrics!). Do NOT write anything to `/tmp`.

## New Source Files to Read and Fold Into V15
1. `scratch/lpi206_ml_campaign/EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V14.md` (baseline V14 — preserve Ch. 1–20!).
2. `scratch/lpi206_ml_campaign/RECEIPT_W16A_PEEL8.md` and `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W16A_SUPERADDITIVE_SYNERGY_PEEL8.md` (**Peel 8**: the causal autopsy of the `0+0 -> 30/48` superadditive synergy & the **SwiGLU `Gate`-Switch vs `Value`-Brake** law across Layers `24..27`!).
3. `scratch/lpi206_ml_campaign/RECEIPT_W15A3_GRH_SHELLS_COLLATZ.md` and `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W15A3_GRH_AND_COLLATZ.md` (`lsernau/grh-lean` classical Dirichlet GRH type, orthogonal-flag `t -> t + 4c + 12` engine distinct from `abc-lean`, `leck`, and Collatz `n=25 m=2/7` intermediate convergent + Lean `Grid` gap).
4. `scratch/lpi206_ml_campaign/RECEIPT_W15B3_FULL_MATMUL_BUDNITZ_SCHUR.md`, `scratch/lpi206_ml_campaign/RECEIPT_W16B_BUDNITZ_COLLAB.md`, and `scratch/lpi206_ml_campaign/RECEIPT_W16B2_MATH0_BUDNITZ_PR.md` (universal `G >= mnp` matmul triangle-inequality proof, Budnitz Haynsworth PASS / Kron FAIL, `k=5` boundary shift `full r=1 / omit-one r=0` across 28 exact-Q cases, Conway-99 Order-10 residual catch, and live `Foundation-0/math0#298`).

## New Chapters to Add
- **Chapter 21: Peel 8 (`W16-A`) — The SwiGLU `Gate`-Switch vs `Value`-Brake Architecture of Transformer Readout (`3/3` R4 SHA `017245b214d6…`):**
  - Explain how BOTH naive stories for `0 + 0 -> 30/48` collapsed simultaneously (`FALSE_BEDROCK_SUSPECT`): energy-matched `~1.96 x ||U` alone wins `70/93` (`127/130` at `3x`), yet norm-only fails (`matched_perp = 0/0`, `||U + random_perp = 0/1`, `random_par + perp = 0/0`) — proving `1.0 x ||U` sits just below the SwiGLU `Gate` knee and specific `perp_U` constructively pushes it over threshold.
  - Detail the stunning `L24..27` component map (`E3`): freezing all `Attn 24..27` slightly helps (`33/52`), freezing all `MLP 24..27` or ONLY `Gate 24..27` kills steering dead (`0/0`), while freezing ONLY `Value 24..27` preserves steering (`35/42`)!
  - Layer-by-layer surgical switches: `MLP 26` / `Gate 26` is the primary nonlinear amplifier switch (`30/48 -> 1/3` / `2/5`, cutting exact log-odds interaction `+2.818 -> +0.771` nats in `B` and `+3.988 -> +1.171` nats in `I`, ~71–73% drop from one layer!), `MLP 24` / `Gate 24` is the secondary switch (`7/17` / `7/19`), `MLP 25` is neutral (`28/50`), and **`Value 27` / `MLP 27` is an active opposition brake** whose freeze **more than doubles** wins (`30/48 -> 63/75` / `63/78`)!
  - Connect the full 28-layer puzzle artwork across Peels 1–8: **Universal SwiGLU division of labor** — `Gate` (`SiLU(W_gate x)`) acts as the nonlinear amplifier/compositional switch (`L24`, `L26`), while `Value` (`W_up x`) acts as the negative-feedback damper & readout brake (`L0-11` prefix `q`, `Q` `SUB` `"1"`-trap, and `L27` final brake)!
- **Chapter 22: Deep Peels of `lsernau/grh-lean`, Collatz Convergents, MatMul `G >= mnp`, and Jacob Budnitz (`Foundation-0/math0#298`):**
  - `W15-A3`: `New.grh` literally states classical Dirichlet GRH; orthogonal-flag `t -> t + 4c + 12` + `IsCutBessel` engine is genuinely distinct from `abc-lean`'s Strassen+Cantor engine; Collatz `(2,605,281,674,813, 1,643,749,725,074)` is the `n=25, m=2/7` intermediate convergent (`third_grid` has no `Grid` witness; `2^71` scalar bound alone gives only `72B`, not `1.64T`).
  - `W15-B3` & `W16-B/B2`: Universal triangle-inequality proof `G >= mnp` for every exact matmul scheme; Jacob Budnitz collaboration — exact Haynsworth PASS vs Laplacian Kron FAIL, our `k=5` rank-one vanishing boundary discovery across 28 exact-Q cases + Pure-`Init` Lean 4.36.0 theorems shipped live to `Foundation-0/math0#298`, and concrete technical feedback on `conway-99-obstructions` (Order-10 `1.65e-11` residual vs strict rational feasibility).
- **Chapter 23: V15 Synthesis, Updated Roadmap & V15 Honest Ledger Addendum.**

## Deliverables
1. `scratch/lpi206_ml_campaign/EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V15.md`
2. `scratch/lpi206_ml_campaign/RECEIPT_W16E_WRITEUP_V15.md` (<=10 lines: word count, byte size, SHA-256, chapters added).
