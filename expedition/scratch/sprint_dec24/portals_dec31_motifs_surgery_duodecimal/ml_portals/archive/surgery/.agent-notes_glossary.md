# Project Glossary (`surgical`)

Approved project terms, plain-language definitions, ID conventions, and banned terms. Agents should check this file before writing docs, code, or reports, and prefer established plain ML terminology for anything not listed here.

## Approved Terms and Definitions

- `surgical` — Name of the project and repository for mechanistic diagnosis and closed-form weight editing on `Qwen/Qwen3.5-9B`.
- `microscope` — Python library (`src/microscope/`) for Layer-1 activation reading, manifold filtering, temporal search, linear probes, and edit verification.
- `decision models` — Single-pass schema classifiers (such as `Cloudflare/clef-flash`) that score typed choices in one forward pass without generating text.
- `WSP` / `Weight-Space Programming` — Closed-form, gradient-free editing of frozen neural network weights without backpropagation.
- `AX` / `Agent Experience` — Design and contract verification of interfaces, repo layout, and tooling built for coding agents.
- `sealed_holdout` — Locked held-out test split that calibration and weight-editing scripts must never read before final evaluation.
- `activation bomb` — An off-manifold activation norm spike that disrupts downstream representations (for example, high-norm random-target steering used by RMU unlearning).
- `push-pull` — A paired dual-polarity weight edit that simultaneously suppresses one behavior or token and promotes another.
- `keyscrub` — Rank-k projection erasure applied to MLP input and output weight subspaces (`gate_proj`, `up_proj`, `down_proj`) to remove stored associations.
- `donor neuron` — An MLP neuron that stays mostly inactive on normal text, so its weights can be repurposed for an edit without degrading normal outputs.
- `private register` — A residual-stream direction orthogonal to normal activations, used to pass a signal between layers without disturbing normal text.
- `noul` — Native schema keyword used by `Cloudflare/clef-flash` for binary yes/no fields (public code exposes `"binary"` and maps to `"noul"` on the wire).
- `latch` (verb) — To write an earlier layer's signal into an orthogonalized residual subspace so a downstream layer can read it.
- `top-768-orthogonalized` — Projected orthogonal to the top 768 principal variance directions of normal text activations.
- `small group of EOS-promoting neurons` — Edited MLP neurons that boost the end-of-sequence token so the model terminates cleanly.
- `near-zero activation constraints on hard negatives` — Constraints keeping edited neurons inactive on benign prompts that closely resemble target prompts.
- `position-balanced </think> promotion gated on convergence` — Promoting `</think>` only once reasoning converges, balanced across early and late trace positions.
- `SAS` — Shorthand for a reasoning stall after the model already derives the answer inside `<think>`. Always pair `SAS:` with a concrete description of the failure or stalling cause rather than another coined label.
- `F.YYYY.MM.DD.N` — Standard ID format for logged findings, incremented by discovery order on that date (for example, `F.2026.12.23.1`).
- `E.YYYY.MM.DD.N` — Standard ID format for experiments and sweep candidates, incremented by run order on that date (for example, `E.2026.12.30.1`).

## Banned Terms (Replace with Plain Alternatives)

- `System One` -> `decision model`
- `Spaced-8` / `spaced8` -> `8 evenly spaced layers`
- `Dense-256` / `dense256` -> `single-pass 256-token scan`
- `snapper` -> `saturating SwiGLU threshold unit`
- `KV latch` -> `cross-token attention KV carry-over`
- `C_prot` (`C_prot_j`, `c_prot`) -> `C_protected` (`C_protected_j`)
- `Multi-manifold linear edit` -> `multi-constraint linear edit`
- `end-of-sequence bank` -> `small group of EOS-promoting neurons`
- `hard-negative silence floors` -> `near-zero activation constraints on hard negatives`
- `position-balanced convergence-gated` -> `position-balanced </think> promotion gated on convergence`
- `QuadScan` / `QuadTree` -> `coarse-to-fine temporal search`
- `Neural Telescope` / `Temporal Telescope` / `telescope` -> `multi-scale activation scan`
- `Blue Dwarf` -> `16-token defect segment`
- `Hydra` -> `redundant downstream backup circuit`
- `Marker-and-Reader` -> `two-stage write-and-read MLP circuit`
- `Residual Peeling` / `peeled_span` -> `dominant-mode deflation` / `secondary cluster span`
- `Verdict A` / `OPEN_PATCH_FRONTIER` -> `verified weight fix` / `open target`
- `Contagion Firewall` -> `claim isolation`
- `Debunk Gate` / `Zero-Holes` -> `falsification review`
- `Two-Critic` -> `dual agent review`
- `autopsy` -> `collateral analysis`
- `X-ray` -> `forward scan`
- `ripple map` -> `downstream shift profile`
- `strata` -> `checkpoints`
- `geology` -> `checkpoint diff`
- `zero-SGD` / `zero-backprop` -> `gradient-free`
- `prior-snap` / `snapback` -> `parametric-prior override`
- `dark-state` / `dark planning` -> `latent hidden state`
- `SPT` -> `surgical`
- `Run-DB` -> `SQLite results store`
- `Stall-After-Solving` / `post-solution overthinking` -> `SAS: <concrete description of the stalling failure>`
- `WD.2026.*` -> `F.YYYY.MM.DD.N`
- Raw sweep IDs (`V2_F6B_04`, `V2_F2B_01`, `V2_F4_01`, `C09`) -> `E.YYYY.MM.DD.N`
- Legacy identifiers (`subq`, `gemini-decision-2`, `StrataAdapter`, `KL_TOXIC`, `cprot_lens`, `s1_microscope`) -> removed; never reintroduce into public files.

## Local-Only Compute Terms (Keep Out of `AGENTS.md.example`)

- `prime intel` / `colab-acct` / `beam serverless` / `gemini neon` / `anthropic` -> keep restricted to local gitignored `AGENTS.md`, never in public templates.
