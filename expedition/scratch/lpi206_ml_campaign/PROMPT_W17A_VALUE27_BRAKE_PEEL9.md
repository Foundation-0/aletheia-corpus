# Task W17-A (Peel 9): Causal Autopsy of the `Value 27` Final-Layer Brake — Sparse Suppressor Neurons vs Distributed Anti-Edit Damper + Reverse-Direction & `Q` (`24L`) Generalization

You are running in `$HOME/Projects/expedition`. Do NOT write anything to `/tmp`; put working files in `scratch/lpi206_ml_campaign/w17a_work/`.
All PyTorch runs MUST run CPU-only (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` wrapped in `scripts/host_resource_guard.py --exec --min-mem-gib 12 --timeout-seconds 420 -- ...` (do NOT pass `--require-gpu-idle`).
CRITICAL DETERMINISM RULE: Reuse the EXACT CPU threading/determinism configuration from `scratch/lpi206_ml_campaign/scripts/probe_w16a_superadditive_synergy_peel8.py` (which achieved 3/3 byte-identical R4 parity SHA `017245b214d6...` in ~200s/run!) so all 3 R4 runs (`-I -B`, `-I -O -B`, `-I -B -W error`) are 100% byte-identical on the FIRST try!

## Scientific Question (Direct Recursive Peel of `W16-A` Surprise!)
In `W16-A` (Peel 8), freezing **`MLP 27`** alone more than **doubled** `h23` `ADD -> WORD_SUB` steering wins (`30/150 -> 63/150` in `B`, `48/150 -> 78/150` in `I`), and freezing **ONLY SwiGLU `Value 27`** reproduced almost the entire jump (`63/150` in `B`, `75/150` in `I`), while freezing `Gate 27` dropped wins (`30/48 -> 21/30`)!

**WHY does `Value 27` cut steered readout wins in half?** Test four sharp competing hypotheses in a single zero-bare-assert script `scratch/lpi206_ml_campaign/scripts/probe_w17a_value27_brake_peel9.py` outputting `scratch/lpi206_ml_campaign/w17a_results.json`:

### E1: Exact Logit-Vector Autopsy of `MLP 27` / `Value 27` (Origin-Retention vs Digit-Format Bias vs Entropy/Norm Brake!)
On the exact same 150 `ADD -> WORD_SUB` swaps (`B` and `I` from `probe_w16a_superadditive_synergy_peel8.py`), compute the exact unembedded logit shift `delta_logits_27 = W_U @ (mlp27_full - mlp27_value_frozen)` (comparing `Full` vs `Full + Value27_frozen`) on:
- The **target `WORD_SUB` token** (`Δ logit(target_word)`),
- The **original clean `ADD` token** (`Δ logit(orig_add)` — digit or word),
- The **target `DIGIT_SUB` token** (`Δ logit(target_digit)`),
- Mean logit of ALL 10 **digit tokens** (`0..9`) vs ALL 10 **word tokens** (`zero..nine`),
- Total **logit entropy** and **unembedded residual norm** (`||h_27||_2`) before/after freezing `Value 27`!
- **Discriminating test:**
  - If `Value 27` mainly **boosts `orig_add`** (and drops `target_word`), it is an **Origin-Retention / Anti-Edit Restoring Damper**.
  - If `Value 27` suppresses **all word tokens** and boosts **all digit tokens**, it is a **Format-Bias Brake** (digit preference).
  - If `Value 27` mainly increases **residual norm / flattens margin** across all answer tokens uniformly, it is a **Confidence / Norm Brake**.

### E2: Sparse Suppressor Neurons vs Distributed Brake (Top-`k` Neuron Knockout Inside `MLP 27`!)
In `MLP 27` (`d_ff` intermediate neurons), each neuron `j` contributes `c_j = gate_j * value_j * w_down[:, j]`.
Under `Full` injection (`30/48` baseline), rank neurons `j` by their **exact braking contribution** along the `(target_word - orig_add)` readout direction (`Δc_j = (gate_j_full * value_j_full - gate_j_full * value_j_clean) * (w_down[:, j] · w_readout)`, AND separately by **prompt-independent static weights** `|(w_down[:, j] · (w_word_mean - w_digit_mean))|` so we avoid per-prompt cherry-picking!).
Freeze ONLY the `Value 27` coordinate (`value_j -> value_j_clean`) for the **top-`k` neurons** with `k in {1, 4, 16, 64, 256, 1024, all}` — plus **matched random-`k` controls** (3 fixed seeds)!
- **Discriminating test:**
  - If top-`16` or top-`64` static neurons reproduce most of the `30/48 -> 63/75` jump while random-`64` stays near `30/48`, the brake is a **localized suppressor neuron circuit**!
  - If even top-`256` fails and only `>=1024` / `all` moves wins, the brake is a **distributed bulk damper**!

### E3: Generalization to Fixed-Operand Counterbalanced Format Steering (`D -> W` and `W -> D`, from `W14-A`) AND Reverse `WORD_ADD -> DIGIT_SUB`!
Test freezing `Attn 24..27`, `Gate 24..27`, `Value 24..27`, `MLP 26` alone, and `Value 27` alone on:
1. **Reverse `WORD_ADD -> DIGIT_SUB`** (`h23` injection, which gave `111/104` in `W13-A`):
   - **CRITICAL SYMMETRY TEST:** If freezing `Value 27` ALSO **boosts** `WORD_ADD -> DIGIT_SUB`, then `Value 27` is a **format-symmetric anti-edit restoring brake**! If freezing `Value 27` **hurts** `WORD_ADD -> DIGIT_SUB` while helping `ADD -> WORD_SUB`, then `Value 27` is an **asymmetric digit-bias brake**!!
2. **Clean unsteered baseline accuracy** (`B` and `I` on clean `ADD` & `SUB` prompts) when freezing `Value 27` to the **mean-prompt `Value 27`** (or zeroing `MLP 27` vs zeroing only top-64 brake neurons): does `MLP 27` help clean arithmetic accuracy, or is it purely a post-processing calibrator?

### E4: Cross-Model Generalization on `Q` (`Qwen2.5-0.5B` vs 3rd local model `Q` from `probe_w14a` — 24-layer `Qwen2.5` or `SmolLM`/`Qwen3`!)
Inspect `probe_w14a_unembed_scalpel_and_q_inversion.py` to get the exact local path of model `Q` (24 layers, where compositional birth is at `h20` and final layer is `L23`!).
Test the **exact same `Gate` vs `Value` freeze** on `Q`'s post-birth layers (`L21..23`: freeze `Attn 21..23`, `Gate 21..23`, `Value 21..23`, `MLP 22`, and `Value 23` alone!) under `Q`'s `h20` steering (`ADD -> WORD_SUB` and `WORD_ADD -> DIGIT_SUB`) — checking whether the **`Gate` Pre-Final Amplifier Switch + `Value` Final-Layer Brake** motif holds across model depth & family (`28L` `B`/`I` vs `24L` `Q`)!

## Rigor & Verification
- Enforce **3x R4 parity** (`-I -B`, `-I -O -B`, `-I -B -W error`) via `host_resource_guard.py --exec --min-mem-gib 12 --timeout-seconds 420`, byte-identical JSON SHA-256 across all 3 runs, `0` bare `assert`s via `ast.parse`, zero stray processes!
- Full **SOP-25 x SOP-27 T1-T4 false-bedrock certificate ledger** covering `E1`–`E4`.

## Deliverables
1. `scratch/lpi206_ml_campaign/scripts/probe_w17a_value27_brake_peel9.py`
2. `scratch/lpi206_ml_campaign/w17a_results.json`
3. `scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W17A_VALUE27_BRAKE_PEEL9.md`
4. `scratch/lpi206_ml_campaign/RECEIPT_W17A_PEEL9.md` (strictly `<=20` lines, exact counts, logit shifts, top-`k` neuron curve, symmetry test verdict, `Q` 24L generalization verdict, `3/3` R4 SHA-256, and `T4` verdicts).
