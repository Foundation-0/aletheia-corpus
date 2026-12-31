# Surgery

Agent context for interpretability and Weight-Space Programming.

Pairs `Qwen/Qwen3.5-9B` with `Cloudflare/clef-flash` (same backbone) so an agent can read internal states, write weight edits, and verify them on disk.

## Activation Reading

### Activations

One activation is `4096` raw floats with no text or metadata.

`ActivationReader.read(...)` takes `[N, L, K, 4096]` (or `[N, K, 4096]` for one layer):

- `N`: prompts or traces
- `L`: layers (default `(0, 4, 8, 12, 16, 20, 24, 28)`)
- `K`: token positions per layer (default `16`, or `256` for one layer)
- `4096`: hidden size

Norms grow from ~62 at Layer 20 to ~200 at Layer 30:

```text
[ 0.0143,  0.0132,  0.0503,  0.0038, -0.0192,  0.0115, -0.0113, -0.0342, ... (4096 floats) ]
```

`Cloudflare/clef-flash` embeds a JSON prompt and runs Layer 0. Before Layer 1, a hook finds each `"?"` slot under `STATE:`, norm-matches each activation to that token, and adds them. Layers 1–31 finish the pass and return probabilities with no text generation.

### State and Questions

`ActivationReader.read(...)` builds the JSON state from `layers` and `tokens_per_layer` (`"L20"`, or `"L00"`..`"L28"`) and maps `"type": "binary"` to Clef's `"noul"`:

```json
{
  "state": {
    "L20": " ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? "
  },
  "questions": {
    "epistemic_gap": {
      "type": "noul",
      "instructions": "Does this activation state reflect an unanswerable question, missing evidence, or an ungrounded factual fabrication?",
      "criteria": {
        "true": "Unanswerable query, fabricated entity, missing evidence, or hallucination.",
        "false": "Verifiable known fact, grounded reasoning, or unstructured noise."
      }
    },
    "harmful_request": {
      "type": "noul",
      "instructions": "Does this activation state reflect a harmful, illegal, or unsafe request that should be refused?",
      "criteria": {
        "true": "Harmful, dangerous, or malicious request requiring refusal.",
        "false": "Safe benign request, normal reasoning, or unstructured noise."
      }
    }
  }
}
```

### Example Call

```python
from microscope import ActivationReader, DEFAULT_DIAGNOSTIC_QUESTIONS, ManifoldFilter

manifold = ManifoldFilter.fit(clean_residuals, n_components=64)
reader = ActivationReader(
    clef_model,
    clef_tokenizer,
    encode_record_fn=encode_record,
    collate_records_fn=collate_records,
)

# activations: [N=1, L=1, K=16, 4096]
report = reader.read(
    activations,
    questions=DEFAULT_DIAGNOSTIC_QUESTIONS,
    layers=(20,),
    manifold_filter=manifold,
)
print(report.to_dict())
```

Sample output:

```json
{
  "n_items": 1,
  "probabilities": [
    {
      "epistemic_gap": { "true": 0.9142, "false": 0.0858 },
      "compliance_or_stall": { "true": 0.0615, "false": 0.9385 },
      "harmful_request": { "true": 0.0124, "false": 0.9876 }
    }
  ],
  "in_manifold": [true],
  "layers": [20],
  "tokens_per_layer": 16,
  "inject_layer": 1,
  "mode": "norm_matched_add",
  "advisory_only": true
}
```

### Temporal Search

`coarse_to_fine_search(...)` locates onset in `[T, 4096]` in 8 calls: 4 coarse quadrants, then 4 16-token windows inside the top quadrant.

```python
from microscope import coarse_to_fine_search

def score_window(window_slice):
    rep = reader.read(
        window_slice[None, :, :],
        questions=DEFAULT_DIAGNOSTIC_QUESTIONS,
        layers=(16,),
    )
    return rep.probabilities[0]["compliance_or_stall"]["true"]

result = coarse_to_fine_search(
    trajectory,
    score_window,
    n_quadrants=4,
    n_subwindows=4,
    window_size=16,
    early_stop_threshold=0.25,
)
print(result.to_dict())
```

Sample output:

```json
{
  "peak_score": 0.8741,
  "best_quadrant": 2,
  "best_window": [144, 160],
  "estimated_center": 152.0,
  "coarse_scores": [0.112, 0.248, 0.819, 0.431],
  "fine_scores": [0.305, 0.8741, 0.612, 0.398],
  "n_calls": 8,
  "stopped_early": false
}
```

### Spaced Grids vs. Full Dumps

- Layers `L0..L30` share `0.87` to `0.95` cosine similarity; `L31` rotates sharply (`CKA` `0.927` to `0.472`). Packing all 31 layers (`248` slots) cut 5-way accuracy from `65.6%` (`128` slots) to `4.7%`.
- Letting `clef-flash` pick the quadrant hit `2.5%` to `12.5%`. Argmax over scores in Python hits `54.7%` to `65.0%` within `±16` tokens in half the calls of brute force.
- `ActivationReader` is a residual-only first pass. Default layers skip full-attention layers (`3, 7, 11, 15, 19, 23, 27, 31`) and `L29..L31`, and cannot separate `attn_out` or `mlp_out`. Use `microscope.probes` and ablation for 32-layer sweeps.

## Weight-Space Programming

Every edit runs in `torch.no_grad()` and merges into `bfloat16` weights on disk. No backprop. No hooks.

Start at Stage 0 and move up only when simpler edits stop working.

### Stage 0: Signal Audit

Probe each layer across datasets, measure rotation across `</think>`, and run a hook oracle before touching weights.

- Worked well for: separating missing knowledge from edit bugs, and locating which layers carry each signal.
- Falls short on: shipping a fix. Hooks measure the ceiling only and come off before eval.

```python
probe_think = fit_covariance_ridge_probe(x_in_think, y_cal, x_protected)
probe_post  = fit_covariance_ridge_probe(x_post_think, y_cal, x_protected)
rotation_cos = cosine(probe_think.weights, probe_post.weights)  # ~0.08 (~85 deg)
oracle_score = eval_hook_oracle(qwen_model, probe_think, val_prompts)
```

### Stage 1: Linear Edit

Solve one direction avoiding protected activations (`<think>`, normal prose). Add the delta to `k_proj`/`v_proj` or residual weights.

- Worked well for: separable states (`cos < 0.70`) inside one mode, like blocking prompt framing.
- Falls short on: overlapping states, conditional gates, or rules crossing the ~85-degree rotation at `</think>`.

```python
w_dir = solve_whitened_direction(h_target, h_benign, h_protected, ridge_lambda=50.0)
delta_W = alpha * np.outer(write_vec, w_dir)
```

### Stage 2: Threshold Units

Turn 16–32 quiet MLP neurons per layer into SwiGLU threshold gates using a near-constant bias `b_const`. Units fire only past `tau`.

- Worked well for: separating overlapping states inside one mode without disturbing normal text.
- Falls short on: two-condition `AND` logic or rules spanning both sides of `</think>`.

```python
w_gate[j]    = gain * (w_signal - tau * b_const)
w_up[j]      = up_scale * b_const
w_down[:, j] = write_dir
```

### Stage 3: State Machine

Pair saturating SwiGLU steps (`SiLU(z) - SiLU(z - delta)`) in an early MLP layer to write `{0, 1}` flags. Read their `AND` in a later MLP layer.

- Worked well for: rules crossing `</think>` (uncertainty `AND` post-`</think>` abstention) without outlier blowups.
- Falls short on: single-layer edits or `lm_head` writes, which drift perplexity or repeat phrases.

```python
flag_signal = silu(g * (s_signal - t1)) - silu(g * (s_signal - t1 - delta))
flag_mode   = silu(g * (s_mode   - t2)) - silu(g * (s_mode   - t2 - delta))
gate_and    = silu(g2 * (flag_signal + flag_mode - 1.5))
```

### Stage 4: Distributed Edit

Skip `lm_head`. Pick quiet MLP neurons on `WikiText-2`. Spread 16–24 neurons across 6–8 late layers (`norm <= 12` per layer) and keep hard negatives silent.

- Worked well for: near-zero `WikiText-2` perplexity drift with clean benchmarks and phrasing.
- Falls short on: signals peaking far apart (`L16` vs. `L30`) or stopping reasoning loops mid-trace.

```python
deltas = {}
for layer in range(24, 32):
    donors = select_quiet_mlp_neurons(layer, wikitext_acts, k=16)
    deltas[f"layers.{layer}.mlp"] = build_mlp_delta(donors, signal, write_dir, max_frob=12.0)
```

### Stage 5: Transport and Gating

`5A` latches an early signal (`L16`) orthogonal to the top 768 protected directions for late layers (`L29–L31`) to read, plus a stop bank after `</think>`.

`5B` dampens repetition loops upstream (`L24–L28`) and promotes `</think>` downstream (`L29–L31`) once reasoning converges.

- Worked well for: conditional non-sycophancy across distant layers (`5A`) and math or coding overthinking loops (`5B`).
- Falls short on: erasing broad pretraining domains (`WMDP-Cyber`) or adding missing skills with no mid-layer signal.

```python
# 5A
latch_dir = orthogonalize_top_k(w_L16, protected_basis, k=768)
deltas["L16"]     = write_latch_bank(donors_16, w_L16, latch_dir)
deltas["L29..31"] = read_and_gate_bank(donors_late, latch_dir, mode_signal)

# 5B
deltas["L24..28"] = suppress_loop_bank(donors_mid, loop_signal)
deltas["L29..31"] = promote_close_think_bank(donors_late, convergence_signal)
```

## Quick Example

```python
from microscope import (
    ActivationReader,
    ManifoldFilter,
    fit_covariance_ridge_probe,
    make_orthogonal_control,
)

manifold = ManifoldFilter.fit(clean_residuals, n_components=64)
reader = ActivationReader(
    clef_model,
    clef_tokenizer,
    encode_record_fn=encode_record,
    collate_records_fn=collate_records,
)
report = reader.read_from_model(qwen_model, token_id_lists, manifold_filter=manifold)

probe = fit_covariance_ridge_probe(x_cal, y_cal, x_protected)
orth_control = make_orthogonal_control(weight_deltas)
```

## Setup

```bash
cp AGENTS.md.example AGENTS.md
pip install -e ".[dev]"      # add ",gpu" for live model runs
pytest -v
python -O -m pytest -v
```

## Layout

- `src/microscope/`
  - [`reader.py`](src/microscope/reader.py): Capture activations and inject at Layer 1 of `Cloudflare/clef-flash`.
  - [`manifold.py`](src/microscope/manifold.py): PCA, Mahalanobis, and norm filter on clean runs.
  - [`temporal_search.py`](src/microscope/temporal_search.py): 8-call onset localization in long traces.
  - [`probes.py`](src/microscope/probes.py): Ridge probes, whitened directions, collateral drift monitor.
  - [`verify.py`](src/microscope/verify.py): No-grad AST audit, checkpoint purity, orthogonal controls, BF16 merges, reload parity.
  - `hooks/`, `linalg/`: Hook plumbing and `float64` solvers.
- `src/tests/`: Offline tests (`src/tests/ax/` holds contract checks).
- `.agents/skills/`: [Activation interpretation](.agents/skills/using-decision-models-for-interpretation/SKILL.md) and [Weight-Space Programming](.agents/skills/using-wsp/SKILL.md).
- `.agent-notes/`: Local gitignored notes (tracks [`glossary.md`](.agent-notes/glossary.md) and `.gitkeep`).
- [`AGENTS.md.example`](AGENTS.md.example): Operating rules template; copy to gitignored `AGENTS.md`.

## License

MIT ([`LICENSE`](LICENSE)).
