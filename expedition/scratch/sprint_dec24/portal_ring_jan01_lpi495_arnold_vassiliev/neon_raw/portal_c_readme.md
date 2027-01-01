# Mockingbird

Mockingbird is a PyTorch optimizer for all the weights of a network, in one
`torch.optim.Optimizer`. Each weight of 2 or more dimensions gets Muon with NorMuon
and a certified Newton-Schulz iteration. Each weight of 0 or 1 dimensions gets AdamW.
On CUDA devices of sm_90 or a subsequent architecture, its own Triton and Gluon
kernels do the matrix step for all the matrices of a device in a few launches.

## Install

```bash
pip install "mockingbird[kernels] @ git+https://github.com/GrigoryEvko/mockingbird.git"
```

Mockingbird needs Python 3.10 and PyTorch 2.4, or subsequent versions. The extra
`kernels` adds Triton 3.8 or a subsequent version. Without it, the optimizer runs its
torch path on each device.

## Usage

```python
from mockingbird import Mockingbird

optimizer = Mockingbird(model.parameters(), lr=2e-3)

for batch in loader:
    loss = model(batch)
    loss.backward()
    optimizer.step()
    optimizer.zero_grad()
```

`lr` has the scale of an AdamW learning rate, and a learning rate scheduler moves the
rate of the matrices and of the vectors together. The defaults put each weight of 2 or
more dimensions on the matrix step, the embedding and the head included. To put a
matrix on AdamW, give it a param group with `use_muon=False`:

```python
optimizer = Mockingbird([
    {"params": body_params},
    {"params": [model.head.weight], "use_muon": False},
])
```

## The step

A matrix W of shape (m, n) is the view (shape[0], numel / shape[0]) of its weight.

1. A non-finite momentum value becomes 0, and a non-finite gradient value becomes the
   momentum value.
2. M ← β·M + (1 − β)·G, then the Nesterov combine N = (1 − β)·G + β·M.
3. F = NS(N): the Newton-Schulz iteration with the S4 normalization
   X0 = N / (‖N Nᵀ‖_F^½ · 1.0125 + 1e-7) and a certified schedule.
4. NorMuon: each index of the long side gets the scale rsqrt(v), with v the running
   mean (β2) of the squares along the short side. The result keeps the norm of F.
5. U = 0.2·sqrt(max(m, n))·NorMuon(F). This scale gives U the RMS of an AdamW update.
6. W ← W·(1 − lr·wd), then W ← W − lr·U. With `cautious=True`, the decay acts only
   where W·U ≥ 0.

A vector gets AdamW at the rate `lr * adamw_lr_ratio`, with the state of
`torch.optim.AdamW`.

## Options

| Option | Default | Meaning |
|---|---|---|
| `lr` | `2e-3` | The rate of the matrices, on the scale of AdamW |
| `momentum` | `0.95` | The β of the momentum of the matrices |
| `weight_decay` | `0.0` | The decoupled decay of the matrices, times `lr` |
| `cautious` | `False` | Decay only where W·U ≥ 0 |
| `beta2` | `0.95` | The β2 of the NorMuon state |
| `adamw_lr_ratio` | `1.0` | The rate of the vectors over `lr` |
| `adamw_betas` | `(0.9, 0.95)` | (β1, β2) of AdamW |
| `adamw_eps` | `1e-20` | The ε of AdamW |
| `adamw_weight_decay` | `2.2e-5` | The decoupled decay of the vectors |
| `use_muon` | `None` | `None`: by the dimensions. `True` or `False`: the rule of the group |
| `normuon` | `True` | `False` gives the plain update 0.2·sqrt(max(m, n))·F |
| `ns_schedule` | `"cert6"` | The NS schedule: `"cert6"`, `"cert7"` or `"cert8"` |
| `ns_residual_steps` | `None` | The kernel NS steps with the fp8 split of X. `None`: each step |
| `backend` | `"auto"` | `"auto"`, `"kernels"` or `"torch"` |
| `sm_budget` | `None` | The SMs that the kernels can use. `None`: all |

Each option from `lr` to `use_muon` is also an option of a param group.

## Newton-Schulz schedules

The three schedules are certified for the robust scaling: the S4 norm, an fp16 body
with power-of-two scales, and the fp8 split storage X = X̂ + 2^-6·R̂ in each step. The
certificate bounds each output singular value for each finite input, under a measured
model of the rounding errors. The safety factor is the multiple of those errors that
it absorbs. The lift edge is the smallest normalized singular value that maps to 0.99
or more.

| Schedule | Steps | Safety factor (m ≤ 2048 / m = 7168) | Lift edge | NS time |
|---|---|---|---|---|
| `CERT6_ROBUST` | 6 | 4.29 / 3.57 | 1.18e-3 | 1.00 |
| `CERT7_ROBUST` | 7 | 4.15 / 4.14 | 5.02e-4 | 1.16 |
| `CERT8_ROBUST` | 8 | 4.32 / 3.51 | 2.43e-4 | 1.32 |

On 1 024 rows of DeepSeek-V3 gradients at a short side of 7168, CERT6 loses 0.83 %,
CERT7 0.13 % and CERT8 0.04 % of the first-order loss decrease of the exact polar
factor. No training run has measured CERT7 or CERT8 yet, thus CERT6 is the default.

The certificate holds with the split in each step, the default of the optimizer.
`ns_residual_steps=k` keeps the split in the first k steps only. That is faster, but
it has measured errors only. The torch path computes the exact polynomial in IEEE
fp32 and ignores this option.

## Backends

- `"kernels"`: the kernels of `mockingbird.kernels`. It needs a CUDA device of sm_90
  or a subsequent architecture (H100, H200), Triton 3.8 or a subsequent version, fp32
  or bf16 params, and fp32, bf16 or fp16 gradients.
- `"torch"`: the functions of `mockingbird.functional`, on each device.
- `"auto"`: the kernels where the device and the dtypes permit them, else the torch
  path. A shape that a kernel refuses also goes to the torch path, with one warning.

## Defaults

The defaults are the best settings of a tuning study. On SmolLM-135M trained on DCLM
text (2.7 B tokens, batches of 131 k tokens, a cosine schedule to 0.1 of the peak),
`lr` 1e-3, 2e-3 and 4e-3 give a final validation loss of 3.2341, 3.2296 and 3.2309.
At `lr=2e-3`, Mockingbird needs 1.46 to 1.88 times fewer tokens than AdamW at 2e-3 to
reach each validation loss from 4.0 to 3.3. Those runs used an earlier 6-step
certified schedule.

## State and limits

- A matrix has the fp32 state `momentum_buffer` and `normuon_v`. `load_state_dict`
  keeps them fp32 for bf16 params.
- `nonfinite_counts()` gives the non-finite values that the steps repaired. It
  synchronizes the host.
- Dense gradients only.
- DDP works: each rank steps its full params. FSDP2 (DTensor params) does not work.
- The kernel plans hold the param storages. After `param.data = ...`, the next step
  builds new plans.

## Tests

```bash
pip install -e ".[dev]"
pytest
```

The GPU tests skip with no CUDA device. The fp16 Newton-Schulz and Gluon tests need an
sm_90 device.

## License

MIT. See [LICENSE](LICENSE).
