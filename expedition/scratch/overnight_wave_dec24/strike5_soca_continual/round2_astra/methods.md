## What each arm sees

A low-rank adapter learns a weight change as a product of two thin matrices. The rank is their shared width. Each task starts with a fresh adapter. At its end we add the product to the old weights and remove the adapter. Evaluation rejects any remaining wrapper. The model receives token sequences alone. A domain index selects the data to score and never selects weights.

SOCA stores a summary of the directions that earlier inputs used. It reduces changes in those directions each time the model runs. Uniform SOCA assigns rank eight everywhere. Viterbi moves rank between layers using the current task's overlap with previous tasks and a cost for adjacent changes. The [derivation](SOCA_THEORY_AND_WHY_PEEL.md) explains the approximation.

| Setting | A | B |
|---|---|---|
| Model | 6 layers, width 128, FP32 | Qwen/Qwen2.5-0.5B, 24 layers, BF16 base, FP32 adapters |
| Seeds | 17, 29, 43, 71, 101 | 17, 29, 43 |
| Trainable parameters per task | 86,016 | 3,096,576 |
| Steps per task | 220 | 75 |
| Batch and length | 64 × 48 | 2 batches of 4 × 256 per step |
| Scored training targets per task | 619,520 | 153,000 |
| AdamW peak learning rate | 0.004 | 0.0003 |
| Saved directions per input | half its width | 192 of 896 |
| Calibration batches | 4 | 6 |

A starts with 180 shared steps on modular walks. The four skills in order are affine recurrence, XOR with a shift and popcount tags, stack operations and a dihedral group walk. All start with token 95. The actions and parameters still give clues about the dynamics. We score targets from position four onward, including random actions. Next-token loss alone cannot establish mastery of a skill.

B uses Lean proofs, GSM8K questions with solutions, then Python standard library code. It predicts the next token throughout packed blocks. The Python split uses top-level files for training and five subpackages for testing. File labels are part of the text. Results measure language modelling on these samples, without testing proof validity, maths accuracy or program execution.

### Checks that changed the comparison


* The synthetic generator used four distinct start tokens. The optional router also read six tokens before scoring earlier predictions. Both are gone. The group walk now uses right multiplication throughout. The old reflection commuted with rotation.

* With the old draws at seed 17, 353 affine and 124 XOR test rows out of 512 occurred in training. We reserve 512 unique test and 128 unique validation trajectories per task, then draw 2,048 training rows excluding both sets. Training rows may repeat.

* B uses 320 training items and 64 further items for validation, then 96 test items per domain. GSM8K uses the official test split. Packing stops at 256, 32 and 48 blocks respectively. The runner rejects identical items or packed sequences across splits. This cannot exclude near duplicates or overlap with Qwen pretraining.

* Every arm resets to the same base and uses the same index arrays, training targets, calibration examples, steps and optimiser settings per seed. All run the same preview, curvature and loss-gradient passes. The verdict records split and index hashes. We check both the rank budget and actual trainable size.

* Total computation differs. Projection, random basis generation, the EWC penalty and rank selection cost different amounts. The random control rotates the basis and preserves the shrinkage spectrum of its own evolving sketch at uniform rank. After trajectories diverge it need not share the primary arm's spectrum or rank schedule.

* Elastic weight consolidation (EWC) discourages weight movement using a diagonal curvature estimate. Each task contributes a product of normalised activation and output-gradient second moments. Multiplying their separate sums added cross-task terms. We now sum the products, anchor at the latest merge and use the training loss mask. This is a factored approximation.

* We merge in FP32 and round the sum once to the base dtype. Cosines use the actual stored changes. We also removed a fallback that awarded full retention when sequential gain was nonpositive. The [evaluation plan](PROTOCOL.md) specifies selection and thresholds.

## Reproduction

Use CPython 3.12.16, PyTorch 2.15.0+cu132, NumPy 2.5.5, Transformers 5.24.0 and PyArrow 26.0.1. GPU runs require Linux, CUDA, NVML, nvidia-smi and an external host_resource_guard.py that exports ALETHEIA_RESOURCE_GUARD_ACTIVE. The guard must support the flags in the wrapper. Set HOST_RESOURCE_GUARD and SOCA_PYTHON to the guard and Python executable if the defaults differ.

The offline cache under ~/.cache/huggingface/hub must contain the following snapshots. The script names the exact parquet files. No model or corpus ships here.

| Repository | Revision |
|---|---|
| Qwen/Qwen2.5-0.5B | 060db6499f32faf8b98477b0a26969ef7d8b9987 |
| project-numina/NuminaMath-LEAN | 51fa67f1f647ae1ecd81eef9f19306aa8a7b3a94 |
| openai/gsm8k | 740312add88f781978c0658806c59bc2815b9866 |

Run from this directory. The first checks read the published files. Run training in a copy because it replaces the verdict and traces. The wrapper waits up to 900 seconds for the heavy pool, requires 10 GiB available host memory and an idle GPU, and checks device memory after the child exits.

```bash
set -e
sha256sum -c SHA256SUMS
python3 -I -B verify_results.py
for flags in '-I -B' '-I -O -B' '-I -B -W error'; do
  python3 $flags verify_soca_exact_q.py | cmp - receipts/exact_q.txt
done
export SOCA_PYTHON="${SOCA_PYTHON:-$HOME/.venvs/aletheia-gpu/bin/python3}"
CUDA_VISIBLE_DEVICES="" "$SOCA_PYTHON" -I -B test_soca.py
work=$(mktemp -d)
cp -R . "$work/"
cd "$work"
./run_guarded.sh --track A
./run_guarded.sh --track B --include-ablations
./run_guarded.sh --probe --track A
./run_guarded.sh --probe --track B
python3 -I -B verify_results.py
```

The rational verifier produced 47 passes, including five fault checks, with empty stderr in all modes. Its stdout SHA-256 was `74fcc8ec56202923e1c73254e0a264837d57162a59834f773e3b683256793678`. GPU timing, power and optimisation can vary across runs. The manifest authenticates the stored bytes only against the supplied hashes.
