# LFM3-1.7B with fixed 4-bit codes

This study tests whether fitting group scales and lookup values brings a packed model closer to its BF16 teacher. It changes no integer codes. Forward KL measures the gap between their next-token distributions, in nats per target.

## Reproduction on the measurement host

Check the saved files with `sha256sum -c SHA256SUMS` before rerunning. The [plan](PROTOCOL.md) fixes the searches, tie rules and gates. The [positive beta check](DIAGNOSTIC.md) records the timing and scope of the extra comparison.

Use the native libraries and pinned snapshot in [preflight](results/preflight.json). The [input hashes](pins.json) identify Strike 18's cached A checkpoint and intervention tensors.

The [overlap scan](results/overlap.json) identifies the separate calibration and evaluation files. Strike 18 stored both files under `~/.cache/strike18-lfm3/`. Its sibling deliverable supplies `corpus.py` and the original fitting code to reproduce those inputs.

Run `bash run.sh all` from this directory. It uses the offline GPU environment and host guard, and checks GPU memory after each process. Intermediate tensors go under `~/hf-releases/.strike19-work/`. Rerunning replaces local measurements, logs and working tensors. The runner reads only the calibration file during fitting. It records the selected arms and hashes before evaluation.

Run `bash verify.sh` to repeat the CPU tests in normal, optimised and warnings-as-errors modes and rebuild the manifest. The tests compare the numerical kernels with small explicit calculations. The GPU results and per-window records supply the evidence on the full model.

## Interpretation

Each scale controls a group of 64 columns. Ridge regression fits changes with a penalty for large moves. All fits use four folds of 12 training windows. The 64-window forward keeps the original numerical shape. Only the assigned slices contribute to each objective. Separate windows never share a cache.

F1 uses gradients of the teacher-student gap. Causality lets us take just the same-position derivatives through convolution and attention. A gradient of the summed losses through an unrestricted causal network would include later predictions. Squared gradients give a sensitivity weight, which differs from the full expected Fisher matrix.

The second and third passes collect inputs from a frozen previous pass. Each compares two targets on windows 48 to 55. The teacher trajectory uses the teacher's own inputs. The local target applies its weights to student inputs. A separate forward measures each rounded fit.

For C1, the design for each code sums the rotated input coordinates assigned to that code, multiplied by the group scales. The normal equations retain interactions across groups and codes. They solve the real-valued surrogate before FP16 rounding. Validation includes the actual expansion and BF16 rounding.

The original LUT is a runtime constant. One global table replaces these 16 constants and adds zero checkpoint bytes. Separate tables use 153 rows of 16 FP16 values in sorted module order. Both decode and expansion read the active levels. A lookup changes memory traffic even when the floating-point operation count stays fixed.

The greedy metric compares all 16 generated tokens with the teacher. The two eight-prompt sets measure agreement on GSM8K and ARC-Challenge. They do not measure answer accuracy.

The original plan is preserved byte for byte in [the registration record](results/registration/PROTOCOL.txt). The formatted copy changes only paragraph breaks. The audit reads guard logs in the parent directory and saved tensors from the working directory. After a rerun, use the isolated Python interpreter to run `audit.py` again if needed. The CPU tests can replay the saved results without any model weights.

After the quality checks pass, run `bash bench.sh` to serialise the selected scale tensors outside the project, compare cold logits and measure three alternating pairs of cached decode runs. Both models use the unmodified Gaussian runtime from the earlier experiment. The learned-table arms use the dynamic lookup in `lut4.py` during evaluation. The two paths have the same floating-point operation count.

The [runtime measurements](results/parity.json) use the median paired rate and direct NVML board power. Idle and display load, temperature and dynamic power limits can affect the readings. The comparison tests parity on one laptop GPU.

The report treats the instruction to withhold staging on falsification as a separate check after quality and runtime. The local staging script enforces it. No script publishes a model.
