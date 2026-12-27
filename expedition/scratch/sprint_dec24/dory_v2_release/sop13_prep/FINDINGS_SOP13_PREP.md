# Dory 2.0 4B release preparation

Prep directory: `$HOME/Projects/expedition/scratch/sprint_dec24/dory_v2_release/sop13_prep/`.
Bundle directories: `$HOME/hf-releases/dory-2.0-4b-spheremap-v2/{tier1_ane_sm86,tier2_cuda_metal_ih4}/`.

- [GPU launcher](./run_eval_dory_v2_gpu.sh), [evaluation harness](./eval_dory_v2_nvml.py), [packed loader](./dory_spheremap.py), and [CPU tests](./test_eval_dory_v2_cpu.py).
- [Tier 1 draft](./README_tier1_draft.md) and [Tier 2 draft](./README_tier2_draft.md) passed strict `apros` at 0/0. Receipts: [Tier 1](./apros_tier1.log) and [Tier 2](./apros_tier2.log).
- The canonical [draft audit](./publish_draft_audit.log) passed for both bundles. Weight files are mode `0644`, with SHA-256 values and gate status in the [checklist](./SOP13_PREFLIGHT_CHECKLIST.md).
- R4 receipts [`-I -B`](./r4_I_B.json), [`-I -O -B`](./r4_I_O_B.json), and [`-I -B -W error`](./r4_I_B_Werror.json) are byte-identical with `TRITON_DEFAULT_FP_FUSION=1`. SHA-256 `7d7eb98cf886c634a6f8ea3f0d879175bd9655cfe2f6a69cde78c2d752d06e6a`.
- Dory prep contains zero weights or bytecode. The wider workspace has 40 pre-existing `.safetensors` files outside Dory prep.
- Live RTX 3080 measurements and PI sign-off remain pending. The live run writes `eval_nvml_receipt.json` in each bundle and a tier-prefixed copy in the prep directory.

Run the live evaluation when GPU use is authorised.

```bash
env -u CUDA_VISIBLE_DEVICES "$HOME/Projects/expedition/scratch/sprint_dec24/dory_v2_release/sop13_prep/run_eval_dory_v2_gpu.sh" --live
```

Seal both local bundles after the GPU run.

```bash
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/Projects/expedition/scratch/sprint_dec24/dory_v2_release/sop13_prep/finalize_sop13_cards.py"
```
