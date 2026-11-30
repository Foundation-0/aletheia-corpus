### SiliGemma-3.0 Live Release (`google/gemma-4-E4B-it`, `.slgb v4` Bare-Metal `sm_86`)

- **Hugging Face Release (`Standard-Stack Release`):** [`ahrazzle/SiliGemma-3.0`](https://huggingface.co/ahrazzle/SiliGemma-3.0) (`commit/eb8dabfd5d85eec4e47b48a56f5db4b94781531b`, `trackDownloads: true`, `9/9 SHA256SUMS` + root `config.json` + receipt)
- **Flagship Collection:** [`ahrazzle/siliquant-flagships`](https://huggingface.co/collections/ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008) (`6` items)
- **Primary Weight Artifact:** `gemma4_e4b_farkas_v4.slgb` (`3,042,551,676 B`, SHA-256 `6cab2be2f0a6280e0b693a7edaa65e09a92502bb9ee1f5eb7f19a25a69886dd5`, `344` live linears = `226` at `4.5 bpw` + `118` at `8.5 bpw`, `305,561,600` `SECDED(72,64)` words)
- **Companion PR:** [`Moissanite-Labs/siligemma#7`](https://github.com/Moissanite-Labs/siligemma/pull/7) (`3/3` CI + CodeQL green; also resolves `#6`)

| Configuration | `WT2` (`\n`, `12,240` tok) NLL / PPL | `GSM8K` (`11,701` tok) NLL | Passkey (`N=40`, `1K/2K`) | `ARC-Easy` (`N=64`) | `B=1` / `B=16` (`T=128`, RTX 3080 Laptop) | `128K` Static Arena |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `google/gemma-4-E4B-it` BF16 | `4.8152` / `123.37` | `2.3646` | Anchor | `96.88%` (`62/64`) | Reference | N/A |
| `SiliGemma-3.0` (`BF16-KV`) | `4.8166` / `123.54` (`+0.0014`) | `2.3686` (`+0.0039`) | `100.00%` (`40/40`) | `95.31%` (`61/64`) | `72.38` / `458.89 tok/s` | `4,994.31 MiB` |
| `SiliGemma-3.0` (`3bK/3bV`-KV, `5.22x`) | `4.8444` / `127.03` (`+0.0293`) | `2.4120` (`+0.0474`) | `100.00%` (`40/40`) | `95.31%` (`61/64`) | `68.31` / `400.10 tok/s` | `3,322.14 MiB` |

- **Runtime Integrity & Disclosures:** `0` clean `SECDED(72,64)` errors, `27/27` live multi-step IRIS, 4-bit/8-bit SEC + live DED rollback PASS, zero-spill `sm_86` SASS (`57`/`50`/`50` kernels, `<= 48` regs, `0` `LDL`/`STL`), `0 B` dynamic VRAM delta over `1,000` steps. Laptop power/energy figures are withheld from GitHub pending a controlled rerun (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`).
