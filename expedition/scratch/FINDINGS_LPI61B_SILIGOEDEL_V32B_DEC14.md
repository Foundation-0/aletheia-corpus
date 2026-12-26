# EXP-LPI61B-V32B Findings: SiliGoedel-V3.2 Masked-Loss Causal Resolution (Dec 14)

- **Verdict:** **`GO`** (`GO_SHIP_V32_MASKED_LORA_SCHMITT`) — masking `K=1` LoRA KL+CE loss strictly to assistant proof tokens (`masked_token_fraction = 0.495209`, `0` prompt leaks, `100%` non-empty spans) eliminated `#179`'s prefix re-echo and lifted `Pass@1` `8->19/80` (`p=0.00738525`, `+13/-2`) & `Pass@4` `20->37/80` (`p=7.629e-5`, `+18/-1`) with `0` axiom violations (`lean 4.36.0` + `leanchecker --fresh []`).
- **Live HF Release:** `https://huggingface.co/ahrazzle/SiliGoedel-V3.2` (rev `06726556b10be7b54156deba9d700dd6eeca2134`, `19/19` Hub SHA-256 verified, `trackDownloads=True`, added to `ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768`; private staging `ahrazzle/siligoedel-v3-2b-staging` deleted).
- **Companion Public PR:** `https://github.com/Moissanite-Labs/siliquant/pull/180` (commit `377757ef775256ff94694d2c099061658d171e69`, **12/12 CI GREEN**, `WEIGHTS=0`, `7/7` mutants killed).
- **Spend & Integrity:** `$3.1160` actual (`a100-large`, `4,487s`, cap `$3.50`; `0s`/`$0` canceled setup); `7.9215 GiB` `.slqw` (`max_lattice_rt_err=0.0`, cold reload `delta=0.0`).

| Arm (`test_eval_80`, `k=4`, `320` cand.) | `Pass@1` | `Pass@4` | `Verif/320` | `Loops` | `SEC_DECL` | `TAMPERED` | `TYPECHECK` | `SYNTAX` | `\ndef/\nprivate` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `SiliGoedel-V3` (`ef8dafdd`) | `8/80` | `20/80` | `30` | `21` | `11` | `154` | `93` | `28` | `191` |
| `SiliGoedel-V3.1` (`020dcc23`, anchor) | `8/80` | `20/80` | `30` | `15` | `11` | `154` | `97` | `24` | `191` |
| Unmasked `#179` (`4d55afda`, `NO_GO`) | `3/80` | `15/80` | `23` | `8` | `22` | `186` | `68` | `19` | `253` |
| `V3.2` Masked LoRA (ablation) | `19/80` | `37/80` | `73` | `5` | `3` | `145` | `77` | `16` | `94` |
| **`SiliGoedel-V3.2` LoRA+Schmitt (Shipped)** | **`19/80`** | **`37/80`** | **`73`** | **`4`** | **`3`** | **`145`** | **`79`** | **`14`** | **`94`** |

- **Surrogates & Schmitt:** Numina full NLL `1.0296` (< BF16 `1.0359`, KLD `0.06897`, `5.04x` ZS / `2.25x` LoRA vs V3); Numina masked `0.7539` (< `0.7635`, KLD `0.04469`); Pure-`Init` full `0.9350` (BF16 `0.9345`), masked `0.3524` (< `0.3656`, KLD `0.03839`, `-33.9%` vs ZS). Schmitt cuts loops `5->4` (`-20.0%` inc / `-73.3%` vs V3.1, `0/73` FP, `592` tok saved); `p1..p6` `2/6` (bit-exact across LoRA & Schmitt).
- **10 Hz A100 NVML (`UNCONTROLLED_CLOUD_BOARD_ONLY_NOT_CLAIMED`):** V3 `328.59 W, 2.9064 J/tok, 0.3441 tok/J, 73.53 Wh`; V3.1 `319.38 W, 2.8308 J/tok, 0.3533 tok/J, 71.23 Wh`; V3.2 LoRA `327.49 W, 2.5424 J/tok, 0.3933 tok/J, 72.14 Wh`; V3.2 LoRA+Schmitt `326.00 W, 2.5517 J/tok, 0.3919 tok/J, 71.99 Wh`. *Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).*
