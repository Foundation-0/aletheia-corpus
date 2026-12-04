# Live NVIDIA Brev (`$100`) Capability Probe & Non-Commodity HALO Plan (`2026-12-03`)

- **Credential Pointer:** `$HOME/Documents/aletheia/setup/chabi/brev.txt` (decoded strictly in-memory via `utf-8-sig` in Python; **ZERO** secret bytes, token prefixes, or `$HOME/.brev/credentials.json` contents logged, printed, or stored).
- **CLI Binary & Active Org:** Official NVIDIA Brev CLI **`v0.6.337`** installed user-locally at `$HOME/.local/bin/brev` (`0` `sudo`). Logged in via `brev login --api-key <REDACTED> --org-id org-3MyopfBqwL8fPVGMJ6QyK2tQ6bf` (`rc=0`, `"API key saved for org aska"`; CLI stderr note: `--org-id` is deprecated and resolved automatically from the API key). Verified via `brev org ls`: active org **`* aska`** (`org-3MyopfBqwL8fPVGMJ6QyK2tQ6bf`).
- **Hard Spend & Instance Audit:** `brev ls --all --json`, `brev ls instances --json`, `brev ls nodes --json`, `brev ls --all`, and `brev secrets ls` confirm **`0` instances created, `0` running (`workspaces: null`), `0` secrets stored, and `$0.00` spent**. *(CLI `v0.6.337` has no `balance`/`billing` command — only `brev redeem`; monitor the `$100` credit balance in the Brev web console Billing/Credits section.)*
- **Policy Guardrail (`#6036` / `#6037` / `#6071`):** Strictly **`$0` commodity LLM inference** on Brev `$100` — all commodity synthesis/audits stay on Tier-0 free ZDR (`opencode/hy4-flash-free`, `hermes solar-mini4.5`) and Tier-1 flat-rate subscriptions (`gemini-4-neon-xhigh`, `hermes tencent/hy4`, `qwen4-max`, `deepseek-v4-pro`, `grok-4.7`, `mistral-large-4-0`).

---

## 1. Live Read-Only GPU & CPU Catalog (`brev search`, `2026-12-03`)

Read-only queries (`brev search gpu --json`, `brev search cpu --json`) returned **`332` GPU SKUs** across **`9` providers** (`gcp` 183, `shadeform` 58, `aws` 50, `nebius` 15, `lambda-labs` 12, `crusoe` 9, `oci` 3, `launchpad` 1, `sfcompute` 1) / **`15` clouds**, plus **`274` CPU SKUs** (`x86_64` 227, `arm64` 47; from `$0.0385/hr` ARM64 / `$0.0494/hr` x86_64).

### 1.1 `B200` / `GB200` / `B300` Negative Probe (`Law-4` Honesty Check)

- `brev search gpu --gpu-name B200 --json`, `--gpu-name GB200 --json`, `--gpu-name B300 --json`, and `--gpu-name Blackwell --json` all returned **`[]` (`0` SKUs)** in org `aska` at probe time (`2026-12-03`).
- While NVIDIA Brev's public docs list `B200` (`192 GB`/`180 GB` HBM3e) in the High Performance catalog, no `B200`/`GB200`/`B300` inventory was exposed to live `brev search` at probe time. Re-poll `brev search gpu --gpu-name B200` (or check Brev console availability) before scheduling `B200`-only runs, and rely immediately on Brev's live **`RTX PRO Server 6000`** (`96 GB` Blackwell) + **`H200`** / **`H100`** + Nebius `$25` **`B300`**.

### 1.2 Live High-Value Blackwell & Hopper GPU SKUs (`brev search gpu --json`)

*(Feature flags: `S=1` Stoppable disk-persistent, `R=1` Rebootable, `P=1` Flex-Ports firewall control.)*

| GPU Family | Count & VRAM | Arch / Cap | Live Rate (`$/hr`) | Provider / Cloud | Instance Type (`brev create --type`) | Flags (`S/R/P`) & HALO Gate Fit |
|---|---:|---|---:|---|---|---|
| **`RTX PRO Server 6000`** | `1x` (`96 GB`) | `x86_64` (`cap=0` meta; Blackwell) | **`$4.0357`** – `$6.3219` | `aws` (`g7e.2/4/8xlarge`) | `g7e.2xlarge` (`8 vCPU, 64G`) | **`S=1 R=1 P=1`** — **HALO `RTX 6000 PRO` tier (`YES`)** |
| **`RTX PRO Server 6000`** | `2x` (`192 GB`) / `4x` (`384 GB`) / `8x` (`768 GB`) | `x86_64` (Blackwell Server) | **`$9.9433`** / **`$19.8866`** / **`$39.7732`** | `aws` (`g7e.12/24/48xlarge`) | `g7e.12xlarge` / `24xlarge` / `48xlarge` | **`S=1 R=1 P=1`** — Multi-GPU Blackwell Server |
| **`RTX PRO 4500`** | `1x` (`32 GB`) .. `8x` (`256 GB`) | `x86_64` (Blackwell) | **`$3.0240`** .. `$34.2159` | `aws` (`g7.*`) | `g7.2xlarge` .. `g7.48xlarge` | `S=1 R=1 P=1` — Non-HALO `32 GB` Blackwell |
| **`RTX5090`** | `1x` (`32 GB`) / `2x` (`64 GB`) / `4x` (`128 GB`) | `x86_64` (`cap=10` `sm_120`) | **`$0.7800`** / `$1.5600` / `$3.1200` | `shadeform` / `excesssupply` | `excesssupply_RTX5090{,x2,x4}` | `S=0 R=0 P=0` — Non-HALO `sm_120` cheap `ncu`/FP4 dry-run |
| **`H200` SXM** | `1x` (`141 GB`) | `x86_64` (`cap=9`) | **`$6.4800`** | `nebius` | `gpu-h200-sxm.1gpu-16vcpu-200gb` | **`S=1`** (`50–2560G` disk) — **HALO `H200` tier (`YES`)** |
| **`H200`** | `8x` (`1128 GB`) | `x86_64` (`cap=9`) | **`$41.7600`** | `shadeform` / `excesssupply` | `excesssupply_H200x8` | `S=0 R=0 P=0` (`$5.22/GPU-hr`) — **HALO `8x H200` (`YES`)** |
| **`H100`** | `1x` (`80 GB`) | `x86_64` (`cap=9`) | **`$3.9600`** | `shadeform` / `scaleway` | `scaleway_H100` | `S=0 R=0 P=0` — Cheapest `1x H100` (**HALO `YES`**) |
| **`H100` PCIe / SXM5** | `1x` (`80 GB`) | `x86_64` (`cap=9`) | **`$4.5480`** / `$5.8680` | `lambda-labs` | `gpu_1x_h100_pcie` / `sxm5` | `R=1` — **HALO `H100` tier (`YES`)** |
| **`H100` SXM** | `1x` (`80 GB`) | `x86_64` (`cap=9`) | **`$5.4000`** | `nebius` | `gpu-h100-sxm.1gpu-16vcpu-200gb` | **`S=1`** (`50–2560G` disk) — Stoppable `1x H100` |
| **`H100`** | `1x` (`80 GB`) | `x86_64` (`cap=9`) | `$7.1880` | `shadeform` / `paperspace` | `paperspace_H100` | `S=0 R=0 P=0` — **HALO `H100` tier (`YES`)** |
| **`H100` SXM5** | `4x` (`320 GB`) | `x86_64` (`cap=9`) | **`$22.5120`** | `lambda-labs` | `gpu_4x_h100_sxm5` | `R=1` (`104 vCPU, 900G RAM`) — **HALO `4x H100` (`YES`)** |
| **`H100` IB / SXM** | `8x` (`592–640 GB`) | `x86_64` (`cap=9`, `oci` `-`) | **`$24.9900`** – `$43.2000` | `sfcompute` / `crusoe` / `hyperstack` / `oci` / `excesssupply` / `nebius` | `h100.ib`, `h100-80gb-sxm-ib.8x` (`S=1 P=1`), `hyperstack_H100x8_NVLINK`, ... | `crusoe` `$26.4960/hr` has **`S=1 P=1`** (`640 GB`) |
| **`GH200` SXM** | `1x` (`96 GB`) | **`arm64`** (`cap=9`) | `$3.3600` | `launchpad` | `dmz.gh200x1.sxm` | `S=0` — **Excluded by HALO `x86_64` gate** |
| **`L40S` / `RTX6000Ada` / `A100`** | `48 GB` / `48 GB` / `80 GB` | `x86_64` (`cap=8.9`/`8`) | `$1.1760` / `$0.8880` / `$1.6800`+ | `massedcompute`, `hyperstack`, `aws`, `crusoe`, `nebius` | e.g. `g6e.xlarge`, `hyperstack_A100_80G` | Utility / non-HALO fallback |

*(Read-only `brev create probe-dryrun --dry-run -g H200` confirmed live selection of `dmz.gh200x1.sxm`, `gpu-h200-sxm.1gpu-16vcpu-200gb`, `excesssupply_H200x8` with zero provisioning.)*

---

## 2. Platform Capabilities: Launchables, Root SSH, CUDA & Nsight Compute (`ncu`)

- **Privileged Root SSH & Container Perf Counters:** `brev shell`, `brev exec`, `brev copy`, and Docker Compose mode (`brev create --mode compose` / `brev launch`) expose full VM SSH and `privileged: true` + `user: root` GPU containers (NVIDIA `nsight-streamer-ncu` pattern with `nvcr.io/nvidia/devtools/nsight-streamer-ncu` + `brev port-forward`). This bypasses serverless container perf-counter restrictions (`ERR_NVGPUCTRPERM`) so **`ncu`**, **`nsys`**, **`ptxas`**, and **`cuobjdump --dump-sass`** run natively on live Hopper and Blackwell silicon.
- **Stoppable State & Flex-Ports (`S=1`, `P=1`):** `aws g7e` (`RTX PRO Server 6000`, `10–16384 GB` disk), `nebius` (`H200`/`H100`, `50–2560 GB` disk), and `crusoe` (`8x H100`, `P=1`) preserve disk/caches across stop-start cycles and expose configurable ports (`brev ports`) for persistent Dec-13 services.
- **Reproducible Brev Launchables:** `brev launch <id> [--explain|--local]` + `brev secrets` bind clean `docker-compose` / startup scripts (`--startup-script @setup.sh`) so HALO judges/team members can replay exact `x86_64` Hopper/Blackwell runs deterministically.

---

## 3. Top Rare, Non-Commodity Uses of NVIDIA Brev `$100` for HALO Dec 13

| Priority | Budget | Target SKUs | Unique Non-Commodity Capability & Exact HALO / Expedition Payoff |
|---|---:|---|---|
| **1. `ncu` + PTX/SASS Silicon Gate (`holoemit` & `wc-opti` R06)** | **`$30`** | `RTX5090` (`$0.78/hr` pre-flight `sm_120`), `RTX PRO Server 6000` (`$4.04/hr`), `H200` (`$6.48/hr`), `B200` *(if console/re-poll opens)* | **Privileged `ncu` + `ptxas` + `cuobjdump --dump-sass`:** **(a)** Live Hopper/Blackwell `make test-silicon` (`LDL=0`/`STL=0`, register cap) for `holoemit` (`compileToPTX_end_to_end_sound`, `24` Pure-`Init` Lean thms); **(b)** Hardware counter verification (DRAM/L2 hit rate, tensor/FP4/MXFP8 stalls, `<=48` regs, `0` spill) for **`wc-opti` R06** kernels: **`D^*`**, **`gauge_free_bilinear`**, **`SIH-Col`**, **`BW_16^int`**, and **`U_64`**. |
| **2. Persistent Stoppable *Proof-Carrying Loom* Host + Launchable** | **`$45`** | `g7e.2xlarge` (`RTX PRO Server 6000` `96 GB`, `$4.04/hr`, `~11` hrs) or `nebius` `H200` (`141 GB`, `$6.48/hr`, `~7` hrs), `S=1` | **Stateful persistent `x86_64` HALO node (`R580+`/`cu130`/`whitehalo==1.3.0`):** Keep HF weights (`Qwen3-14B`/`Gemma-4-26B-A4B`/`Gemma-4-31B`/`Muse-Glimmer-30B`), Lean/kernel toolchains, and live *Proof-Carrying Loom* cockpit tunnels (`brev port-forward`) warm across Dec 10–13 sprints without cold image rebuilds; export a reproducible **Brev Launchable** (`brev launch`). |
| **3. Multi-GPU Burst & `B200` Console Contingency** | **`$25`** | `4x H100 SXM5` (`$22.51/hr`), `8x H100 IB` (`$24.99–$26.50/hr`), `4x g7e` (`$19.89/hr`), or `B200` (if unlocked) | Standby burst capacity strictly if Modal/Nebius queues bottleneck during Dec-13 final multi-seed/long-context HALO verification sweeps or if `B200` becomes available in Brev console. |
