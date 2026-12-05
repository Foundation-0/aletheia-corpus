# Mission: Update Compute Credits Ledger (`COMPUTE_CREDITS.md`) + Verify HF Jobs/Spaces Capabilities (`$0` Spend)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` AND read `$HOME/.agents/skills/hf-cli/SKILL.md` first.
HARD RULE: **ZERO spend (`$0.00`)** — inspection & ledger updates ONLY! Do NOT launch any Modal or HF paid job yet!

## Tasks
1. **Verify Access & Available Novel Primitives (`$0` RO commands):**
   - Run `hf auth whoami` (via `$HOME/.venvs/aletheia-gpu/bin/hf` or `hf` in PATH — check `which hf`), inspect `hf jobs --help` / `hf jobs hardware` (or available GPU flavors/pricing) and `hf buckets --help` if supported.
   - Verify `modal` CLI / profile (`ahraz-arifuddin`) is authenticated (`modal profile current`, `modal app list` -> confirm `0` stray running apps!).
2. **Update `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md` (`SOP-7`):**
   - Update **Modal (`ahraz-arifuddin`):** **`$212.00` remaining** (refilled `2026-12-04`).
   - Add **Hugging Face (`ahrazzle`):** **`$150.00` credits** (added `2026-12-04`, same authenticated `ahrazzle` account).
   - Codify PI's explicit **Novel-Use-Only Allocation Policy**:
     - **BAN:** Routine LLM chat/completion inference or anything already covered by flat-rate/ZDR/Meta/Baseten/Nebius/local.
     - **APPROVED NOVEL USES — Modal (`$212`):** (a) HALO Dec-13 Flagship #1 elastic `gVisor` Lean `4.36.0` `Oracle-Lock` pools + `Gemma-4-31B-it` `J_q-CISPO` + `T1` (`Hodge-Curl+D^3+DetReduce-TSD+Plant Ca2+/JerkBrake`); (b) Multi-container parallel Lean `4.36` compilation/fuzzing (`openai/math#family-381`, `Goedel-Prover-V3`, `math0`/`aletheia`); (c) Multi-seed `K=1` LoRA / `PostTrain-KN` / `SiliLoop` `BF16` (`L3`/`L4`+`P437`) bursts & `OptiFab` 3D FDTD photonics (`G^3` bends).
     - **APPROVED NOVEL USES — Hugging Face (`$150`):** (a) Datacenter Hub-native `hf jobs` weight surgery/quantization pipelines (`0` local disk/download latency, pushing straight to `ahrazzle/...`, e.g., `SiliGoedel-V3` `7.40 GiB` 8GB formal prover, `SiliQwen-4` v2 / `SLQW4PLE` sweeps); (b) Persistent GPU/ZeroGPU interactive **HF Spaces** showcases (HALO Dec-13 live red-team / `Proof-Carrying Loom` + `Exo-MDE CST` demo, live `SiliQwen-4`/`TokenPage` `Bayt al-Hikma` explorer); (c) HF Buckets for `100+ GiB` Hessians/calibration caches/RL trajectories.
   - Keep urgent note on **Meta (`~$93.37`, expires `2026-12-09 15:00 PST`)** prominent at the top!
3. **Update `cartography/EXPERIMENTATION_QUEUE.md` & `verification/AUDIT_LOG.md` (`SOP-12`):**
   - Append concise timestamped note recording the `$212` Modal + `$150` HF novel-use allocation rule and the concrete high-ROI novel tracks unlocked.
   - Run `audit-check --safety-scan` on `COMPUTE_CREDITS.md` (confirm `0` secrets/host paths).

## Output
Post `<=8L / <=1,500 B` `[done]` summary to `@coordinator` with `COMPUTE_CREDITS.md` SHA-256, `hf jobs` / `modal` auth & `0` stray-app check, and top novel GPU flavors available, then `swarm_wait`.
