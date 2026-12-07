# Assignment: Concurrent Blinded Audit (`SOP-11b`) — `ahrazzle/SiliGoedel-V3` Public HF Release

## Target Live Release
- **HF Repo:** `https://huggingface.co/ahrazzle/SiliGoedel-V3 @ 6a5cb137fc23332ff6c94de4404e359f45a9c267` (`[PRE-AUDIT / LIVE-PREVIEW]`)
- **Staging Dir:** `$HOME/hf-releases/SiliGoedel-V3` (verify exact path from receipt!)
- **Release Receipt:** `$HOME/Projects/expedition/scratch/SILIGOEDEL_HF_RELEASE_RECEIPT.md` (`sha256: b9166f6c...`)

## Hard Rules (`SOP-11`, `SOP-11b`, `SOP-13`, `SOP-24`, `H4`, `profiles/council-router.md`)
1. **HARD `H4` ZERO CLAUDE & QUOTA ROUTING:** Use strictly non-Claude native external CLIs via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:
   - Auditor 1: `qwen` CLI -> `qwen4-max` (freshly reset! `--max-session-turns 36 --max-wall-time 900`, `<=500L` slices)
   - Auditor 2: `$HOME/.local/bin/vibe` CLI -> `mistral-large-4-0` (`--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only, 0 bash)
   - Fallback if either hits a transient limit: `muse` (`muse-wonder-full-1.0`) or `commandcode` (`deepseek-v4-pro`, upgraded tier!). **BAN `opencode-go`, `grok`, and `claude` (`H4`).**
   - **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names in external auditor prompts!
2. **Single Ephemeral Text/Code Snapshot (Exclude Multi-GB Binary Weights!):**
   - Copy ONLY non-weight text/JSON/Python/MD/SHA256SUMS files (NO `.slqw`/`.safetensors` multi-GB binaries!) from `$HOME/hf-releases/SiliGoedel-V3` into `$HOME/.cache/aletheia-snaps/siligoedel_r1_audit/`.
   - Audit thoroughly for:
     - **Model Card (`README.md`) & `SOP-13`/`SOP-24` (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.gemini/config/skills/apros/SKILL.md` (`<=120L` slices) and verify natural Raz voice, zero stock hype, **ZERO internal IDs** (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#45xx`, `#65xx`), **ZERO host paths**, **ZERO secrets**, pure Apache-2.0 attribution (`NuminaMath-LEAN`, CC-BY-SA excluded), exact consistency between every table number in `README.md` and the JSON receipts (NLL `1.0358 -> 1.3523 -> 1.0595`, `3/6` Lean `4.36.0`, `7.9215 GiB` archive, `7.2335 GiB` peak VRAM, `5.11-5.45 tok/s`, NVML `66.7-77.2 W`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`).
     - **Inference & Verification Scripts:** Correctness, security (`O_NOFOLLOW`/bounds/finite guards/no arbitrary pickle/eval), `3x -I` determinism, accurate VRAM/RAM math, `SHA256SUMS` parity with live HF `6a5cb137...` (`17/17` files + `3/3` LFS SHA-256).
   - Delete snapshot completely post-verdict (`chmod -R u+w`, `rm -rf`, `rmdir`, verify `SNAP_GONE=1`).
3. **Host Verification (`$0` CPU Only — Do NOT load 7.9 GiB weights into GPU!):**
   - Independently verify `publish_hf_artifact.sh` / `audit-check --safety-scan --include-host-hygiene` on `README.md` + scripts + JSONs (skip raw `tokenizer.json`/`vocab.json` per Rule 11!), `3x -I` on verify script, and `hf` API file/SHA parity against live `ahrazzle/SiliGoedel-V3 @ 6a5cb137`.
4. **Conditional Live Stamp (`SOP-11b`):**
   - **IF `P0 == 0` AND `P1 == 0` ACROSS BOTH BLINDED AUDITORS + HOST CHECKS:** Update the status banner on `ahrazzle/SiliGoedel-V3` `README.md` from `[PRE-AUDIT / LIVE-PREVIEW]` to **`[BLINDED PASS]`** (preserving `apros` prose & `SHA256SUMS` resync via `hf` CLI / `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`) and record the new live HF commit SHA!
   - **IF `P0 > 0` OR `P1 > 0`:** Leave `[PRE-AUDIT / LIVE-PREVIEW]` and list exact `P0`/`P1` findings for immediate hotfix!
5. **Report & Clean Handoff:**
   - Write full report to `$HOME/Projects/expedition/verification/reports/AUDIT_SILIGOEDEL_V3_R1_DEC05.md` and raw critiques to `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SILIGOEDEL_V3_R1_CRITIQUES.md` (`audit-check PASS`), append verdict to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, `PASS` or `HOLD`, `P0|P1|P2` per auditor, live HF commit SHA if stamped, `SNAP_GONE=1`, report path + SHA-256) AND call `swarm_wait` in the same turn.
