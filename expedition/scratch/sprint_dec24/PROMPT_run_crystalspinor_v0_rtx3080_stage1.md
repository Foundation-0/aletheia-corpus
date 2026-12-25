Execute the preregistered **RTX 3080 Laptop GPU (`8 GiB` VRAM) Stage-1 Benchmark** for our clean-slate post-Transformer architecture **`CrystalSpinor-0`** (`815,304` params, `0` RMSNorm / `0` LayerNorm / `0` RoPE, rational stereographic lift $\Phi_{\mathrm{stereo}}$, division-free `PCS-WY`, undamped `Causal O(1) Ewald`, and `IsometricExitHead`).

### Mandatory Pre-Read (Do FIRST)
1. `$HOME/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/FINDINGS.md`
2. `$HOME/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/BENCHMARK_PROTOCOL.md`
3. `$HOME/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/crystalspinor_model.py`
4. `$HOME/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/verify_crystalspinor_invariants.py`

### Required Protocol Upgrades BEFORE Running GPU (From Round 3 & Kaizen Delta-15)
1. **Sticking-Floor & Digital-Register Nulls (`R_stick`):** Add a diagnostic check in the Stage-1 runner / `BENCHMARK_PROTOCOL.md` verifying that strict `Q1.15` / `W4A8` rounding does NOT create an artificial sticking-floor dead zone $R_{\mathrm{stick}}(q) = \lfloor 1/(2(1-q)) \rfloor$ acting as hidden LSB memory on the contracting arms (compare truncate vs round-to-nearest on `Q1.15` eval + report max/median quantization residual vs `1/2 LSB`).
2. **Moving-Field Framing for Arm `A4` ($\lambda_{\mathrm{Lyap}}$-matched `gamma=0`):** Explicitly document in the protocol and report that `gamma=0` traps nothing under a moving field $H(t)=s'(t)$ (`zero_precession_moving_field`), so `A4` isolates dynamic-field phase mixing vs non-zero precession ($\gamma \neq 0$) at matched contraction rate.

### Strict GPU & Host Guard Discipline (`K-06`, 1-Pass GPU Budget)
1. **Exclusive GPU Wrap:** Run ALL GPU scripts through:
   `PYTORCH_ALLOC_CONF=expandable_segments:True python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B <script>`
2. **Single-Pass Budget (`<= 12 min` total GPU wall-clock):** Keep the 4 parameter-matched arms (`<0.6%` param delta: `A1 CrystalSpinor-0`, `A2 Local-LLG`, `A3 Looped-TF + RoPE`, `A4 lambda_Lyap-matched gamma=0`) × 3 matched seeds (`0, 1, 2`) across all 3 preregistered tasks:
   - **T1:** Byte-level LM (`1x -> 4x` length extrapolation, real byte text corpus available locally or clean deterministic synthetic/WikiText-2 byte split — document exact dataset & SHA-256!)
   - **T2:** `4x` OOD associative recall + adversarial decoy rejection
   - **T3:** Modular arithmetic / parity (`K=4 -> 12` loop extrapolation) + post-training `W4A8` & strict `Q1.15` quantization eval (both round-to-nearest and truncation to test `R_stick`!)
3. **Honest Evaluation of ALL 5 Hard Kill Gates (`G1..G5`):**
   - **G1:** Q1.15 loss `> 2 pp` or `> 0.05 bpb`
   - **G2:** `4x` recall `< 85%` or decoy `> 15%`
   - **G3:** `1x` ID tax `> 0.15 bpb` or losing to RoPE Looped-TF at `4x`
   - **G4:** $\lambda_{\text{Lyap}}$-matched `gamma=0` tying within `1.5 pp`
   - **G5:** `K=8..12` degrading `> 3 pp`
   **NEVER move goalposts or cherry-pick seeds!** Report the exact raw per-seed numbers, mean ± std, wall-clock throughput, peak VRAM (`<= 6.8 GiB`), real RTX 3080 NVML power/energy, and honest `PROMOTE_TO_STAGE2` / `PARTIAL_WITH_DIAGNOSIS` / `KILLED` verdict!
4. **Teardown Hygiene:** Flush `STAGE1_VERDICT.json` BEFORE teardown, ensure `torch.cuda.memory_allocated() == 0` and final `nvidia-smi < 50 MiB` with `0` compute processes, and keep **ZERO** weight checkpoints (`.pt`/`.safetensors`) inside `$HOME/Projects/expedition/` (delete any temp checkpoints after eval or store outside `expedition/`).

### Deliverables
- `$HOME/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/run_stage1_rtx3080.py`
- `$HOME/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/STAGE1_VERDICT.json`
- `$HOME/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/CRYSTALSPINOR_V0_STAGE1_REPORT.md`
- Updated `SHA256SUMS` (`sha256sum -c SHA256SUMS` `OK`)
- Crisp receipt (`<=35L`) at `$HOME/Projects/expedition/scratch/sprint_dec24/CRYSTALSPINOR_V0_STAGE1_RECEIPT.md` with exact 4-arm × 3-seed table, `G1..G5` pass/fail verdicts, `R_stick` truncate-vs-round result, NVML telemetry, and final GPU VRAM (`0 B`).
