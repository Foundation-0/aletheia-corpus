# Publish `ahrazzle/Spark-X2.6-4B-SphereMap-v2-CUDA-Metal-IH4` to Public Hugging Face (`SOP-13` + `apros 0/0`)

Blinded cross-family audit (`BLINDED_AUDIT_VERDICT_R2.md`) returned **`AUDIT_VERDICT: PASS_TIER2_HOLD_TIER1`**. PI explicitly authorized public HF upload for verified post-Dory frontier models (`Spark-X2.6-4B` Tier 2 ONLY — do **NOT** publish Tier 1 `tier1_ane_sm86/`!).

## Step 1: Read Mandatory Skills & Proven Dory Reference First
1. Read ALL THREE skill files before executing any HF command or writing the card:
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md`
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/hf-cli/SKILL.md`
2. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory_v2_release/sop13_prep/` (especially `PUBLISH_HF_DORY_V2.log` and the Dory Tier 2 `README.md` under `$HOME/hf-releases/`) to reuse the exact proven `publish_hf_artifact.sh` invocation, YAML frontmatter conventions, and `ahrazzle` HF collection slugs!

## Step 2: Prepare `$HOME/hf-releases/spark-x2.6-4b-spheremap-v2/tier2_cuda_metal_ih4/`
1. Fix file permissions: `chmod 644 "$HOME/hf-releases/spark-x2.6-4b-spheremap-v2/tier2_cuda_metal_ih4/model.safetensors"`.
2. Write **`README.md`** inside `$HOME/hf-releases/spark-x2.6-4b-spheremap-v2/tier2_cuda_metal_ih4/` following `aletheia-hf-publish` + `apros` strictly:
   - **YAML frontmatter:**
     - `license: apache-2.0`
     - `base_model: XHToken/Spark-X2.6-4B`
     - `base_model_relation: quantized`
     - `pipeline_tag: text-generation`
     - `tags: [quantized, spheremap, ih-4, 4-bit, spark, pytorch, safetensors]`
   - **Prose style (`apros`):** Raz's plain, direct, mathematically precise voice — **ZERO em-dashes**, **ZERO stock intros**, **ZERO internal IDs** (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `LPI-*`), **ZERO `/home/` paths**, **ZERO internal model/agent names**. Include `> Automated posting by agentic team with human oversight.` once at the bottom of `README.md`.
   - **Exact verified numbers (verbatim from `eval_nvml_receipt.json` & `BLINDED_AUDIT_VERDICT_R2.md`):**
     - Upstream: `XHToken/Spark-X2.6-4B` @ pinned commit `12ccdad6047e5a42fc84915b73ec854b50b6cba5`, `Apache-2.0`, `4,112,079,360` params (`7.659 GiB` BF16).
     - Quantized payload: `2,354,754,560` bytes (`2.193 GiB`, `3.49x` compression): `180` W4 linear matrices with `IH-4` rotated 64-element blocks (all `180` W4 matrices within `22.341-22.367 dB` SQNR; overall mean SQNR `22.47 dB` including tied W8 embeddings/head), `36` sigmoid head gates & norms kept in BF16.
     - Quality vs BF16 streaming reference (244 predictions, 8-token logit chunks): `PPL 42.17` vs `40.26` (`+4.75%`), `84.02%` Top-1 exact token match, `KL 0.0715`, `Logit RMSE 0.519`, `0` NaN/Inf, math and code greedy samples byte-identical to BF16, prose coherent.
     - Live RTX 3080 Laptop GPU telemetry (uncontrolled laptop readings, CUDA only; Metal and ANE remain unverified): `125.09 tok/s` prefill (`2.72x` vs BF16 `45.96`), `9.96 tok/s` decode (`2.82x` vs BF16 `3.53`), `2,333 MiB` peak allocated VRAM (`2,877 MiB` board peak vs `5,880 / 6,423 MiB` BF16), `78.03 W` average NVML board power (`nvml_avg_power_w`), `7.86 J/tok` (`energy_j_per_tok`, `26.4%` lower than BF16 `10.68 J/tok`), `0.1273 tok/J` (`energy_tok_per_j`), `0.1047 Wh` (`energy_wh_run` over three 16-token greedy runs including prefill; explicit uncontrolled-laptop thermal/display/boost disclaimer!).
     - Honest scope & usage notes: requires `transformers==4.57.1` (upstream custom `modeling_spark.py` / `configuration_spark.py` + `spark_spheremap.py` included), explain cleanly how to load and run inference with `spark_spheremap.py`, and note honestly why only the rotated `IH-4` tier is published (unrotated `down_proj` in the companion LUT4 tier dropped to `17.97 dB` at layer 35 and `+62.13%` PPL, so that variant was held back).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict "$HOME/hf-releases/spark-x2.6-4b-spheremap-v2/tier2_cuda_metal_ih4/README.md"` -> MUST return **`0/0 PASS`** before regenerating `SHA256SUMS` or uploading!
3. Regenerate `SHA256SUMS` inside `tier2_cuda_metal_ih4/` covering ALL files (excluding `SHA256SUMS` itself) and confirm `sha256sum -c SHA256SUMS` passes 100% (17/17 OK!).

## Step 3: Publish to Public Hugging Face & Verify Live Read-Back
1. Publish **`ahrazzle/Spark-X2.6-4B-SphereMap-v2-CUDA-Metal-IH4`** using the `aletheia-hf-publish` workflow (`publish_hf_artifact.sh` or `hf` CLI with `$HOME/.venvs/aletheia-gpu/bin/python -I -B`, NEVER `/usr/bin/python3`!).
2. Add the live model repo to the exact same `ahrazzle` HF collection(s) used for `ahrazzle/Dory-2.0-4B-SphereMap-v2-CUDA-Metal-IH4` (check via `PUBLISH_HF_DORY_V2.log`!).
3. Read back the live `README.md` from Hugging Face Hub and verify `verify_apros_gate.py --dupes --strict` returns **`0/0 PASS`** on the live published card!
4. Confirm `WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/spark_x26_v2_release/`.
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/spark_x26_v2_release/PUBLISH_HF_RECEIPT.md` (`<=20` lines) with: live HF URL, exact HF commit SHA, file count + `SHA256SUMS` pass, collection(s) added, and live `apros 0/0` confirmation.
