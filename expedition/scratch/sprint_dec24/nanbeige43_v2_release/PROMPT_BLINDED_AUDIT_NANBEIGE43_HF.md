You are performing an independent, blinded, read-only release audit of a staged public model release directory.

Target directory (READ-ONLY — do NOT modify any file in this directory or anywhere else):
`$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/tier2_cuda_metal_ih4`

Strict rules:
- Do NOT read raw weight blobs (`model.safetensors`) or raw tokenizer dumps (`tokenizer.json`, `tokenizer.model`) into your context; verify their integrity strictly via `sha256sum -c SHA256SUMS` and targeted Python metadata/header inspection only.
- Do NOT write any files to disk. Print your full structured audit report directly to stdout.
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) for any Python checks.

Audit checklist (execute EVERY check directly and report exact measured outputs):
1. **Integrity & Dry-Run Publish Gate:**
   - Run `cd "$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/tier2_cuda_metal_ih4" && sha256sum -c SHA256SUMS`.
   - Run `$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh --type model --repo ahrazzle/Nanbeige4.3-3B-SphereMap-v2-CUDA-Metal-IH4 --dir "$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/tier2_cuda_metal_ih4" --message "Dry-run audit" --sha256 a1dcaa194296acf7e15a30cc1287ba21ede2c13d6ff33fa7eb51ab14f120217f --dry-run`. Report exact exit code and any gate warnings/failures.
2. **Prose & Privacy Gate:**
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" "$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/tier2_cuda_metal_ih4/README.md" --dupes --strict`.
   - Check all non-binary text/code/JSON files (`.md`, `.py`, `.json` excluding `tokenizer.json`, `.txt`, `SHA256SUMS`) for: `/home/` paths, internal workflow tags (`Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `LPI-`, `AUDIT-`, `Wave-`, `Portal `, `CLAIMS-RULING`), secrets, or model/vendor/CLI names.
   - Check why `eval_r4_fused_receipt.json` is ~5.8 MB (inspect top-level keys and largest fields via Python — verify whether it is legitimate telemetry or accidentally embeds raw arrays/paths/bloat, and check whether keeping both `eval_nvml_receipt.json` and `eval_r4_fused_receipt.json` is clearly explained in `README.md` with zero contradiction).
3. **Numerical & Provenance Consistency (`README.md` vs Receipts & `config.json`):**
   - Cross-check EVERY headline number in `README.md` (tok/s, J/tok, W, VRAM, speedup, Layer-0 ms/J, chat PPL, Top-1, KL, Direct 4/5, Thinking 2/2, FP32 kernel parity, BF16 cosine, SHA-256 hashes, file size, parameter count, bpw, license, base_model) against `eval_r4_fused_receipt.json`, `eval_nvml_receipt.json`, `quant_manifest.json`, and `config.json`.
   - Verify `README.md` YAML frontmatter matches `LICENSE` and `NOTICE_UPSTREAM_LICENSE.txt` and upstream base model license.
   - Verify `README.md` includes:
     (a) full-repo `hf download ahrazzle/Nanbeige4.3-3B-SphereMap-v2-CUDA-Metal-IH4 --local-dir ...` (or explicit `config.json` fetch),
     (b) `### Energy Efficiency & Power Profile` labeled `Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)` AND the verbatim disclaimer: *"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."*,
     (c) honest scope & limitations (including BF16 near-zero cancellation note vs exact FP32 parity, laptop thermal caveats, and `eval_nvml_receipt.json` unfused baseline vs `eval_r4_fused_receipt.json` fused runtime).
4. **Runtime Code Audit (`nanbeige_spheremap.py`):**
   - Read `nanbeige_spheremap.py` completely and inspect for correctness bugs, shape/stride errors, Hadamard normalization/symmetry bugs, Triton kernel masking/bounds errors, bare `assert`s, hardcoded local paths, silent fallback traps, or `trust_remote_code`/dependency pitfalls.
   - Verify 3-mode Python compile/import/AST check (`-I -B`, `-I -O -B`, `-I -B -W error`) on CPU.

Output format (strictly structured at the end):
- `CRITICAL:` (blocking defects that must be fixed before public upload, or `0`)
- `MAJOR:` (substantive accuracy, consistency, or code issues, or `0`)
- `MINOR:` (optional polish items, or `0`)
- `VERDICT:` strictly `PASS` or `FAIL` (pass only if `CRITICAL == 0` and `MAJOR == 0`).
