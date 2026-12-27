# Stage + Kernels#52 Receipt

Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4 (staging: tier2_cuda_metal_ih4, NOT uploaded live; dry-run only pending cross-family blinded audit).

- README.md authored from primary receipts only; `verify_apros_gate.py --dupes --strict`: **0 failures / 0 warnings**.
- YAML frontmatter: `license: apache-2.0` + `license_link` (Gemma license page), `base_model: google/gemma-4-E4B-it` — verified against LICENSE (Apache-2.0 text) and NOTICE_UPSTREAM_LICENSE.txt, per the fail-closed gemma-4 rule.
- SHA256SUMS regenerated over all 13 files (excl. itself); `sha256sum -c`: **13/13 OK**.
- `publish_hf_artifact.sh --dry-run`: all gates PASS (ROOT_CONFIG, LICENSE, README_FETCH, NO_PYCACHE, LEAK_SCAN, INTERNAL_IDS, SHA256SUMS, SHA256SUMS_COMPLETE 13 entries, SHA256 model e018cda0…); **DRY_RUN_COMPLETE=PASS** repo=ahrazzle/Gemma-4-E4B-it-SphereMap-v2-CUDA-Metal-IH4.
- Kernels#52 comment drafted at civ_strike3_lut4_inversion/KERNELS52_SOP25_RESOLUTION.md; local gate **0/0**; posted (footer NOT duplicated, thread already carries it 4x).
- Live comment: https://github.com/Moissanite-Labs/kernels/issues/52#issuecomment-8110456423 — fetched back, byte-identical to local file, live gate **0 failures / 0 warnings**.
