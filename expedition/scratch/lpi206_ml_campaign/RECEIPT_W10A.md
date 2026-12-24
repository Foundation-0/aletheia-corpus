# W10-A · LPI-210 · Peel 3 · 2026-12-20
[Report](SOP27_WHY_PEEL_W10A_SPECTRAL_LAPLACIAN.md) · [JSON](w10a_results.json) · [Probe](scripts/probe_w10a_spectral_laplacian_peel.py)

Guarded offline CPU R4 PASS. Completed wall times include guard startup.
- `-I -B` 28.464 s
- `-I -O -B` 30.197 s
- `-I -B -W error` 28.117 s after retrying a temporary-storage quota failure

All three 21,989,577-byte outputs matched by cmp. AST bare asserts = 0.
JSON SHA-256 `4465f2b59e2294da070b7247c10986962bed6385970a616ac115082e9c322a68`
Probe SHA-256 `848b8025c1659c3c1dd3c183cfacc7aa600edd31705dd3567b0bac3ed6bb3fa3`
Seed 2101001 + N for 500 permutations. Checked 327,464 p summaries, PC residuals, ratios, changes and weighted means.
W9-A Input D1 native log1p ρ reproduced exactly. Maximum cross-family R² error < 2.312 × 10⁻⁷.
Raw digit cross-family R² 0.813055–0.988737, all p = 1/501. Native middle D1→A10 maximum 0.636850.
Strict topology split fails. Hone splits six weekday names. Both calendar abbreviations tested.

Run in the campaign directory with pinned W8-A and W9-A siblings.
```bash
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 -- "$HOME/.venvs/aletheia-gpu/bin/python3" $flags scripts/probe_w10a_spectral_laplacian_peel.py || exit 1
  sha256sum w10a_results.json
done
```
