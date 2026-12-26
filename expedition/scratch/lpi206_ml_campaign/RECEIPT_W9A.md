# W9-A · LPI-210 · Peel 2 · 2026-12-20
[Report](SOP27_WHY_PEEL_W9A_CAUSAL_SPLIT_AND_NUMBERLINE.md) · [JSON](w9a_results.json) · [Probe](scripts/probe_w9a_causal_opposition_and_numberline.py)
Guarded CPU-only offline R4 PASS. Wall times include the guard.
- `-I -B` 33.585 s
- `-I -O -B` 39.729 s
- `-I -B -W error` 36.136 s

All three 11,372,133-byte files matched by cmp. AST bare asserts = 0.
JSON SHA-256 `d1de4bc5307049102870d1433b8b531db4d073add9f434528337f7ac7c7d9cde`
Script SHA-256 `f73fb0330fbcc8c920e9d00815e73dabf3609419ec24a4e58ff8d090f69f4cc9`
Seed 2100901. 500 item permutations. Verified 105,914 upper and two-sided p pairs, weights, cell means and changes.
W8-A native pair deltas agree within 1.13 × 10⁻¹⁵. All framed feedback coefficients match exactly.
Native split 7/7, cancel off 3/7, matched 5/7, no response 4/7. Mean split survives every edit.
D1 Euclidean log1p ρ 0.9063–0.9374 across 15 model–frame cells, each p = 1/501.
D1 Procrustes R² 0.8591–0.9589 over 21 pair–frame cells, each p = 1/501.
Hone has variable target counts on D2/D3. Number tails use the W8-A native reference basis.
The probe checks the pinned W8-A sibling script and JSON. Reproduce from the campaign directory.

```bash
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
for flags in "-I -B" "-I -O -B" "-I -B -W error"; do
  python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 -- "$HOME/.venvs/aletheia-gpu/bin/python3" $flags scripts/probe_w9a_causal_opposition_and_numberline.py || exit 1
  sha256sum w9a_results.json
done
```
