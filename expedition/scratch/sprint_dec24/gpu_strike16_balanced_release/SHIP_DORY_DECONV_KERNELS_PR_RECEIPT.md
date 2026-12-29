# Ship Dory Deconv Companion Study PR Receipt

- PR: https://github.com/Moissanite-Labs/kernels/pull/79 (OPEN, 1 PR for head branch, 0 duplicates)
- Commit: `fb32bab67868582af02b00de56dae2c921a0fb97` (author `shahid arifuddin <shahid@askaconsult.com>`, 0 `Co-Authored-By` trailers)
- Target dir: `studies/dory-v4-lut4-multiband-deconv/` (93 files, 0 weight/cache/pyc/DS_Store files)
- SHA256SUMS staged: 92/92 OK; archive: 92/92 OK (`git archive HEAD <target_dir>`)
- R4 tests staged: 18/18 OK in `-I -B`, `-I -O -B`, `-I -B -W error` (RC=0 each)
- R4 tests archive: 18/18 OK in all 3 modes (RC=0 each), 0 skips, 0 bare asserts
- Full recursive leak grep (staged dir): `0` hits for `/home/`, `shahid`, `GPU_STRIKE`, `STRIKE`, `LPI-`, `SOP-`, `EXP-Q`, `EXP-`, `Track S`, `KG-`, `CS-`, `AUDIT-`, `#45xx`, `K-1`..`K-4`, em dash, secret patterns
- Live HF deconv: https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv @ `4a4e9c32`, `model.safetensors` SHA-256 `56d8fee78a570a02758e66d3978837b986f4b8322e0fc94b54b28ec5b1fb0ef1`
- Live HF baseline: https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4 @ `38d42c50`, exact `0 B` weight delta
- Apros `--dupes --strict`: staged README `0/0`, `M1_MAX_CROSSVAL_DIRECTIVE.md` `0/0`, staged PR body `0/0`, live PR body `0/0`, staged & live issue comment `0/0`
- CI / CodeQL: 25/25 SUCCESS (CodeQL `SUCCESS`, `Analyze (actions/python)` pass, all GitHub Actions matrices pass)
- Issue comment: https://github.com/Moissanite-Labs/kernels/issues/52#issuecomment-8165425605 (orda-aska M1 Max directive pointer)
- `ship_work/` deletion: confirmed removed
