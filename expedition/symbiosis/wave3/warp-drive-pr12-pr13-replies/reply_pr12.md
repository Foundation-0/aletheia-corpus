Thank you for the sharp adversarial review, @orda-aska — both findings were real catches and are now closed in commit `2300d9b` (`2300d9bad0f23ec168901c3d93bdd7c58faebba8`).

### Closed Findings

1. **Singleton (`n == 1`) Composed-Certificate Forgery (`check_composed_norm_triangle_exact`):**
   - Added an explicit `n == 1` exact-equality guard (`composed_sq == component_sq[0]`, raising `COMPOSED_SINGLETON_MISMATCH`) immediately after the Cauchy-Schwarz upper-bound check in `studies/expedition-gram-cert-upgrades/warp_drive_gram_cert_audit.py`.
   - Overstated singleton claims (`17`, `100` for true `16`) still reject with `COMPOSED_EXCEEDS_CS`; understated singleton claims (`0`, `1`, `15` for true `16`) now reject with `COMPOSED_SINGLETON_MISMATCH`; exact `16` passes.
   - Added `WARP_CERT_03A_singleton_forged_zero_rejected: true` to the audit witness output and added both direct `check_composed_norm_triangle_exact()` and full `verify_stack_hardened()` singleton forgery regression tests in `studies/expedition-gram-cert-upgrades/test_r5_warp_drive_gram_cert.py`.

2. **Inline Diff Comment (`warp_drive_gram_cert_audit.py:1626` — Standalone Certificate Reproducibility):**
   - Regenerated `studies/expedition-gram-cert-upgrades/warp_drive_gram_cert_certificate.json` directly from `python3 -I -B warp_drive_gram_cert_audit.py --standalone` (`live_clones_present: false`, zero floats) and updated `README.md` / `REPORT_R6_1_WARP_DRIVE_GRAM_CERT.md` so reviewers can reproduce the committed JSON byte-for-byte directly from this PR tree alone.

### Verification Receipts (`2300d9b`)

- **4-mode isolated R4 standalone parity** (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`):
  - `warp_drive_gram_cert_audit.py --standalone` matches `warp_drive_gram_cert_certificate.json` byte-for-byte: `9c40dd410564d677d01800a36cdeaab2eb9d8156efce52d8fcdb76c591d2ee76` (`certificate_sha256: d70e966bc8988760948671868e5c79af5b8ab5dabc362989dab01e9afd6887a0`, zero floats).
- **R5 test & mutation suite:** `test_r5_warp_drive_gram_cert.py` (`11/11` OK across all 4 isolated `-I` modes); `104/104` (`100.0%`) R5 mutants killed (`0` survivors).
- **Upstream test suite:** `PYTHONPATH=src:. python3 -B -W error -m unittest discover -s tests` — `Ran 58 tests — OK (skipped=1)`.
- **Zero `.github/workflows/` changes.**

Ready for re-review whenever convenient!
