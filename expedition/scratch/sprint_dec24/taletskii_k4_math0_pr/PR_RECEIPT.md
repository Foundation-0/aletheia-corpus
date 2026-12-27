# PR Receipt: Taletskii k = 4 Connected Potential Refutation

**PR:** https://github.com/Foundation-0/math0/pull/363
**Commit:** `4d4f313bcfb65eb5a06b506ff641894de6258e50`
**Branch:** `taletskii-k4-connected-potential-refutation` from `origin/main`

## Fixes Applied (R2 audit: 0 critical, 0 major, 2 minor)

- **D6 residual** (FINDINGS.md lines 12-14): Replaced "Best connected S = 0 test that is not 4-regular: D4/i = 0.95706110... (n = 108). Longer versions tend to 0.957061108... < 1." with "The largest nonregular ratio in the displayed table occurs at n = 108, with D4/i = 0.957061105... Longer chains give strictly larger ratios through m = 40 and converge to 0.957061108682... < 1."
- **R2-N1** (PROOF_FULL_K4_TALETSKII.md line 322): Replaced ambiguous Phi>1 threshold wording with explicit identification that sqrt(8) = 2.8284... applies to the S = -6 chains C_m, while at S = 0, Phi = (D4/i)^2 makes Phi>1 equivalent to D4>i.

No theorem, numerical certificate, or verifier logic was altered. Decimal count preserved at 48 (41 proof + 7 findings).

## Verification

- **3x R4 stdout SHA-256:** `14a9d9c3850c67bbea2de5eff8186a934a064a3e9ec7efa9dcef6331c16792d7` (identical across `-I -B`, `-I -O -B`, `-I -B -W error`; exit 0, empty stderr, zero bare asserts)
- **SHA256SUMS:** 4 files (README.md, FINDINGS.md, PROOF_FULL_K4_TALETSKII.md, verify_taletskii_k4_full.py), `sha256sum -c` passes 100%
- **Hygiene:** zero /home/ paths, zero secrets, zero __pycache__, zero vendor/model names, zero internal workflow IDs

## apros Gate (--dupes --strict)

- **README.md:** 0 failure(s), 0 warning(s)
- **Live PR body (read-back):** 0 failure(s), 0 warning(s)
