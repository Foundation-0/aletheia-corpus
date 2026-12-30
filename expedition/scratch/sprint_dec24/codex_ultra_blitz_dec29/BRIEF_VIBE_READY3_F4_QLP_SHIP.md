# Live Prior-Art Audit, Pure-Init Lean Packaging & PR Ship: F4 Hermitian Grassl Upper Bounds (`Foundation-0/quotient-lp-bounds`)

## Verified Artifacts Already on Disk
- Workdir: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/vibe_ready3_f4_hermitian_metacyclic_sieve`
- Read `READY3_F4_EXTENDED_REPORT.md` (13.4 KB), `f4_hermitian_full_hits.json`, and `f4_full_hits_verify.py` (passes 3x R4, 363 exact rational Farkas certificates, 112 improved cells / 127 exclusions vs pinned `pinned_gf4_grassl.csv`).
- **BRAID WITH ALREADY-COMPILED PURE-INIT LEAN:** `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike05_corecert_v2_tier1/CoreCertKernelV2/K11a.lean` ALREADY proves in pure-`Init` Lean 4.37.1 the norm-one classification ($q \in \{2,3,4\}$) and the $\mathbb{F}_4$ Hermitian bounds $N \le 3M/4$, $5M/8$, and $(1/2 + 2^{-m-1})M$!

## Mission (Strict Law-4 Live Prior-Art Check + Pure-Init Lean + Ship to `Foundation-0/quotient-lp-bounds`)
1. **Live Grassl `codetables.de` Prior-Art Check (CRITICAL — Law 4!):**
   - Query live `codetables.de` (e.g. `https://www.codetables.de/BKLC/BKLC.php?q=4&n=<n>&k=<k>` via `curl`/`urllib`) for ALL 6 strict Hermitian-cut wins (`[191,10]_4`, `[195,10]_4`, `[98,16]_4`, `[116,7]_4`, `[143,13]_4`, `[196,7]_4`) AND a representative sample / full check of the 121 ordinary Delsarte LP hits against `pinned_gf4_grassl.csv`!
   - Also check `Foundation-0/quotient-lp-bounds` (`main` + open PRs `#45-#49`) so we do not duplicate or misclassify any existing bound.
   - Separate EVERY result honestly:
     - **`N1` LIVE STRICT UNCONDITIONAL IMPROVEMENTS** (strictly beating live 2026 `codetables.de` `d_UB` unconditionally!),
     - **`N1` LIVE EXTENSION-LICENSED IMPROVEMENTS** (strictly beating live `codetables.de` under explicit extension license, clearly stated as conditional!),
     - **`N0` / STALE-PINNED MATCHES** (if live `codetables.de` already tightened a cell beyond `pinned_gf4_grassl.csv`, report it transparently — NEVER overclaim!).
2. **Standalone Zero-Float 3x R4 Verifier + Pure-Init Lean 4.37.1 Package (`--pool lean`):**
   - Ensure `f4_full_hits_verify.py` (or clean standalone `verify_f4_hermitian_bounds.py`) verifies all exact Farkas certificates in zero-float `int`/`Fraction` with zero bare `assert`s under 3x R4 (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout).
   - Include a clean standalone pure-`Init` Lean 4.37.1 module `F4HermitianBounds.lean` (adapting the proved norm-one & Hermitian cardinality bounds from `K11a.lean` + certifying the exact Farkas positivity lemma and landmark unconditional certificates `[191,10]_4` and `[195,10]_4`), verified with `lake build && leanchecker --fresh F4HermitianBounds` RC=0 under `flock` on `$HOME/.cache/aletheia-pools/lean.lock`.
3. **Stage, `apros`-Gate & Open PR on `Foundation-0/quotient-lp-bounds`:**
   - Clone `Foundation-0/quotient-lp-bounds` into `$HOME/.cache/pr_stage/qlp_f4_hermitian` (NEVER `/tmp`), create branch `feat/f4-hermitian-delsarte-bounds`, place clean files in `f4_hermitian_bounds/` (ZERO `.lake/`, `lake-manifest.json`, `*.olean`, `__pycache__`, `*.log`).
   - Generate `SHA256SUMS` (`sha256sum -c SHA256SUMS` RC=0).
   - Gate `README.md`, PR title, and PR body via `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` (`0/0` failures/warnings; zero em dashes, zero `@`-mentions, zero internal IDs/host paths/model names; end PR body with plain automated-workflow note).
   - Re-verify 3x R4 + `leanchecker --fresh` in a fresh verify clone of the pushed commit, open PR via `gh pr create`, delete `$HOME/.cache/pr_stage/qlp_f4_hermitian`, and write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/vibe_ready3_f4_hermitian_metacyclic_sieve/QLP_F4_HERMITIAN_PR_RECEIPT.md`.
