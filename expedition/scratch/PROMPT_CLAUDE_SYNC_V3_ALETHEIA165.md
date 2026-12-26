ALETHEIA-SCOPE: systems

# Fast Sync: Option A v3 (`15/15 PASS`, `LPI-113`) -> `Foundation-0/aletheia#165` + Local Ledgers + Bedrock K-15 Cleanup

Execute this fast, bounded engineering sync cleanly (**ZERO** internal IDs/host paths/vendor names/`Co-Authored-By` in public PR/comments; **ZERO** `lake build`s; use `apros` voice from `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`; clean up temp clone under `$HOME/.cache/aletheia-work/`).

1. **Fast-Forward Sync Option A v3 to `Foundation-0/aletheia#165`:**
   - Read installed v3 files:
     - `$HOME/.gemini/config/plugins/aletheia-research/scripts/breakthrough_autopeel_check.py`
     - `$HOME/.gemini/config/plugins/aletheia-research/tests/test_breakthrough_autopeel.py`
   - Clone `https://github.com/Foundation-0/aletheia.git` into `$HOME/.cache/aletheia-work/aletheia_pr165_v3`, check out `feat/auto-sop27-breakthrough-peel-and-pdf-gate` (PR `#165`, head `fa83d74f`).
   - Mirror BOTH files identically into `adapters/antigravity/aletheia-research/` (verify exact byte-for-byte `sha256sum` parity with installed copies).
   - Run `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_breakthrough_autopeel.py` (`15/15 PASS` x3), run `tests/run_all.py` (confirm all OK, `PYCACHE=0`), and run `$HOME/.local/bin/aletheia audit-check` on both files.
   - Commit (author `Ahraz Arifuddin <shahid@askaconsult.com>`, no `Co-Authored-By`), push fast-forward to `feat/auto-sop27-breakthrough-peel-and-pdf-gate`, post a crisp `apros` comment on `Foundation-0/aletheia#165` (`--body-file - <<'EOF'`), and `rm -rf "$HOME/.cache/aletheia-work/aletheia_pr165_v3"`.
2. **Update Local Ledgers (`cartography/`):**
   - Append concise entries for `LPI-113` (Option A v3 writer-agnostic 3-layer second-order emergence engine + Options B & C), `LPI-114` (zero-gap `math0` + `ground0` capture wave), and `LPI-115` (`cameronfreer/vc-simpler` & `elliotglazer/astra-6-3-math` Vaught portals) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` and `LPI-113` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/KAIZEN_CHANGELOG.md`.
3. **Clear Bedrocked Depth-2/Depth-3 Receipt Aliases in `K-15` (Check First!):**
   - Inspect whether `portal_1337_dec16_wave/SOP27_WHY_PEEL_1337_DEC16_WAVE_EMERGENCE_D2.md` and `depth3_allm_and_tao_asymptotic/SOP27_WHY_PEEL_ALLM_AND_TAO_ASYMPTOTIC_D3.md` contain `<!-- SOP27-BEDROCK: STOP -->`.
   - For each one confirmed at bedrock, run `breakthrough_autopeel_check.py --mark-peeled <receipt_cid> --treatise <rel_path>` (`cerny_triff_emergence_d2` and `allm_and_tao_asymptotic_d3`). Do NOT touch `portal_freer_glazer` (its peel is running right now!).
   - Run `breakthrough_autopeel_check.py --scan --json` to confirm final `K-15` state.
4. **Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sync_v3_aletheia165_receipt.txt` (`<=20` lines) with: `PR_URL`, `COMMIT_SHA`, `MIRROR_SHA256`, `TESTS=15/15 x3 + run_all`, `AUDIT_CHECK=PASS`, `K15_SCAN`, and `CLEANUP_OK`.
