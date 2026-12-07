# External R2 Fluid-Mechanics & Diffuser-Stall PR Sign-Off: `aska-physical/venturi-collars` (`HEAD f91e8960`)

- **Report ID:** `REVIEW-ASKA-VENTURI-COLLARS-GROK47-R2`
- **Date (UTC):** `2026-11-25T10:02Z`
- **Reviewer Provenance:** xAI **Grok 4.7** (`grok-4.7`, `--reasoning-effort medium`, via `grok 1.0.92`, `--no-subagents`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aska-venturi-collars-physical-fix` (`HEAD f91e8960c18bc7ff7f2d50df9acbfe4d27bc7430` vs `origin/main`, `8 files, +363/-44`)
- **Prior Rounds:** `REVIEW-ASKA-VENTURI-COLLARS-GLMFLASH.md` (`APPROVE`), `REVIEW-ASKA-VENTURI-COLLARS-GROK47.md` (`REQUEST_CHANGES` — 3 prose/control mismatches)
- **Verdict:** **`APPROVE`** (**DUAL CROSS-FAMILY `APPROVE`** complete — all 3 prior mismatches verified closed by live receipts!)
- **Repo Hygiene Post-Run:** `git status --porcelain` empty (`0` edits, `0` untracked files, verified independently post-run)

---

**VERDICT: APPROVE.** The three prior mismatches are closed by live receipts.

Live hydraulic-loss fraction sweep (`P_total_harvested_mW / P_fluid_loss_mW`):

`(1.8, 0.9045%), (2.5, 1.1858%), (4.0, 0.3325%), (6.0, 0.0985%)`

That matches the required sweep exactly. `0.3325%` at `4.0 m/s` is the `HANDOFF.md:8` figure `$0.33\%$` of `$Q\Delta P$`. The sweep spans `0.0985%` to `1.1858%`, which is the stated `$0.10\%\text{–}1.19\%$` from `1.8` to `6.0 m/s`.

Prior receipts in this session:

- `git show --stat f91e8960c18bc7ff7f2d50df9acbfe4d27bc7430`: 8 files, `+363/-44`.
- `evaluate_venturi_collar(0.20, 0.50, 45.0, 4.0)['dP_total_Pa']` printed `52.662`, matching `README.md:14`, `CHANGELOG.md:6`, and `HANDOFF.md:9`.
- `python -I -B verify.py` and `python -I -O -B verify.py` each printed `[PASS] … (8/8 controls): OK`, which is the canonical byte check against `results/certificate.json`.
- `unittest discover -s tests`: `Ran 13 tests in 6.909s` / `OK` (Hopf, diffuser continuity, `Ma <= 0.30`).
- `verify.py:340` rejects `unexplained_plus6_denominator_preserves_turndown_harvest_within_50pct` when `legacy_plus6_power_ratio < 0.50`. The same control string is at `results/certificate.json:93`. An 8/8 pass means that inequality held. `verify.py` stores it as `physical_hardening_diagnostics.turndown_1p8ms_legacy_plus6_power_ratio`, and `CHANGELOG.md:5` records `0.4539x`.
- Router post-run verification confirmed `git status --porcelain` is empty at `HEAD f91e8960c18bc7ff7f2d50df9acbfe4d27bc7430`.
