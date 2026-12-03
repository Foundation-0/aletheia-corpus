# External Fluid-Mechanics & Diffuser-Stall PR Review Report: `aska-physical/venturi-collars` (`HEAD bfc252b2`)

- **Report ID:** `REVIEW-ASKA-VENTURI-COLLARS-GROK47`
- **Date (UTC):** `2026-11-25T09:46Z`
- **Reviewer Provenance:** xAI **Grok 4.7** (`grok-4.7`, `--reasoning-effort medium`, via `grok 1.0.92`, `--no-subagents`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aska-venturi-collars-physical-fix` (`HEAD bfc252b20efbbd2a20cef295fd2d974b3cf3b793` vs `origin/main @ 73e1c7de`, `8 files, +363/-44`)
- **Cross-Family Companion Review:** `REVIEW-ASKA-VENTURI-COLLARS-GLMFLASH.md` (`APPROVE`, flagged the same `52.56` vs `52.662 Pa` doc drift)
- **Verdict:** **`REQUEST_CHANGES`** (All fluid/Hopf/diffuser-$C^0$/Mach-gate physics 100% verified; 3 crisp prose/control-predicate mismatches to fix in a 2-minute R2)
- **Repo Hygiene Post-Run:** `git status --porcelain` empty (`0` edits, `0` untracked files)

---

**REQUEST_CHANGES.** The solver math at `bfc252b` is sound and matches the Hopf, diffuser-K, continuity, area-ratio, and Mach receipts. Three published numbers do not match the live solver: the `45°` baffle pressure, the blanket `< 0.5%` fluid-loss claim at turndown, and a must-fail control named “10%” that actually tests `50%`.

HEAD `bfc252b20efbbd2a20cef295fd2d974b3cf3b793` vs `origin/main` `73e1c7de` is 8 files, `+363/−44`. `unittest discover -s tests` ran 13 tests, OK. `verify.py` printed `8/8` controls. `run_verification()` matched `results/certificate.json` byte-for-byte (`PARITY True`). `git status --porcelain` was empty before and after.

## Hopf factor — passes

`supercritical_vel_factor` (`verify.py:162–176`) is

\[\sqrt{(U_t^2-U_c^2)/(U_c^2+U_{\mathrm{sat}}^2)}\]

with `U_sat_m_s = 0` by default, so it is \(\sqrt{(U_t/U_c)^2-1}\). Numerator and denominator are both \(\mathrm{m}^2/\mathrm{s}^2\). The old bare `+ 6.0` is gone. `U_sat = sqrt(6)` still reproduces that legacy term. Tip amplitude is `min(4.0 mm, 2.6 mm · vel_factor)` (`verify.py:248–249`). \(U_c\) is the pre-existing reduced-velocity estimate `0.95 * sqrt(D/(ρ W L³))` (`verify.py:229`).

Live `evaluate_venturi_collar(0.20, 0.64, 7°, U)`:

| \(U\) (m/s) | \(U_t\) | Ma | tip (mm) | \(P\) (mW) |
|---:|---:|---:|---:|---:|
| 1.8 | 2.812 | 0.00819 | 1.991 | 0.2291 |
| 2.5 | 3.906 | 0.01138 | 3.732 | 0.8048 |
| 4.0 | 6.250 | 0.01821 | 4.0 | 0.9244 |
| 6.0 | 9.375 | 0.02731 | 4.0 | 0.9244 |

Legacy power ratio at 1.8 m/s is \(U_c^2/(U_c^2+6) = 0.4539\) (`physical_hardening_diagnostics`). That restores \(0.1040 \to 0.2291\,\mathrm{mW}\) (\(2.203\times\)) and \(1.341 \to 1.991\,\mathrm{mm}\). At 4 and 6 m/s the 4.0 mm stop is already active, \(f = 5.32\,\mathrm{Hz}\) is structural, and power stays `0.9244 mW` (`11.55×` on an `0.08 mW` node). \(2.212\,\mathrm{Pa} < 6.0\,\mathrm{Pa}\) at 4 m/s.

## Diffuser loss — equation passes; one advertised pressure does not

`compute_venturi_loss_coeff` (`verify.py:110–159`) references \(K\) to duct dynamic pressure. \(\beta\) is an area ratio: \(U_t = U/\beta\) (`verify.py:202`). Diffuser area ratio is therefore

\[AR = A_{\mathrm{duct}}/A_{\mathrm{throat}} = 1/\beta\]

at `verify.py:136` (\(AR = 1.5625\) at \(\beta = 0.64\)). Using \(1/\beta^2\) would be the diameter-ratio mistake; that counterfactual returns \(K(7°) = 0.7834\), and the code returns `0.1608`.

Duct-referenced pieces:

- Contraction: \(0.04(AR^2-1)\) (`verify.py:137`).
- Idelchik wall friction: \(\zeta_{\mathrm{in}}=(f/(8\sin\theta))(1-1/AR^2)\) times \(q_{\mathrm{in}}/q_{\mathrm{duct}}=AR^2\) is \((f/(8\sin\theta))(AR^2-1)\) (`verify.py:138`, \(f=0.020\)).
- Expansion: \(\phi(AR-1)^2\) is \(\phi(1-1/AR)^2\,q_{\mathrm{in}}\) brought to the duct reference (`verify.py:158`).
- \(\phi_0=\min(1,\ 3.2\tan^{1.25}\theta)\), forced to 1 for \(\theta\ge 45°\) (`verify.py:140–143`). At \(45°\), \(\tan 45°=1\) so \(3.2\) is already capped and this branch adds no jump.
- Stall: \(2\theta_{\mathrm{stall}}=16/(AR-1)^{0.35}\), then \(\phi=\min(1,\phi_0(1+0.5\,\mathrm{excess}))\) (`verify.py:146–149`). At \(\beta=0.64\), \(2\theta_{\mathrm{stall}}\approx 19.6°\), so the \(7°\) design (included \(14°\)) is still attached.
- \(C_c=1\) for \(\theta\le 15°\), then linear to \(0.61\) at \(45°\) (`verify.py:152–156`).

Live \(K\) and \(\Delta P\) at \(4\,\mathrm{m/s}\), \(\beta=0.64\):

| \(\theta\) | \(K\) | \(\Delta P\) (Pa) |
|---:|---:|---:|
| 4.221° (numerical minimum) | 0.145563 | — |
| 4° | 0.1457 | 2.067 |
| 7° | 0.1608 | 2.212 |
| 15° | 0.3188 | 3.734 |
| 25° | 0.6998 | 7.403 |

Finite differences across 4°, 7°, 8°, 15°, 21.5°, 25°, and 45° are \(|\Delta K|\sim 10^{-8}\)–\(10^{-7}\) (roundoff). The model is \(C^0\). It is not \(C^1\): at 15° the slope steps from `0.0306` to `0.0485` per degree as \(C_c\) starts falling; at 45° it steps from `0.170` to `~0` once \(C_c\) and \(\phi\) are both saturated. \(\theta=0\) with \(\beta<1\) is rejected.

`β=0.50`, `45°`, `4 m/s` live result is **\(K=5.323\), \(\Delta P=52.662\,\mathrm{Pa}\), \(\mathrm{Ma}=0.02331\)**. README.md:14, CHANGELOG.md:6, and HANDOFF.md:9 all say **`52.56 Pa`**. The “over \(23\times\)” comparison with `2.212 Pa` still holds (`23.8×`), but the quoted pressure is not the solver output.

From 15° to 45°, full \(\phi\to 1\) and a falling \(C_c\) act together, so that band is a conservative closure. The \(7°\) design point has \(C_c=1\) and zero stall excess, so it is outside that band. The constants `3.2`, `1.25`, `16`, and `0.35` are fitted surrogates of Gibson/Idelchik and Kline–Reneau, not a digitized chart.

## Mach gate — passes

`A_SOUND_M_S = sqrt(1.4 · 287.05 · 293.15) = 343.231977… m/s` (`verify.py:21–26`), which rounds to the stated `343.232`. \(\rho=1.204\) sits `0.01%` under \(101325/(R T)=1.20412\). The guard is `Ma_throat = (U/β)/a <= 0.30` (`verify.py:202–206`), before a result dict is returned.

Design sweep Ma is `0.00819, 0.01138, 0.01821, 0.02731`. Exact `Ma=0.30` is accepted. One ulp above it raises `CheckFailure` (`throat Mach number 0.3000 exceeds…`). `β=0.05` at `6 m/s` gives \(U_t=120\), \(\mathrm{Ma}=0.3496\), and fails closed. Changelog/test text that says `0.350` is three-decimal rounding of `0.3496`.

## Must-fail controls and prose

All 8 controls return `rejected: true`. Ordering `K(4°)<K(7°)<K(15°)<K(25°)` and \(\Delta P(15°)=3.734 > 1.5\times 2.212\) both hold. First-law `P < 0.15 Q\Delta P` still holds at turndown (`0.2291` vs `0.15·25.33`).

These three published statements do not:

1. **`52.56 Pa`** in README.md:14, CHANGELOG.md:6, and HANDOFF.md:9. Live value is **`52.662 Pa`**.
2. **HANDOFF.md:8** places `< 0.5%` of \(Q\Delta P\) on the same verified architecture that now includes `0.229 mW` at `1.8 m/s`. That fraction is `0.9244/277.98 = 0.33%` at `4 m/s` and **`0.2291/25.33 = 0.90%` at `1.8 m/s`**.
3. **`verify.py:340`** names the \(+6\) control `…within_10pct` and sets `rejected` from `legacy_plus6_power_ratio < 0.50`. The live ratio is `0.4539`, and `tests/test_physical_hardening.py:138` correctly asserts `< 0.46`. A ratio of `0.49` (about a `2×` error, far outside 10%) would still satisfy `< 0.50`.

## Verdict

Request changes to the three prose/control mismatches above. No change is indicated to the Hopf deletion, the \(AR=1/\beta\) diffuser closure, the \(C^0\) regime boundaries, or the `Ma <= 0.30` gate.
