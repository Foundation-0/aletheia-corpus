# Theta-200M Hyperspherical Shell + Fisher/BlockH4 Unlock Brief (2026-12-08)

Load profile: `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (STRICT `H4` PERMANENT: **0 Claude** on WSP/Theta).

## Context
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PORTAL_SCOUT_DEC08_REPORT.md` (Portal 3 `weightspacelabs/theta` + `U-1` unlock).

## Tasks (`U-1`, CPU/local, `host_resource_guard.py` if >1 GiB)
1. Clone/inspect `weightspacelabs/theta` (MIT license) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/theta-shell-probe/` (or `/tmp` -> copy verified study scripts/results into `studies/theta-shell-probe/`). Respect `WEIGHTS=0` in git! Stage any downloaded HF weights ONLY in `$HOME/.cache` or `/tmp`, NEVER in `expedition/`.
2. Reproduce/test the `U-1` hypothesis on `theta-200M` (`eval-zoo-vit-cifar10` or small MLP/ViT task):
   - Compare unconstrained latent Adam vs. $S^{127}(\sqrt{128})$ hyperspherical shell vs. **Fisher / `BlockH4`-prewhitened + $S^{127}$ shell** (`Caelis` Cayley/Riemannian retraction).
   - Measure exact MSE, negative-$R^2$ tail count, `bf16` vs `fp32` delta cancellation (`dec(z)-dec(z0)`), and downstream task accuracy/loss.
3. Also verify the 3 `SOP-23` MIT code defects (`EncodedModel` 150% RAM copy, 8 bare `assert`s, `O(L*N)` `_unslice`) cleanly in `studies/theta-shell-probe/FINDINGS.md` (do NOT open 3rd-party upstream PR without PI sign-off per `SOP-23`!).
4. Enforce `R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s), `audit-check PASS`, and Law 4 honest tagging.
5. Final turn: `post_message` (`<=8L` / `<=1500 B` `[done]` with `FINDINGS.md` path, SHA-256, and exact `U-1` metrics) + `swarm_wait`.
