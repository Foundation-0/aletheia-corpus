# Wave 2b scan — incomplete

Branch `refactor/weak-bsd-sniper-wave2b` at `7dea51c01b28a559f8e1422641a67d92a4abd5ec`; no new commit or patch was created. No source files were changed. Existing untracked `lake-manifest.json` was preserved.

Top five textual scan hits (module → consumer; module lines; textual names; exclusive modules/lines):
1. `BSD.RADCOM.Join.Part24` → `BSD.WeakBSD`; 1902; 3; 12467/1705418.
2. `BSD.RADCOM.C03.Casting.Fusion` → `BSD.RADCOM.C03.Casting.Assembly`; 236; 1; 38/7568.
3. `RankCircuits.XL.Fiber.Shades` → `RankCircuits.XL.Fiber.Bar`; 220; 0; 31/5683.
4. `HeckeWeil.Money.Driver` → `HeckeWeil.Money`; 276; 0; 17/3998.
5. `RankCircuits.Analytic.DES.Response` → `RankCircuits.Analytic.Step`; 254; 1; 19/3683.

All names have prefix `OAI.NumberTheory.`. The scan is a textual heuristic, not a Lean elaboration check. In particular it does not establish that exported declarations, typeclass instances, notation, or imported transitive modules are unused. The exclusive closure can include protected paths and is not a deletion list. `Fusion.pattern` depends on `series` and substantial fusion machinery; `DES.destruction` depends on its proof machinery. No mathematical elimination was verified.

`PATH="$HOME/.elan/bin:$PATH" scripts/check-imports.sh main` returned 0:
```text
Base commit 7dea51c01b28a559f8e1422641a67d92a4abd5ec
14071 project modules, 1933988 lines, 74002329 bytes
Current proof
14071 project modules, 1933988 lines, 74002329 bytes
All tracked project modules are reachable. Proof terms were not checked.
```
Delta: 0 modules, 0 lines, 0 bytes. Build, axiom and diff leak gates were not run; no qualifying change exists. Exclusion overlap for modified source files: 0. Full scan: `/tmp/sniper_scan_wave2b.txt`; script: `/tmp/sniper_scan.py`.
