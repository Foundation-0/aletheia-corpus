# Worker Brief: `shipper-f0-wave2` — Ship `PR-F0-3a` (`Foundation-0/bayt-al-hikma`) & `PR-F0-3b` (`Foundation-0/point-charges`) (`SOP-14` / `SOP-15` / `SOP-16`)

## Mission & Strict Constraints
- **CPU-ONLY GITHUB PR PROMOTION (`SOP-14` / `SOP-15` / `SOP-16`).** NEVER touch GPU (`CUDA_VISIBLE_DEVICES=""`), PyTorch, multi-GB model weights, `epistemic_rag.sqlite`, or modify any `track-s*` files (read-only source only!).
- **HARD `NO-CLAUDE` RULE:** NEVER invoke Claude anywhere.
- **ZERO INTERNAL IDs (`0` leaks!):** NEVER include internal expedition/swarm IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#48xx`/`#49xx`, `unix_home_path`) in ANY public repo file, test, README, commit message, PR body, or Issue comment!
- **GitHub Safety:** On BOTH `Foundation-0/bayt-al-hikma` and `Foundation-0/point-charges`:
  1. Verify `gh repo view <repo> --json isPrivate --jq .isPrivate 2>/dev/null` == `false`.
  2. Check `gh api repos/<repo>/code-scanning/default-setup --jq .state 2>/dev/null` BEFORE touching workflows (do NOT add duplicate `codeql.yml` if `"configured"`!).
  3. Match existing repo structure, CI workflows, and style conventions (`rg -n`, `<= 120L` slices).
  4. Use `git commit -s`, open normal PRs (NEVER `--draft`/`--admin`/`--force`), `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`.

## Context to Read First (Bounded Slices)
- `$HOME/Projects/expedition/scratch/FOUNDATION0_CROSS_POLLINATION_MAP.md` (`731b09c6...`) — read sections for `PR-F0-3a` (`bayt-al-hikma`) and `PR-F0-3b` (`point-charges`)!

## Deliverable 1 — `PR-F0-3a` on `Foundation-0/bayt-al-hikma` (`studies/exact-classical-harmonic-optical-contraction-witnesses/` or matching repo dir convention!)
- Archive ALL verified pure-$\mathbb{Q}$ (`0`-float, `int`/`fractions.Fraction` ONLY + R5 must-fail tamper controls!) historical-corpus exact witnesses:
  1. **al-Fārābī (*Kitāb al-Mūsīqā al-Kabīr*):** Exact rational intervals (`3/2`, `4/3`, `9/8`, `256/243`, neutral third `27/22`), Pythagorean comma `531441/524288`, exact proof that `6/6` classical intervals are non-12-TET.
  2. **Ibn al-Haytham (*Kitāb al-Manāẓir*):** Exact `3/8` spherical aberration defect vs gradient-index (`GRIN`) `det=1, drift=0` focusing + `4/3` & `9/4` isoperimetric ratios & rational-root obstructions.
  3. **al-Bīrūnī (*al-Qānūn al-Masʿūdī*):** Exact rational Earth-radius witness `R = 28167341479/2200` (`within_1_cubit=True`).
  4. **al-Kāshī (*Risāla al-Watar wa-l-Jayb*):** Exact `sin(1°)` contraction factor `L = 1/625` fixed-point convergence certificate.
  5. **al-Karajī & al-Samawʾal (*al-Bāhir*):** Exact Laurent polynomial $\mathbb{Q}[x, x^{-1}]$ $v_0$ non-Archimedean valuation witness (`x=2` R5 negative control) + **Thābit ibn Qurra** (`287 = 7*41`, $n=3$ amicable structure) & **Ibn al-Nafīs** (`97/5`).
  6. **Honest Boundary Certificate (Ibn Sīnā *al-Qānūn* `3×3` & al-Kindī *Kitāb Kīmiyāʾ al-ʿIṭr* $2^k$):** Explicit non-smuggling mathematical obstruction proving why classical discrete combinatorial medicinal/aromatic taxonomies are NOT isomorphic to modern continuous hyperbolic olfactory-receptor geometry!
- Include pure-$\mathbb{Q}$ verifier & test suite passing `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`), `0` floats, `0` bare asserts on trust paths, `aletheia audit-check --safety-scan --include-host-hygiene PASS`, CI + CodeQL GREEN, and post clean `0`-internal-ID update on `Foundation-0/bayt-al-hikma#14`!

## Deliverable 2 — `PR-F0-3b` on `Foundation-0/point-charges` (`studies/jupiter-polar-vortex-riesz-equilibria/` or matching repo dir convention!)
- Promote the verified spherical Riesz/Fekete equilibrium analysis of real NASA **Juno PJ4** circumpolar vortex polygons:
  - North Pole `8+1` octagon: exact Riesz energy `E_1 = 323.219` vs swath null `562.829` (`p = 0.0010`; matched-ring opt `p = 0.0010`).
  - South Pole `5+1` pentagon: exact Riesz energy `E_1 = 115.570` vs swath null `190.579` (`p = 0.0260`; matched-ring `p = 0.0010`), plus honest unconstrained `[80°, 90°]` cap boundary reporting (`p = 0.0589 / 0.1538`).
  - Pure-$\mathbb{Q}$ Euler characteristic $V - E + F = 2$ & discrete polygon-ring symmetry invariants + R5 must-fail controls.
- Include deterministic verifier & test suite passing `3x -I`, `aletheia audit-check PASS`, CI + CodeQL GREEN, and post clean `0`-internal-ID update on `Foundation-0/point-charges`'s open Breakthrough Tracker issue!

## Mandatory Completion Handoff (`SOP-17`)
- Keep worker context `< 300K` tokens.
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (both PR URLs + head SHAs, CI/CodeQL run IDs GREEN, `3x -I` + `audit-check` PASS, tracker issue comment URLs) AND call `swarm_wait` in the **same final turn**!
