# Worker Brief: `shipper-f0-wave1` — Ship `PR-F0-1` (`Foundation-0/cave-expedition`) & `PR-F0-2` (`Foundation-0/continuum`) (`SOP-14` / `SOP-15`)

## Mission & Strict Constraints
- **CPU-ONLY GITHUB PR PROMOTION (`SOP-14` / `SOP-15`).** NEVER touch GPU (`CUDA_VISIBLE_DEVICES=""`), PyTorch, multi-GB model weights, `epistemic_rag.sqlite`, or modify any `track-s*` files (read-only source only!).
- **HARD `NO-CLAUDE` RULE:** NEVER invoke Claude anywhere.
- **ZERO INTERNAL IDs (`0` leaks!):** NEVER include internal expedition/swarm IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#48xx`/`#49xx`, `unix_home_path`) in ANY public repo file, test, README, commit message, PR body, or Issue comment! Use clean scientific study names (`natural-pattern-cave-shadows`, `curvature-triad-and-transform-crossover`).
- **GitHub Safety:** On BOTH `Foundation-0/cave-expedition` and `Foundation-0/continuum`:
  1. Verify `gh repo view <repo> --json isPrivate --jq .isPrivate 2>/dev/null` == `false`.
  2. Check `gh api repos/<repo>/code-scanning/default-setup --jq .state 2>/dev/null` BEFORE touching workflows (do NOT add duplicate `codeql.yml` if `"configured"`!).
  3. Check existing repo layout, open PRs, CI workflows, and style conventions first (`rg -n`, `<= 120L` slices) so we match 100% and cause zero conflicts!
  4. Use `git commit -s`, open normal PRs (NEVER `--draft`/`--admin`/`--force`), `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`.

## Context to Read First (Bounded Slices)
- `$HOME/Projects/expedition/scratch/FOUNDATION0_CROSS_POLLINATION_MAP.md` (`731b09c6...`) — read sections for `PR-F0-1` (`cave-expedition`) and `PR-F0-2` (`continuum`)!

## Deliverable 1 — `PR-F0-1` on `Foundation-0/cave-expedition` (`studies/natural-pattern-cave-shadows/`)
- Clean, self-contained scientific study summarizing and reproducing (via pure-Python stdlib/deterministic offline verifiers + exact JSON receipts, `WEIGHTS=0`, `0` raw audio/parquet binaries committed!) our 4 empirical tomography & cave-shadow falsification arcs:
  1. **Weight-Cloud Cellular Geometry & Partition-Invariant Error-Feedback Unlock:** Real cellular/triad/multifractal geometry (`R_cell=4.72x`, `C_triad=0.4622`, `29/29` `Delta2_tau p<0.01`) + honest isotropic quantization & cellular-ES falsifications + partition-invariant Activation-Gram Error Feedback discovery (`+4.51 dB` -> `+4.89..+6.04 dB` composed with `Had.16.3`).
  2. **Odontocete Biosonar Tomography (`248` Watkins clips, `20` species):** `4/5` dimensionless invariants beat `IAAFT` (`p <= 0.0001`), honest raw `Delta2_tau` cave-shadow (`0.0958` vs `0.1036`), localized `Slepian-Packet` `+2.959 dB` crossover vs `H_64`, `EchoLock ICI` `2.38x` burst MSE cut (`3.66x` P99).
  3. **Multi-Domain Natural Waveform Atlas (`245` clips, `7.23` decades `7.32 mHz`–`125 kHz`):** Official NOAA PMEL (Bloop `0.855`, Upsweep, Challenger Deep, 52-Hz Whale), USCG `DVIDS 951839` Titan implosion (`0.875` shock), EarthScope/NCEDC `145–284m` deep boreholes (excluding 1972 *Baron Blood* Kola hoax), honest 4-class silhouette falsification (`0.0023`), and `+8.13 dB` `DCT-II`/`Slepian` advantage over `Walsh-Hadamard` (`+1.195 dB` `d=16` U-1 router).
  4. **Chemosensory Metric Geometry & Evolutionary Taste (`4,075` `ChemTastesDB v2.1` molecules + `5` multi-species OR matrices):** `CAT(-1)` hyperbolic $\mathbb{H}^3$ (`0.5046–0.5929` stress vs $\mathbb{R}^3$), mammalian OR compressed sensing (`Gini=0.9310`, `RIP_k3=1.56`), Bitter vs Sweet (`1.567x`) / Umami (`2.645x`) topological dispersion (`AUC=0.6996`), `36.50:1` evolutionary minimax `FN/FP` risk law.
- Include deterministic self-contained `verify_study.py` + `test_natural_pattern_cave_shadows.py` passing `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`), `0` bare `assert` on trust paths, `O_NOFOLLOW` + `fstat`, `aletheia audit-check --safety-scan --include-host-hygiene PASS`.
- Push branch, open PR on `Foundation-0/cave-expedition`, verify CI + CodeQL GREEN, and post clean `0`-internal-ID update on `Foundation-0/cave-expedition#31`!

## Deliverable 2 — `PR-F0-2` on `Foundation-0/continuum` (`studies/curvature-triad-and-transform-crossover/`)
- Clean, self-contained mathematical & empirical study unifying:
  1. **Universal Curvature Triad:** `CAT(-1)` hyperbolic / ultrametric trees (olfaction `0.5046–0.5929`, $p$-adic `Kozyrev-Haar`) $\longleftrightarrow$ `CAT(0)` flat Euclidean (`oaM` tripod) $\longleftrightarrow$ `CAT(+1)` positive curvature ($S^3$ quaternion manifolds & Jupiter `Juno PJ4` polar vortices).
  2. **Non-Acoustic Multi-Domain Field Continuum (`9/9` real datasets `p < 0.01`):** Planck 2018 CMB BAO, GWOSC `GW150914`, CHIME FRB (`n=600`), NOAA NDBC ocean spectra (`beta=3.36`), Saturn Lindblad (`rel_err=0.00137`), Europa `1:2:4` Laplace (`1.70e-8`) + Galileo MAG (`E4/E14`), NOAA ITRDB tree rings (`H=0.746`), `LeafVeinCNN` reticulated Kirchhoff loop resilience (`0.943` vs MST `0.400`), Turing PDEs (`Slepian - Had.16.3 = +1.32 dB`).
  3. **Universal Sparse-Transform Crossover Law:** Exact conditions separating dense isotropic slabs (`Had.16.3 + ActGram-EF`) from continuous/localized physical & KV fields (`DCT-II` / `Slepian DPSS` / `Kozyrev-Haar`).
- Include pure-$\mathbb{Q}$ (`0`-float) exact witnesses + deterministic `verify_continuum_triad.py` + tests passing `3x -I`, `aletheia audit-check PASS`, CI + CodeQL GREEN, and post clean `0`-internal-ID update on `Foundation-0/continuum`'s open Breakthrough Tracker issue!

## Mandatory Completion Handoff (`SOP-17`)
- Keep worker context `< 300K` tokens.
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (both PR URLs + head SHAs, CI/CodeQL run IDs GREEN, `3x -I` + `audit-check` PASS, tracker issue comment URLs) AND call `swarm_wait` in the **same final turn**!
