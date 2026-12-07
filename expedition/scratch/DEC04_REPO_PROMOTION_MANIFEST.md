# Dec-04 Breakthroughs → Standalone Repo Promotion Manifest (`SOP-14` / `SOP-11b` / `SOP-15`)

- **Author Role:** `repo-map-scout` (Swarm `#6313`, read-only remote reconnaissance & staging manifest)
- **Date (UTC):** `2026-12-04`
- **Source Compendium:** `$HOME/Projects/expedition/scratch/GRAND_CONVERGENCE_DEC04_COMPENDIUM.md` (`242L`, `sha256: d5150b828798c556cec0469ed1d1124a38ddb607b2b9512b1aab8c70acd34963`)
- **Governance Posture:** **READ-ONLY on all remotes** (`0` pushes, `0` PRs created, `0` issues posted during manifest generation); CPU-only (`CUDA_VISIBLE_DEVICES=""`, `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, `0` secrets); enforces two-lane `SOP-11b` routing (**Wave A `isPrivate == true` push-first team collab** vs **Wave B `isPrivate == false` local-stage + blinded external `PASS` + PI sign-off** vs **Wave C existing PRs/branches awaiting PI merge/push sign-off**) and strict `Law 5` zero-copy `license: null` / `NOASSERTION` / `AGPL-3.0` / `CC-BY-NC` quarantine.

---

## §1 Executive Summary & Critical Forensic Catches

| Dimension | Verified Live Count / Status | Actionable Takeaway for Shipping Workers |
| :--- | :--- | :--- |
| **GitHub Orgs & User Audited** | `6` namespaces (`Foundation-0`: `59` [`49` PUB / `10` PRIV]; `Moissanite-Labs`: `51` [`44` PUB / `7` PRIV]; `siliconcordat`: `6` [`6` PUB / `0` PRIV]; `aska-physical`: `13` [`12` PUB / `1` PRIV]; `Proven-Commons`: `42` [`42` PUB / `0` PRIV]; `ahrazzle`: `54` [`47` PUB / `7` PRIV]) | Total **`225` repos** enumerated (`200` public, `25` private). Every target repo's live `isPrivate`, default branch, remote `main` SHA, open PRs, tracker issues, and CodeQL `default-setup` state verified. |
| **Local Checkouts Mapped** | `22` top-level repos under `$HOME/Projects/` + `320` staging clones across `51` unique remotes under `$HOME/Projects/expedition/publish/` | Wave-2 studies (`brev_polymerized_sm120`, `ufo_gauge_rank_steelman`, `halo_loom_creative_prime`, `meta_sam31_firewall_scale`) are **ALREADY promoted** in `wc-opti@6ae8e0f` and `wc-spec@3e388b4` — zero duplication! |
| **Wave A Targets (`isPrivate == true`)** | **`5` active private repos** (`Foundation-0/wc-opti`, `Foundation-0/wc-spec`, `Foundation-0/wc-showcase`, `ahrazzle/halo-private` [competition-gated], `Foundation-0/aletheia-corpus` [Pass `#114` synced]) | Eligible for immediate `SOP-11b` `[PRE-AUDIT / TEAM-OPEN]` push + `SOP-15` issue signpost + concurrent blinded external audit (`wc-opti`, `wc-spec`, `wc-showcase` ready now after 5 host-path scrubs + 2 Lean extractions). |
| **Wave B Targets (`isPrivate == false`)** | **`23` public standalone target repos** (`20` primary/sequenced targets + `3` secondary/sync/clean-room targets across `Foundation-0`, `Moissanite-Labs`, `aska-physical`, `siliconcordat`) + `7` permissive `SOP-23` upstream PR targets | Stage clean local branches + run `3x -I` parity, `audit-check --safety-scan --include-host-hygiene`, `git merge-tree`, and blinded external `PASS` audit FIRST; **HOLD push/PR for explicit PI sign-off!** |
| **Wave C Ready PRs / Branches (`B7`)** | **`3` GREEN MERGEABLE open PRs** (`holoemit#3` `10/10`, `bayt-al-hikma#26` `6/6`, `incentre-lattices#113` `3/3`) + **`1` local-only Blinded-PASS branch** (`transverse-interp` `feat/exp-ti-scale-01@e8dc896e`) + **`1` dirty rebase-required tree** (`aletheia-s168-velocity-engine`) | `3` open PRs need PI merge sign-off; `transverse-interp` needs PI push+PR sign-off; `aletheia-s168-velocity-engine` MUST rebase onto `origin/main@5fd1a241a83a` & split into 2 PRs (`CS-33/34` + TOCTOU). |

### Five Critical Pre-Promotion Forensic Catches (Must Clear Before Any Staging/Push!)

1. **Catch C1 — Volatile `/tmp` Lean File (`QuasimetricHolonomy.lean`, `19` Pure-`Init` thms):** Currently exists ONLY at `/tmp/lean_check/QuasimetricHolonomy.lean` (`340L`, `14,767 B`, `sha256: 7615a810f339073b...`) and inline in `scratch/INVERSE_PSYCHOPHYSICS_EXPEDITION.md` §3.2. **URGENT:** Copy out of `/tmp/` immediately into persistent `wc-spec` (Wave A) and `math0` (Wave B) packages with `lakefile.toml`, `lean-toolchain` (`leanprover/lean4:v4.36.0`), `VerifyAxioms.lean`, and `leanchecker --fresh RC=0` before any reboot!
2. **Catch C2 — Inline-Only Lean File (`UniversalJerkConservation.lean`, `8` Pure-`Init` thms):** Exists ONLY inline inside `scratch/UNIVERSAL_JERK_PROBE.md` (`L206–L286`, `0` standalone `.lean` file on disk). Uses Pure-`Init` `grind` (`[propext, Classical.choice, Quot.sound]`, transparently logged per Law 4) plus `decide` (`[]`). Extract into a standalone `UniversalJerkConservation.lean` + `lakefile.toml` + `VerifyAxioms.lean`; if targeting literal-`[]` zero-Choice policy in `math0`/`ground0`, replace `grind` proofs with `omega`/`Int` ring lemmas (`[]`) before `ground0` registration.
3. **Catch C3 — Hardcoded Personal Host Paths in `5` Scratch Probe Scripts:** `audit-check --include-host-hygiene` will FAIL unless shippers replace hardcoded output paths (`Path("<USER_HOME>/Projects/expedition/scratch/...")`) with `Path(__file__).resolve().parent / "..."` (or CLI `--out`) in:
   - `scratch/probe_detreduce_gate0.py` (`L999`)
   - `scratch/probe_grand_convergence_fusion.py` (`L2173`, `L2424`, `L2460`)
   - `scratch/probe_universal_jerk.py` (`L64`)
   - `scratch/probe_harmonic_gauge_fix.py` (`L1704`, `L1707`)
   - `scratch/probe_psychophysics_residual.py` (`L53`)
4. **Catch C4 — `aletheia-s168-velocity-engine` Dirty Tree Split & Stale Base (`Foundation-0/aletheia`):** Local checkout `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine` sits on **ALREADY-MERGED** branch `feat/study-s168-velocity-engine @ 81542364f6ad` (PR `#133` MERGED), **`7+` commits behind remote `main @ 5fd1a241a83a`** (`#136`, `#140`, `#141`, `#142`, `#143` `CS-32`), with **`15` uncommitted files** containing **TWO distinct features**:
   - **Feature 1 (`CS-33` + `CS-34`):** `aletheia/{sop12_guard.py,law2b_rescue_guard.py}`, `tests/{test_sop12_guard_r5.py,test_law2b_rescue_guard_r5.py}`, and wiring in `aletheia/{__init__.py,cli.py,diagnose.py}`.
   - **Feature 2 (TOCTOU `_step_dir_nofollow` Symlink Hardening — verified `NOT_ON_MAIN`!):** `aletheia/{claim_witness.py,flow_audit.py,magnetic_field_v21.py,zone_b_fuzzer.py}` + `tests/{test_continual_toroid_flow_r5.py,test_v21_claim_witness.py,test_v21_magnetic_field.py,test_v21_zone_b_fuzzer.py}`.
   - **Action:** NEVER discard Feature 2! Rebase both cleanly onto fresh `origin/main @ 5fd1a241a83a` as separate clean branches (`feat/cs33-cs34-sop12-law2b-guards` + `fix/toctou-step-dir-nofollow`). Also note **`aletheia/cite_witness.py` (`CS-29`) is BLUEPRINT-ONLY (`0` files on disk)** — must be implemented before staging its PR.
5. **Catch C5 — CodeQL `default-setup` Collision Guard (`13` Public Targets Have `cql=configured`!):** On repos where live CodeQL default setup is `"configured"` (`aletheia`, `bayt-al-hikma`, `cave-expedition`, `continuum`, `ground0`, `bi0`, `holoemit`, `silikernels`, `siliquant`, `holosphere`, `siliqwen`, `siligemma`, `weft`), **OMIT** custom `.github/workflows/codeql.yml` in all PRs so SARIF uploads never collide!

---

## §2 Verified Repository & Local Checkout Inventory

### 2.1 Private Repositories Across All Audited Orgs (`isPrivate == true`)

| Repository | Default | Remote `main` | Local Checkout (`$HOME/...`) | Local Branch / `HEAD` / Dirty | Open PRs | Open Issues | CodeQL | Wave A Role |
| :--- | :---: | :---: | :--- | :--- | :--- | :--- | :---: | :--- |
| **`Foundation-0/wc-opti`** | `main` | `6ae8e0f10e4b` | `Projects/wc-opti` | `main @ 6ae8e0f10e4b` (`dirty=0`) | `0` | `#1`, `#2`, `#3` | `none` | **PRIMARY WAVE A** (`B1`, `B2`, `B3`) |
| **`Foundation-0/wc-spec`** | `main` | `3e388b45fdca` | `Projects/wc-spec` | `main @ 3e388b45fdca` (`dirty=0`) | `0` | `#1`, `#2`, `#3` | `none` | **PRIMARY WAVE A** (`B4`, `B5`, `B6` Lean) |
| **`Foundation-0/wc-showcase`** | `main` | `c027fc8a7ad7` | `Projects/wc-showcase` | `main @ c027fc8a7ad7` (`dirty=0`) | `#1` (`qualia-extract`, DO NOT TOUCH) | `#2` | `none` | **WAVE A** (telemetry sync `metrics.json`) |
| **`ahrazzle/halo-private`** | `main` | `1b236cecf20b` | `Projects/halo-private` | `work @ 2e91de0e3aab` (`dirty=1`, `submission.yaml` pin) | `#1`, `#2` (dependabot) | `0` | `none` | **WAVE A (Gated)** (HALO submission wiring) |
| **`Foundation-0/aletheia-corpus`** | `main` | `e63ac7cf01d8` | `Projects/expedition/publish/aletheia-corpus` | `corpus/bulk-initial-import @ a4b9c18617c5` (`dirty=0`) | `#1`, `#2(D)` (UNTOUCHED) | `#3` | `none` | **SYNCED** (Pass `#114`; Pass `#115` next) |
| `[REDACTED_SECRET:private_org_ref]` | `main` | `2af78c944e0d` | *(no local clone)* | — | `#4`, `#3`, `#1` | `#5` (Apple Metal) | `none` | Out of Dec-04 primary scope (optional Apple port) |
| `[REDACTED_SECRET:private_org_ref]` | `main` | `f348a802877c` | *(no local clone)* | — | `#4` | `0` | `none` | Out of Dec-04 primary scope |

*(Remaining `18` non-research/site private repos audited and excluded: `Foundation-0/{alch,asma-data,medcode,[REDACTED_SECRET:private_org_ref],ion-tracker,demo-repository}`, `Moissanite-Labs/{[REDACTED_SECRET:private_org_ref],[REDACTED_SECRET:private_org_ref],siliconcordat-site,n001,mettle}`, `aska-physical/[REDACTED_SECRET:private_org_ref]`, `ahrazzle/{vibetrade,ahraz-site,aska-website,workforce-proposal,jormil-site,sharia-docs}`.)*

### 2.2 Public Standalone Target Repositories (`isPrivate == false` — Wave B & Wave C)

| Repository | Default | Remote `main` | Local Checkout (`$HOME/...`) | Local Branch / `HEAD` / Dirty | Open PRs (Count / Key `#`) | Tracker / Target Issue `#` | CodeQL | Track(s) |
| :--- | :---: | :---: | :--- | :--- | :--- | :--- | :---: | :---: |
| **`Moissanite-Labs/silikernels`** | `main` | `1ec2494c6adc` | `Projects/silikernels` | `v2-ampere-avx512-sass @ 79edc9e2205f` (`dirty=0`) | `0` | `#20`, `#18`, `#13`, `#2` | `configured` | `B1` |
| **`Moissanite-Labs/holoemit`** | `main` | `e0e843e3a118` | `Projects/holoemit` | `main @ e0e843e3a118` (`dirty=0`) | **`#3`** (`10/10` GREEN), `#2` | **`#1`** `[Breakthrough Tracker]` | `configured` | `B7` → `B1` |
| **`Moissanite-Labs/siliqwen`** | `main` | `1fc096fbffd3` | `Projects/siliqwen` | `siliqwen-v2 @ f12b2e1eea43` (`dirty=0`) | `0` | **`#1`** `Milestone 1 Breakthrough Tracker` | `configured` | `B1`, `B2` |
| **`Moissanite-Labs/siligemma`** | `main` | `2b32f0b9af38` | `Projects/siligemma` | `siligemma-v2-r3 @ 25312e952912` (`dirty=0`) | `0` | **`#1`** `Breakthrough Tracker` | `configured` | `B1`, `B5` |
| **`Moissanite-Labs/siliquant`** | `main` | `7868b979f4db` | `Projects/siliquant` | `v2-hadamard-pareto-wire @ 0bb9f6efb9b1` (`dirty=0`) | `5` (`#137,#135,#134,#129,#126`) | **`#138`**, `#16`, `#3` | `configured` | `B3` |
| **`Foundation-0/incentre-lattices`** | `main` | `9701e93a83e7` | `Projects/incentre-lattices` | `feat/silver-polytope-pure-init-lean @ e18db9dc6d9f` (`dirty=0`) | `20` (incl. **`#113`** `3/3` GREEN) | **`#103`**, `#110` | `not-configured` | `B7` → `B3` |
| **`Moissanite-Labs/silitrain`** | `main` | `732a7b6296f6` | `Projects/silitrain` | `main @ 732a7b6296f6` (`dirty=0`) | `0` | **`#1`** `[Roadmap]` | `not-configured` | `B2`, `B5` |
| **`Moissanite-Labs/sililoop`** | `main` | `bfad53c5f938` | `Projects/sililoop` | `main @ bfad53c5f938` (`dirty=0`) | `0` | **`#1`** `Breakthrough Tracker` | `not-configured` | `B2`, `B4` |
| **`Moissanite-Labs/holosphere`** | `main` | `c8b3713b3696` | `Projects/holosphere` | `silisphere-v5-flagship @ 7d5ab7fd6ae7` (`dirty=0`) | `#5` | **`#2`** `[Breakthrough Tracker]` | `configured` | `B2` |
| **`Moissanite-Labs/weft`** | `main` | `f57061c67b98` | `Projects/expedition/publish/weft-s111-geosphere-spec8-lean` | `feat/weft-geosphere-... @ b776e822d347` (`dirty=0`) | `10` (`#245..#171`) | **`#230`** `Tracker` | `configured` | `B2` |
| **`Moissanite-Labs/silistack`** | `main` | `e04d4cc48c80` | `Projects/silistack` | `main @ 73b70049564d` (`dirty=0`, **behind remote!**) | `#2` | **`#1`** `[Breakthrough Tracker]` | `not-configured` | `B1–B3` |
| **`Moissanite-Labs/transverse-interp`** | `main` | `2f9a51f3cddb` | `Projects/transverse-interp` | **`feat/exp-ti-scale-01 @ e8dc896e54bd`** (`dirty=0`, local-only) | `3` (`#8,#7,#6`) | **`#1`** `[Breakthrough & Roadmap Tracker]` | `not-configured` | **`B7`** |
| **`Foundation-0/math0`** | `main` | `df559baf3167` | `Projects/math0` | `feat/exact-finite-witnesses-... @ 58dfe2710f6a` (`dirty=0`) | `15` (`#77..#3`) | **`#54`** `[Breakthrough Tracker]` | `not-configured` | `B2`, `B4` |
| **`Foundation-0/continuum`** | `main` | `d02c95b9885e` | `Projects/expedition/publish/continuum` | `...` (clean) | `9` (`#40..#23`) | **`#21`** `[Breakthrough Tracker]` | `configured` | `B2`, `B4` |
| **`Foundation-0/cave-expedition`** | `main` | `4ae533e54144` | `Projects/expedition/publish/cave-expedition` | `...` (clean) | `7` (`#38..#1`) | **`#31`** `[Convergence Map]` | `configured` | `B2`, `B3`, `B4` |
| **`Foundation-0/bayt-al-hikma`** | `main` | `a66b43d1f897` | `Projects/bayt-al-hikma` | `feat/pure-init-choice-zero-and-c1-c2 @ 090f9112ac00` (`dirty=0`) | `5` (incl. **`#26`** `6/6` GREEN) | **`#14`** `[Breakthrough Tracker]` | `configured` | `B7` → `B2`/`B4` |
| **`Foundation-0/bi0`** | `main` | `281b8b223a4c` | *(no local clone)* | — | `0` | **`#2`** `Roadmap` | `configured` | `B2`, `B4` |
| **`Foundation-0/aletheia`** | `main` | `5fd1a241a83a` | `Projects/expedition/publish/aletheia-s168-velocity-engine` | `feat/study-s168-velocity-engine @ 81542364f6ad` (**`dirty=15`**, PR `#133` MERGED) | `8` (`#145..#96`) | **`#110`** `[Breakthrough Tracker]` | `configured` | **`B6`**, **`B7`** |
| **`Foundation-0/ground0`** | `main` | `c689829dbca5` | *(clone via `publish/`)* | — | `#3` | `0` | `configured` | `B2`, `B4`, `B6` |
| **`Foundation-0/gfq-codes`** | `main` | `6b4faac33566` | *(clone via `publish/`)* | — | `6` (`#20..#9`) | `#1–#5` | `not-configured` | `B3` *(clean-room audit only)* |
| **`siliconcordat/loom`** | `main` | `4957b15777a2` | `Projects/expedition/publish/siliconcordat-loom-hardening` | clean | `3` (`#9(D),#7(D),#5`) | `#3` | `not-configured` | `B1` |
| **`aska-physical/optifab`** | `main` | `09180cb85e47` | `Projects/expedition/publish/optifab-bio-thermal-study` | clean | `2` (`#26,#12`) | **`#3`** `Tracker` | `not-configured` | `B2` |
| **`aska-physical/venturi-collars`** | `main` | `34fa64f86a3e` | `Projects/expedition/publish/venturi-collars-bio-operators-study` | clean | `0` | `#4` | `not-configured` | `B2` |
| **`aska-physical/fibral-rigidity`** | `main` | `95908460d17e` | `Projects/expedition/publish/fibral-rigidity-prestress-bracing-study` | clean | `#5` | `#6` | `not-configured` | `B2` |

---

## §3 Complete Dec-04 Breakthrough Artifact Inventory (Exact Paths, Line Counts, SHA-256, License Purity)

All paths below are rooted under `$HOME/Projects/expedition/` unless prefixed `$HOME/...` or `<TMP>/...`. Every Python/Lean artifact audited below has **`0` bare `assert`s** and **`0` copied code** from any quarantined source.

### Track B1 — `DetReduce-Core` Fix A/B2 (`GO sm_120a`) + `Qwen4-35B-A3B` `sm_120` Plan + Kill-Gate Probes

| Artifact Path | Lines | Bytes | SHA-256 (16-hex / Full) | License Purity & Hygiene Status |
| :--- | ---: | ---: | :--- | :--- |
| `scratch/probe_detreduce_gate0.py` | `1,033` | `50,576` | `7b19c298223d7b47` (`7b19c298223d7b47f6dd9f166609e8c0677e5edad54b0f0479de572fdd4f8e0a`) | Clean original (`0` asserts); **SCRUB `L999` host path** before staging! |
| `scratch/detreduce_gate0_results.json` | `501` | `17,099` | `62a4c7216e94b939` (`62a4c7216e94b939bd9b6286d05fe0291e43b5ae357c9f38c16e17441d3c08b5`) | Clean empirical receipt (`PASS GO sm_120a`) |
| `scratch/NEO_LAB_ACQUISITION_MASTERPLAN.md` | `127` | `25,418` | `d5e43d35c83f306b` (`d5e43d35c83f306b793f196cd72ac74c21e2981b8543077acc7f44cf9df405d7`) | Clean synthesis (3-arch blinded IC + `cite-audit` §6 spec) |
| `scratch/NEO_LAB_IC_DOSSIER.md` | `102` | `19,910` | `a0d77d9059abb513` (`a0d77d9059abb513d0e3146a580aca42f00049ae82ece101d8654ee92a0738df`) | Clean dossier (`audit-check` `0` findings) |
| `scratch/PORTAL_SELENITE_QWEN4_EXCAVATION.md` | `283` | `48,215` | `477cf12d47cb00fd` (`477cf12d47cb00fd6943a3ab17d2db68426647d05f045bdc6abd310743d345c2`) | Clean metadata audit (`WEIGHTS=0`, `Apache-2.0` Qwen4/GeoRefine; `ulg`/`OBLITERATUS` quarantined) |
| `scratch/INTERPOSE_SELENITE_QWEN4.json` | `336` | `12,404` | `405039bbc7748e8c` (`405039bbc7748e8c0065a65919ecb4744596c664c2a36d8574b242128d06cc36`) | Clean (`5/7p`, `8/8` RAG) |
| `scratch/HUNT_LIVE_PROBES.md` | `179` | `25,075` | `74c4f76e29287bbb` (`74c4f76e29287bbbcfb63efe83c3aa23cc25c5148c5c37b4bc218599382fbde1`) | Clean (`L20` falsification + `int64 O(log B)` `1/20` `PASS`) |
| `scratch/probe_fp4_cayley_bent4.py` | `1,137` | `45,567` | `a025c322574a26d8` (`a025c322574a26d8b36227b5f1efdb2bc7646b1db65dce0bd3853bdb51d779eb`) | Clean original (`0` host paths, `0` asserts) |
| `scratch/probe_l20_wm_dnu.py` | `857` | `35,009` | `82eea45ba2ab7273` (`82eea45ba2ab72736284a9e953ddb5ffe0ea04bdf27e5a7c94ad00f2772a7cd1`) | Clean original (`0` host paths, `0` asserts; includes 20L QR hook) |

### Track B2 — Grand Convergence `S5` + 4-Kingdom Bio-Evo + Universal Min-Jerk

| Artifact Path | Lines | Bytes | SHA-256 (16-hex / Full) | License Purity & Hygiene Status |
| :--- | ---: | ---: | :--- | :--- |
| `scratch/GRAND_CONVERGENCE_DEC04_COMPENDIUM.md` | `242` | `67,720` | `d5150b828798c556` (`d5150b828798c556cec0469ed1d1124a38ddb607b2b9512b1aab8c70acd34963`) | Master synthesis (`0` host paths, `0` secrets) |
| `scratch/GRAND_CONVERGENCE_FUSION.md` | `216` | `40,253` | `43a6232d21bdb94d` (`43a6232d21bdb94dfa7dccf502d0d979d73c7a1b7ffe8aac1715f2c5c42d0f0f`) | Clean (`S0..S5` `0.388x` blind + Gate 0 `PASS`) |
| `scratch/probe_grand_convergence_fusion.py` | `2,470` | `109,644` | `f5e52bf5fca196d4` (`f5e52bf5fca196d47542804de9708811b3c7f410a91aa659fc7864137b1ddcdd`) | Clean original (`0` asserts); **SCRUB `L2173/2424/2460` host paths!** |
| `scratch/grand_convergence_fusion_results.json` | `7,182` | `178,479` | `b1a802bd30616473` (`b1a802bd30616473507c47b678142aef276a38e20627c575298a4c51cedb92df`) | Clean locked results |
| `scratch/grand_fusion_law2b_rescue_results.json` | `708` | `18,602` | `6e715fc83b4f765e` (`6e715fc83b4f765edf7395710b262368f625e189e6f6893ac3dc0773208b1ea3`) | Clean Law-2b Boundary `PostTrain-KN` results |
| `scratch/BIO_LOCOMOTION_CAVE.md` | `231` | `44,045` | `83e8783d352d20d5` (`83e8783d352d20d54aef3e250f26876ec946bc19cccd6c8172c745200eaef429`) | Clean (`OpC_Shark`, `OpA_Snake`, `SCS-Opt`, Al-Tusi) |
| `scratch/probe_bio_locomotion_opt.py` | `1,308` | `56,668` | `f84851eca3b8bc1a` (`f84851eca3b8bc1af7571533832f1af514670a1d7e614c2b64eb79624142e6db`) | Clean original (`0` host paths, `0` asserts) |
| `scratch/bio_locomotion_opt_results.json` | `1,320` | `42,784` | `9b7d2da3acf0602e` (`9b7d2da3acf0602e02da38b0ee5d30bb8de13d808cf5fa50746ea666712f25e3`) | Clean locked results |
| `scratch/WILD_EVO_TOURNAMENT.md` | `256` | `36,503` | `26f68695c9468c24` (`26f68695c9468c24f01da0a21117c3c14a9e9eb0236bafb2b968d7d7aefb2dd6`) | Clean (`W5 Cataglyphis S¹/T^k`, `W1`, `W2b`, `W3`) |
| `scratch/probe_wild_evo_tournament.py` | `1,916` | `82,399` | `bdcf12ddcee7ace2` (`bdcf12ddcee7ace2d0278eba0edddabded403fb74283bd2313657a828a4cc814`) | Clean original (`0` host paths, `0` asserts) |
| `scratch/wild_evo_tournament_results.json` | `2,102` | `62,867` | `23d5ae560859b2e6` (`23d5ae560859b2e6739e35ebe4db3b2c88b625a18f05e9ea28f4aed52b8305f8`) | Clean locked results |
| `scratch/DAD_CIVIL_EVO_TOURNAMENT.md` | `222` | `41,132` | `72be4f15e8e6f193` (`72be4f15e8e6f1939ba34f84e797e7075d12f85b776f00f4bfa6a6d0a8a0c261`) | Clean (`C1 Weaver`, `C2 Beaver`, `C3 E₈+H64`, `C5`) |
| `scratch/probe_dad_civil_evo.py` | `1,773` | `78,009` | `21069b1fcaf60161` (`21069b1fcaf60161fa79eac47c37e3da73b1d72494958d70c917a64933e98f95`) | Clean original (`0` host paths, `0` asserts) |
| `scratch/dad_civil_evo_results.json` | `2,534` | `74,635` | `978d21bd94c97e92` (`978d21bd94c97e92d59d366db3a3ac5a18d6470c078954947ddb752327b17ba9`) | Clean locked results |
| `scratch/JERK_ANISO_PROBE.md` | `185` | `29,757` | `410de16cf95d0298` (`410de16cf95d0298cdb2f09f4de35f4e12e775a9c9b1eb84630b2b2066439173`) | Clean (`JSAF-Opt`, `Coupled_BioEnsemble` `47/50`) |
| `scratch/probe_jerk_aniso_opt.py` | `1,933` | `84,137` | `dde5491dcf7e5171` (`dde5491dcf7e517192198318798074487f3c1e23ed8ad6fbbed49756aa2dbb96`) | Clean original (`0` host paths, `0` asserts) |
| `scratch/jerk_aniso_opt_results.json` | `3,684` | `121,989` | `3c16d7c45a8b7809` (`3c16d7c45a8b7809c2a11fb35444ac07734e1ec184f506c1c504ebeb4574dc19`) | Clean locked results |
| `scratch/UNIVERSAL_JERK_PROBE.md` | `301` | `35,392` | `4513d2323d0202c6` (`4513d2323d0202c6616ae41ef85878e6b0bc63bed76537a9bc732f5db71810a8`) | **CONTAINS INLINE `UniversalJerkConservation.lean` (`L206–L286`, `8` thms)** — extract to standalone `.lean`! |
| `scratch/probe_universal_jerk.py` | `1,483` | `61,594` | `3b21f3db4dc1bbac` (`3b21f3db4dc1bbacb4d35142662e2bb2cbcfc1595cbc244e068a025ff80ab534`) | Clean original (`0` asserts); **SCRUB `L64` host path!** |
| `scratch/universal_jerk_probe_results.json` | `7,858` | `249,291` | `d56153af950d62fd` (`d56153af950d62fd3d9254f0db420a3e3bee8886e9779268ede91e03f0828224`) | Clean locked results |
| `scratch/FLORA_MYCO_CAVE.md` | `196` | `45,313` | `29121d1f92f4620b` (`29121d1f92f4620b965c580e9696cdd7154ca4c89d5a07ac17e32b497369c56d`) | Clean (`F1 Myco MoE`, `F2 α*(q,ρ)`, `F3 Plant Ca²⁺`) |
| `scratch/probe_flora_myco.py` | `2,050` | `101,922` | `92398a3b333f380d` (`92398a3b333f380d5de41fc313ca5560ef1650e2f8047e0584b50da70c84cd6d`) | Clean original (`0` host paths, `0` asserts) |
| `scratch/flora_myco_results.json` | `2,087` | `47,115` | `907bbde8255c0377` (`907bbde8255c037797aeacfbfce05d66178fe6437d2e50ccd9b62a3c1d8825f1`) | Clean locked results |
| `scratch/BEAUTY_MOL_NET_PROBE.md` | `157` | `28,009` | `7983dd512a635160` (`7983dd512a635160088fad60e1c60c95e2024bdffd6ff02752bdab517e51f35b`) | Clean (`H1a` falsified, `Arm 3/4` partial) |
| `scratch/probe_mol_geom_oracle.py` | `1,356` | `52,293` | `a2f1f6e8566927a1` (`a2f1f6e8566927a14a405e29013feb3d42d41f06b14a75a69c20e148c03cff2a`) | Clean original (`0` host paths, `0` asserts, `0` APIs) |
| `scratch/probe_aesthetic_net_shape.py` | `947` | `40,814` | `6ebedd32b29185c9` (`6ebedd32b29185c9736830cdf71d3409d09ce26eacc68dfeb0439c0b2d5f9fe0`) | Clean original (`0` host paths, `0` asserts) |

*(Companion interposition JSONs verified on disk: `INTERPOSE_BIO_LOCOMOTION.json` `f54ff6692ecb424c`, `INTERPOSE_WILD_EVO.json` `26d1ec6a7bfda2e2`, `INTERPOSE_DAD_CIVIL_EVO.json` `34ac39c742616b37`, `INTERPOSE_FLORA_MYCO.json` `750de18c89a2c37d`; results JSONs `mol_geom_oracle_results.json` `d7a1996917590bf4`, `aesthetic_net_shape_results.json` `594ab5831daca024`.)*

### Track B3 — Lattice & Quantization Chain (`cave#38` `RM(1,4)` → `Beehive E₈+H64` → `BW16` + `PostTrain-KN` + `bent_4`)

| Artifact Path | Lines | Bytes | SHA-256 (16-hex / Full) | License Purity & Hygiene Status |
| :--- | ---: | ---: | :--- | :--- |
| `scratch/HARMONIC_GAUGE_PROBE.md` | `204` | `29,406` | `51ce0978e6022f38` (`51ce0978e6022f38cd2fa3924b173a93569f31bf61fcd3dd2bddcc15f75da968`) | Clean (Exact $G_{\text{free}}$ `6.22e-15`, Subgroup Split Law, `bent_4` `-54.2%`) |
| `scratch/probe_harmonic_gauge_fix.py` | `1,716` | `69,377` | `397ef7c762ff32ba` (`397ef7c762ff32badf94e63fb579046c3f6a441921cc0034690bf0783fab7b3e`) | Clean original (`0` asserts); **SCRUB `L1704/1707` host paths!** |
| `scratch/harmonic_gauge_probe_results.json` | `7,085` | `294,261` | `5942699a3fb647e1` (`5942699a3fb647e10c3fd40395b919839fb8e4b60cbf7956abb750626c48e2c8`) | Clean locked results |
| `scratch/probe_dad_civil_evo.py` + `DAD_CIVIL_EVO_TOURNAMENT.md` | *(above)* | *(above)* | `21069b1fcaf60161` / `72be4f15e8e6f193` | `C3 Beehive E₈+H64` (`B>d\|d_in`, `-25.6%` vs `Z1+H64`, bit-exact `4/2 bpw`) |
| `scratch/PORTAL_SELENITE_QWEN4_EXCAVATION.md` | *(above)* | *(above)* | `477cf12d47cb00fd` | `GeoRefine` (`Apache-2.0`) `Facet BW16 = Λ_A(RM(1,4))` (`d_min²=4`) vs true index-2 `BW_16` (`d_min²=8`) |

### Track B4 — Inverse Psychophysics (`Hodge-Curl + Snowflake β=0.55` + `19` Pure-`Init` Lean `4.36.0` thms + NN Pilot)

| Artifact Path | Lines | Bytes | SHA-256 (16-hex / Full) | License Purity & Hygiene Status |
| :--- | ---: | ---: | :--- | :--- |
| `<TMP>/lean_check/QuasimetricHolonomy.lean` *(volatile `/tmp`!)* | `340` | `14,767` | `7615a810f339073b` (`7615a810f339073b45628c13b4f7c76ed297293076b4d0bdd6b48e0d0ca879a4`) | Pure-`Init` Lean `4.36.0` (`19` thms, `EXIT 0`, `0` sorry/axiom); **URGENT: copy out of `/tmp/`!** |
| `scratch/INVERSE_PSYCHOPHYSICS_EXPEDITION.md` | `347` | `52,111` | `23d4d0c6255ed13c` (`23d4d0c6255ed13ccfe11f4df7377014f14858d502b9c27644c0436e85c57ce8`) | Clean (includes full `QuasimetricHolonomy.lean` in §3.2) |
| `scratch/probe_psychophysics_residual.py` | `1,397` | `65,901` | `3a0b392882072286` (`3a0b392882072286fe94f462056263194aeecad89dc19c0e8b6fd66c1b14f9c0`) | Clean (`L31` is quarantine-exclusion docstring only; `0` quarantined data copied; `0` asserts); **SCRUB `L53` host path!** |
| `scratch/psychophysics_residual_results.json` | `710` | `16,922` | `ffd64612cd5579ac` (`ffd64612cd5579ac84c09d414ad69b2bb902d50b5ed4d4776c7ee1ea1088caff`) | Clean locked results (`z=+35.7/+41.5/+36.85σ`, NN `3.57x–20.6x`) |
| `scratch/INTERPOSE_INVERSE_PSYCHOPHYSICS.json` | `361` | `13,675` | `9afdf127bae35ca3` (`9afdf127bae35ca3d596d5a5930b9bae64d0f6e0b769a70e28a1264e97a4d3bd`) | Clean interposition artifact |

### Track B5 — HALO Dec-13 RLVR Cure (`J_q-CISPO` + `AdamW-JerkBrake` + `Plant 2-Count+Ca²⁺` + `Oracle-Lock` + Zone-B PDF Airlock)

| Artifact Path | Lines | Bytes | SHA-256 (16-hex / Full) | License Purity & Hygiene Status |
| :--- | ---: | ---: | :--- | :--- |
| `scratch/PORTAL_COMMIT_TINKLING_EXCAVATION.md` | `188` | `41,721` | `6c74253312385cce` (`6c74253312385cce0e4033f6e02d47478e417d52288d35fca8c74660906e3dd6`) | Clean (`P426` `2604.25907` `0` code; `P427` `Tinkling` `NOASSERTION` metadata audit only, `0` code copied) |
| `scratch/INTERPOSE_COMMIT_TINKLING.json` | `327` | `11,525` | `042bf0a7f1347abb` (`042bf0a7f1347abbef7806fe2540b524d7c14154c3d36936d8d2a002dbb577db`) | Clean (`4/7p`, `8/8` RAG) |
| `scratch/PORTALS_DEC04_SYNTHESIS.md` | `116` | `29,036` | `cd030a777dc27e6d` (`cd030a777dc27e6dc8b45f0cc44516a901890686d443ca8e3d6817cb1b0cec37`) | Clean (`P415` MIT, `P416` CC-BY-4.0, `P417` MIT; `HALO XT-10` Lean families) |
| `studies/halo_loom_creative_prime/` | `23` files | — | `SHA256SUMS: afba862ccce9aa1b` | **ALREADY PROMOTED** to `Foundation-0/wc-spec@3e388b45fdca` (`gVisor Oracle-Lock` + Creative-Priming) |
| `studies/meta_sam31_firewall_scale/` | `66` files | — | `SHA256SUMS: 96f59ba635d83085` | **ALREADY PROMOTED** to `Foundation-0/wc-spec@3e388b45fdca` (Zone-B VLM/PDF firewall baseline) |
| `studies/brev_polymerized_sm120/` & `studies/ufo_gauge_rank_steelman/` | `46+11` files | — | `838fa12a6250a7fe` / `bcf7e7fcafca4e51` | **ALREADY PROMOTED** to `Foundation-0/wc-opti@6ae8e0f10e4b` |

*(Plus `7` Dec-04 portal excavation reports cleanly archived in Corpus Pass `#114`: `PORTAL_GRAPHIC_EXCAVATION.md` `4b6efd266cb00789`, `PORTAL_2612_03144_EXCAVATION.md` `fac21e6fd13a7efb`, `PORTAL_ERDOS561_EXCAVATION.md` `636422de10925280`, `PORTAL_DEEPMIND_AGY_EXCAVATION.md` `edc15a05f2becba0`, `PORTAL_FORMAL_CODESIGN_EXCAVATION.md` `7c52ce7ee1566c1d`, `PORTAL_MOLT_ARCH_EXCAVATION.md` `e6e15a3a976d1948`, `PORTAL_AUTOFIT_6167_EXCAVATION.md` `632d3af8c5f940b8` — zero quarantined code copied in any report!)*

### Track B6 — Aletheia Self-Governance (`CS-33`, `CS-34`, `cite-audit` Spec, `tavily_client.py`, Plugin)

| Artifact Path | Lines | Bytes | SHA-256 (16-hex / Full) | License Purity & Hygiene Status |
| :--- | ---: | ---: | :--- | :--- |
| `studies/aletheia_sop12_formal/Sop12ZeroDrop.lean` | `501` | `24,733` | `a53e7d341087c4e2` (`a53e7d341087c4e2af2ebdf518eb40a797ec643ed638d80ad84443627d674885`) | Clean Pure-`Init` (`11/11` literal `[]`, `leanchecker --fresh RC=0`, `0` host paths) |
| `studies/aletheia_sop12_formal/verify_sop12_formal.py` | `624` | `26,778` | `7bff7e45f4364c4d` (`7bff7e45f4364c4d80e481ec182d94a8d0502cbd05c42c295d898579ec2fef18`) | Clean (`3x -I`, `9/9` R5, `0` host paths, `0` asserts) |
| `studies/aletheia_law2b_formal/Law2bTransformRescue.lean` | `611` | `33,188` | `1f23e61b1ad05390` (`1f23e61b1ad05390d05744d4d1b2684ead0a973ecded4e70b8164467e8786d63`) | Clean Pure-`Init` (`11/11` literal `[]`, `leanchecker --fresh RC=0`, `0` host paths) |
| `studies/aletheia_law2b_formal/verify_law2b_formal.py` | `661` | `29,225` | `152077ee42af792e` (`152077ee42af792ee7d4b00887d5941f7707cbc91ecb1de8aa226841c4838d33`) | Clean (`3x -I`, `10/10` R5, `0` host paths, `0` asserts) |
| `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/aletheia/sop12_guard.py` | `767` | `31,741` | `b1ed8c22c55a6874` (`b1ed8c22c55a6874c069fbc4621e4858771147cbb98e671b719f79dabe9830a9`) | Clean (`12/12` mutate, `0` host paths, `0` asserts; uncommitted in stale tree!) |
| `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/aletheia/law2b_rescue_guard.py` | `864` | `35,339` | `976dc3d0935c4d3a` (`976dc3d0935c4d3ac9cb6c6fecd11fc868ede5924761bea94a8f4b75b8ae4ab8`) | Clean (`25/25` mutate, `0` host paths, `0` asserts; uncommitted in stale tree!) |
| `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/tests/test_sop12_guard_r5.py` | `276` | `16,172` | `deed0a2b90ee6707` (`deed0a2b90ee670732f4d9b3334e547da74dc3994ac30c0abfdcfea0ef392771`) | Clean R5 suite (uncommitted) |
| `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine/tests/test_law2b_rescue_guard_r5.py` | `566` | `30,450` | `4d3d64befe07ae19` (`4d3d64befe07ae1989af0d802ae2a30c164a01cecf5607a1b1d9a2ef6b782657`) | Clean R5 suite (uncommitted) |
| `tools/tavily_client.py` + `scratch/TAVILY_SETUP_RECEIPT.md` | `432` / `103` | `16,865` / `10,405` | `5482907dbbe557c4` / `00c6d0ce37196af4` | Clean (`0` host paths, `0` secrets, `0` asserts, `chmod 600` key external) |
| `$HOME/.gemini/config/plugins/aletheia-research/{hooks.json,scripts/sop12_guard.py,tests/test_sop12_guard.py}` | `118/726/180` | `2.6K/28.8K/9.8K` | `6eb8f89cf32af043` / `2e9361156f0ad497` / `919a743c481131ce` | Live local plugin (NOT a git repo; mirror into `Foundation-0/aletheia` `adapters/` or `.agents/`) |
| `aletheia/cite_witness.py` (`aletheia cite-audit`, `CS-29`) | `0` *(spec only)* | `0` | *Spec in `NEO_LAB_ACQUISITION_MASTERPLAN.md` §6 (`d5e43d35...`)* | **NOT YET CODED** — requires implementation + `100%` `--guards` mutation before PR |

*(Reports on disk: `scratch/SOP12_BAKEIN_REPORT.md` `2d0f91f253a95abd`, `scratch/LAW2B_BAKEIN_REPORT.md` `2bce9e9afd56b79d`, `scratch/CORPUS_PASS114_RECEIPT.md` `5c04a79d7a5b4442`.)*

---

## §4 Actionable Execution Waves (`SOP-11b` / `SOP-14` / `SOP-15`)

### WAVE A — Private Team Collab Repos (`isPrivate == true` — Immediate `SOP-11b` `[PRE-AUDIT / TEAM-OPEN]` Push + `SOP-15` Issue Signpost + Concurrent Blinded External Audit)

> **Rule (`SOP-11b`):** Live `isPrivate == true` verified above. Push directly to team repo IMMEDIATELY after mechanical hygiene pass (scrub the 5 host paths, extract 2 Lean files, run `3x -I`, `audit-check --safety-scan --include-host-hygiene` `PASS`, `0` quarantined code, `WEIGHTS=0`), tag **`[PRE-AUDIT / TEAM-OPEN]`**, post `5–8L` issue signpost, and launch blinded external audits (`0` Gemini, `0` Claude `H4`) concurrently!

| Target Repo (`isPrivate: true`) | Destination Path(s) | Exact Artifacts Promoted | Required Pre-Push Hygiene | Issue Signpost (`SOP-15`) |
| :--- | :--- | :--- | :--- | :--- |
| **`Foundation-0/wc-opti`** (`main @ 6ae8e0f10e4b`) | `experiments/dec04_detreduce_gate0/`<br>`experiments/dec04_grand_convergence_s5/`<br>`experiments/dec04_harmonic_gauge_e8/`<br>`lean/UniversalJerkConservation.lean`<br>Update `experiments/INDEX.md` | **Track B1:** `probe_detreduce_gate0.py`, `detreduce_gate0_results.json`, `probe_fp4_cayley_bent4.py`, `probe_l20_wm_dnu.py`, `HUNT_LIVE_PROBES.md`, `NEO_LAB_ACQUISITION_MASTERPLAN.md`, `PORTAL_SELENITE_QWEN4_EXCAVATION.md`.<br>**Track B2:** `probe_grand_convergence_fusion.py`, `grand_convergence_fusion_results.json`, `grand_fusion_law2b_rescue_results.json`, `GRAND_CONVERGENCE_FUSION.md`, `GRAND_CONVERGENCE_DEC04_COMPENDIUM.md`, `probe_{bio_locomotion_opt,wild_evo_tournament,dad_civil_evo,jerk_aniso_opt,universal_jerk,flora_myco}.py` + JSONs/reports + extracted `UniversalJerkConservation.lean`.<br>**Track B3:** `probe_harmonic_gauge_fix.py`, `harmonic_gauge_probe_results.json`, `HARMONIC_GAUGE_PROBE.md`, `BEAUTY_MOL_NET_PROBE.md`, `probe_{mol_geom_oracle,aesthetic_net_shape}.py`. | Scrub host paths in `probe_detreduce_gate0.py:L999`, `probe_grand_convergence_fusion.py:L2173/2424/2460`, `probe_universal_jerk.py:L64`, `probe_harmonic_gauge_fix.py:L1704/1707`; extract `UniversalJerkConservation.lean` (`UNIVERSAL_JERK_PROBE.md:L206-286`) + compile `lean` `4.36.0`; add `SHA256SUMS`; run `audit-check --safety-scan --include-host-hygiene` `PASS`. | Post `[PRE-AUDIT / TEAM-OPEN]` signpost on **`#1`** (Qwen4 `sm_120`), **`#2`** (S5 + `DetReduce-Core` + `E₈+H64` + `PostTrain-KN`), **`#3`** (Universal Jerk Lean). |
| **`Foundation-0/wc-spec`** (`main @ 3e388b45fdca`) | `experiments/dec04_halo_rlvr_cure/`<br>`experiments/dec04_inverse_psychophysics/`<br>`experiments/dec04_formal_governance_lean/`<br>Update `experiments/INDEX.md` | **Track B5:** `PORTAL_COMMIT_TINKLING_EXCAVATION.md`, `PORTAL_SELENITE_QWEN4_EXCAVATION.md`, `PORTALS_DEC04_SYNTHESIS.md`, `NEO_LAB_ACQUISITION_MASTERPLAN.md` (`M4-Lite` Zone-B PDF Airlock), `probe_universal_jerk.py` (`AdamW-JerkBrake`), `probe_flora_myco.py` (`Plant 2-Count+Ca²⁺`).<br>**Track B4:** Copy `<TMP>/lean_check/QuasimetricHolonomy.lean` (`19` thms) + `lakefile.toml` + `probe_psychophysics_residual.py` + `psychophysics_residual_results.json` + `INVERSE_PSYCHOPHYSICS_EXPEDITION.md`.<br>**Track B6 Lean Corpus:** `Sop12ZeroDrop.lean` (`11/11` `[]`) + `Law2bTransformRescue.lean` (`11/11` `[]`) + verifiers. | **URGENT:** copy `QuasimetricHolonomy.lean` out of `/tmp/` and verify `leanchecker --fresh RC=0`; scrub host paths in `probe_psychophysics_residual.py:L53` & `probe_universal_jerk.py:L64`; add `SHA256SUMS`; run `audit-check --safety-scan --include-host-hygiene` `PASS`. | Post `[PRE-AUDIT / TEAM-OPEN]` signpost on **`#1`** (Qwen4 dual-frontier), **`#2`** (`+41` zero-Choice / `+49` Pure-`Init` Lean thms), **`#3`** (`J_q-CISPO` + `JerkBrake` + `Plant Ca²⁺` + Zone-B PDF Airlock). |
| **`Foundation-0/wc-showcase`** (`main @ c027fc8a7ad7`) | `scripts/sync_metrics.py` → `data/metrics.json`, `README.md` | Refresh telemetry payload after `wc-opti` & `wc-spec` Wave-A pushes land (`S5` `0.388x` blind, Gate 0 `GO sm_120a`, Wave-2 `34/34`, `+49` Dec-04 Lean thms = `2,433`). **DO NOT touch PR `#1` (`qualia-extract`).** | Run `3x -I -B scripts/sync_metrics.py --check` (`-I -B`, `-I -O -B`, `-I -B -W error`) + `audit-check --safety-scan --include-host-hygiene` `PASS`. | Post update on **`#2`**. |
| **`ahrazzle/halo-private`** (`work @ 2e91de0e3aab`) | `competition/` *(gated on Brev/H200 live runs)* | Preserve `competition/submission.yaml` `base_commit: "2e91de0e3aab1387d608845ecc3ec119c7924775"`; stage `DetReduce-Core` Fix A/B2 + `J_q-CISPO` + `AdamW-JerkBrake` + `Plant Ca²⁺` integration when live GPU receipts land. | Never overwrite `base_commit`; keep `WEIGHTS=0`, `audit-check PASS`. | N/A (`0` issues). |
| **`Foundation-0/aletheia-corpus`** (`corpus/bulk-initial-import @ a4b9c18617c5`) | Archival mirror (`expedition/`) | **ALREADY SYNCED through Pass `#114`** (`13,615` files, `2.150 GB`). Run Pass `#115` after copying `QuasimetricHolonomy.lean` & `UniversalJerkConservation.lean` into `expedition/studies/` so `/tmp/` proofs are archived permanently. **DO NOT touch PR `#2`.** | `3x -I --verify-only`, `sha256sum -c`, `merge-tree main/PR#2 CLEAN`, `PYCACHE=0`. | No issue spam (leave `#3` untouched). |

---

### WAVE B — Public Standalone Repos (`isPrivate == false` — Stage Clean Local Branches + Blinded External `PASS` Audit First; HOLD Push/PR for PI Sign-Off!)

> **Rule (`SOP-11b` / `SOP-13` / `SOP-14`):** Live `isPrivate == false` verified for EVERY repo below. Stage clean branches locally from up-to-date `origin/main`, scrub host paths & internal expedition/swarm IDs (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `#63xx`), verify `git merge-tree` against open peer PRs, run `3x -I` + `audit-check --safety-scan --include-host-hygiene` (`--lean-audit` if Lean), obtain blinded external `PASS` (`0` Gemini, `0` Claude `H4`), and **HOLD `git push` / `gh pr create` / issue comments for explicit PI sign-off!** On all `cql=configured` repos, **OMIT** custom `codeql.yml`.

| Priority | Public Target Repo (`isPrivate: false`) | Track | Proposed Clean Branch & Scope | CodeQL / Merge-Tree / Special Guardrails | Tracker Issue `#` |
| :---: | :--- | :---: | :--- | :--- | :---: |
| **B-P0** | **`Foundation-0/aletheia`** (`main @ 5fd1a241a83a`) | `B6` | **Branch 1:** `feat/cs33-cs34-sop12-law2b-guards` (`sop12_guard.py`, `law2b_rescue_guard.py`, R5 tests, CLI/diagnose wiring, `studies/aletheia_{sop12,law2b}_formal/`, plugin mirror, `tools/tavily_client.py`).<br>**Branch 2:** `fix/toctou-step-dir-nofollow` (4 security modules + 4 R5 test files from dirty `aletheia-s168-velocity-engine`).<br>**Branch 3 (after coding):** `feat/cs29-cite-witness` (`aletheia/cite_witness.py` per `NEO_LAB_ACQUISITION_MASTERPLAN.md` §6). | `cql=configured` (NO custom `codeql.yml`); **MUST rebase cleanly onto `origin/main @ 5fd1a241a83a`** (PR `#133` already merged; `8` open PRs — check `merge-tree`); run `280/280` tests + `leanchecker --fresh RC=0` + `12/12` & `25/25` mutate. | `#110` |
| **B-P0** | **`Moissanite-Labs/silikernels`** (`main @ 1ec2494c6adc`) | `B1` | `feat/detreduce-core-gate0-fix-a-b2` — `Fix A` (`2`-pass `pow2` seq-`amax` + `Q_safe` `int64` `O(log\|G\|)` Split-KV ATT `0` extra HBM pass) + `Fix B2` (`1`-pass `s_glob=1` Split-K GEMM `<=64x`) + `probe_detreduce_gate0.py` (scrub `L999`) + `probe_fp4_cayley_bent4.py`. | `cql=configured` (NO custom `codeql.yml`); `0` open PRs; local checkout on `v2-ampere-avx512-sass` -> branch cleanly from `origin/main`. | `#20` / `#2` |
| **B-P0** | **`Moissanite-Labs/siliquant`** (`main @ 7868b979f4db`) | `B3` | `feat/beehive-e8-h64-bw16-posttrain-kn` — `C3 Beehive E₈+H64` (`B>d\|d_in`, `-25.6%` vs `Z1+H64`), `BW16 = Λ_A(RM(1,4))` vs true index-2 `BW_16` (`d_min²=8`), `Boundary PostTrain-KN` (`-35.2% dPTQ4`), `bent_4` NVFP4/INT4 + scrubbed `probe_harmonic_gauge_fix.py` & `probe_dad_civil_evo.py`. | `cql=configured` (NO custom `codeql.yml`); **`5` open PRs (`#137,#135,#134,#129,#126`) — verify `git merge-tree` clean!** | `#138`, `#16` |
| **B-P0** | **`Foundation-0/math0`** (`main @ df559baf3167`) | `B4`, `B2` | `feat/quasimetric-holonomy-and-universal-jerk-lean` — standalone Pure-`Init` Lean `4.36.0` packages: `QuasimetricHolonomy` (`19` thms, copied from `/tmp/lean_check/`) + `UniversalJerkConservation` (`8` thms, extracted from `UNIVERSAL_JERK_PROBE.md` L206–286; recommend replacing `grind` with literal-`[]` proofs) + `VerifyAxioms.lean` + `lakefile.toml`. | `cql=not-configured`; `15` open PRs — isolate in fresh `packages/` subdirs & check `git merge-tree`; run `leanchecker --fresh RC=0`. | `#54` |
| **B-P1** | **`Moissanite-Labs/silitrain`** (`main @ 732a7b6296f6`) | `B2`, `B5` | `feat/bio-evo-jerk-optimizers-and-rlvr-stabilizers` — `JSAF-Opt`, `Coupled_BioEnsemble` (`SCS-Opt`, `O(d)`, `-50%` state, `0` SVD), `AdamW-JerkBrake`, `Plant 2-Count+Ca²⁺`, `Boundary PostTrain-KN` Subgroup Split Law, `W1 Sidewinder`, `W2b FallingCat L=0`, `J_q-CISPO` stabilizer. | `cql=not-configured`; `0` open PRs; scrub `probe_universal_jerk.py:L64` & `probe_harmonic_gauge_fix.py:L1704/1707`. | `#1` |
| **B-P1** | **`Moissanite-Labs/sililoop`** (`main @ bfad53c5f938`) | `B2`, `B4` | `feat/cataglyphis-weaver-myco-hodge-s5` — `W5 Cataglyphis S¹/T^k` `O(1)` ring, `C1 Weaver` `0`-param braided skip, `PreNorm Depth-Jerk Δ³h`, `C²Vent+Jerk` Anthill, `F1 Myco Dual-Currency MoE`, `F2 α*(q,ρ)`, `Hodge-Curl + Snowflake β=0.55` Attention, `S0..S5` Fusion bench. | `cql=not-configured`; `0` open PRs; scrub `probe_grand_convergence_fusion.py:L2173/2424/2460` & `probe_psychophysics_residual.py:L53`. | `#1` |
| **B-P1** | **`Moissanite-Labs/holosphere`** (`main @ c8b3713b3696`) | `B2` | `feat/cataglyphis-ring-fallingcat-minjerk-flow` — `W5 Cataglyphis` unitary ring + `W2b FallingCat` continual $SO(d)$ + `Coupled_BioEnsemble` + `Boundary PostTrain-KN` + `Min-Jerk Flow` Euler-4 (`-50.6%` 8D MMD). | `cql=configured` (NO custom `codeql.yml`); check `merge-tree` vs PR `#5`. | `#2` |
| **B-P1** | **`Moissanite-Labs/siliqwen`** (`main @ 1fc096fbffd3`) | `B1`, `B2` | `feat/qwen4-35b-a3b-sm120-cpu-ple-myco-plan` — `Qwen/Qwen4-35B-A3B` (`Apache-2.0`) `sm_120` CPU-PLE (`65.3 GiB BF16 / 19.7 GiB NVFP4`), `5.52M G_diag` + offline `GL(128)^16` `H128` PLE, `256E` `Myco-MoE` & `DetReduce` parity plan. | `cql=configured` (NO custom `codeql.yml`); `0` open PRs; strictly upstream `Qwen4` + `Apache-2.0` `GeoRefine` metadata (`0` `ulg`/`OBLITERATUS`!). | `#1` |
| **B-P1** | **`Moissanite-Labs/siligemma`** (`main @ 2b32f0b9af38`) | `B1`, `B5` | `feat/gemma4-nvfp4-detreduce-and-l20-qr-hook` — `Gemma-4-31B` `NVFP4 + int64` `0`-ULP RLVR parity + `20`-line lossless `L20` QR telemetry hook (`probe_l20_wm_dnu.py`, documenting `L20` falsification + BetaEdit confound). | `cql=configured` (NO custom `codeql.yml`); `0` open PRs. | `#1` |
| **B-P1** | **`Moissanite-Labs/holoemit`** (`main @ e0e843e3a118`) | `B1` | **Sequenced AFTER Wave C PR `#3` merges:** `feat/detreduce-fix-a-b2-sm120a-lean` — Pure-`Init` Lean `4.36.0` certs for `Fix A`/`Fix B2` (`ceil_pow2_order_invariant`, `Q_safe`, `MUFU.EX2`) + `.ptx -> HoloIR` re-parser. | `cql=configured` (NO custom `codeql.yml`); wait for PR `#3` (`dc0ec927e101`) merge first! | `#1` |
| **B-P1** | **`Foundation-0/incentre-lattices`** (`main @ 9701e93a83e7`) | `B3` | **Sequenced AFTER Wave C PR `#113` merges:** `studies/beehive-e8-h64-rm14-bw16-chain` — Bamana `RM(1,4)` → `Beehive E₈+H64` ($O(8)$ $B>d\mid d_{\text{in}}$) → `Λ_A(RM(1,4))` vs index-2 `BW_16` (`d_min²=8`) synthesis. | `cql=not-configured`; wait for PR `#113` (`e18db9dc6d9f`) merge + check `merge-tree` vs open PRs. | `#103`, `#110` |
| **B-P1** | **`Foundation-0/bayt-al-hikma`** (`main @ a66b43d1f897`) | `B2`, `B4` | **Sequenced AFTER Wave C PR `#26` merges:** `feat/sop16-classical-obstruction-certs` — Al-Tusi (`0.0` holonomic drift), Al-Kindi (Snowflake/Umami log-additivity obstruction), Ibn al-Haytham, Ibn al-Nafis, Ibn Sina, Al-Kashi (*muqarnas* honeycombs). | `cql=configured` (NO custom `codeql.yml`); wait for PR `#26` (`090f9112ac00`) merge first! | `#14` |
| **B-P2** | **`Foundation-0/continuum`** (`main @ d02c95b9885e`) | `B2`, `B4` | `feat/grand-convergence-four-kingdom-psychophysics` — cross-kingdom unification + Inverse Psychophysics Hodge-Curl + dynamical self-clearing kinetics. | `cql=configured` (NO custom `codeql.yml`); `9` open PRs — check `merge-tree`. | `#21` |
| **B-P2** | **`Foundation-0/cave-expedition`** (`main @ 4ae533e54144`) | `B2–B4` | `feat/caves-inverse-psychophysics-and-four-kingdom` — `P429` Inverse Psychophysics + `P430` 4-Kingdom Bio-Evo + `cave#38` Bamana-to-Blackwell chain. | `cql=configured` (NO custom `codeql.yml`); `7` open PRs — check `merge-tree`. | `#31` |
| **B-P2** | **`Foundation-0/bi0`** (`main @ 281b8b223a4c`) | `B2`, `B4` | `feat/mol-geom-self-clearing-and-psychophysics` — `probe_mol_geom_oracle.py` (`H1a` falsification, self-clearing `p=0.000181`), `hT1R1/T1R3` umami (`98.76%` rank-1), `keller_2016`/`snitz_2013` open-corpus findings. | `cql=configured` (NO custom `codeql.yml`); `0` open PRs; **strictly `0` `CC-BY-NC` / proprietary datasets!** | `#2` |
| **B-P2** | **`Moissanite-Labs/weft`** (`main @ f57061c67b98`) | `B2` | `feat/beaver-flood-shield-and-plant-ca2-firewall` — `C2 Beaver` + `F3 Plant 2-Count+Ca²⁺` rollback/spike shield. | `cql=configured` (NO custom `codeql.yml`); `10` open PRs — check `merge-tree`. | `#230` |
| **B-P2** | **`aska-physical/{optifab,venturi-collars,fibral-rigidity}`** | `B2` | `optifab`: `GraPHIC` (`MIT`) Spot-safe MDO + `mcdp-language` (`MIT`) co-design bridge; `venturi-collars`: `C²Vent+Jerk` continuous quintic draft; `fibral-rigidity`: `C1 Weaver` fail-safe truss + `F2 α*(q,ρ)`. | `cql=not-configured` across all 3; check `merge-tree` vs `optifab#26`, `fibral-rigidity#5`. | `optifab#3`, `venturi#4`, `fibral#6` |
| **B-P2** | **`Foundation-0/ground0`** (`main @ c689829dbca5`) | `B2,B4,B6` | **Sequenced AFTER `math0` & `aletheia` PRs merge:** register `+49` Dec-04 Pure-`Init` Lean `4.36.0` theorems (`2,384 -> 2,433`; note `UniversalJerk` axiom profile if `grind` remains!). | `cql=configured` (NO custom `codeql.yml`); check PR `#3`. | `0` |
| **B-P2** | **`siliconcordat/loom`** (`main @ 4957b15777a2`) & **`Moissanite-Labs/silistack`** (`main @ e04d4cc48c80`) & **`Foundation-0/gfq-codes`** (`main @ 6b4faac33566`) | `B1,B3` | `loom`: `DetReduce-Core` Fix A/B2 deterministic compute gate contract (align with `#9(D)`). `silistack`: `git pull --ff-only` local `73b70049 -> e04d4cc4`, then sync child manifests after Wave B lands. `gfq-codes`: clean-room $\mathbb{F}_3$ math audit ONLY (**ZERO copy from `license: null` `three-check-qutrit-codes`!**). | `cql=not-configured` across all 3; `silistack` local `main` is behind remote! | `loom#3`, `silistack#1`, `gfq#1–#5` |

*(Upstream External `SOP-23` Public PR Queue — **STAGED ONLY, ZERO UNSOLICITED PUSHES, PI SIGN-OFF REQUIRED**: `PriorLabs/autofit` [`Apache-2.0`, `postprocess.py:L292` f32 Hessian fix], `Fortuna-laboratories/lemma` [`Apache-2.0`, `tier1-verifier.yml` + `--reject-nonfinite`], `ojus1/Tinkling` [`NOASSERTION` — fill copyright + `6` fixes], `Tsotchke-Corporation/GeoRefine` [`Apache-2.0`, true index-2 `BW_16` + receipt/README + split-K], `rleshner/erdos-561` [`MIT`, restore green CI], `terrorproforma/GraPHIC` [`MIT`, `5` PRs], `nasqret/riemann-rev` [`0BSD`]. Issue-only license requests for `mit-zardini-lab/leanncd` & `hustvl/MoLT`.)*

---

### WAVE C — Existing Open PRs / Ready Branches Needing PI Merge/Push Sign-Off (`Track B7`)

| Target Repo (`isPrivate: false`) | PR `#` / Local Branch & SHA | Base `main` | CI / Audit / Merge Status | Exact PI Action Required |
| :--- | :--- | :---: | :--- | :--- |
| **`Moissanite-Labs/holoemit`** | **PR `#3`** (`feat/lean4-ptx-ir-lift @ dc0ec927e101`) | `e0e843e3a118` | **OPEN, `MERGEABLE`, `10/10` CI GREEN** (`python-verify 3.11/12/13`, `ir-lift-python-verify 3.11/12/13`, `lean436-formal-kernel`, `ir-lift-lean436-formal-kernel`, `Analyze (actions)`, `CodeQL`) | **PI Merge Sign-Off** (`#3` unblocks Wave B `DetReduce` Lean certs) |
| **`Foundation-0/bayt-al-hikma`** | **PR `#26`** (`feat/pure-init-choice-zero-and-c1-c2 @ 090f9112ac00`) | `a66b43d1f897` | **OPEN, `MERGEABLE`, `6/6` CI GREEN** (local `$HOME/Projects/bayt-al-hikma` clean at `090f9112ac00`) | **PI Merge Sign-Off** (`#26` unblocks Wave B `SOP-16` certs) |
| **`Foundation-0/incentre-lattices`** | **PR `#113`** (`feat/silver-polytope-pure-init-lean @ e18db9dc6d9f`) | `9701e93a83e7` | **OPEN, `MERGEABLE`, `3/3` CI GREEN** (`make verify` Py `3.11/12/13`; local `$HOME/Projects/incentre-lattices` clean at `e18db9dc6d9f`) | **PI Merge Sign-Off** (`#113` unblocks Wave B `E₈+H64`/`BW16` study) |
| **`Moissanite-Labs/transverse-interp`** | **LOCAL-ONLY** `feat/exp-ti-scale-01 @ e8dc896e54bd` (`$HOME/Projects/transverse-interp`, `dirty=0`, `5` files `+18,929L`) | `2f9a51f3cddb` | **NOT PUSHED TO REMOTE** (verified `4` remote branches: `main`, `feat/paper-assets`, `feat/whitening-hadamard-lean`, `43therean-patch-1`); **Blinded R2 PASS `0\|0\|8`** | Run `git merge-tree` vs open PRs `#6,#7,#8` + `audit-check`, then **PI Push + Open PR Sign-Off** |
| **`Foundation-0/aletheia`** | **DIRTY LOCAL** `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine` (`feat/study-s168-velocity-engine @ 81542364f6ad`, **`dirty=15`**, PR `#133` ALREADY MERGED) | `5fd1a241a83a` | **`7+` commits behind `origin/main`!** Holds `CS-33/34` (`sop12_guard.py`, `law2b_rescue_guard.py`, `280/280` tests) + TOCTOU `_step_dir_nofollow` (`NOT_ON_MAIN`!) | **Split & rebase onto `origin/main @ 5fd1a241a83a`** into 2 clean branches, run `280/280` + blinded audit, then **PI Push + Open PR Sign-Off** |

---

## §5 Strict License Purity & Zero-Copy Quarantine Firewall (`Law 5`)

**Verified Clean Scan:** Across all `19` Dec-04 Python scripts and Lean proof files audited on disk (`§3`), **`0/19`** contain copied quarantined code (`probe_psychophysics_residual.py:L31` is solely a docstring exclusion note listing forbidden datasets) and **`0/19`** contain bare `assert`s.

| Quarantine Category | Quarantined External Sources (**`0` BYTES COPIED INTO ANY WAVE A/B/C REPO!**) | Permitted Clean-Room / Permissive Alternatives |
| :--- | :--- | :--- |
| **`license: null` (All Rights Reserved)** | `mit-zardini-lab/{leanncd,pyncd,tsncd}`, `hustvl/MoLT` (+ embedded `erogol/BlaGPT`), `rleshner/three-check-qutrit-codes`, `rleshner/erdos-51`, `terrorproforma/maths`, `terrorproforma/spacecraft-trajectory-optmiser` (`SpacePDHCG`), `Infatoshi/rh-verification-receipts`, `Tsotchke-Corporation/ulg`, `tsotchke/{PINN,PIMC}`, `zdealveindy/anadat-r` | `mit-zardini-lab/mcdp-language` (`MIT`), `hustvl/MoDA` (`MIT`), `hustvl/MeT` (`Apache-2.0`), `rleshner/{erdos-561,graph-state-false-approvals}` (`MIT`), `terrorproforma/GraPHIC` (`MIT`), `Tsotchke-Corporation/{GeoRefine,bonsai-fidelity-study}` (`Apache-2.0`), `tsotchke/{quantum_geometric_tensor,eshkol,moonlab,libirrep,tensorcore}` (`MIT`), `Qwen/Qwen4-35B-A3B` (`Apache-2.0`), `Fortuna-laboratories/lemma` (`Apache-2.0`), `PriorLabs/autofit` (`Apache-2.0`), `nasqret/riemann-rev` (`0BSD`). |
| **`NOASSERTION` / `AGPL-3.0`** | `facebookresearch/HyperAgents` (`NOASSERTION`), `Tsotchke-Corporation/SolanaQuantumFlux` (`NOASSERTION`), `Tsotchke-Corporation/OBLITERATUS` (`AGPL-3.0`), `ojus1/Tinkling` (Apache-2.0 text with `NOASSERTION` copyright placeholder — metadata audit & upstream PR only, `0` code copy!) | Clean-room independent implementations from first-principles mathematics only. |
| **`CC-BY-NC` / Proprietary / Scraped Data** | `FlavorDB`, `BitterDB`, `snitz_2019` (`CC-BY-NC`), `goodscents`, `leffingwell`, `sisson_2024`, `dravnieks_1985`, `bushdid_2014`, `ravia_2020`, `weiss_2012` | Open permissive human psychophysics corpora only: `keller_2016` (`CC-BY-4.0`), `snitz_2013` (`PLOS CC-BY`), `lanl/color` (`BSD-3-Clause`), published 1957 Rothkopf / 1967 Wish numerical confusion matrices & `hT1R1/T1R3` published kinetics. |

---

## §6 Immediate Execution Sequence for Parallel Shipper & Audit Workers

1. **Step 1 (Immediate Mechanical Prep — `$0.00` CPU):**
   - Copy `<TMP>/lean_check/QuasimetricHolonomy.lean` (`7615a810f339073b`) out of `/tmp/` and extract `UniversalJerkConservation.lean` (`UNIVERSAL_JERK_PROBE.md:L206-L286`) into persistent `studies/` packages with `lakefile.toml` + `lean-toolchain` + `VerifyAxioms.lean` + `leanchecker --fresh RC=0`.
   - Scrub hardcoded host paths in the `5` scratch probe scripts (`probe_detreduce_gate0.py`, `probe_grand_convergence_fusion.py`, `probe_universal_jerk.py`, `probe_harmonic_gauge_fix.py`, `probe_psychophysics_residual.py`) when staging into repos.
2. **Step 2 (Wave A Immediate `SOP-11b` Team Push — `isPrivate == true`):**
   - Dispatch parallel shippers for **`Foundation-0/wc-opti`** (`B1/B2/B3`) and **`Foundation-0/wc-spec`** (`B4/B5/B6-Lean`), push tagged `[PRE-AUDIT / TEAM-OPEN]` with `SHA256SUMS` + `audit-check --safety-scan --include-host-hygiene` `PASS`, signpost issues `#1–#3`, refresh **`Foundation-0/wc-showcase`** (`data/metrics.json`), and launch concurrent blinded external audits (`0` Gemini, `0` Claude `H4`).
   - Run Corpus Pass `#115` on **`Foundation-0/aletheia-corpus`** once the 2 Lean files are persisted under `expedition/studies/`.
3. **Step 3 (Wave C PI Merge/Push Sign-Off + `aletheia` Rebase):**
   - Present `holoemit#3`, `bayt-al-hikma#26`, `incentre-lattices#113` (all `MERGEABLE`, `100%` CI GREEN) and `transverse-interp` `feat/exp-ti-scale-01@e8dc896e` (Blinded R2 PASS) to PI for merge/push sign-off.
   - Rebase & split `aletheia-s168-velocity-engine` (`dirty=15`) cleanly onto `Foundation-0/aletheia` `origin/main @ 5fd1a241a83a` (`CS-33/34` PR + TOCTOU `_step_dir_nofollow` PR), run `280/280` tests + `leanchecker --fresh RC=0` + blinded external audit.
4. **Step 4 (Wave B Local Branch Staging + Blinded External Audit — `isPrivate == false`):**
   - Stage clean branches locally across Wave B-P0 (`aletheia`, `silikernels`, `siliquant`, `math0`) and B-P1 (`silitrain`, `sililoop`, `holosphere`, `siliqwen`, `siligemma`, plus post-Wave-C `holoemit`, `incentre-lattices`, `bayt-al-hikma`), run `git merge-tree` + `3x -I` + `audit-check --safety-scan --include-host-hygiene` + blinded external `PASS`, then hold all public pushes/PRs and `SOP-23` upstream PRs for PI sign-off.
