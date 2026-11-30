# Post-Compaction Re-Anchor & Inventory Sweep (`Pass #101` Read-Only Receipt)

- **Generated (UTC):** `2026-11-29T23:16Z` | **Mode:** Strictly read-only verification (`0` GPU, `0` mutations to target tracks/repos/logs)
- **Linked Companion Note (`#5280`):** [SILQING_ISSUE4_NOTES.md](SILQING_ISSUE4_NOTES.md) (`$HOME/Projects/expedition/scratch/SILQING_ISSUE4_NOTES.md`, `47` L, `5,407` B, SHA-256 `9609a320964f4cb83367c9ae6ffa387b45e774329931cec5917611897ca0689d`, `audit-check PASS`)

---

## 1. `aletheia diagnose` (`CS-01..CS-31`) & Cartography / Audit Log Tail Integrity

### 1.1 `aletheia diagnose` (`aletheia 2.1.0`)
- **Command:** `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia diagnose $HOME/Projects/expedition` (also matched `--portals-path $HOME/Projects/expedition/cartography/frontier_portals.md`)
- **Result:** `status = RELAPSE_DETECTED` (`RC = 1`), `health_score = 81.7`, `alert_count = 3`, `warning_count = 0`
- **Automated Checks in `diagnose.py` (`CS-01..CS-12`, 12 patterns):**
  - `CLEAR` (`risk = 0`, 9 patterns): `CS-01` Static-Map Trap, `CS-02` Premature Dismissal Bias, `CS-03` Language Smuggling, `CS-04` Substitution Shadow, `CS-06` Local-Optimum Closure, `CS-07` Provenance Inflation, `CS-08` Compute Leakage, `CS-09` Finite-Sample / Support-Truncation Mirage, `CS-11` Unit-Gauge / Radix Fragility.
  - `ALERT` (3 patterns, legacy expedition files):
    - `CS-05` Glass Gate (`risk = 100`, 6 findings): `verification/checks/check_015_aletheia_framework.py`, `probes/fractals/probe_all_n_theorem.py`, `probes/fractals/probe_dn_fold_exact.py`, `probes/fractals/probe_e8_spinor_fold.py`, `probes/gravity/probe4_witness_zeno_schur.py`, `synthesis/optimal_inertia_rank.py`.
    - `CS-10` Sparse-Collision Denominator Collapse (`risk = 60`, 1 finding): `verification/checks/check_031_audit040_aletheia_v12.py`.
    - `CS-12` Trust-Boundary Shadow (`risk = 60`, 1 finding): `verification/checks/check_057_audit067_aletheia_v140.py`.
- **Policy / Methodology Patterns `CS-13..CS-31` (not automated in `diagnose.py`; governed by `QUICK_REFERENCE.md`, `SKILL.md`, `UNIFIED_OPERATOR_ATLAS.md`, `EXPEDITION_LIVING_LEDGER.md`, `VALUE_CAPTURE_LEDGER.json`):**
  - `CS-13` Citation-Trail Search & `CS-14` One-Sided Verifier (`QUICK_REFERENCE.md` / `SKILL.md`).
  - `CS-15` reconciled into `CS-26`; `CS-18..CS-25` gate/ledger invariants (`CS-18` random-edit wall, `CS-19` exact/AST hygiene, `CS-20` bifurcation-blind extrapolation, `CS-21` boundary-cost compiler, `CS-22` hardening treadmill, `CS-23` ledger parity, `CS-24` mock-anchor silicon divergence, `CS-25` zero-stranded shipment policy in `VCL`).
  - `CS-26` Context-Bloat & Cold-Cache Reactivation Trap (`SOP-17`), `CS-27` Depth-0 Portal & Single-Platform Tunnel Vision (`SOP-18`), `CS-28` Domain-Silo Portal Blindness (`SOP-19`), `CS-29` Fat-Coordinator / Inline-Orchestrator Bloat (`SOP-20`), `CS-30` Kaizen Blindspot & Recurring Pipeline Churn (`SOP-21`), `CS-31` Premature Breakthrough Closure / Unexplored Unlock-Horizon (`SOP-22`).

### 1.2 `frontier_portals.md` & `AUDIT_LOG.md` Tail Integrity
| Artifact | SHA-256 | Lines | Bytes | CRLF / EOF NL | Tail Integrity & `audit-check` Notes |
|---|---|---:|---:|---|---|
| `$HOME/Projects/expedition/cartography/frontier_portals.md` | `a9d074ce5927e2819f2cce298f4643dc6b94d7242f66b0240660899708446227` | `3,945` | `1,127,475` | `0` CRLF / `\n` EOF | `135` portals (`Portal 181`..`Portal 315` at L3943-3945); tail `200` lines clean (`0` leaks, `0` safety findings). `audit-check` exits `1` solely due to `5` legacy `unix_home_path` hits (`L5, L6, L112, L121, L786`). |
| `$HOME/Projects/expedition/verification/AUDIT_LOG.md` | `7a7d2c230a988d33a8a15f2a3b2d336c7ac93eb62cbb94c43a02cbb3ee39592c` | `8,460` | `2,899,571` | `0` CRLF / `\n` EOF | `893` headings; cleanly ends at `AUDIT-S230-HINGED-ANNA-R4` (`L8456-8460`) after `AUDIT-S231-QA-SELFDISTILL-R1` (`L8450-8454`); tail `200` lines (`L8261-8460`) clean (`0` leaks, `0` CRLF, `0` safety). `audit-check` exits `1` solely due to `385` legacy leak hits (latest at `L6907`). |

---

## 2. `SILISTACK_ISSUE1_REPLY_DRAFT.md` Hygiene & Internal-ID Check

- **File:** `$HOME/Projects/expedition/scratch/SILISTACK_ISSUE1_REPLY_DRAFT.md` (`94` lines, `14,577` bytes, LF-only UTF-8)
- **SHA-256:** `bb00571476f956cc07f92e8088dec7a89405825b2fba395e70bd6ab04663832`
- **`aletheia audit-check --safety-scan --include-host-hygiene`:** **`PASS`** (`RC = 0`, `files_scanned = 1`, `crlf_count = 0`, `leak_count = 0`, `safety_findings_count = 0`, `path_findings_count = 0`, `symlink_count = 0`).
- **Independent Regex Scan (`0` matches across all patterns):**
  - `Track S*` (`0`), standalone `S\d{2,3}` (`0`), `EXP-Q*` (`0`), `KG-*` (`0`), `SOP-*` (`0`), `CS-*` (`0`), `AUDIT-*` (`0`), `#5xxx` (`0`), `unix_home_path` / `$HOME` (`0`), `Pass #N` (`0`), `Wave-N` (`0`), `Portal N` (`0`), `R1..R7` (`0`), `Law 1..5` (`0`), `Kaizen` (`0`), `scratch/` (`0`), personal user (`0`).
- **Verdict:** Clean and safe for maintainer review / external posting on `Moissanite-Labs/silistack#1`.

---

## 3. Flagship Model Roster (`silqing -> siligemma -> siliqwen -> holosphere`) & HF/GH Correspondence

### 3.1 `silqing` Identity Resolution
- **`silqing` resolves to HF [`ahrazzle/Silqing`](https://huggingface.co/ahrazzle/Silqing)** (`thinkingmachines/Inkling-2-Mini` flagship, `.slqi`) paired with GitHub [`Moissanite-Labs/silqing`](https://github.com/Moissanite-Labs/silqing).
- **`SiliQing` (CamelCase `Q`)** and **`SiliLing`** have **`0`** HF repos (`ahrazzle` / `Moissanite-Labs` / `M-Labs`), **`0`** GitHub repos (`Moissanite-Labs`), **`0`** `$HOME/hf-releases/` directories, and **`0`** entries in `VALUE_CAPTURE_LEDGER.json`.

### 3.2 Live HF Collection: `ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008`
- **Title:** `SiliQuant Flagships` | **Visibility:** `private = False` | **Owner:** `ahrazzle` | **Items (`4`):**
  - `pos=0`: `ahrazzle/SiliQwen-2.0` (`object_id = 6b0b519d2cbcb3cea979d524`)
  - `pos=1`: `ahrazzle/SiliGemma-2.0` (`object_id = 6b0ab7c0294d30cac45909e6`)
  - `pos=2`: `ahrazzle/Silqing` (`object_id = 6b0a89da58bd6cabd50b08af`)
  - `pos=3`: `ahrazzle/SiliSphere` (`object_id = 6b0af20b883ed7061e18a8f8`)

### 3.3 4-Flagship Cross-Platform Matrix (PI Order: `silqing -> siligemma -> siliqwen -> holosphere`)

| Order | Key | Live HF Repo & Commit (`private=False`) | Current Version / Quant Format / Artifact | License & Base Model | Local `$HOME/hf-releases/` & VCL Status | Corresponding GitHub Repo (`Moissanite-Labs/*`, `private=False`) |
|---|---|---|---|---|---|---|
| `1` | **`silqing`** | `ahrazzle/Silqing` @ `8102497a5f40966d0a48f156c46a94d22274e8ba` (`2026-11-29T22:58:50Z`, `downloads=0`, `likes=1`, `library=custom-cuda`) | **V2** (`v2_post_r2_live_verified`), `silqing-formb-v1` (`.slqi` `inkling2_formb.slqi` `12,067,738,528 B`, `ZERO_TABLE_SOA_3125BPW`, `A_16` Block-H4 + `168` BF16 loops, `sm_86` + `AVX-512`) | `apache-2.0` (inherited from `thinkingmachines/Inkling-2-Mini`) | `staging-silqing-1.0` (`9` files, lacks `config.json`); VCL `hf_artifacts['Silqing']` = `SHIPPED_HF` (stale `hf_commit=2303a7aa...`) | **`Moissanite-Labs/silqing`** \| `default=main` @ `9fa33b768bf6f6442a31894944e70068de819340` (`V1` pre-audit) \| `code-scanning=not-configured` \| Open PRs: `1` (`#2` `silqing-v2` @ `e2afdae57a6d`) \| Open Issues: `3` (`#4`, `#3`, `#1`) |
| `2` | **`siligemma`** | `ahrazzle/SiliGemma-2.0` @ `d50c1c238187ca63a639abd8a64cb4dc60d88914` (`2026-11-28T15:50:37Z`, `downloads=660`, `likes=0`, `library=custom-cuda`) | **V2** (`SiliGemma V2`), `slgb-v1` (`.slgb` `gemma4_formb_g32.slgb` `2,094,062,080 B`, `4.5 bpw` `g=32` `A_16` Block-H4 + `Hamming(72,64)` SECDED + `IRIS`, `sm_86` 47-kernel) | `apache-2.0` (inherited from `google/gemma-4-E2B-it`) | `staging-siligemma-2.0` (`11` files); VCL `hf_artifacts['SiliGemma-2.0']` = `SHIPPED_HF` (`d50c1c2381...`) | **`Moissanite-Labs/siligemma`** \| `default=main` @ `4374dfd57f542c62a21e012a08b1dd0a57e416a5` (PR `#5` merged) \| `code-scanning=configured` \| Open PRs: `0` \| Open Issues: `2` (`#6`, `#1`) |
| `3` | **`siliqwen`** | `ahrazzle/SiliQwen-2.0` @ `1075f43cc7a6c0dc8d45fed819e8a08c6c4c62fc` (`2026-11-28T22:11:38Z`, `downloads=139`, `likes=0`, `library=custom-cuda`) | **V2** (`SiliQwen 2.0`), `.slqw v2` (`siliqwen_2.0_u1_mxfp8.slqw` `912,714,688 B`, `U-1` `Sloane Had.16.3 + ActGram-EF` `4.500 bpw` + `MXFP8` `8.25 bpw` `L0/L27` + SECDED + `IRIS`, `sm_86` 49-kernel) | `apache-2.0` (inherited from `Qwen/Qwen2.5-1.5B-Instruct`) | `SiliQwen-2.0` (`13` files) + `siliqwen-2.0-stage1` (`10` files); **VCL DRIFT:** `hf_artifacts['SiliQwen-2.0']` is **MISSING** (`siliqwen-2.0-stage1` & `track-s194` still `QUEUED_ACTIVE`) | **`Moissanite-Labs/siliqwen`** \| `default=main` @ `b9558de40c6046b72c5419b8cd5649861fb9f991` (PR `#2` merged) \| `code-scanning=configured` \| Open PRs: `0` \| Open Issues: `2` (`#3`, `#1`) |
| `4` | **`holosphere`** | `ahrazzle/SiliSphere` @ `1a9d546f41fbd983361c6b8aa333bfaa0d6c83ef` (`2026-11-28T17:10:04Z`, `downloads=251`, `likes=0`, `library=transformers`) | **V5** (`HoloSphere-V5` 15M / `SiliSphere`), `A_16` Block-H4 + `Hamming(72,64)` SECDED + `IRIS` (`model.safetensors` `9,020,624 B` + `silisphere_v5_15m.slhs` `9,942,656 B`, `sm_86` 14-kernel) | `apache-2.0` (from-scratch `Moissanite-Labs/holosphere`) | `staging-silisphere-1.0` (`11` files); VCL `hf_artifacts['SiliSphere']` = `SHIPPED_HF` (`1a9d546f41...`) | **`Moissanite-Labs/holosphere`** \| `default=main` @ `eee64e67b4a7195fc2a302a6156fc47f5ecf4965` (PR `#21` merged) \| `code-scanning=configured` \| Open PRs: `1` (`#5`) \| Open Issues: `5` (`#23`, `#22`, `#20`, `#14`, `#2`) |

### 3.4 `Moissanite-Labs/silqing#4` Summary & Design Constraints (Full Dump in `SILQING_ISSUE4_NOTES.md`)
- **Issue `#4` (`open`, `@zero-aska`, `2026-11-29T23:04:42Z`, `0` comments):** *"HF upload checklist: include root config.json so Hub download tracking is active"*.
- **Root Cause:** Repos with `library_name: custom-cuda` do not trigger HF Hub download tracking (`trackDownloads: false`) without a root `config.json`.
- **Hotfix Applied on HF:** Commit `8102497a5f40966d0a48f156c46a94d22274e8ba` added `config.json` (`2,722 B`, SHA-256 `a7a349601f0984c4abf999c480ef775d8567d21f5f84b4e8a3e035b44f288dc`, copied from `thinkingmachines/Inkling-2-Mini`), flipping `trackDownloads` to `true` without altering existing checksummed files.
- **Constraints for Next `SiliQing` HF Upgrade:**
  1. Ship root `config.json` inside staging from day one (no Hub download backfill) and include `config.json` in `SHA256SUMS` + `silqing_verification_receipt.json` (`file_sha256`) before upload (currently HF `SHA256SUMS` has 8 files excluding `config.json`, local `staging-silqing-1.0` lacks `config.json`, and VCL lags at `2303a7aa...`).
  2. Keep README `hf download <repo> --local-dir ...` fetching full repo (or `config.json` explicitly alongside `.slqi`), and honor `#3` disclosure constraints (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`, receipt/README binding in `verify_silqing.py`, no unbacked Lean claim).

---

## 4. Live GitHub Inventory (`13` Requested Repos + `3` Sibling Flagships + `math0` Branch)

| Repository | `isPrivate` (`visibility`) | `default_branch` | Live `headRefOid` | Open PRs | `code-scanning/default-setup` |
|---|---|---|---|---|---|
| `Moissanite-Labs/silistack` | `false` (`public`) | `main` | `73b70049564d00f7f6e738a3158a56ddc7077eb1` | `0` | `not-configured` |
| `Moissanite-Labs/siliquant` | `false` (`public`) | `main` | `275ee6c2eff1c067622f0655840bde4efd4e9f4e` | `2` (`#129`, `#126`) | `configured` |
| `Moissanite-Labs/silikernels` | `false` (`public`) | `main` | `9867a8ff70bf8baddec728955cc6b84af8a08ddb` | `0` | `configured` |
| `Moissanite-Labs/silisense` | `false` (`public`) | `main` | `94815d4000475358a9ffefb1231dcf35a3b81c3a` | `1` (`#6` draft) | `configured` |
| `Moissanite-Labs/holosphere` | `false` (`public`) | `main` | `eee64e67b4a7195fc2a302a6156fc47f5ecf4965` | `1` (`#5`) | `configured` |
| `Moissanite-Labs/weft` | `false` (`public`) | `main` | `6f1611518f0aeb3b16d8e1885ffd667b00dfce1c` | `7` (`#240, #239, #182, #181, #180, #173, #171`) | `configured` |
| `Foundation-0/math0` | `false` (`public`) | `main` | `7c11233e0394ecde2fc113684ef2530a96e7d105` | `22` (`#50, #49, #48, #43, #42, #37..#30, #24, #23, #21, #20, #17, #9, #4, #3, #1`) | `not-configured` |
| `Foundation-0/quotient-lp-bounds` | `false` (`public`) | `main` | `f01502d3e0a0a0df4264fbed57c022984588daef` | `1` (`#5`) | `configured` |
| `Foundation-0/aletheia` | `false` (`public`) | `main` | `aacab79fa54a0b3edec407e56636c30ae3e00e74` | `5` (`#131, #130, #109, #107, #96`) | `configured` |
| `Foundation-0/bayt-al-hikma` | `false` (`public`) | `main` | `a66b43d1f897b689b29d62331be09cdcc0a4f741` | `2` (`#19, #10`) | `configured` |
| `Foundation-0/cave-expedition` | `false` (`public`) | `main` | `3156ffc6daaac741e00595255b8b13c679f4c2b4` | `4` (`#30, #27, #26, #1`) | `configured` |
| `Foundation-0/continuum` | `false` (`public`) | `main` | `c88b7d5f0ad11aad6763511a6b1efe95da21fe57` | `4` (`#23, #19, #8, #1`) | `configured` |
| `Foundation-0/aletheia-corpus` | `true` (`internal`) | `main` | `e63ac7cf01d8f6543daa8136838fc7b0a76a4730` | `2` (`#2` draft, `#1`) | `HTTP 403` (Code Security disabled) |
| `Moissanite-Labs/silqing` *(flagship)* | `false` (`public`) | `main` | `9fa33b768bf6f6442a31894944e70068de819340` | `1` (`#2`) | `not-configured` |
| `Moissanite-Labs/siligemma` *(flagship)* | `false` (`public`) | `main` | `4374dfd57f542c62a21e012a08b1dd0a57e416a5` | `0` | `configured` |
| `Moissanite-Labs/siliqwen` *(flagship)* | `false` (`public`) | `main` | `b9558de40c6046b72c5419b8cd5649861fb9f991` | `0` | `configured` |

- **`Foundation-0/math0` branch `feat/sidon-gramian-heritage-lean4`:** **`EXISTS`** @ `8a464193b75840808c54a61dea5e2bdd289de091`.

---

## 5. `Track S230` & `Track S231` Readiness for Blinded 2-CLI R5 / R2 Sign-Off

Both directories are **READY** and passed live read-only CPU-only verification (`6x -I --check`, `--cpu-selftest`, `aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors`). In-flight audit snapshots (`$HOME/.cache/aletheia-snaps/s230_audit`, `s231_audit`) are active from `#5276`/`#5277`.

### 5.1 `Track S230` (`$HOME/Projects/expedition/track-s230-hinged-anna-gpu/` -> R5 Sign-Off)
- **Immutable Anchors (Preserved Verbatim from R1..R4):**
  - `PREREG.json`: `8705ba42dcec0b104d07e9139305958d367e332a465cc533a2d4d194ac899380` (`7,691` B)
  - `outcomes.json`: `0ee71ac44f413b30ba19d2852bbeb1c38cd093f07d37cee0a4b08695ad3857a3` (`29,674` B)
- **R4 Fix Hashes (`AUDIT-S230-HINGED-ANNA-R4.md` `9964e33d...` -> Current Disk):**
  - `run_s230_hinged_anna_gpu.py`: `fe71f3438b5cfa09483483f3d886cdf2d771f9d37451ca6ad0f0f9c13686f0ce` -> **`c081c4deffaf787c6eb1bcbce44802fe6b347f18b8edac96f2c9329165cc26bb`** (`257,376` B)
  - `STAGE1_VERDICT.json`: `4ef82292ffb81d738c6d4a97682875cee1c8d2fe5a8d222afc73a9cc8be001f5` -> **`fb05048810bc5d0076b206df0bf842281eda25960735afe24436c5f2344cc75b`** (`35,001` B; `--check` `verdict_canonical_sha256` = **`21aaafbd1e50c455e59824bd30a7304ab31ad76c27c38923ce8c446271212bc0`**)
  - `STAGE1_REPORT.md`: `37108a093c8cd83059950de74543d0451ee1409deb7e44d321b50a82c7e8fe34` -> **`fedae5880f1e96e0493129b93558877a40ac4744100ced09456d656d1a3323a5`** (`8,712` B)
- **Read-Only Gate Checks (`PASS`):**
  - `6x -I --check`: `1/1` unique bit-identical output (`RC=0`; raw stdout `c06b1c7747e5fb2ec92619236281bdf088cd604a18c1f0fd2fec120829e1905c`, stripped `231d2c3ee4bad11d3bdb37872179e63b90c4a419fccfe478bde9043b788882ab`), `decision = FALSIFIED`, `overall_pass = False`, `KG-1..4 = T/F/F/T`, `72` R5 probes.
  - `--cpu-selftest`: `CPU_SELFTEST_PASS` (`exact_q_all_passed = true`, `ast_clean = true`, `dir_hygiene_clean = true`, `72` R5 probes).
  - `aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors`: **`PASS`** (`5/5` files, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` safety/ancestor findings).

### 5.2 `Track S231` (`$HOME/Projects/expedition/track-s231-qa-selfdistill-k2/` -> R2 Sign-Off)
- **Immutable Anchors (Preserved Verbatim from R1):**
  - `PREREG.json`: `24e69a5724112bdd49ec652ea8d6e8bc68a1ca48eee4c8be8e691f16efaaca0a` (`11,272` B)
  - `paired_outcomes.json`: `af752b98a088d614c64eb8627728faef4da26947e37fb1b7d6461c127e50529c` (`749,467` B)
- **R1 Fix Hashes (`AUDIT-S231-QA-SELFDISTILL-R1.md` `7722a4d6...` -> Current Disk):**
  - `run_s231_qa_selfdistill.py`: `496bc8a9c1f22a1e5cfca716f975903da67a38b52f65495f2ea604c3bde23ee` -> **`11119db361a5e735f68982d39ec9f7dcf27d25c5f764643f14911f0c745b80b3`** (`425,544` B)
  - `STAGE1_VERDICT.json`: `3c61af22b835eda82b4cdd3a865c83112e04a2a20dd16c87bb975b67f73ac915` -> **`5efe44629abaf12e6c2ae09d3e8182ef452fe7355a9b7aea65dde7539010b01f`** (`81,438` B)
  - `STAGE1_REPORT.md`: `20cafda0194b9ba10f15b431c043f1eadd4e630a36f17283ef2e13a9c9754269` -> **`ae6fba074caf5a926f68d55d44721cd6607d10d084aeb1c1d3b7689608e29b9a`** (`8,271` B)
- **Read-Only Gate Checks (`PASS`):**
  - `6x -I --check`: `1/1` unique bit-identical output (`RC=0`; raw stdout `a5b7df60bfd4c48e13a92086bfb0c7f9cdf9eac9aced51af74210066fe1aa3d9`), `decision = FALSIFIED`, `overall_pass = False`, `KG-1..4 = F/F/F/T`, `92` R5 probes.
  - `--cpu-selftest`: `CPU_SELFTEST_PASS` (`exact_q = {had163: true, qrge2: true, zobolt: true}`, `0` hygiene defects, `92` R5 probes).
  - `aletheia audit-check --safety-scan --include-host-hygiene --strict-ancestors`: **`PASS`** (`5/5` files, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` safety/ancestor findings).
