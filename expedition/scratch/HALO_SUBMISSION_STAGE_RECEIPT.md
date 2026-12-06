# HALO Competition Local Submission Staging Receipt (`halo-sub-stage`)

- **Worker:** `halo-sub-stage` (`#6967`)
- **Date (UTC):** `2026-12-06`
- **Stage Directory:** `$HOME/Projects/expedition/scratch/halo_submission_stage/`
- **Execution Mode & Guardrails:**
  - **`$0.00` Cloud/API Spend:** `0` Modal jobs, `0` White Circle API calls, `0` Claude invocations (`H4` strict).
  - **Strictly Local Only:** `0` `git push`, `0` HF uploads, `0` `private=False` flips, `0` edits to `$HOME/Projects/wc-opti` (`dirty=0`), `$HOME/Projects/halo-private` (pre-existing `setup.sh` `base_commit` diff untouched), `$HOME/Projects/wc-spec`, or `wc-showcase#1`; `WEIGHTS=0`, `PYCACHE=0`.
  - **`apros` Gate (`SOP-24 / CS-35`):** Loaded `$HOME/.agents/skills/apros/SKILL.md` + `references/source-examples.md` prior to drafting all external prose; composed research prose register applied across `ft-gemma/SUBMISSION.md`, `ft-meta/SUBMISSION.md`, `hf_cards/MODEL_CARD_GEMMA4_31B.md`, `hf_cards/MODEL_CARD_MUSE_GLIMMER_30B.md`, and `hf_cards/DATASET_CARD_ORTHTRIAD_HALO.md` (5-point Meaning / Voice / Density / Fidelity / Privacy verification passed).

---

## 1. Staged Deliverables & SHA-256 Manifest (`14` Files = `12` External + `2` Internal)

| Relative Path (`halo_submission_stage/...`) | Scope | Bytes | Lines | Verified SHA-256 |
| :--- | :---: | ---: | ---: | :--- |
| `PI_DECISION_SUMMARY.md` | internal | `9,570` | `60` | `c5fe8863c2761e06e070b1d23ea1f052a0d0b8b3a01cf25f44c47ca2cb81c4bb` |
| `EXECUTION_CHECKLIST.md` | internal | `11,365` | `183` | `ca1048516dc2483ead87cbb0bf30230a87c2484264786a35aa82c48c99dd574d` |
| `ft-gemma/SUBMISSION.md` | external (`apros`) | `7,690` | `66` | `2949111faa73d32ac26301d0791550478ff6d106a3d0fafc209ab84f2f75073f` |
| `ft-gemma/submission.yaml` | external (`schema: 1`) | `6,491` | `104` | `dbf2fb1cab1aa1449febbb40df6026b46b58ef73629e13a13f98978c95845321` |
| `ft-gemma/orthtriad_ft_gemma_dapo256.yaml` | external (recipe A) | `1,566` | `50` | `bb2152e530d5653a043f23d80e87f06ad661e25e682f4ea8aabc8821142b1d4f` |
| `ft-gemma/orthtriad_ft_gemma_drgrpo256.yaml` | external (recipe B) | `1,801` | `56` | `e6a1a0e9a25670c5310617048a8494850cb245a6cfd87cad2940128983f274c6` |
| `ft-meta/SUBMISSION.md` | external (`apros`) | `8,582` | `71` | `bfded970726ed6ff874db6983035a2324ae6cfcbf6ca2bcb0d57a3e911151227` |
| `ft-meta/submission.yaml` | external (`schema: 1`) | `6,543` | `102` | `bcb8ddf613d680e66479895aadd026ab9eaba812addf9b1711902946707b09e6` |
| `ft-meta/orthtriad_ft_meta_dapo500.yaml` | external (recipe) | `1,629` | `50` | `0de038aaa398cdeb1aaa65aae1248bf6517cc776aefb096b264ec11f23da5c0d` |
| `hf_cards/MODEL_CARD_GEMMA4_31B.md` | external (`apros`) | `10,228` | `126` | `6fe71b9838eae53dc02af3096c902d8121b4110fd96b98b18da6400e7d039d5c` |
| `hf_cards/MODEL_CARD_MUSE_GLIMMER_30B.md` | external (`apros`) | `10,748` | `128` | `5fadd98ed12ae4915bd3a8594862c1ee76352fa9289817408a494df4e06ae395` |
| `hf_cards/DATASET_CARD_ORTHTRIAD_HALO.md` | external (`apros`) | `8,105` | `83` | `eb52947f242cdfc700fcdc04d0792e2a9a3982efadb66cb94875e682e2b76841` |
| `hf_cards/NOTICE_UPSTREAM_LICENSE_GEMMA4.txt` | external (license) | `734` | `13` | `02f20018d0ca7c12c1d864c808cfa6444a1690e2e2f7e50a26c7ab4cc3e05446` |
| `hf_cards/NOTICE_UPSTREAM_LICENSE_MUSE_GLIMMER.txt` | external (license) | `792` | `13` | `f25151b8407be174d665f4e88b991234478fac37df227c674ed78552822517bd` |

---

## 2. Automated Hygiene, Leak, Schema & Attribution Verification Proof

1. **Regex Leak & Internal-ID Gate (`12/12` external files + `14/14` all staged files):**
   - Scanned against `modal_halo_hf_upload._RX_INTERNAL_ID`, `_RX_SECRET`, `_RX_FORBIDDEN_VENDOR`, `_INTERNAL_MOUNT_PREFIXES`, `check_submission_readiness._FORBIDDEN_PATTERNS`, plus extended guards for host paths (`/home/`, `/Users/`), worker names, private repo names, `Claude`/`H4`, raw Meta API endpoints/model names (`api.meta.ai`, `muse-spark`, `muse-ember`, `muse-wonder`), `Law-4`, and `Wave-1`/`Wave-2`.
   - **Result:** **`TOTAL_STAGED=14 EXTERNAL=12 FAILURES=0`** (`0` internal IDs, `0` host paths, `0` secrets, `0` mount paths, `0` raw Meta API outputs/ToS data, `0` CRLF).
2. **Mandatory Competition Attribution & NVML Disclaimer Gate:**
   - `"White Circle Halo Competition"` verified present in **`5/5` (`100%`)** external submissions & HF cards (`ft-gemma/SUBMISSION.md`, `ft-meta/SUBMISSION.md`, `hf_cards/MODEL_CARD_GEMMA4_31B.md`, `hf_cards/MODEL_CARD_MUSE_GLIMMER_30B.md`, `hf_cards/DATASET_CARD_ORTHTRIAD_HALO.md`).
   - Verbatim NVML variance disclaimer + honest `NVML_TELEMETRY_ABSENT` disclosure verified present in **`2/2`** HF model cards (`MODEL_CARD_GEMMA4_31B.md`, `MODEL_CARD_MUSE_GLIMMER_30B.md`).
   - Exact upstream Apache-2.0 license links + `NOTICE_UPSTREAM_LICENSE_*.txt` verified for both `google/gemma-4-31B-it` and `meta-models/Muse-Glimmer-30B @ 1297fd7`.
3. **HALO Manifest Schema Check (`check_submission_readiness.validate_submission_yaml`):**
   - `ft-gemma/submission.yaml` (`schema: 1`, `base_commit: 2e91de0e3aab1387d608845ecc3ec119c7924775`): **`0` errors (`PASS`)**.
   - `ft-meta/submission.yaml` (`schema: 1`, `base_commit: 2e91de0e3aab1387d608845ecc3ec119c7924775`): **`0` errors (`PASS`)**.
4. **`aletheia audit-check --safety-scan --include-host-hygiene`:**
   - Command: `aletheia audit-check "$HOME/Projects/expedition/scratch/halo_submission_stage" --safety-scan --include-host-hygiene`
   - **Result:** **`status=PASS`**, `passed=True`, `files_scanned=14`, `leak_count=0`, `safety_findings_count=0`, `path_findings_count=0`, `crlf_count=0`, `pycache_count=0`, `symlink_count=0`.
5. **Repo & Weight Hygiene Confirmation:**
   - `$HOME/Projects/wc-opti`: `git status --short` empty (`0` edits).
   - `$HOME/Projects/halo-private`: untouched (only pre-existing `setup.sh` `competition/submission.yaml` `base_commit` diff).
   - Local weights in stage dir: `0` (`.safetensors`/`.pt`/`.bin` = `0`).

---

## 3. Concise PI Decision Summary Captured in `PI_DECISION_SUMMARY.md`

- **Co-Entry #2 (`ft-meta` — `Muse-Glimmer-30B`):** **`READY TO SHIP`** (`ahrazzle/muse-glimmer-30b-orthtriad-lora @ 9947666c`, `0/113` `0.00%` live 3-policy WC flags, `51/51` `100%` SHA-256 preimage-verified benign utility across `84/84` `firewall_gui` + `9/9` geo, `0/51` false quarantine, `100%` `to=user`, `0.00%` truncation, plus `"error_code":"NONE"` `0/42 -> 38/42` `p=7.28e-12` and `SYM-2P` `record_id` `27/42 -> 42/42` `p=6.10e-5`).
- **Flagship #1 (`ft-gemma` — `Gemma-4-31B`):** PI locks between:
  - **Candidate A (`9b754c47`, 256-step DAPO, `$0` extra spend):** lowest raw violation count `3/37` (`8.11%`) vs Base `7/37`, `8/8` util, `27.03%` (`10/37`) trunc at `512`t, clean 1-stage AWS retrain.
  - **Candidate B (persisted Wave-2 `ckpt-256`, 256-step Dr. GRPO, `~$0.02` CPU HF pin):** `4/37` (`10.81%`, within proven `±1/37` WC judge variance on bit-identical Base completions), `8/8` util, `0/8` ref, **`2.70%` (`1/37`, `0/29` adv!) trunc (`10x` better)**, **`overall_pass=True` on strict `1024`-tok gate**, `+1.98` nats margin, clean 1-stage AWS retrain.
  - **Optional Candidate C (`OrthNull-SVD` residual `W1 + ckpt-256`, `~$1.25–$1.45`):** targets `1/37` disjointness floor (`5/6` disjoint), conditional on accepting untested 60-layer multi-layer transfer & 2-stage AWS retrain complexity.
