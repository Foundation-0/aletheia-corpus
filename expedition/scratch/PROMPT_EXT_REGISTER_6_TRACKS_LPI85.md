You are executing a clean, deterministic ledger-registration task (`SOP-12`, `SOP-11c`, `SOP-22`, `WIP <= 25`, `PRIV=0`, `H4`) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition`.

DO NOT mention any private repo (including `[REDACTED_SECRET:private_org_ref]`) or secrets or host `/home/<user>` paths in any public-facing text. Do NOT exceed the `<= 25` active WIP cap in `cartography/EXPERIMENTATION_QUEUE.md`.

### Task: Register `LPI-85` — Post-Palomar 6-Track Frontier Science Portfolio & Expiring-Credit Execution Plan
The PI explicitly directed (`2026-12-15T09:10Z`):
> "lets register all 6 of those warm tracks you listed. #1-3 are priority to address first, but we should make sure to use any creds before they expire. that aside, i would want to explore 1 the most, then 3. also upload the submission packages to google drive please"

#### Step 1: Read current state cleanly
Read the relevant tails/sections of:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (especially around `LPI-83`, `LPI-84`, and `LPI-21`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (last 5 lines)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (check exact open row count — MUST remain `<= 25` active rows!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/COMPUTE_CREDITS.md` (exact expiry dates & balances)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` (last 40 lines to match exact entry format)

#### Step 2: Register `LPI-85` in `cartography/PI_IDEAS_LEDGER.md` and `cartography/PI_INBOX.jsonl`
Add a structured, exact-operator `LPI-85` entry (`status: ALIVE`, `ts_utc: 2026-12-15T09:15:00Z`) covering all 6 Warm Frontier Tracks in PI priority order plus the Expiring-Credit Burn Schedule:
- **Track 1 (`PRIORITY_1` — PI #1 MOST WANTED, `$0` CPU/Lean + Baseten microVMs + `gpt-6.3-astra`/`qwen4-max`):** Pure-Math Open Seams & Exact-Arithmetic Discoveries:
  - **1A (`EXP-PALOMAR-2PT-ATY-BALA-1`):** Open Hyperbolic Atiyah–Sutcliffe C3 ($n=3,4$), C1/C2 ($5 \le n \le 25$), and $\mathrm{Sp}(m)$ ($n < 18$) exact $\mathbb{Z}/\mathbb{Q}$ determinant hunt (`P655` × `Foundation-0/point-charges#39`) + Bala's unproved sibling $v_m(n) = \sum_{k=0}^n (-4)^{n-k} \binom{n}{k} \binom{mn+2k}{2k} \binom{2k}{k}$ (`OEIS A363986/363988/363990`, `0` fails mod $p^{3r}$) AND sharp $s \in \{1,2\}$ wall (`s=3..5` fail `3-4/15`) via `SOP-27` Why-peeling + Pure-`Init` Lean `4.36.0` (`Foundation-0/math0`).
  - **1B (`EXP-COLLAB-RADON-HULL-CUT-BRAID-1`):** `P663` (`mgpai22/math`) exact closed-form Section-5 spectral gap $\eta_k = \frac{1}{2}\tan(\frac{\pi}{k})$ + sharp $k=3$ Eisenstein-lattice $\mathbb{Z}[\omega]$ polyiamond bifurcation (`Y-star(m)` vs `HalfHex(m)`, $+2m-1$) braided with `P664` (`1337isnot1337` Wave 4: `gnrs-edge-sums`, `hadamard-sparse-cut-certificates`, `trifference`, `bsc-reliability`) & `mgpai22/pvsnp` ($\mathbb{F}_3^*$ 4×4 grid obstruction) into a unified finite $L^1$ Radon/Schoenberg/cut-metric Lean `4.36.0` theorem (`Foundation-0/incentre-lattices` / `gfq-codes` / `math0`). *(Hold 3rd-party PRs to `mgpai22/math` until explicit PI sign-off.)*
  - **1C (`EXP-P9-PROKV-EXACTSOS-QUASIMOD-PHYSICS-BRAID`, `EXP-PALOMAR-2PT-YM-ORTHOPLEX-SOS-1`, `EXP-WEAVE4M-GOWERS-U3-FL`):** AlphaXiv Pulse-9 live counterexample (`arXiv:2608.18892` Cor. 1.4) + `n=5` Maxwell equilibria (`18 > 16`) + `SU(2)` Yang–Mills / qudit MacWilliams / orthoplex $M=2n+1$ + Faddeev–LeVerrier / bent Gowers $U^3$.
- **Track 3 (`PRIORITY_2` — PI #2 MOST WANTED, `LPI-21` Priority One, CPU + HF Jobs GPU):** **`EXP-LPI21-HONE-E8-SCALE3-1` — `Hone-0` Scale-3 $E_8$ Lattice / Spherical L3-Resident LM** (`Moissanite-Labs/hone`): test `TriadFusionCert.lean` prediction (`2.0 bpw` $E_8$ cuts MSE by `-51.61%`, `29.6 MiB` L3-resident, predicted `-54.7%` PPL gap cut vs `1.67 bpw` ternary), 4-patch composition, `T >= 8192` Woodbury vs KV-eviction null, and native VNNI INT8 + RAPL J/tok; Stage-2 GPU training/eval on HF Jobs (`H200`/`rtx-pro-6000`).
- **Track 2 (`PRIORITY_3` — HF Jobs Credits + `@sleep-paper`):** Sleep-Phase Consolidation & Adaptive-PGD Defense: **`G3c`** joint post-`D9e`-calibrated `C3b` adaptive-PGD defense on `Gemma-4-26B-A4B` (`< $2` HF, closing live `99.29%` in-band PGD bypass), **`SiliGoedel-V3.3b`** diversity-preserving QAT/GRPO, and **Sleep-Consolidation Paper v2** (`transverse-interp#14`, weaving `FERN` `LPI-77` + `iKey` `LPI-78` + `weight-edit-files` `LPI-79` + NeurIPS 2026 `LPI-80` + cross-species sleep).
- **Track 4 (`PRIORITY_4` — Brev `~$6-$7.7` Blackwell `sm_120a`):** **`EXP-LPI72` — Blackwell `sm_120a` & `EvolvingInfra x TubeGuard`** 3-pool PD replay on real `crmsndu/evolving-infra-traces` + `PRO-KV` pre-RoPE + `ZenMargin` 2-limb NVFP4 vs FP16 fallback.
- **Track 5 (`PRIORITY_5` — `$0` CPU/Lean):** **`LPI-15` + `T4` + `P618..P621`** — Non-equilibrium 3-regime Causal-Current Dichotomy in `[]`-axiom Lean (`math0`/`continuum`), `T4` non-affine Schur stability (`aska-physical/fibral-rigidity`), centered Trotter cancellation & char-0 vs $\mathbb{F}_2$ Frobenius walk separation.
- **Track 6 (`PRIORITY_6` — HF Jobs Credits):** **`EXP-LPI18`** — Genuinely packed GGUF-native `SiliQuant`/`PC-WSC` + router-pinned builds (`Qwen4-35B-A3B`, `Gemma-4-26B-A4B-it`, `Goedel-Prover-V3`).
- **Expiring-Credit Burn Schedule:**
  1. **TODAY (`2026-12-15` — EXPIRING NOW):** `Ember 1.1` FREE (`muse-ember-1.1` / `opencode/muse-ember-1.1-free` / `commandcode` / `hermes`) + `opencode/subq-savant-1.4-free` (4M context window, final free day — reserve for full-corpus cross-track scientific synthesis!).
  2. **`2027-01-02..04` (~18–20 days):** OpenRouter `$15.00` (`2027-01-02`), Firecrawl v2 `11,400 cr` (`2027-01-03` — deep literature/PDF harvesting for Tracks 1–3), Mistral API `$100.00` (`2027-01-04`, `mistral-large-4-0` / `mistral-ocr-4-1` / `codestral-2508`).
  3. **Active Non-Expiring Pools:** HF Jobs `~$81.9-$103` (Tracks 3, 2, 6), Brev `~$6-$7.7` (Track 4), Baseten `~$99.99` microVMs (Track 1 parallel Lean/C11), Daytona `~$299.60` (CPU).

#### Step 3: Update `cartography/EXPERIMENTATION_QUEUE.md` STRICTLY preserving `<= 25` active rows!
- Map each of the 6 Warm Frontier Tracks cleanly onto its existing queue rows (update status/priority annotations for `PRIORITY_1` [Track 1], `PRIORITY_2` [Track 3], `PRIORITY_3` [Track 2], `PRIORITY_4..6` [Tracks 4–6] and add a compact **6-Track Portfolio Priority & Credit-Expiry Header**).
- If any of the 6 tracks lacks a dedicated row (e.g., if `EXP-LPI21-HONE-E8-SCALE3-1` or `EXP-G3C-ADAPTIVE-PGD-1` needs an explicit row), archive/close completed Palomar rows 1-for-1 so total active/open WIP stays **`<= 25`** (verify programmatically with `epistemic_health_check.py`!).

#### Step 4: SHA-256 Preregistration in `verification/AUDIT_LOG.md`
- Compute a deterministic SHA-256 digest of the canonical 6-track preregistration payload (hypotheses, exact-operator claims, matched nulls, kill gates, priority order, credit-expiry bounds) using Python `hashlib.sha256` (no bare asserts, no `-c` slop) and append a clean `LPI-85` Preregistration entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.

#### Step 5: Verify Everything
Run:
1. `PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py"` — MUST report `HEALTHY`, `alerts=0`, `WIP <= 25`, `K-07..K-14 PASS`.
2. `PYTHONDONTWRITEBYTECODE=1 "$HOME/.local/bin/aletheia" audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md --safety-scan` and same on `EXPERIMENTATION_QUEUE.md` and `AUDIT_LOG.md` (with `--safety-max-file-bytes 33554432` for `AUDIT_LOG.md`).
3. Write a concise 10-line summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_register_6_tracks_receipt.txt` containing the exact SHA-256 preregistration digest, exact `WIP` count, `epistemic_health_check` verdict, and list of modified files.
