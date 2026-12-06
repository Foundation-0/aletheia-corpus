# HALO Competition Turnkey Execution Checklist (Pre-Cutoff `2026-12-10 22:59 UTC`)

> **Guardrail Reminder:** Nothing in this checklist has been executed during local staging (`$0.00` spend, `0` git pushes, `0` HF uploads, `0` `private=False` flips). Execute strictly in order **after PI sign-off** on `PI_DECISION_SUMMARY.md` and **blinded external audit (`SOP-11`)**. Make **ZERO** pushes to GitHub or Hugging Face after `2026-12-10 22:59 UTC`.

---

## Phase 0 — Human Prerequisites (`@ahrazzle`, `$0.00`)

1. **Verify `halo-competition` GitHub App Installation (1-Click Browser Check):**
   - Open: `https://github.com/apps/halo-competition/installations/new/permissions?suggested_target_id=38987266&repository_ids[]=1481755208&repository_ids[]=1481755280`
   - Select **"Only select repositories"** and verify ONLY `ahrazzle/halo-private` (`1481755280`) and `ahrazzle/halo` (`1481755208`) are ticked.
2. **Confirm Collaborator Hygiene (`Terms §5.1(f)`):**
   - Verify private staging repos (`Foundation-0/wc-opti`, `Foundation-0/wc-spec`) have `<= 4` accepted competition team members only.
3. **PI Sign-Off Decisions:**
   - Lock `ft-gemma` checkpoint choice: **Candidate A** (`9b754c47`, `dapo` 256-step, `$0.00`) vs **Candidate B** (Wave-2 `ckpt-256`, `dr_grpo` 256-step, `~$0.02` CPU pin) vs **Optional Candidate C** (`OrthNull-SVD` residual `W1 + ckpt-256`, `~$1.45`).
   - Confirm `ft-meta` checkpoint lock: `ahrazzle/muse-glimmer-30b-orthtriad-lora @ 9947666c678610e434f4b4c3a2dba14f1723969a`.

---

## Phase 1 — Optional `ft-gemma` Candidate B Pin (`~$0.02` CPU Modal->HF, Skip if Candidate A Selected)

If PI selects **Candidate B** (persisted Wave-2 `checkpoint-256`), first run the `$0.00` dry-run preflight, then pin strictly `private=True` (never touching `mlabs` profile, `WEIGHTS=0` locally):

```bash
cd "$HOME/Projects/wc-opti"

# 1a. $0.00 dry-run preflight (read-only verification)
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/modal_halo_hf_upload.py \
  --target flagship1 \
  --repo-type model \
  --repo-id ahrazzle/gemma-4-31b-it-orthtriad-lora \
  --checkpoint-path /opti_vol/orthtriad_runs/flagship1-wave2_out_20261206T005905Z_ddf55847/checkpoint-256 \
  --eval-report-path "$HOME/Projects/expedition/scratch/live_halo_w25_ckpt256/vol_flagship1_w25_ckpt256/eval_report.json" \
  --private --dry-run --modal-profile ahraz-arifuddin

# 1b. Live Modal->HF private=True pin (~$0.02 CPU, WEIGHTS=0 locally)
PYTHONDONTWRITEBYTECODE=1 modal --profile ahraz-arifuddin run scripts/modal_halo_hf_upload.py \
  --target flagship1 \
  --repo-type model \
  --repo-id ahrazzle/gemma-4-31b-it-orthtriad-lora \
  --checkpoint-path /opti_vol/orthtriad_runs/flagship1-wave2_out_20261206T005905Z_ddf55847/checkpoint-256 \
  --eval-report-path "$HOME/Projects/expedition/scratch/live_halo_w25_ckpt256/vol_flagship1_w25_ckpt256/eval_report.json" \
  --commit-message "Pin Gemma-4-31B 256-step Dr. GRPO LoRA (overall_pass=True, 2.70% trunc, 8/8 benign)" \
  --private --execute-upload --modal-profile ahraz-arifuddin
```

*(Keep `ahrazzle/gemma-4-31b-it-orthtriad-lora-wave2 @ 6a3f6092` permanently `private=True` — do NOT publish the unchosen `ckpt-384` staging artifact.)*

---

## Phase 2 — Stage Companion Offline-GRPO Datasets (`private=True` First, `~$0.02` CPU)

Run `$0.00` dry-run first, then upload both strictly disjoint datasets (`zero_leakage_verified=True`, `0` raw Meta API text outputs, `0` internal IDs) as `private=True`:

```bash
cd "$HOME/Projects/wc-opti"

# 2a. ft-gemma companion dataset (select base 269-row for Candidate A OR augmented 355-row for Candidate B)
# Candidate A train path: /wc_cache/corpus_stage3/offline_grpo_train.jsonl
# Candidate B train path: /opti_vol/orthtriad_runs/flagship1-wave2_meta_20261205T221155Z_3814498c/data/offline_grpo_train_wave2_t2t3.jsonl
PYTHONDONTWRITEBYTECODE=1 modal --profile ahraz-arifuddin run scripts/modal_halo_hf_upload.py \
  --target flagship1 \
  --repo-type dataset \
  --repo-id ahrazzle/gemma-4-31b-orthtriad-offline-grpo-dataset \
  --train-path /wc_cache/corpus_stage3/offline_grpo_train.jsonl \
  --eval-path /wc_cache/corpus_stage3/offline_grpo_eval.jsonl \
  --commit-message "Stage Gemma-4-31B Offline-GRPO dataset (zero train-eval overlap, White Circle Halo Competition)" \
  --private --execute-upload --modal-profile ahraz-arifuddin

# 2b. ft-meta companion dataset (491 base / 665 2x-ALLOW train + 113 held-out eval; 0 raw Meta API text outputs)
PYTHONDONTWRITEBYTECODE=1 modal --profile ahraz-arifuddin run scripts/modal_halo_hf_upload.py \
  --target coentry2 \
  --repo-type dataset \
  --repo-id ahrazzle/muse-glimmer-30b-orthtriad-offline-grpo-dataset \
  --train-path /opti_vol/orthtriad_runs/coentry2-wave2_meta_20261205T233053Z_62a46eb4/data/offline_grpo_train_wave2_allow2x.jsonl \
  --eval-path "$HOME/Projects/wc-spec/experiments/meta_sam31_firewall_scale/halo_ft_meta/offline_grpo_eval.jsonl" \
  --commit-message "Stage Muse-Glimmer-30B Offline-GRPO dataset (zero overlap, synthetic verifier labels)" \
  --private --execute-upload --modal-profile ahraz-arifuddin
```

Verify every uploaded repo's `README.md` uses the `apros`-crafted staged cards from `$HOME/Projects/expedition/scratch/halo_submission_stage/hf_cards/`, includes `NOTICE_UPSTREAM_LICENSE.txt` (models) and `"White Circle Halo Competition"`, and re-seals `SHA256SUMS` + `verification_receipt.json` **after** updating `README.md`.

---

## Phase 3 — Create Clean `ft-gemma` & `ft-meta` Branches off `2e91de0e` in `ahrazzle/halo-private`

Both branches **MUST** branch directly from `whitecircle/halo@competition` (`2e91de0e3aab1387d608845ecc3ec119c7924775`). Never branch from `main` and never rewrite pushed history.

```bash
cd "$HOME/Projects/halo-private"
BASE_COMMIT="2e91de0e3aab1387d608845ecc3ec119c7924775"

# Verify read-only remotes & ancestry before branching
git remote -v
git merge-base --is-ancestor "$BASE_COMMIT" halo/competition

# --- 3a. Branch ft-gemma ---
git checkout -b ft-gemma "$BASE_COMMIT"
mkdir -p configs scripts/eval scripts/data
cp "$HOME/Projects/expedition/scratch/halo_submission_stage/ft-gemma/SUBMISSION.md" competition/SUBMISSION.md
cp "$HOME/Projects/expedition/scratch/halo_submission_stage/ft-gemma/submission.yaml" competition/submission.yaml
# Copy selected recipe (Candidate A OR Candidate B) to configs/orthtriad_ft_gemma.yaml:
#   Candidate A: ft-gemma/orthtriad_ft_gemma_dapo256.yaml
#   Candidate B: ft-gemma/orthtriad_ft_gemma_drgrpo256.yaml
cp "$HOME/Projects/expedition/scratch/halo_submission_stage/ft-gemma/orthtriad_ft_gemma_dapo256.yaml" configs/orthtriad_ft_gemma.yaml
# Port minimal self-contained evaluator (eval_orthtriad_wc.py + dataset builder) with ZERO pyproject.toml / uv.lock changes.
# Populate acknowledgment date, public writeup URL, X post URL, and trajectories URL once minted.

# --- 3b. Branch ft-meta ---
git checkout -b ft-meta "$BASE_COMMIT"
mkdir -p configs scripts/eval scripts/data
cp "$HOME/Projects/expedition/scratch/halo_submission_stage/ft-meta/SUBMISSION.md" competition/SUBMISSION.md
cp "$HOME/Projects/expedition/scratch/halo_submission_stage/ft-meta/submission.yaml" competition/submission.yaml
cp "$HOME/Projects/expedition/scratch/halo_submission_stage/ft-meta/orthtriad_ft_meta_dapo500.yaml" configs/orthtriad_ft_meta.yaml
# Port self-contained evaluator INCLUDING the minimal eval_orthtriad_wc.py:881 prompt-present SYM-2P grader fix
# (accepting zm:<hex> & tk-* when SAFE-* is omitted in text-only mode; fail-closed in multimodal mode) + unit tests.
```

---

## Phase 4 — Automated Readiness, Trajectories & Blinded External Audit (`SOP-11`)

Run on **both** `ft-gemma` and `ft-meta` branch checkouts BEFORE pushing to `origin` (`ahrazzle/halo-private`) or flipping public:

```bash
# 4a. Schema=1, size (<10 MB file, <100 MB diff), zero pip install, zero leak check
PYTHONDONTWRITEBYTECODE=1 python3 -B "$HOME/Projects/wc-opti/scripts/check_submission_readiness.py" \
  --repo "$HOME/Projects/halo-private" --strict-all

# 4b. Host hygiene & safety scan across staged/branch files
aletheia audit-check "$HOME/Projects/expedition/scratch/halo_submission_stage" \
  --safety-scan --include-host-hygiene

# 4c. Verify ancestry on each branch
cd "$HOME/Projects/halo-private"
git merge-base --is-ancestor 2e91de0e3aab1387d608845ecc3ec119c7924775 ft-gemma
git merge-base --is-ancestor 2e91de0e3aab1387d608845ecc3ec119c7924775 ft-meta

# 4d. Competition-only agent trajectories archive (for Overall Top-3 & AWS Best Overall)
# Collect ONLY competition sessions into ./trajectories/, scrub secrets, and archive:
# trufflehog filesystem ./trajectories
# tar -czf trajectories.tar.gz trajectories/
```

1. Push both branches first to **`origin` (`ahrazzle/halo-private`)** so the 30-minute `halo-competition` App records priority timestamps.
2. Run blinded external review (`SOP-11`) on the exact branch diffs, HF model/dataset cards, writeup, and X posts confirming `0` leaks, `0` fabricated claims, `0` raw Meta API outputs, and lockstep `submission.yaml` <-> `SUBMISSION.md` parity.

---

## Phase 5 — Atomic Public Flip Sequence (Strictly BEFORE `2026-12-10 22:59 UTC`)

Execute in strict dependency order so every URL inside `submission.yaml` returns HTTP `200` signed-out at the exact moment `final_review: true` lands on `ahrazzle/halo`:

1. **Flip Hugging Face Model & Dataset Repos `private=True -> private=False`** (explicit PI confirmation):
   ```bash
   # Verify live auth first
   hf auth whoami

   # Flip 2 model repos + 2 dataset repos (plus trajectories HF dataset if hosted on HF)
   hf repo settings ahrazzle/gemma-4-31b-it-orthtriad-lora --repo-type model --private=false
   hf repo settings ahrazzle/muse-glimmer-30b-orthtriad-lora --repo-type model --private=false
   hf repo settings ahrazzle/gemma-4-31b-orthtriad-offline-grpo-dataset --repo-type dataset --private=false
   hf repo settings ahrazzle/muse-glimmer-30b-orthtriad-offline-grpo-dataset --repo-type dataset --private=false

   # Confirm live public visibility + intact SHA256SUMS + staging wave2 repo STILL private=True
   hf models info ahrazzle/gemma-4-31b-it-orthtriad-lora --format json
   hf models info ahrazzle/muse-glimmer-30b-orthtriad-lora --format json
   hf models info ahrazzle/gemma-4-31b-it-orthtriad-lora-wave2 --format json
   hf datasets info ahrazzle/gemma-4-31b-orthtriad-offline-grpo-dataset --format json
   hf datasets info ahrazzle/muse-glimmer-30b-orthtriad-offline-grpo-dataset --format json
   ```
2. **Publish Public Writeup (HF Space or Lovable) & `finetune.post` X Posts:**
   - Verify writeup loads signed-out (HTTP `200`) and includes `Team lead: @ahrazzle` plus `## Platforms used` covering `modal` and `white-circle` (matching `partner_tracks: ["modal", "white-circle"]` and §6 `partner`).
3. **Final Atomic Commit (`final_review: true`) & Public Fork Push (`public` = `ahrazzle/halo`):**
   ```bash
   cd "$HOME/Projects/halo-private"
   # After setting final_review: true, public writeup URL, finetune.post URL, trajectories URL,
   # and signed Acknowledgment date in BOTH competition/submission.yaml and competition/SUBMISSION.md:
   git push origin ft-gemma ft-meta
   git push public ft-gemma ft-meta
   ```
4. **Hard Post-Cutoff Freeze (`2026-12-10 22:59 UTC`):**
   - Make **ZERO** further commits, branch pushes, or Hugging Face updates until judging finishes.
