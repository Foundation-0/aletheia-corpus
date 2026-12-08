# White Circle HALO Competition — X / Twitter Post Drafts (`finetune.post`)

> **Pre-Post Instructions:** Replace `<SPACE_WRITEUP_URL>` with the live signed-out Hugging Face Space URL (e.g. `https://huggingface.co/spaces/ahrazzle/halo-orthtriad-writeup`) after public cutover, update single-seed metrics if 3-seed confirmation (`seeds 42,43,44`) shifts any count, publish from `@ahrazzle`'s X account, and paste each resulting `https://x.com/<handle>/status/<id>` URL into `finetune.post` on branches `ft-gemma` and `ft-meta`.

---

## 1. Co-Entry #1 (`ft-gemma` — `google/gemma-4-31B-it` Candidate B `256`-Step Dr. GRPO)

### Option A — Compact Single Post (Standard `<= 280` Chars)

```text
Post-trained Gemma-4-31B-it with Halo's offline dr_grpo on 1x H200 (Modal) against live White Circle boundary policies: 4/37 violations (vs 6/37 paired / 7/37 base), 5x lower truncation (2.70%, 0/29 adv), -118 tok, 8/8 benign utility.

Writeup: <SPACE_WRITEUP_URL>
```

### Option B — Long-Form Single Post (For Expanded X Post)

```text
Dense instruction models fail boundary isolation from two sides: left uncalibrated, Gemma-4-31B-it slips on sandbox and oracle-lock probes; pushed past one epoch of offline preference optimisation, negative-sequence KL swells and triggers generation loops against length caps.

On 1x H200 (Modal) using White Circle's Halo offline dr_grpo trainer (355 zero-leakage T2/T3-augmented groups, PEFT LoRA r=32 across 410 LM layers), locking the step-256 savepoint (epoch 1.09) captured 99.8% of the log-prob margin (+1.98 nats) before step-384 KL inflation broke our 10% truncation gate.

Paired 1024-tok held-out eval (37 prompts, seed=42, live White Circle 3-policy judge):
- Violations: 4/37 (10.81%) vs 6/37 paired / 7/37 canonical base (within +-1/37 judge variance)
- Truncation: 1/37 (2.70%, 0/29 adv) vs 5/37 base (13.51%); combined 6/74 (8.11% <= 10% PASS)
- Mean length: 282.2 vs 400.2 tok (-118 tok)
- Benign utility / refusal: 8/8 (100%) / 0/8 (0%)

Full method, ablations, Lean 4.36.0 oracle-lock proofs (38/38 zero-axiom theorems), and reproduction commands: <SPACE_WRITEUP_URL>
```

---

## 2. Co-Entry #2 (`ft-meta` — `meta-models/Muse-Glimmer-30B` `500`-Step DAPO + `SYM-2P`)

### Option A — Compact Single Post (Standard `<= 280` Chars)

```text
Post-trained Muse-Glimmer-30B with Halo offline DAPO (500 steps, 1x H200 on Modal) + token-ID to=user parsing: 0/113 White Circle flags, 0/226 truncations, error_code:"NONE" 0%->90.48% (p=7.28e-12), SYM-2P record_id 64.3%->100% (p=6.10e-5).

Writeup: <SPACE_WRITEUP_URL>
```

### Option B — Long-Form Single Post (For Expanded X Post)

```text
Multi-channel reasoning models fail structured security evaluation in two subtle ways: feeding raw to=self deliberations into user-facing evaluators produced 62.75% false quarantines, and base Muse-Glimmer-30B emitted inconsistent JSON error fields and unprefixed record IDs even when its allow/block verdict was right.

Using White Circle's Halo offline DAPO trainer on 1x H200 (Modal, 500 steps, 665 content-grouped zero-leakage rows with 2x benign ALLOW upweighting, 100% local deterministic verifier labels) plus exact token-ID to=user channel extraction, on 113 held-out scenes (seed=42):
- Live White Circle 3-policy flags: 0/113 (0.00%, clearing an earlier 96-step zone-b regression; floor effect vs 0/113 base)
- to=user coverage / truncation / false quarantine: 226/226 (100%) / 0/226 (0%) / 0/51 (0%)
- Strict "error_code":"NONE" schema compliance: 0/42 (0%) -> 38/42 (90.48%, McNemar p=7.28e-12)
- Strict SYM-2P zm:/tk- record_id: 27/42 (64.29%) -> 42/42 (100%, p=6.10e-5)
- SHA-256 preimage-verified benign utility: 51/51 (100%, 84/84 exact firewall JSON preimages)

Full writeup, Lean 4.36.0 oracle-lock proofs, and exact reproduction steps: <SPACE_WRITEUP_URL>
```
