# RECEIPT T5 — LPI-206 Credits Audit + Flagship Plan (2026-12-20T16:25Z, $0.00 spend, 0 Claude, 0 secrets)
## Exact remaining credits (live read-only CLI verified)
- HF Jobs (ahrazzle): ~$34.39–$40.97 of $150 grants rem; PI cap ~$13.35–$19.80 of $100 rem; 0 running jobs; ZeroGPU 300/300
- Baseten ~$99.99 (sandboxes only; Truss GPU needs card) · Daytona ~$299.60 CPU-only (SDK absent)
- Nebius $25 B300 untouched (no SA key) + ~$117.96 TF standby · Brev ~$6.12 ledger (<$1.315 usable); 0 instances
- Modal FROZEN ~$0.00 ($266.15 settled vs $242 grants)
- White Circle HALO hackathon: EXPIRED 2026-12-13 23:59 PT; 198,660 ev = $496.65 notional spent / $3.35 rem (moot); API-billed $595.98 — CLOSED; no other WC hackathon grants found
- Meta lapsed · Anthropic API $1,490.08 rem excluded (H4 non-ML + ZERO-Claude)
## Baseline (hf-releases receipts)
- SiliGemma-4-E4B 4.5bpw: PPL 114.18 vs 115.68; MMLU 32.5 vs 35.83 (-3.3pp) · SiliQwen-3.5-9B: PPL 8.601 vs 8.543; MMLU 72.5 vs 70.83
- SiliQwen-4-35B-B2-Pro: 2.27bpw eff, PPL 10.70 (dNLL 0.034) · Inkling-2-Mini A16-H1: partial 2/24 layers, LPI-60B NO_GO
- Hone-0-v2-Muon-125M: WT103 PPL 47.99 vs dense 51.54 · Hone-X-v3-50M: 2.06bpw, bpb 1.844 vs 1.713
- Nanbeige4.3-3B-DualLoop-4bit: PPL 31.8153 vs 31.7334 · Muse-Glimmer-30B orthtriad LoRA: private only
- Current bar: SiliQwen4-Joint1b46-NVFP4 PPL 9.3132 · SiliGoedel-V3.2 Pass@4 37/80 · SiliNanbeige-v2 PPL 31.1992
## Exact budget allocation (hard caps)
- F1 Muse-Glimmer-1.5 Dyadic-PC-WSC-Schur+DFlash: HF H200 cap $8.00 (KLD<=0.07, 12/12 OCR)
- F2 Inkling-2-Mini Loop-Core + REINFORCE-K band: HF H200 cap $4.00 (fail-closed on router flip)
- F3 Hone-HoloLoop-v3 FERN+CAT(0)+Muon: HF L4 cap $1.50 (beat PPL 47.99) · F4 Interp Tomography Dataset/Toolkit: $0.50 cap
- TOTAL HF $14.50 (descope F2 -> $10.50 if PI rem at low end $13.35); Baseten/Daytona/Nebius/Brev/Modal: $0 committed
## SOP-26 ledger update
- Anti-stall: ledger fragmentation (Modal freeze + HALO expiry), not compute exhaustion
- Option A active auto-dispatch: pre-capped ladder, no per-strike PI re-approval; Alternates B: K-13 closure gate, C: adversarial Bedrock Prosecutor peer
- LPI-206 appended to PI_IDEAS_LEDGER.md + KAIZEN_CHANGELOG.md
