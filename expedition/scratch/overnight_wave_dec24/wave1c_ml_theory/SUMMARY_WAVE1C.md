# SUMMARY_WAVE1C (LPI-306, 2026-12-23) - all 5 portals read in full; zero Claude; siblings unopened
1. Chunking peel: "shorter sequences" is FALSE bedrock. At matched FLOPs throughput is equal; the gain is credit-depth: flat rho^8 vs chunked rho per boundary, SNR ratio 131072 (k=1), 2^-28 at k=4; ALL optimal models tie at 12 free params (gain is depth/compute, not table size).
2. Witnessed obstruction: phase-blind flat order-1 mixes 7 dead PAD phases -> conditional 1/28 non-dyadic; positional encoding is the minimal cure (A21). Misaligned + iid nulls kill the gain (MI = 1/4 bit/super-phrase is the whole effect).
3. Reward-seeking = positive-drift cycle in quotient MDP (proxy +1/2/lap, true -1/2/lap); SGQ4 reproduced exactly: A_wrong=+k/16, 254/256 inversions, 0/6561 clip violations, 6304 pass-preservations. NEW T3 separation: A_safe clip fixes inversion but NOT positive-reward hacks (B17b); deterministic zero gate restores potential feasibility (B16); clip leaves cycle drift intact (B18).
4. SWM continual learning = compressive quotient: skills re-chunk actions 74->3->0 (same operator as Layer-k); exact interference identity Delta L_A = -eta<g_A,g_B> + eta^2/2||g_B||^2, witnesses 1/128 vs 37/512 (ratio 37/4); disjoint support = cos 0 exactly.
5. Paper ID: 1803.03382v6 = Latent Transformer (Kaiser et al.): m=n/8 discrete latents, DVQ fixes index collapse 5%->74.5%, BLEU 19.8/22.5 vs 22.7; Sec 7 itself proposes hierarchical latents (= beyond Layer 1, open).
6. R4 receipt: 64/64 checks, modes -I -B / -I -O -B / -I -B -W error, bit-identical stdout SHA-256 7c5baef4a8da628000e0d1714e87ba04ee38fdc004501f0fa5c2c26f65dbd354, runtimes 0.259/0.263/0.266s, zero floats/asserts/em-dashes (AST self-audit).
7. SOP-19: 5/5 interpose receipts (P1 3/7, P2 1/7, P3 3/7, P4 4/7, P5 3/7 pillars); RAG hits track-s47/s104/s108/s132/s165. aletheia audit-check . = PASS (14 files).
8. Author graph: FareedKhan-dev 197 repos/3307 followers; train-llm-from-scratch 13664 stars MIT, 7 branches, 28 PRs (1 OPEN #44 Codex tied-logit argmax determinism fix), grpo.py scale="none" IS the SGQ4-vulnerable operator (no asym clip).
9. KG-ML-1 Layer-2 re-chunking at matched FLOPs (3 tiny arms + misaligned null; kill: >=0.02 BPB gain, null >=0.01 worse; <=7.5GiB/45min) -> Moissanite-Labs/silitok + Foundation-0/math0 + outbound train-llm demo.
10. KG-ML-2 gate-vs-clip GRPO quotient-MDP env (kill: gate >=5x hack reduction, clip-alone must NOT; <=6GiB) -> train-llm-from-scratch PR (adv_clip="asym" + 0/6561 test) + quotient-lp-bounds Lean corollary.
11. KG-ML-3 continual quotient adapters on Qwen2.5-0.5B/1.5B LoRA (kill: >=5x less interference, cos<=0.01; <=7.5GiB) -> Moissanite-Labs/weft + pc-wsc + math0 C1 lemma.
12. KG-ML-4 eval-science tiny scale: EMA gap + planted-duplicate loss-drop detector (kill: >=90% catch, <=5% FP) + Muon NS exact-Q audit -> train-llm PR#44 review + silikernels + aletheia CS-28.
13. Honesty: 7-10x multiplier N2 open (not reproduced); blog/paper numbers cited-not-replayed; N0 reproduction of our own math0 theorem labeled; no conjecture claimed proved.
FILES (sha256):
DISCRETE_CHUNKING_BEYOND_L1_WHY_PEEL.md 91ab1117283cedfb52572eab6046e575d4c27068081e162097f13687404adfc4
PRETRAIN_REWARD_CONTINUAL_WHY_PEEL.md 2190667503a01e982e4a1ec5d1e36f8ade2ab7cfc1b47d025a94dbd278762954
verify_multilayer_chunking_and_rl_math.py a9aef37eb28405534de0a80c0035af2fedc8abad9fad12dc63305d7ad9e4214a
SUMMARY_WAVE1C.md (this file; hash self-referential, omitted)
receipts_interpose/: 5 interpose JSON + 3 R4 stdout + 3 R4 time files. /tmp/wave1c_fetch removed at exit.
