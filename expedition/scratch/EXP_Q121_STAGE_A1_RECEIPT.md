EXP-Q121 Stage A1 (Track S253) · Qwen3.5-9B · VERDICT: DEFERRED_RAM_GUARD (fail-closed, ZERO OOM, 0 Claude/0 subagents)
Model SHA c202236235762e1c871ad0ccb60c8ee5ba337b9a (matches); download COMPLETE hf exit 0, 19,306,216,416 B tensor data (+94,464 B headers), $HF_HOME/hub only, WEIGHTS=0 in expedition/.
Phase 1 DONE: streaming quantizer + tests; 3x -I = 117 checks PASS each (-I -B / -I -O -B / -I -B -W error), 0 failures, 0 bare asserts; torch-selftest 15/15 ((P,S) FP32 invariance 4.77e-7<1e-5).
n_quant=6,912,212,992; protected BF16 embed/lm_head/norms/conv1d/gates=3.8028 GiB; vision(27L ViT)+MTP excluded; transformers 5.24.0 native qwen3_5 verified pre-download.
A0/A1/A2: 3.0 bpw (eff 3.25), packed 2.6152 GiB, static 6.418 GiB → fits KG-1 ≤7.2 (A1 +0.000 bpw; A2 n4==n2 exact parity).
A_ref4: 4.0 bpw (eff 4.25), packed 3.4199 GiB, static 7.2227 GiB > 7.2 → KG-1 byte-math FINDING (5.5 GiB anchor infeasible w/ protected BF16 embed+head; flagged for PI, not changed).
KG-2 FAIL: MemAvailable poll min 9.647 / max 10.528 / final 9.831 GiB < 12.2 (agy harness ~11 GiB persists; ffmpeg finished); GPU idle 2 MiB; guard never bypassed.
KG-1/KG-3/KG-4 NOT EVALUATED LIVE; PPL / tok·s⁻¹ / NVML J·tok⁻¹ / generations / paired-NLL CI = NOT MEASURED (no GPU pass; nothing claimed).
Phase 2 (1-layer dry-smoke + 4-arm RTX 3080 benchmark + NVML + staging) DEFERRED; ~/hf-releases/SiliQwen-3.5-9B-stageA/ reserved empty (no checkpoint yet).
Artifacts: track-s253-flagship-scaleup-qwen-gemma/quant_stream_qwen35_9b.py@6d13bd574d61f409, test_quant_stream_qwen35_9b.py@3331c5d647ed7768, STAGE_A1_VERDICT.json, STAGE_A1_REPORT.md.
Next (MemAvailable≥12.2 GiB): host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1500 -- venv/python3 -I -B quant_stream_qwen35_9b.py --dry-smoke → --run-live-gpu (HF_HUB_OFFLINE=1); resolve A_ref4 finding first.
