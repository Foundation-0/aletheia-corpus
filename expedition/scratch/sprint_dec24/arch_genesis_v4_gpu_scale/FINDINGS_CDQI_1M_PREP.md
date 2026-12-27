# CDQI 1M preparation · CPU only
R4 PASS under `-I -B`, `-I -O -B` and `-I -B -W error`. No CUDA initialization or checkpoint I/O.
Each replay's stdout SHA-256 is `0b05953f40fd5961a74ee76e50678b627e21257a7620d59c741d4f76f65c6687`.
Llama-RoPE 963,072 · ALiBi 963,072 · Qwen4-Mini HD hybrid 963,616 · CDQI 963,230. Spread 0.05649%.
The independent controls have 963,210 parameters without CSOT and 962,990 without delay. Six-way spread 0.06501%.
Seeds 370/371 had exact 0.0 FP64 and BF16 prefix differences at initialization. Both data streams and the LR schedule matched.
CPU smoke checks covered one update per primary, 1,280 ANE rows each, cached vs full logits through 4K, zero WD violations, and 26 evidence faults.
The largest cached dense logit error was 1.20e−6 or less. The separate full-model IH-4 smoke used initial CDQI weights. Trained accuracy, hardware immunity, speed and NVML remain unmeasured.
G4 pending. The trusted Ed25519 public key, external blinded PASS and detached signature must follow CDQI_1M_PREREG.md.
Only after the audit and RTX 3080 release, from this directory with a new output path, run
`CUDA_VISIBLE_DEVICES=0 CDQI_PASS_REPORT=/path/to/blinded.pass ./run_cdqi_1m_gpu.sh ./cdqi_1m_gpu_results.json`

SHA256SUMS digest for G4 is `eaf63bf9ecf2cf03fef0b80d5ea95763c3e4394f2ae0e71aaf9a4cc4745cc7e3`. All 13 entries passed `sha256sum -c SHA256SUMS`.
```
bb016321ae88a31c6ec83ec3ad7a7575cea5b8c1b462e60adfcd1c416b4e4730  cdqi_1m_eval_hardware.py
eedbbe1f0f04aff8a964ad5cd0d8e0a95e91b3115fb788e6e6b552314fbf30bb  cdqi_1m_models.py
3978976131a59464251b23767378bedcbe1b3e07834141566952fd2a4dc17cf2  cdqi_1m_protocol.py
8beba3564ff2772a62cdae4d18cf68169d322584ea21149b8f2d36bb53e342bb  cdqi_1m_sparse.py
c683b1784192443342ddefd50a4c674abfddec17c741615bc2a2d19c43a7ba85  cdqi_1m_telemetry.py
fe3e776207ae5bf99c3fc7c98b8ebc4f0b05ba84a0bf9bb79d704410f194660f  cdqi_ih4.py
50d7554b8548a4f030bd985e26226e135b9de6a5bb592dc18f5c0427b38bf82b  pre_audit_cdqi_1m.py
a595df41c152491591628dae659b506f13174580b7a36f609b26e3b664b7383b  run_cdqi_1m_gpu.sh
ec47d85b1b80d9f41372889aa0be52094803d5748e2ee62f8c728a56c320fa22  test_cdqi_1m_cpu.py
353022a98d78dc432e725d962e5301fd728830265796641b28b1992de4dc281b  train_falsify_cdqi_1m.py
41e3134b0ada540607b357caf3129925c43910f17217baa123be0a21c5f2f848  validate_cdqi_1m.py
508ccc43c20639e0825f730c8c05793c9760840fed7bac6391b2f4fb65d77c29  verify_cpu.sh
0a1b29c2750d1df0fd8f470e9a78cf0bf11b46ebbba7e12fc4e01e88215be8fd  CDQI_1M_PREREG.md
```
