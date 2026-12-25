# CrystalSpinor v2 Stage-1 receipt

Law 4 **KILL** · A3 **PASS** · B1 **KILL** · fp_loss + BoundedLLG **PASS**.

- H4 held. Scratch-only build, zero upstream edits and zero Git pushes.
- A3 full L6, seed 101, K=4. At cut 6, global changed W8A8 1536/1,536 (max 0.009002327919006348) and Q1.15 892/1,536 (max 0.00030517578125).
- Both row codecs changed 0 prefix logits (max 0.0) at all CPU and trained GPU cuts. CPU companion swaps were exact.
- FP32 and both row codecs had max_future_grad 0.0 and planted 1.0. Active current-token VJPs were FP32 23, W8A8 23, Q1.15 0 through hard stores.
- Trained byte-LM row quantization across six checkpoints, listing logit SNR range and mean Δbyte-PPL against FP32.
- W8A8 [48.372123384968575, 49.84026762233049] dB, ΔPPL -0.0024068181723801985.
- Q1.15 [66.42369688923003, 73.9330633432861] dB, ΔPPL -2.4969692553019247e-05.
- B1 exact corner, hard idempotence, two-sided unit-ball and duplicate attenuation checks passed. R8 survival 1732076671/2147483648, Monte Carlo 211572/262144 = 0.8070831298828125 (SE 0.0006364638495696069, z 0.8202784016750927).
- B1 repeated-label correct out of 768 for delta, scaled delta, balanced [80, 80, 78]. With 0.05-rad input noise [79, 79, 78].
- Matched shuffled/random training control repeated-label correct [64, 48].
- K=6→8 absolute bit/byte drift, paired by seed, listing original delta / balanced / balanced + fp_loss, then regularized λ̂ and recovery.
- 101 0.0003777845879651362 / 0.0002659909128470865 / 0.00019280859317713603, λ̂ -1.1387320275886619, recovery 0.9894847438570235.
- 202 0.00771761206615425 / 0.003751894771572983 / 0.003250218664615397, λ̂ -0.9027956900084002, recovery 0.9729801300627136.
- 303 0.0006353799086970741 / 0.0007336803715008014 / 0.0005597284016552798, λ̂ -1.0302618561025727, recovery 0.983772491551209.
- K=6 fixed-point residual by seed, balanced / regularized [(0.00026896322378888726, 0.00017797178588807583), (0.007462530396878719, 0.0025103287771344185), (0.0003161817730870098, 0.00017204752657562494)].
- Three seeds, 39,346 parameters per arm, 48 AdamW updates, T=24, official WikiText-2 slice plus byte recall, and matched shuffled/random training controls.
- SympLLG arm used frozen-field midpoint precession and split damping. Kick gain is a finite local measurement.
- RTX 3080 Laptop final run NVML 285.0 MiB peak, 5591.748390146537 J gross, 22.400159259143695 W mean and 26.83 W peak across 2491 samples. After process exit 2 MiB and 0 compute apps.
- Timing pilot NVML 285.0 MiB peak, 2032.6254288269126 J gross, 23.11630126853677 W mean, and 4 MiB post-exit.
- CPU SHA-256 A3 3× -I -B 9ebdeadca9ef47dc3785e501811d1a4586ccb6c5cb405f90bb16edfcd0054eda
- CPU SHA-256 combined 3× -I -B, -I -O -B and -I -B -W error 3f1d8631e42711a736df7b4d70650e113dbb734716b7969fe932b6090b8b05f4
- `crystalspinor_v2.py` SHA-256 `e49d1933b9c3249a1e67d5894542cf3318af72c8e63d4a9ce5a00a49e4fa83a1`
- `verify_a3_causal_quant.py` SHA-256 `8b4d2146540fafbb215e68c04f57aef4e487503d7a856eabe49f1ff74db8c462`
- `verify_a3_b1_fploss.py` SHA-256 `eea282dd2393e4e679d9c973d5dc32f4db3f5aaf5db3dceb84d0be6f13a7b068`
- `STAGE1_VERDICT.json` SHA-256 `fa1c3207fda9c0e06b2c4cc413178fe46d5392043ea641c4c8e5b91fedb7a442`
