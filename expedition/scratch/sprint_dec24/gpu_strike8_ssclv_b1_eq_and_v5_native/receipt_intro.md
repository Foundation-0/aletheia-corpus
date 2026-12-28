# GPU Strike 8 | RTX 3080 Laptop, SM 86, 8 GiB

[Local package](deliverable/README.md) · [Measurements](deliverable/RESULTS.md) · [CPU replay](deliverable/reproduce_cpu.sh) · [Manifest](deliverable/SHA256SUMS)

**Gate 2A PASS on all three medians.** The single-stream C++ dispatcher crossed both 1.25× targets with 0/6,144 flips. Batch 64 failed. Batch 2,048 passed. The WikiText-2 transfer test failed.

**Gate 1 FAIL.** Dory-2.0-4B produced exact greedy outputs and identical final cache hashes in all 72 repaired runs. The fastest policy was 0.8950× as fast and 0.9011× as efficient as fixed four. The packed verifier shares its weight reads. Uncompressed adapters and the state update still use single-token calls.

**Nemotron-3.5-Decision-8B.** SphereMap v5 passed the causal KL and Top-1 comparison. The bidirectional probe failed the joint comparison because v5 lost one teacher decision to both controls despite the lowest KL and score errors.

**Dory-2.0-4B SphereMap v5 fusion PASS.** It beat v4 and NF4 on KL and Top-1 in all eight fresh windows. Speed and efficiency both cleared the 99.5% floor against the matched kernel and the original loader. The two v4 implementations produced different continuations. V5 increased raw and calibrated PPL relative to v4.

## Local execution

The hybrid tables refer to Dory-2.0-4B and the dense tables to Nemotron-3.5-Decision-8B. The source revisions and local release digests are in [inputs.json](deliverable/results/inputs.json). The packed inputs were the local v4 and v3 releases, respectively. Nothing was uploaded. The release and hub inputs stayed read only.

Every GPU stage ran through the specified exclusive host guard with offline mode, expandable segments, disabled bytecode, two OpenMP threads, the 12 GiB minimum, the idle-device check and the 1,800-second timeout. Conflicting host jobs delayed launches. No conditional graph nodes were used.

After validation I deleted the 1,760 temporary weight blocks and four teacher output files. No weights or full logits are in the package.

Both fixed-4 sweeps reproduced all 384 greedy tokens from GPU Strike 7 on each repeat. The calibration split hashes and pass-three penalty matched. The three program training hashes, test arrays and every untimed prediction and loss matched the previous receipt's raw files.

