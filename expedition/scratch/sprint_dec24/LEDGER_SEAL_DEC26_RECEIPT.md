# Dec 26 ledger seal receipt

- Appended five Law-4 audit entries covering FC-Net v1 GPU `FAIL` and v2 Stage-2, RTX 3080 Steps 0/0B, Dory `STILL_MIXED` pending PI selection, and `math0#350/#351`. The original audit bytes match the pre-edit snapshot.
- Added the missing `LPI-370` ledger entry with the `fc_static` win and the active v2 pivot. Updated `LPI-372` with the shipped PRs, real-silicon gates, and `B_sat=6` / `fc_static` saturation findings.
- Queue verified at **25/25 open WIP**, including legacy statuses and excluding fenced archive copies. There were zero open rows for LPI-372, Step 0, Step 0B or FC-Net v1.
- Corrected the blog findings to record `math0#351` live at `04755023326d7513f7ac47778f9754264783d2ec`. Patched the Round 2 doubling condition, paired telemetry, codec sizes, `P*L` / `P(a+b)` caps and odd-stride low-bit default, with a dated Law-4 note.
- Dory non-weight manifest `47/47` verified (`100%`, `sha256sum -c` RC `0`). `WEIGHTS=0` for the Dory v2 build and seal in `expedition/`. The build report records unrelated pre-existing checkpoints elsewhere in the tree.
- Full `audit-check --safety-scan --safety-max-file-bytes 33554432` RC `1`. The pre-edit snapshot returned the same `404` path/credential findings and `38` safety findings. The append alone passed at RC `0` with zero findings.
- GPU runs `0`, Lake builds `0`, Claude calls `0` (`H4=0`), pushes `0`, Hub uploads `0`.

## Three #351 oracle verdicts

- **Holm.** The blog uses the primary results and is correct. The five-test replay gave `X3=0.0156` (exploratory, raw `0.0031`), `X2=0.0758`, `T5=0.1071`, `I8=0.8790` and `T7=0.9599`. The four null values in section 6 of `OTHER_ARTIFACTS_WHYPEEL.md` are incorrect for that family. [Primary oracle transcript](eim1_visual_timing/other_artifacts_deep/r4/run1.txt)
- **Half duplex.** Both grids pass `72/72` by whole-state-graph search. Fig. 28 has `6` exceptions on the Cartesian grid `a<=6, b<=4, P<=3`. X1.2 has `7` on its port-dependent grid, all with `P=1`. [X1.2 oracle](eim1_visual_timing/dial_compiler_suite/compute_multipliers.py)
- **Carry avalanche.** Both counts replay. The suite’s `LCG(3)` generator gives `542/5,000` margin-only stalls (`537` lead-in fixes, `5` need more buffers). The bedrock `random.Random(20261226)` generator uses different stream parameters and gives `338/5,000`. [Suite X3.1](eim1_visual_timing/dial_compiler_suite/compute_multipliers.py) · [Bedrock B3.1](eim1_visual_timing/neon_synthesis/verify_whypeel_bedrock.py)

## SHA-256 of sealed and checked files

- [AUDIT_LOG.md](../../verification/AUDIT_LOG.md) `32996513b36490f93a9d8ab6c4d8aee35a6860ddee0648f2451d22d453b63cdd`
- [PI_IDEAS_LEDGER.md](../../cartography/PI_IDEAS_LEDGER.md) `d2b0f11432bfd9687105ed598b0a30c5e109020649b80b68bf5d42830d0f20ff`
- [EXPERIMENTATION_QUEUE.md](../../cartography/EXPERIMENTATION_QUEUE.md) `d4cd008f0ff41875b673b4c0ba7531ab0d816bace5a2cf3b47652cd4cc80cc1f`
- [BLOG_V3_FINDINGS.md](eim1_visual_timing/BLOG_V3_FINDINGS.md) `deee5405b2735febc1c89d303e6311bc53894322a66fc7986952a8be6447491e`
- [ROUND2_UNIFIED_SYNTHESIS.md](eim1_visual_timing/neon_synthesis/ROUND2_UNIFIED_SYNTHESIS.md) `4f78ae59ff825ec0aae8c75caccf1dc10e577e5ba3ac2adaed42c99b1d2bf2bb`
- [Dory SHA256SUMS](dory2_crystalspec_v2/SHA256SUMS) `5a0d64eb920702ac49bae26c1a21821192bb172bdee7f0651db3a0f28743459c`
- [V2_SURGICAL_RESULTS.json](dory2_crystalspec_v2/V2_SURGICAL_RESULTS.json) `9f3dab74e82f51a981b4c77d639ffc37efae6a3ef6fe1c9271f136cc05e3b775`
