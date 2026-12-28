# Full symmetric 3 × 3 multiplication, 27 December 2026

Two circuits compute all nine entries of AB with 15 ordered products. They improve the addition count for the published factors at the same rank.

| Formula | Products | Left + right + output | Total sums | Nonzeros | Saving |
| --- | ---: | --- | ---: | ---: | ---: |
| Published, both rings | 15 | 12 + 15 + 21 | 48 | 108 | 0 |
| Integer | 15 | 13 + 13 + 21 | 47 | 115 | 1 |
| Binary | 15 | 12 + 12 + 20 | 44 | 122 | 4 |

[Khoruzhii, Gelß and Pokutta](https://arxiv.org/abs/2511.10786) supply the factors. The [48 sum minimum](WHY_PEEL.md) is derived here for those maps. [Reed, Theorem 1.3, Corollary 1.7 and Remark 1.8](https://doi.org/10.5281/zenodo.25469924) gives the rank lower bounds and credits the same construction.

These are candidate additive records. The [finite search](deliverable/REPORT.md) gives minima over 22,736 binary decompositions and 1,064 normalized integer lifts on 218 supports. Global addition minima remain open. The [source audit](deliverable/sources.json) records the comparison and 35 source hashes.

## Verification

- Lean 4.37.1 imported only Init. All 18 theorems passed. Six use no axioms and 12 report only propext, Classical.choice and Quot.sound. The build with warnings as errors and fresh replay of Symmetric both exited 0.

- The C++17 verifier compiled with -O3 and both Python oracles checked all 324 coordinates per formula and every gate. All six isolated Python runs passed. Both oracles exhausted all 4,096 binary pairs.

- Each verifier rejected 630 coefficient, 2,605 gate and 933 selection edits for the integer result. The binary counts were 315, 1,620 and 894. [Replay log](verification.log) records peak process memory of 836,752 KiB.

- The strict prose gate with duplicate checks reported zero failures and zero warnings for the README and all other study Markdown files.

- All 21 entries passed in place and after [archive](symmetric-three-additions.tar.gz) extraction. The archive contains studies/symmetric-three-additions/ and no build artifacts.

[SHA256SUMS](deliverable/SHA256SUMS) has SHA-256 `08ec937b925933aa1fe7258f91ab39070eb7f9762fecd7dc7967a79f58902f69`.
