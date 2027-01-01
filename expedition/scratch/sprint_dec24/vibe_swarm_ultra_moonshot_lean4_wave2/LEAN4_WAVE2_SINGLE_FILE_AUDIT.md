# Independent review of the single-file proofs

Status is `uncompiled_source`. All four declaration headers match. **One import list still differs.** The formula proof adds `import Mathlib` on line 3. Removing it would leave the current proof without its power series and Wronskian libraries.

This supplement covers the four files in `SingleFile/`. The original [adversarial audit](LEAN4_WAVE2_ADVERSARIAL_AUDIT.md) covers the modular edition. The frozen manifest has digest `807e53b488768f89527592fa7ae9d93e03887820d4c2d64016ea34e11f61a9ae`. Its 119 entries and all 120 archive members passed a fresh comparison. That manifest does not cover this supplement or the single-file edition.

## Declaration and scope checks

I compared each public declaration to the corresponding file under `openai/math`, revision `a2bbc6fd79ca59f967fa6599169d1e688ca75185`, in `lean/ComparatorChallenges/`. The complete header from `theorem` through `:= by` agreed byte for byte, including the universe arguments and instance binders. The table counts private declarations in the **entire file**, including the final proof section.

| Source in SingleFile | Target lines | Inlined modules | Private declarations | Import list |
|---|---:|---:|---:|---|
| FormulaHittingProof.lean | 3246-3250 | 23 | 7 | Two original imports plus Mathlib |
| ProjectionVolumeProof.lean | 2936-2945 | 28 | 2 | Exact |
| EuclideanRamseySphericalProof.lean | 179-181 | 0 | 7 | Exact |
| GrothendieckElementaryExpansionProof.lean | 12752-12758 | 55 | 5 | Exact |

I checked the assembled files without invoking their generator or importing either modular verifier. I matched each source block to the corresponding frozen module from its opening namespace through its closing command. Each local dependency occurred earlier in the file. The 106 blocks cover the full support tree once. The three appended proof sections match their modular counterparts, and the Ramsey file is unchanged. Each block closes its namespaces and sections, including the scopes of local instances and universe declarations. I found no duplicate explicitly named declarations or active proof holes. Generated names, notation resolution and changes to simplification from a larger import environment still require elaboration.

The pinned Mathlib revision is `d13f23b723b8a846827a245b89c10fc7d3f11612`. Its umbrella module lists every direct Mathlib dependency of the support files. The import graph from `Mathlib.Data.Matrix.Basic` and `Mathlib.Data.Rat.Defs` lacks `Mathlib.RingTheory.PowerSeries.Basic`, `Mathlib.RingTheory.PowerSeries.Order` and `Mathlib.RingTheory.Polynomial.Wronskian`. For instance, the formula file already uses `PowerSeries` at lines 16 and 20. The comparator configuration designates a separate solution module. Its upstream solution also imports additional supports. That precedent does not establish literal import equality for the submitted proof.

## Replay

The two original verifiers passed all twelve runs, including the detached runs, with the output digests recorded in the original audit and its packaging addendum. I also ran the separate reconstruction program in all three modes, with live references and with a temporary detached copy. All six exits were successful, with identical output within each setting, 0 B stderr and no bytecode caches. Altering an import and inserting a proof hole separately in each temporary copy produced eight rejections. The reconstruction program checks exact bytes and calls both original parsers. This test complements the independent block comparison.

| Reconstruction output | Bytes | SHA-256 |
|---|---:|---|
| Live | 479 | `2271ffa63d3701d342e63a77e6ec9cba472165ca4000967080125c3fdbc75882` |
| Detached | 470 | `1f093bd6ef34eb9786bdc2d553998b103e984b3f647b2c5a255948c52354ce55` |

## Reviewed bytes

| File in SingleFile | SHA-256 |
|---|---|
| FormulaHittingProof.lean | `9b21f3d175c6243e6e308af5d37b73fbbf8648b4943f6759ba4bb252a3d4e404` |
| ProjectionVolumeProof.lean | `ce365ba72c1c5372028dd14ef5bf43277c777fc90ad4bb19e39ee1add28e23be` |
| EuclideanRamseySphericalProof.lean | `1e7a25c25ec82bd0d31ee1f0c72368521f86e06788c6e46a06250f7ec4f753cc` |
| GrothendieckElementaryExpansionProof.lean | `8c70c4d74de3941626e739ec8c460ffa9607e760dd433963b68eb7326a9897c6` |
| verify_single_file.py | `f0c02eb77b39ecd4fc1e5a69ee7e8cf4d88d09683a47164c1630101ac4e6cdb6` |

The cellular theorem covers every degree. The auxiliary splitting in these four sources has a right inverse strictly below the attachment dimension. Separate experimental extensions fall outside these hashes. No compiler or kernel check ran.
