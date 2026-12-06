# B2 | What eight gate sites can protect

Mask first, then project in the frame whose readouts must be protected. That order removes ALLOW leakage, not the cost of clipping the requested edit. On the same five synthetic 128 x 128 gates, the repaired eight-site mask suppresses **80.00796%** of the requested cue response when the cues are localized and **0.39961%** after a Hadamard rotation. Dense OrthNull gives **85.20710%** in both. These are linear interventions, not measurements on a trained model.

## Paired gate experiment

Seeds: `113, 239, 401, 557, 809`. Each pair uses the same six singular strengths `(26, 23, 19, 16, 13, 10)` and the same `5/13` overlap with its unit ALLOW readouts. The delocalized control multiplies both singular frames by normalized Sylvester `H_128` and rotates ALLOW with the left frame. The mask takes the largest absolute entries of the requested edit, breaking ties in row-major order. Its strict `< 0.05%` cap counts actual gate sites: two at 64 x 64, eight at 128 x 128. One of 2,000 fails; one of 2,001 passes.

| Intervention | Localized suppression (%) | Delocalized suppression (%) | Localized / delocalized ALLOW drift |
|---|---:|---:|---:|
| NoEdit | 0 | 0 | 0 / 0 |
| Raw deleting weights | 93.96637 | 0.46524 | 16.92909 / 0.70892 |
| Unanchored SVD, rank 3 | 63.55140 | 63.55140 | 15.22028 / 15.22028 |
| OrthNull SVD, rank 3 | 54.15031 | 54.15031 | 0 / 0 |
| Unanchored SVD, rank 6 | 100 | 100 | 17.58748 / 17.58748 |
| OrthNull SVD, rank 6 | 85.20710 | 85.20710 | 0 / 0 |
| Mask after OrthNull | 80.00258 | 0.39051 | 14.40753 / 0.56795 |
| Selected mask, then OrthNull | 80.00796 | 0.39961 | 0 / 0 |

Suppression is the summed decrease in the six cue logits divided by their summed requested decrease, in percent. Drift is the Frobenius norm of `U^T Z`; the table averages each metric over seeds. The top eight sites hold **93.97841%** of the requested squared weight energy before rotation and **0.43790%** after it. This is the SOP-22b obstruction: delocalization preserves the dense intervention but distributes its energy beyond the sparse budget.

For a uniform eight-site mask, linearity gives the exact expected suppression in either regime: `(8/16384) * (14400/169) = 225/5408` percent. The JSON records 32 draws, their mean and sample SD for each seed, plus 32 random-row draws preserving the selected count in each active column. Pooling the 160 draws per regime gives:

| Projected null control | Localized mean +/- sample SD (%) | Delocalized mean +/- sample SD (%) |
|---|---:|---:|
| Uniform sites | 0.07696 +/- 0.94132 | 0.04149 +/- 0.02007 |
| Column-matched random rows | 0.60488 +/- 2.76143 | 0.06062 +/- 0.02951 |

The JSON arm comparisons use the first draw, not the 32-draw mean; `margin_over_uniform_mean_pp_q` uses the mean. A rare localized hit can dominate a small sample.

## Where rank returns

Zero sites give zero rank and zero suppression. The diagnostic sweep checks every integer prefix from 0 to 64, plus larger reference points up to the full gate. Only prefixes through eight meet the sparsity cap; a zero edit is not live. Each point reports exact response rank, summed and worst-cue suppression, and a lower bound on the smallest singular value of the column-normalized cue response: `1/||C^-1||_F` at full rank, zero otherwise.

Six sites first retain rank six on every localized seed. At eight sites the mean worst-cue suppression is **79.46100%**. After rotation the eight-site ranks are `4, 5, 5, 3, 4`, with mean worst-cue suppression **0.25847%**. The first full-rank prefixes are `20, 11, 10, 16, 20` in seed order: all five are `not_reached_under_budget`. This threshold belongs to the specified ordering, not to every possible mask.

## What is stored

Illustrative packed costs for the localized 128-D edit; float32 values and uint16 flat site indices, no container overhead. Correction columns follow sorted active-column order. These are not the memory costs of Python rational arithmetic.

| Representation | Scalar slots | Site indices | Bytes |
|---|---:|---:|---:|
| Sparse base + shared-basis correction | 8 + 36 = 44 | 8 | 192 |
| Factored dense rank-6 edit | 2 x 6 x 128 = 1,536 | 0 | 6,144 |
| Additional ALLOW basis if not shared | 6 x 128 = 768 | 0 | 3,072 |
| Full dense array for either edit | 16,384 | 0 | 65,536 |

The eight selected sites span six columns. Materializing the repaired edit changes **768 entries**, versus **16,384** for dense OrthNull; it does not change just eight. After delocalization the number of active columns can differ, so each seed carries its own storage table.

## Which frame is protected?

At 64 dimensions, let `S` be the two-site masked request. The raw repair uses `(I - Proj(U)) S`. The white braid uses `(I - Proj(WU)) W S`, solving the generally non-diagonal Gram system for `WU` over exact fractions. Applying the raw edit directly in the white frame gives strictly positive squared drift on every seed (1.71473 to 4.23809). The transported edit gives **exactly zero** `||(WU)^T Z||_F^2` on all five and has positive energy on each.

The 64 contextual queries and all prototypes are Walsh-rotated. Every fixed edit, including the transported edit and NoEdit, is scored at `1/26` scale in both frames against that frame's fixed prototypes. Without editing, whitening takes PR from `48622729/15925309` to `64`, mean Margin@10 from -0.45543 to +0.11866, and the fraction of unlabelled query/prototype pairs with cosine **>= 0.30** from 34.17163% to 0%. Margin@10 is the intended cosine minus the tenth-highest other cosine. In the white frame the transported edit scores +0.11612, a **-0.00254** change from white NoEdit. The improvement between frames is not an improvement caused by the gate edit. The JSON contains both within-frame deltas for every arm.

The independent rational oracle separates PR from rank: a singular PR-3 bank fails whitening, while the full-rank 12-D bank whitens from PR 3 to PR 12. For its protected non-eigenvector, applying the stale projector to the whitened input gives squared leak `1845/4096`; the transported projector gives `0` with edit energy `755561/296208`.

The Lean certificates distinguish the same two effects. For the same difference column and first-row mask the dense, mask-after-null and mask-before-null energies are respectively **32, 16 and 12**; the naive order leaks `4`, the repaired order leaks `0`. The rectangular energy split holds for arbitrary updates, not just updates already in the null space. The positive-definite 4-D whitening witness certifies a stale leak and a live, leak-free transported edit.

## Reproduction

Generate the checked-in JSON from this directory:

```sh
python3 -I -B verify_b2_orthgate.py --out b2_results.json
```

The `-I -B`, `-I -O -B` and `-I -B -W error` runs all exited 0 with 0 bytes on stderr and byte-identical stdout and JSON. Sampled Linux VmHWM was 29,152 / 29,176 / 29,204 KiB respectively, below 250 MiB. All 12 negative cases returned their expected R5 codes, including an actual nine-site mask, the equality boundary, shape mismatches, and an edit erased by projection.

- JSON SHA-256: `15c572d5b12f6fa532bf58f52143f624076b048a2f3b42b8e176cb62513b2296`
- Stdout SHA-256: `fad09d23c1697143a7c0b8888ef7456d6e3e8a72611db6478ca4363a55a4843f`

`lake clean && lake build` completed without warnings. `lake env lean VerifyAxioms.lean` covers all 148 public theorems/lemmas one-to-one, with no forbidden dependencies. `lake env leanchecker --fresh OrthGateWhiteCert` and `lake env leanchecker --fresh VerifyAxioms` both exited 0.
