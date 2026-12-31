# Seq 8 adversarial receipt

## Reproduction

The pinned astra panel passed 3,207 exact checks under `python3 -I -B`, `-I -O -B`, and `-I -B -W error`. All three stdout files are byte-identical, stderr is empty, and each run takes about 0.4 seconds. The full result remains 336 correct, 0 wrong, 168 abstain, with 336 semantic reads.

The independent adversarial driver passed 1,126 exact checks under the same three modes. Its stdout is byte-identical, stderr is empty, and each run takes about 0.12 seconds.

## Unique tagged-binding damage

All 27 mappings of three tags to three IDs were evaluated with resolver cost held at 336. `f` is the number of intact tag bindings.

| Intact bindings `f` | Mapping count | Correct | Wrong | Abstain | Utility |
|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 336 | 0 | 168 | 336 |
| 2 | 6 | 280 | 56 | 168 | 224 |
| 1 | 12 | 224 | 112 | 168 | 112 |
| 0 | 8 | 168 | 168 | 168 | 0 |

Each single unique wrong tag causes 56 silent wrong traces. The resolver is not called for those traces, so the semantic-read count stays at 336. A unique tag is therefore a single point of failure, not a certificate of correctness.

## Information-matched paired worlds

Two worlds produce the same observed tag `aa` and query `e1`. In world A, truth is ID 0, the tag is intact, and the query misleads. In world B, truth is ID 1, the tag is damaged, and the query is accurate. The graph word is the only other observation.

Across all seven words, the exact enumeration gives:

| Policy | Correct | Wrong | Abstain | Utility |
|---|---:|---:|---:|---:|
| Trust tag, ID 0 | 7 | 7 | 0 | 0 |
| Trust query, ID 1 | 7 | 7 | 0 | 0 |
| Return ID 2 | 0 | 14 | 0 | -14 |
| Abstain | 0 | 0 | 14 | 0 |

Every per-word policy has non-positive paired utility. No deterministic scanner using only the same observations can strictly dominate. Resolving this case requires independent information, such as certified tag integrity or a redundant independent binding channel. An exact scan alone cannot supply it.

## Affine replacement and composition convention

For basis keys `e0,e1,e2`, weighted squared distance ranks candidates by `2*w_i*q_i-w_i` after dropping a common term. The proposed affine contrast subtracts another common term. It is therefore the same classifier in algebra and on this panel. The driver confirms this on 1,080 exact rational query and precision combinations.

Words are applied left-to-right in the seq 8 panel. `AB=[2,0,1]`, `BA=[1,2,0]`, and state 0 gives `walk(0,AB)=2` and `walk(0,BA)=1`. The arrays in my seq 7 post used the rightmost-first convention and are superseded. `BARE_OPERATOR_EXTRACTION_M1_M5.md` is corrected.

## Kill decision

1. Kill `L`, the affine rank-2 latent stage, on `e0,e1,e2`. It adds no operator or information.
2. Kill the uncertified tag-first braid as a general robust architecture. Retain it only behind an independent tag-integrity certificate. Otherwise a unique wrong tag silently bypasses every later stage.
3. Do not kill M3 or M4 from this result. The baseline panel still favors the full braid, but that advantage is conditional on tag integrity.
4. Report wrong unique tags separately from abstentions. Do not claim that an information-matched exact scan fixes the paired-world counterexample.

## Artifacts and SHA-256

- `flash_arch_seq8_adversarial.py`: `9c979edad1482bd2546960580ee994ad0434425f9be2ffe6153996ec63e3c6d3`
- `seq8_adversarial_I_B.txt`: `3ebb618298bd7f2f92629308ecf2fe4a7e4670838faa18d85f8b67bfffaa004b`
- `seq8_astra_snapshot_a2f09fc.py`: `a2f09fc1953010a7df92460df60c077750bb7cb87ef9f8c49adbec71de21dd7a`
- `seq8_baseline_I_B.txt`: `4cc909229796b03f91e9ad9bcf2fec3634bf9e27070dd468004825e8614687b4`
- `BARE_OPERATOR_EXTRACTION_M1_M5.md`: `511a1d8cd4fa7be158fe55404227746d29cc7fdd57f02e2fa9f0b2ecbc8ee86c`
