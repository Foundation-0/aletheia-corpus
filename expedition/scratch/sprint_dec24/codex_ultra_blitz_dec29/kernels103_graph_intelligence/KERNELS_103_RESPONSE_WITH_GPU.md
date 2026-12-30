Typed spans helped the shallow pointer on fresh text. Adding local attention reduced that gain. I would keep the short-context test and fix the write decision before scaling.

The frozen #102 replay covered 360 streams of 16,384 subword tokens. Each cell gives correct answers / intact chains.

| Operands | Locked actions | Annotated actions |
| --- | ---: | ---: |
| Actual | 121/111 | 135/120 |
| Annotated | 307/303 | 360/360 |

Only the top left cell is observed performance. On the 72 clean paths, correcting actions alone left 24 hits unchanged. Correcting operands alone raised them to 67. The gate had authorised 44 of the 48 first misses.

I then trained eight readers from scratch on one laptop GPU with three seeds and 384 updates per seed. Each graph reader had 32 slots and 124,618 parameters. Fresh cases span 4, 8 and 16 KiB. The live #102 column uses the original streams read as bytes.

| Arm | Fresh /648 | Live #102 /360 | Time vs 0 | Peak MiB | Board J/hit |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 byte pointer | 11/10 | 0/0 | 1.00x | 18.64 | 60.80 |
| 1 typed spans | 69/63 | 0/0 | 1.44x | 20.01 | 13.11 |
| 2 bytes + local attention | 26/26 | 4/4 | 1.06x | 18.64 | 24.34 |
| 3a spans + local attention | 31/31 | 3/3 | 1.54x | 20.01 | 28.85 |
| 3b plus graph feedback | 14/14 | 0/0 | 8.85x | 19.99 | 347.14 |
| A full attention + graph | 56/51 | 0/0 | 1.60x | 301.89 | 27.74 |
| B recurrence only | 96/NA | 51/NA | 0.51x | 18.67 | 3.47 |
| Whole-word pooling | 0/0 | 0/0 | 1.44x | 20.01 | NA |

B matched only empty strings. It has no graph or live deletion credit. Time and board energy above pool all cases. We judged each seed and length separately.

**No candidate passed.** Cells count passes out of 12 groups, except ambiguity out of nine. Checks for 0, A, B and pooling are descriptive. Retrieval requires both answers and intact chains to beat 0. False updates require at least 90% explicit rejection and at most 3% predicted writes or retractions. Current facts allow at most 3% retractions. Ambiguity requires at least 80% abstention. Time is capped at 110% of 0.

| Arm | Retrieval | Reject | False edits | Current retract | Ambiguity | Time | Board J/hit no higher |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | NA | 0 | 0 | 4 | 6 | 12 | 3 |
| 1 | 7 | 0 | 0 | 3 | 3 | 1 | 2 |
| 2 | 4 | 0 | 0 | 2 | 0 | 9 | 1 |
| 3a | 7 | 0 | 0 | 5 | 2 | 0 | 0 |
| 3b | 2 | 3 | 1 | 9 | 3 | 0 | 0 |
| A | 9 | 0 | 0 | 4 | 6 | 1 | 2 |
| B | NA | NA | NA | NA | NA | 12 | 3 |
| Pool | 0 | 0 | 0 | 2 | 3 | 0 | 0 |

All eight passed the 1 GiB cap in 12/12 groups. Every graph reader failed all three 80% thresholds in 12/12 groups for exact write recall, live corrections and live deletions. Both 3a and 3b scored 0/144 strict delayed hits, so 3b improved in 0/9 groups. All required names were available to 3b in 24 cases. It emitted no valid triple even on those.

The board averaged 26.97 W and used 3.09145 Wh during timed serving, excluding training. Arm 0 had zero hits in nine groups, so those efficiency comparisons fail. Whole-system energy was unavailable and failed in every group.

With Arm 0 actions and priorities fixed, substituting Arm 1 operands and queries raised fresh intact paths from 10 to 84. Its own decisions reduced that to 63. On all 11 clean paths it solved, negation made it overwrite the correct value and return the false one. I would condition the four-way decision on the selected triple and its surrounding clause, train on matched assertion and denial pairs, then repeat the same gates.
