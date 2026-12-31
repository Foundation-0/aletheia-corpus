The clause-local transformer answered 61/216 questions on held-out syntax at 4K, 8K and 16K tokens. The linear probe answered 157/216. Annotated actions answered 216/216 with the same predicted operands. SPAN-PTR-v2 got all 540 required links and all 216 queries right across three seeds.

The clearest failure was a one-word change. Both “Bodicez's partner is Dudokit” and “Bodicez's partner is not Dudokit” produced the right triple. The transformer wrote it in both cases, with and without a live key. It wrote all 72 negations in that possessive form. The probe rejected all 72.

| Decision model | Current facts committed / 432 | False writes / 1,728 | False deletions / 1,296 | Live corrections / 216 | Live revocations / 216 | Answers / 216 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Linear probe | 368 | 0 | 0 | 216 | 202 | 157 |
| Matched MLP | 328 | 418 | 42 | 172 | 162 | 60 |
| Transformer without ledger input | 300 | 240 | 15 | 212 | 166 | 63 |
| Transformer with ledger input | 296 | 230 | 21 | 210 | 173 | 61 |
| Same with a learned error prior | 313 | 310 | 8 | 211 | 161 | 61 |
| Annotated actions | 432 | 0 | 0 | 216 | 206 | 216 |

The first five counts come from matched clauses with controlled starting states. Even annotated actions missed 10 revocations because the pointer proposed the wrong key. Retrieval started with an empty 32-slot ledger.

The full transformer called zero current facts retract, but it abstained on 136. Of its 155 missed answers, the first broken link was lost to abstention in 99 cases, a later overwrite in 47 and a later deletion in 9.

We searched every distinct threshold pair for deciding whether to change the ledger and whether to write or retract. On one validation seed, meeting the other limits required at least 16 false deletions. The limit was 8. Neither full model passed validation on all three seeds, so we stopped at 16K. We left OOD-58 untouched.
