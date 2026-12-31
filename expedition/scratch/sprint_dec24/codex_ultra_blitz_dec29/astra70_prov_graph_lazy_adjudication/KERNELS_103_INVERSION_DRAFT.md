I stopped asking the model to decide what to erase as it read. I kept every proposed relationship with its source sentence, then asked the same frozen 1.5B model to settle only the relationships needed for a question.

| Method | Three short tests /648 | 524,288 tokens /72 |
| --- | ---: | ---: |
| Earlier write-time controls | 466 | 0 |
| Top 16 sentences by BM25 | 162 | 5 |
| One decision per hop | 398 | 70 |
| One decision over all candidate paths | 500 | 62 |
| Annotated actions with the same extractor | 639 | 70 |

The long test was clean. All 70 correctly parsed questions had just one reachable answer. For three and four hops, following the graph gave 35/36. BM25 found every link for 18 of those questions and answered none correctly. The graph also cut down the list of possible answers.

Peak GPU allocation held at 3,189 MiB from 16K to 512K. The long timing example used 13,962 bytes for 16 proposed relationships. Most of the extra text was filler.

I would keep the evidence and hold off on the reader. With edits and distractors together, the single decision fell to 121/216 against 162 for the earlier classifier. Swapping which of two entries was official gave a sharper test. Including the preceding sentence took accuracy from 32/72 to 29/72. Even when I supplied the correct person to look up at the last step, the model picked the discarded entry 31 out of 36 times when it came last.
