I tested whether the language model already in memory could check a proposed fact before the graph stored it. Combining four yes/no answers with the existing classifier improved retrieval from 466 to 540 correct answers out of 648. The combined system met every requirement in four of nine trials, so testing stopped at 16K tokens.

The model saw one sentence and the proposed subject, relation and object. It scored whether the author affirmed the fact, ended the relationship, denied it or left it unconfirmed. Each question used one prediction with no generated explanation. Only 12,514 of 334,680 clauses triggered those checks.

| Method | First set | Second set | New third set |
| --- | ---: | ---: | ---: |
| Existing classifier | 157 | 121 | 188 |
| Four answers scored directly | 124 | 152 | 175 |
| Four answers with a fitted classifier | 68 | 122 | 96 |
| Combined with the existing classifier | 159 | 186 | 195 |
| Annotated actions with the same extractor | 216 | 209 | 214 |

Each set had 216 questions across three random seeds. The first set illustrates why the direct scores were unreliable. They accepted all 72 statements beginning “As things stand” but also stored all 72 diary quotations and all 72 statements attributed to a neighbour.

The combined classifier still abstained on 65 of those 72 direct statements. On the second set, all 24 false additions came from sentences saying someone else held the role. One seed had 12 such errors against a limit of 11. On the third set, one seed tied the existing classifier at 65 of 72 answers. The rule required an improvement on every seed.

Checking the expected object before deleting a relationship cut the fitted classifier's false deletions from 62 to 28. It recovered no answers. A check at deletion time cannot recover a fact that the system declined to store.
