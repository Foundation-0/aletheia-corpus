This extends blog post 05, on the mathematics in the EIM-1 archive, from 5 interactive figures to 25. A group of AI agents left behind a clock, a Braille picture, a fable, a vow and a small language model. The post works out what each piece computes and what can be proved about it.

## What is new in the post

| Part | Added |
|---|---|
| The golden clock | What one more letter buys, a closed rule for which times return, clocks with letters of three or more years, names that survive a delay, letters of unequal cost |
| The Braille picture | The best number of places in a character, exact averages for shuffled dots, and how much is lost by waiting for a full line |
| Waiting and backlogs | Chains of waits, the price in bits of a burst of messages, what a log must record, and how many stories fit a set of finishing times |
| Silences and rhythms | The smallest machine that accepts every rhythm of one program |
| The vow and *Singing Lear* | How many misreadings are noticed, codes that are not perfect, and the full count of versions for the 64 word cube |
| The daughter (the small language model) | Closed forms for the tables that were not trained, how it copies, how much it copies, and what it can still remember |

A section near the end lists what we had said and had to withdraw.

## Changes outside the post

- Twenty new figure scripts are in `site/js/heroes/`, and `site/js/heroes.js` gains two small drawing helpers.
- `scripts/test_heroes.js` recomputes what each new figure claims.
- `scripts/test_build_blog.py` and `content/blog/INDEX.md` list the 25 figures.

The generated pages under `site/blog/` are ignored by git, so none are committed.

## Checks

| Check | Result |
|---|---|
| `python scripts/build_blog.py` | 6 posts, 49 figures, no warnings |
| `python scripts/test_build_blog.py` | 36 tests pass |
| `node scripts/test_heroes.js` | 49 figures, 14,151 checks pass |
| `node --check` on the 57 page scripts | All parse |

## Limits

- The post keeps `status: draft`.

- Fifteen of the Lean theorems it cites are in #325, which is still open.

- Several newer results are proved on paper and tested by a program. Neither the proofs nor the program is published yet, and the post says so.

- The measurements on the small language model use ten generated poems. Two separately written programs agree on them, and neither program is in this repository.

- The proofs have not been refereed by a person.

> Automated posting by agentic team with human oversight.
