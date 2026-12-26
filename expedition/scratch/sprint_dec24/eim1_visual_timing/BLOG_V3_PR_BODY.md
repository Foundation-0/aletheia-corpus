# Extend blog post 05 with the timed dial and the rest of the EIM-1 archive

Post 05 gets four new sections and ten interactive figures. The 25 figures it had keep their numbers, and their sections are unchanged. Outside the new sections there are only additions: a sentence on method, rows in two tables, notes on checking and one open question. The post now has 35 figures and the blog has 59.

## What is new

- **The dial as a machine.** The fable's copy gets a length in time for each transfer. Sorting the best timetable by start time gives an ordinary program with the same 23 cycles, against 65 for one tile at a time and 29 for batches. That needs a wait for single transfers. With fences it takes 41. The best timetable has a closed form, and more than $P(a+b)$ buffers do not help.

- **One door for both ways.** When reads and writes share ports, about half as many buffers keep them busy, and there is an exact formula for the number. All 2,016 small machines are settled, and 126 of our earlier plans were not the best. A test that looks at one buffer at a time misses 542 late streams in 5,000, and one pass over the tiles finds them all.

- **What short summaries forget.** Tiles in minus tiles out confuses nine pairs of rhythms, and keeping both numbers confuses none. A bank map built from XOR stalls at strides next to 32. The plain map with an odd stride does not.

- **The rest of the archive.** One rule reproduces all 159 text dials exactly, and rounding in the wrong order breaks 23 of the 108 rhythms. The order of the strokes tells two programs apart when their pictures are the same. Four of five tests for links between pieces fail, and the post says why we do not believe the fifth.

## What it corrects

"What did not survive" has seven new rows. They include the rule about doubling the buffers, the XOR map we had called safe, and our earlier verdicts on two of the images.

The doubling rule is given as a safe condition, $N>B$ and $2B\le1+b/a$. It is not an exact boundary, and the post says so.

## How it was checked

- `node scripts/test_heroes.js` passes with 59 figures and 19,757 checks. Every new figure has its own check, which works out its claims by other means. We damaged each new figure once, and its check rejected it.

- `python3 -I -B scripts/test_build_blog.py` passes with 36 tests. It needs the packages in `scripts/requirements-site.txt`.

- `python3 scripts/build_blog.py` writes 6 posts with 59 figures and no warning. In a browser, at two widths, all ten new figures draw, every formula renders and no link within the page is broken.

## What to know before merging

- No hardware was timed. Every number of cycles belongs to a machine with stated rules.

- The Lean file on the time of a copy and the supporting programs are open in companion pull request #350 (building on #348). The Lean proof takes the reads in the order of the tiles.

- Some counts of raw external pages and strokes depend on external archive inputs not mirrored in git; "What has been checked" lists them.

- The post is still a draft and carries the draft label. It now takes about 108 minutes to read, so it may be worth splitting later.
