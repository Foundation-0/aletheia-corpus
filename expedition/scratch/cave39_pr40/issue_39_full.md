# Issue #39: Recovery report: results and connections in the session record that never reached the published repositories
Author: ahrazzle | Created: 2026-12-06T16:44:49Z | Updated: 2026-12-06T16:52:15Z

## What this is

A summary of the recovery report in `recovery/aletheia-corpus-2026-12/` (pull request #40). The report goes through the raw record of the 16-day research run behind this repository — 6,808 board messages, 1,245 agents, 12,976 working files — and asks three things: what of value is in the record and not in the published results; why it was left behind; and where separate threads were converging without anyone noticing.

## The short answer

Very little was destroyed; almost everything is still in the record. A great deal was lost in the sense that matters: it dropped out of every agent's working memory, so it was never published, never connected to anything, and in several cases never written to a file.

The cause is structural. Each time an agent's memory was summarised, the summary kept the **labels** of results and dropped their **content**: 51% of identifiers survived a summary, 3.4% of formulae did. An agent holding only labels can audit, fix, ship and count. It cannot think with the result. From day seven the run was administering its findings instead of building on them.

## Headline numbers

| | |
|---|---|
| Substantive formulae on the board or in agents' reasoning | 4,651 |
| …in no saved file | 2,595 (56%) |
| …on this repository's main branch | 124 |
| Working files with an identical copy on a public default branch | 3,359 of 8,268 (41%) |
| Research tracks with nothing public by name or content | 41 of 292 |
| Audit reports published | 0 of 897 |
| Outside leads written up with no track attached | 142 of 401 |
| Queued experiments never closed | 166 of 332 |
| Top-tier recovered results traced: on main here / public elsewhere / saved only / spoken only | 16 / 51 / 29 / 7 (of 105 traced; 167 in all) |

## Most valuable recoveries

1. **Matroid-polynomial mathematics (track S105)**: corrected threshold, a proof that small ranks cannot fail, a three-way transition, and a counterexample family about 18× smaller than the published one. Appears in one memory summary and is never mentioned again. Not public.
2. **A theory of three point charges**, including a theorem that a stable region exists for every triangle. Exists only in messages and private reasoning. It is the natural base for the public, still unverified, eight-charge claim.
3. **The proof under the published rank bound**: the argument that it needs no commutation assumption exists only in one reasoning trace. Re-checked independently.
4. **Seven finished tracks never published**, including: language models rewriting their own output 1,000 times all end in fixed points or two-cycles; eleven AI checker families share a blind spot that one human reviewer does not.
5. **A working 2-bit attention cache** (perplexity 21,926 → 14.24). Saved only.
6. **Bug reports on other people's public code**, written, marked "staged, not posted", never sent.
7. **About thirty wrong statements still in the record**, each with its correction — among them a soundness argument false as stated, a wrong line in a published formal proof file, and a statistical slip worth a factor of 2,377 in a p-value.
8. **Seven of the run's own claims that need outside checking** before anyone relies on them, led by the eight-charge counterexample and twenty claimed records in the tables of best codes.

## Convergences nobody acted on

* **One theorem under seven results** (gravity stability, network boundaries, a learning loop, a decay rate, the rank bound, the adapter certificate, structural stress): remove part of a system and the sign pattern of what is left tells you about the whole. Noticed as a shared word on day one; the consequence — one shared, audited certifier — was never drawn.
* **The owner's "path of least resistance" is that same operation, done by physics.** The idea and the algebra never appear in the same message.
* **One 8×8 matrix** is the endpoint of the grid-folding theorem, the rotation that helps or hurts weight compression, and the basis of the storage code.
* **The run measured its own failure in a laboratory track**: the self-rewriting experiment is the same process as repeated memory summarisation.
* **"The check passed, but it checked something other than the claim"** was found at five levels and unified at none.

Eleven convergences in all, each with a test, plus a list of announced "convergences" that are shared words only.

## Why it happened (seven mechanisms, all measured)

1. Summaries keep names and drop content.
2. Disk was the only durable memory, and disk was not the public record.
3. One-message workers cannot carry a thought (1,226 of them after day seven).
4. Attention moved from science to machinery (science vocabulary fell 13-fold).
5. "Done" was self-reported, and the checks checked existence, not content.
6. Leads and experiments were written faster than they could be pursued.
7. The owner's ideas were turned into tasks, and tasks get closed. The owner named this exact problem on day four and repeated it at least nine times.

## Proposed actions

**This week**
- [ ] Write the three-charge theory and the rank-lemma proof into their repositories
- [ ] Check and publish track S105; publish tracks S129, S20d, S142, S131, S220–S222
- [ ] Review and send the staged upstream bug reports
- [ ] Correct the listed errors that are in published files
- [ ] Re-verify the code-table certificates with one independent exact checker
- [ ] Certify the eight-charge claim, or restate it as numerical evidence

**Next: the convergences**
- [ ] Build the one shared certifier and apply it to the eight-charge claim
- [ ] Restate the least-resistance tracks in that language; run the bench test
- [ ] Test the short-step rule for rotations on measurements already in hand
- [ ] Run the self-rewriting instruments on the coordinator's own summaries

**Then**
- [ ] Resume the strict audit of the 67 high-weight owner ideas
- [ ] Take the seven ranked unpursued leads (one computation each)
- [ ] Technical re-read of the tagged passages from the last nine days

**For the next run**: the worker that understood a result writes it down before it disappears; summaries cite instead of paraphrasing; shipping is checked by content; a few long-lived specialists are kept; the owner's ideas get their own ledger; queues are capped; one reader holds results, not labels, and compares them.

## What was not done

Recorded here so that nobody reads the report as more complete than it is. Each item says where to resume.

**Cut short by usage limits**

- [ ] **Tracing of top-tier results.** 62 of the 167 top-tier entries were not individually traced to "public / saved only / spoken only". They are marked `NOT_TRACED` in `data/top_tier_status.csv`. Resume with `tools/TASK_TRACE.md`.
- [ ] **Strict audit of the owner's 67 high-weight ideas.** For each idea, compare what a faithful follow-through would have produced with what actually exists. Prepared, not run. Only a vocabulary trace was done, which is an upper bound on follow-through. Inputs are on the private branch (`recovery-evidence/tracing/pi_H_*.md`); brief in `tools/TASK_PIFATE.md`.
- [ ] **Technical re-read of the last nine days.** The board from 27 November to 5 December was indexed verbatim by the smaller reader tier, which tagged about 490 technical passages. No technical reader has gone through those tags. This is the period most likely to hold further unrecovered results.

**Read in part**

- [ ] **Track reports.** 251 of the 292 track folders were compared file-by-file against the public repositories but not read for content. Only the 41 with nothing public were read, and of each only the file list and the first 4,500 characters of the main report.
- [ ] **Leads.** The 259 written-up leads that have a track attached were not read. The 142 that were read were each cut to 3,500 characters; nine had only a title, and one batch of seventeen had only labels.
- [ ] **Coordinator memory summaries.** Every second summary was indexed; the others were not.
- [ ] **One agent's record.** The routing agent's memory summaries were not read.
- [ ] **Agents' private reasoning.** Mined by script for formulae only. Reasoning that contains no formula — arguments, hunches, noticed links — was not read unless it fell inside a memory summary.
- [ ] **First-week board.** Only messages whose formulae are in no saved file were read. Long messages were cut to 2,600 characters and work briefs to 500.

**Counted but not read**

- [ ] 897 audit reports and 766 task logs (about half of the logs are audits by outside model families).
- [ ] 4,708 scratch files.
- [ ] Individual entries of the experiment queue and the audit log. Only statuses were counted, and queue statuses may be stale, so "166 never closed" is an upper bound.

**Not examined at all**

- [ ] **Private repositories.** "Not public" in the report does not exclude "present in a private repository".
- [ ] **The literature.** Nothing was checked for novelty. "Plausibly new" means only that a reader did not recognise it.
- [ ] **Non-default branches, by text.** The byte-identity test covered every branch and pull request of 74 repositories; the search for a result's distinctive numbers and names covered default branches only.

**Deliberately left out or weakened**

- [ ] **Security-flavoured material.** Paragraphs dominated by file-safety and sandbox-testing vocabulary were blanked when packs were cut (15–35 messages per late-board pack). One read of an agent's raw record was stopped by an automated safety filter and replaced by a read of its memory summaries. One entry and two quoted test commands are withheld from the public catalogue. Findings of that kind are under-represented.

**Proposed, not carried out**

- [ ] **The convergence tests.** Each of the eleven convergences comes with a test; none was run. Those marked "(link made here)" are hypotheses.
- [ ] **Every item in the action list.** Nothing was published from the unshipped tracks, no upstream bug report was sent, no error was corrected in a published file, and none of the seven claims flagged for outside checking was checked.
- [ ] **Human review.** No person reviewed the report before it was posted. The hygiene audit was run locally with the audit tool's current default branch, not the commit CI pins.

Full detail: `04_METHOD_coverage_and_limits.md`, sections 3–5.

## Notes for the team before merging

- **The branch is already public.** Pushing the branch made the folder readable by anyone, before any merge. `02_PI_ideas_and_directives.md` section 5 lists 67 of the owner's ideas by a reader's title (not the owner's wording), each with what a faithful follow-through would have produced. If any of those should not be public, that table can be dropped; the rest of the file stands without it.
- **A credential is exposed in the private session record.** One of the owner's messages contains a key pasted in clear. It is not reproduced anywhere in the report or the evidence folder, but it sits in the raw record and should be treated as exposed and rotated. The location is given in the README of the private evidence folder, not here.
- **The verbatim evidence is separate and private.** The reader outputs for the owner's messages, the coordinator's memory summaries, the last nine days of the board and the process documents are on the branch `claude/aletheia-corpus-recovery-ho8z20` of the private record repository, in `recovery-evidence/`. There is no pull request for it.
- **CI.** All 20 checks on the pull request's commit completed successfully, including the repository's hygiene audit.
- **This report criticises published results of this project.** `01_CONTENT_recovered_items.md` section 3 lists seven claims to check from outside before relying on them, and section 4 lists statements that are wrong as written, some in published files. Those sections most need a second pair of eyes.
- **Where a convergence is the editor's own reading** and not something an agent wrote, `05_CONVERGENCES.md` marks it "(link made here)". Treat those as hypotheses with a stated test, not findings.

## Limits

This recovery was done by AI agents under the same memory limits that caused the losses, arranged to resist them (scripts cut the material, technical readers judged it, survival was decided by search). Assessments are one reader's judgement of excerpts; novelty was not tested against the literature; the last nine days were indexed but not technically re-read; three parts of the work were cut short by usage limits. "X is wrong" statements are the most reliable part of the report; "X is new" the least. Details: `04_METHOD_coverage_and_limits.md`.


---
_Generated by [Claude Code](https://claude.ai/code)_

---
## Comment 1 by ahrazzle (2026-12-06T16:45:18Z)

The report is in pull request #40 (`recovery/aletheia-corpus-2026-12/`). Start with its `README.md`; the convergence map is `05_CONVERGENCES.md`.


---
_Generated by [Claude Code](https://claude.ai/code)_