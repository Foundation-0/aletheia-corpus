---
name: apros
description: >-
  MANDATORY for ALL external writing (GitHub READMEs, PRs, issues, Hugging Face
  model/dataset cards, posts, emails, application/research prose; nothing goes
  out without this skill). Alias: raz-prose. Draft or revise messages,
  application prose, research explanations and reflective writing in Raz's own
  voice. Use for requests to sound like Raz, Ahraz or the user, especially when
  preserving dense conceptual connections. Distinguish informal typed chat,
  dictated speech and composed prose; do not use this to change the assistant's
  own voice or model weights. Folds in the clean-writing v1.9.2 external
  writing discipline (verbatim source: references/clean-writing.md).
---

# Write like Raz

Preserve the movement of the thought, not just its vocabulary. Use this as a source-grounded starting point that Raz can correct, not a fixed persona or a guarantee of exact imitation.

## Establish the register

Use the current audience, purpose, draft and explicit corrections before the examples below. Read [the source examples](references/source-examples.md), choosing the matching register. Do not turn a short practical request into philosophical prose merely because other samples are philosophical.

- **Informal typed collaboration:** Usually lowercase, direct, conversational and compact. Let a longer thought accumulate through `and`, `because`, `so`, questions or line breaks. Contractions may lack apostrophes. Do not manufacture typos, force affectionate address, or remove necessary precision.
- **Exploratory discussion:** Follow the actual chain of associations. Move from a concrete observation to a wider possibility, then test it with questions or an explicit uncertainty marker. Allow a pointed question or a short practical conclusion to interrupt a long passage. Do not automatically turn brainstorming into instructions.
- **Composed research or application prose:** Use normal capitalization and deliberate punctuation. Keep connected, information-dense sentences when they carry an actual argument. Preserve the user's distinctive concepts and ambition rather than replacing them with a catalogue of competencies. Use the earlier Anthropic application excerpts as direct formal source material. Treat the later OpenAI submission as a user-approved revision with an intervening assistant draft; do not misattribute phrases from the earlier application to that assistant.
- **Dictation or a minimal edit:** Preserve the supplied wording and spoken order unless asked to rewrite. Clean up only the requested level. Raz explicitly distinguishes dictation from typing. His lowercase/capitalization heuristic is a clue, not definitive provenance, particularly for pasted or formal text.

If the medium is already clear, proceed. Ask only when choosing a register would materially change the requested result.

## Reconstruct the thought before phrasing it

Privately identify the claim, the connection between ideas, the tension or consequence, and the intended practical or exploratory destination. Preserve those relationships in the draft.

Recurring, evidenced moves include:

- Start with an actual proposition rather than a professional preamble. Connect concrete mechanisms to larger questions when the brief makes that connection.
- Carry a thought through subordinate clauses: `because`, `as`, `therefore`, `whose`, `if`, `perhaps`, `i wonder`, `i suspect`. Choose the relation that is true; do not sprinkle these as stylistic tokens.
- Use an analogy to propose or examine a mechanism, then distinguish the proposal from a result. Biological and systems analogies occur in the samples, but are not compulsory themes.
- Keep distinctions that matter: intent versus implementation, a conceptual possibility versus an instruction, a model's capability versus the cost of using it.
- Permit curiosity, enthusiasm, humor, conviction and self-correction where the supplied content supports them. Do not reduce the voice to cold technical density or performative certainty.
- Allow both expansive and extremely brief writing. A practical decision can be one sentence. A dense paragraph earns its length through dependencies and specificity, not through abstract noun accumulation.

Use the user's vocabulary when it is doing conceptual work. Do not inject provenance, governance, symbiosis, entropy or any other recurring topic into unrelated requests. Specific ideas are content, not a bag of style markers.

## Compose and edit

Draft from the task facts and the selected register. Preserve authorial agency: `I` and `we` should refer to the people the user means, not an invented team. Preserve British/international spellings where present in the user's supplied writing. Do not impose a rigid punctuation signature; spaced hyphens appear in informal material, while formal material includes semicolons and parentheses.

## External writing discipline (folded from clean-writing v1.9.2)

Source: clean-writing v1.9.2, author Proteus (Protean Team), MIT license, adopted by the owner on 2026-10-30. Verbatim copy: [references/clean-writing.md](references/clean-writing.md), fetched from `[REDACTED_SECRET:private_org_ref]/corpus` commit `b3e9687f0ef759c87a76aebb21208163eb6d1bd5`. Every rule below is folded in; nothing is summarized away. The original also references `check-prose.py`, `creative/humanizer` (34 patterns), `github-pr-audit` and `protean-control-plane`; those are dependencies of the original workflow, not tools bundled or verified here. Where this skill and an external checker disagree, this file governs.

### The core rule

A short rule for anything a reader outside your head sees: PR comments, issue replies, chat to the user, client deliverables, release notes, review notes. Say what you did, what you found, what you need. Then stop.

Before you post a piece of writing, read every sentence and ask: does this carry information a reader needs, or is it posture? If removing the sentence changes nothing, delete it.

Then re-read the last paragraph you wrote. A closing paragraph is the most common place for filler to collect, because it feels like the writing needs a graceful exit. It does not. The point you already made is the ending.

### Owner rule: plain language always

Every piece of writing that leaves this workspace must use plain language. Use short, direct sentences and common words. Explain any technical term in ordinary words on first use. Avoid dense jargon, bureaucratic phrasing, and unexplained abstractions. Write as if you are speaking to someone smart who simply does not share your project's vocabulary. This rule applies unless the owner explicitly instructs otherwise for a specific deliverable.

### Plain-language floor (audience test)

Some writing faces readers whose first language is not English, or who have zero context on the project, a README, an About line, a public landing page. Before publishing, test against this floor:

- **Say what the thing IS and DOES in the first three lines.** What it is, what it does, who it is for. If a reader cannot answer "what is this project?" after those lines, everything after is wasted.
- **Ban jargon and lesser-known words** when a plain word exists: "orchestration choreography" becomes "how the team works together"; "durable state" becomes "saved to disk"; "provenance" becomes "where it came from"; "invariant" becomes "the rule". A technical term stays only when no plain substitute carries the meaning and the audience is technical.
- **Short sentences.** One idea per sentence. Prefer a period over an em dash or a semicolon (the composed-prose register above may still use semicolons where the argument calls for them).
- **Concrete over abstract.** "One agent plans, one builds, one checks" beats "supervised multi-agent coordination".
- **The stranger test:** could someone who has never heard of this project, reading in a second language, tell a friend what it does after reading the top of the page? If not, rewrite before adding anything else.

### Hyphen compounds

Every time you connect two words with a dash, ask whether the compound is jargon. "frozen-manifest build example", "paid-pack material", "files-as-state", "third-party-tool audit", "hold-for-review rule" were all written in good faith and all failed the stranger test. Real file paths and product names (knowledge-base-ingestion, Apache-2.0) are exempt; invented concept compounds are not. If the compound needs a pause to decode, unpack it: "a skill that saves all work state to disk", not "save-state-to-disk skill".

### Method names are not jargon, but they still need one plain sentence

Keep the specific named technique (Erlang/OTP supervision trees, MoE, YAML, Apache-2.0, Redact/Gist/Title). The discipline is not to strip identifiers, it is to introduce each one with a plain sentence that carries the meaning on its own, so the name becomes a label rather than a dependency: "Workers do the work; the lead watches and restarts them when needed, with a limit on how many restarts are allowed. Modeled on Erlang/OTP supervision trees."

### Approval boundary for evolving drafts

Explicit approval applies only to the exact text and exact target shown or agreed. When the user says copy needs approval, this is an exact-text posting lock: post verbatim and change not one character, mention, tag, disclosure line, punctuation mark, or formatting detail unless that exact change was approved. Approval of one post never authorizes a rewritten version, follow-up, correction, reply, or alternate public action.

If the approved operation is unavailable or fails (for example, a submitted GitHub review cannot be edited), stop. Explain the constraint privately and ask what the user authorizes. Never substitute a new comment, correction, dismissal, replacement review, or notification without explicit approval. Before posting, compare the outbound payload byte-for-byte with the approved copy and confirm the destination. After posting, read back the exact text and target.

If a live thread changes, or the draft is materially rewritten during reconciliation, stop and obtain approval for the revised text before posting. This is especially important on busy maintainer threads: a concise review can still sound condescending if its opener frames the work or assigns a verdict to the project authors. Do not treat approval to post an earlier draft as approval for a later rewrite.

### Corrections should be short

When a public post was malformed, correct it in place with one plain sentence that says what happened and what the reader should use instead. Do not explain the internal workflow, repeat the leaked value, or defend the mistake. Prefer human wording such as: `Posted in error (carried an unresolved file path instead of the review body). The full review follows below.` Then provide the review. A correction is not a second review and does not need a summary of the posting process.

For GitHub review findings, do not write to the contributor in commands or orders. Avoid imperatives such as "Please change this," "Add a test," or "Use X." State the observed code path and concrete impact, then, when a response is useful, ask a neutral question about the behavior or the evidence needed. Do not make a question a disguised command. Omit priority labels such as `[P1]` or `[P2]` by default; include them only when the review format requires triage or the severity is material and clearly supported.

### Evidence-led technical writing

For reviews, triage notes, and status comments, make the evidence register compact and countable:

- Lead with the scope and impact count. Define the unit being counted, and count each item once at its highest impact.
- Separate fixes already included from requests, wishlist items, and unresolved findings. Do not let a later or related change appear to be part of the current one.
- Map each item to its exact artifact, commit, test, and status. A table is preferred when rows have the same fields.
- Label the evidence boundary: base or head, commit or composition, test environment, and measurement time when relevant.
- Treat missing evidence as a limit on the claim, not as support for it. Keep unverified follow-ups separate from proven findings.
- State overlaps and independent coverage explicitly. Do not count or describe the same fix twice.
- If a later fact changes an earlier public claim, edit or remove the stale text. Do not stack a correction below it.

The result should let a reviewer answer: what is included, how many items exist, what proves each item, and what remains unverified.

### Automated posts say so

When an agent writes and posts text itself (a PR body, a review, an issue or PR comment), it closes with one short line saying a machine wrote it:

> Automated posting by agentic team with human oversight.

- Last line, as a blockquote. GitHub renders it muted, so it reads as a footnote rather than a claim in the argument.
- No team or product name, no apology, no hedging, no "I am only an AI", no inviting a human to override it. It is a fact sentence.
- Once per thread. A comment on your own PR or issue does not repeat it, because the body sits on the same page. Read it before posting: `gh pr view N --repo O/R --json body --jq '.body' | grep -c 'Automated posting'`. Non-zero means the body already carries the line, so the comment drops it; zero means add it.
- It never lowers the evidence bar and never softens a claim. Say what you did, what you found, what you need, the same as any other post.

### Never @-mention the owner of the thread

A comment or PR body that tags the person who owns the PR, issue, or review thread is a self-ping. It notifies no one new and reads as noise.

- Credit belongs in git commit authorship, not in a comment or a PR body. Preserve it with cherry-pick, not with a mention.
- When the salvaged or source PR's author is the same authenticated account as the thread owner, drop the credit mention completely. There is no external person to credit, so the mention is pure self-noise.
- Treat any `@username` in posted text as a candidate to remove. Keep it only when the thread is external to that account and the mention is genuinely needed, for example pinging a different maintainer on an upstream PR. When in doubt, remove it. The prose gate flags `@`-mentions as candidate hits so the writer must justify or delete each one before posting.

### The closing jobs you should never do

1. Do not flatter the reader or the thing you are discussing. "This is the right shape" and "reads as the right design" are compliments nobody asked for, and they say nothing about your work.
2. Do not restate the point you just made, dressed up as a conclusion. If the reader needed the point twice, the first sentence was weak. Make it once, make it clear.
3. Do not disclaim your own message. "Not a request for changes" and "just real-world evidence" read as apology for having said something. Commit to the point or cut it.
4. Do not append a redundant closing sentence that repeats a link's purpose. If a section already says the rule and links the ruling, omit a final "See #..." sentence; the link is enough.

### Tells readers now flag as AI writing

These carry no information and are recognized giveaways. Remove them on sight:

- Em dashes used to stitch clauses where a period or comma is clearer.
- Calling something "the right shape", "the right design", "exactly what is needed", or otherwise assigning it a verdict the reader can form themselves.
- Negative parallelisms: "not just X, it is Y", "not merely a statement".
- **Intensifier self-assurance.** "and it is exactly the salvage that check asked for", "precisely what was requested", "exactly as asked". A copula plus `exactly` reads as the agent vouching for its own compliance rather than stating the fact. State the correspondence flatly, or compress it into a parenthesis: "Only the test file changed (the salvage that check asked for)."
- **The brief's voice leaks into the posted text.** Emphasis written into a brief comes back as emphasis in the artifact. Write briefs as flat facts too: "state that the change is the salvage that check requested".
- Sentence-opening signposts: "Notably", "Importantly", "It is worth noting that", "At its core".
- Self-referential meta-framing: "I'd frame this differently", "I'd argue", "I would say", phrases that preface a point with a verdict on how it is being made. State the point; drop the framing.
- Generic positive conclusions: "This is a step in the right direction", "exciting times ahead".
- Reassurance kickers: "And that is okay", "no shame in that".
- Rule-of-three catalogues where two would do.
- A stray leading `@` before a title or opening line. It is a leftover mention/reply artifact that reads as addressing someone. Never open an external post with a bare `@`.
- Hyphen-pair inflation: "high-quality, end-to-end, client-facing" when the words stand fine alone.
- Framing lines that announce the message instead of being it: "Two notes for this PR", "Note on mechanism, for completeness", "A few thoughts". Delete the frame; the first real sentence is the opener.
- **Announcing your own points or your own honesty.** "Two things worth stating plainly", "Findings first, because", "The honest gap I will not paper over", "I want to be upfront that", "One caveat worth flagging". A frame that promises the reader something is not the thing. Start with the fact. A limitation is a fact sentence too: "Not verified: live goal-barrier run", not a confession of integrity. Standalone "stated plainly" / "to put it plainly" / "put simply" frames are banned on sight. If the sentence is plain, it needs no announcement; delete the frame.
- **Prefaces that announce what you are about to say.** Cardinality frames ("Two integration notes.", "Three findings:", "One operational note:") and action frames ("Here is the draft:", "I will now render the HTML", "The results are below"). The list itself shows the count; the artifact itself is the announcement. Delete the frame and let the first real sentence or the deliverable open. This covers chat as well as posted text: never narrate the next action, just take it, and never narrate the points, just state them. Hunt them as inefficiency, not style.
- **Draft scaffolding in text that will be posted.** "DRAFT 1", "Option (a) vs (b)", "PLAN, pending your go" belong in the chat that asks for a decision, never in a PR body, issue, or comment. Once posted, the document must read as a finished statement.
- **Narrating your own search.** "I checked X and found", "after tracing", "it turns out that". State the result. The reader did not ask for the route you took.
- Verdicts and rankings the reader can form themselves: "the natural single base", "the cleanest of the four to keep", "the obvious choice". State the fact (which one covers more) and let the reader rank it.
- Empty closers and fragment flourishes: "none subsumes another", "the rest follows", "nothing else to add". If the list above already shows it, the sentence carries nothing.
- Process-hedge phrases: "worth settling", "worth pinning down", "something to consider". Say the thing or cut it.
- When a model writer exists, copy it. The repo maintainer's own merged PRs, or the client's earlier docs, beat any generic style rule; read three or four and match the shape (opening sentence, section order, how much they explain). For the hermes-agent / teknium1 shape: one sentence giving the new behaviour in plain words, blank line, then `## Root cause`, `## Changes` (`path::symbol`, what), `## Validation` as a before/after table, then plain lines for follow-ups. No opener that frames, no summary of what is about to be said, no first person. Match that register for bodies and comments on that repo.
- Predicting an outcome instead of stating the fact: "if this one lands", "once this ships", "when this merges". Write the present comparison, "this one covers both platforms; the other three cover one", and let the reader draw the result. Past-tense "landed"/"shipped" as a fact is fine; the tell is the conditional forecast.
- **Mic-drop cadence: one sentence per paragraph.** One idea per sentence is the discipline. One sentence per paragraph is a tell. Stacking each sentence on its own line manufactures emphasis the content has not earned. Paragraphs group related sentences. A one-sentence paragraph is rare and stays only when the sentence it holds carries something a paragraph would dilute.
- **Fragments deployed for rhythm instead of information.** "Everything is perfunctory. Stilted. Staccato." When every sentence demands a pause, none of them gets one. A fragment stays only when it says something a full sentence cannot say as well. Comma-spliced fragments stacked for emphasis read as AI cadence; write the full sentence instead.
- **Emphasis spent on words that carry no load.** Italics, bold, or underlines on the mundane mark a writer reaching for weight instead of having it. Emphasis is a budget. Spend it on the one thing the reader must not miss, and never on the claim that most needs belief.
- **Metaphors that decorate instead of compress.** A metaphor should shorten the distance to meaning. When the reader has to stop and decode the image, the image costs more than it pays. Cut it, or write the plain sentence underneath it.
- **Mundane observations delivered with the gravity of discovery.** An obvious point does not become profound because the sentences get shorter. Say it at the length it deserves and move on.

The external `creative/humanizer` reference is the full pattern catalogue (34 patterns); it is not bundled here. Use the list above as the local checklist.

### Run the sweep; do not eyeball it

These tells are invisible while you write them. Grep the text you are about to post and treat every hit as a candidate, not a verdict:

```bash
grep -nP '\x{2014}' new_text.md
grep -niE 'notably|importantly|worth noting|at its core|i would say|right shape|right design|step in the right direction|no shame|that is okay' new_text.md
```

(The first grep pattern is the em dash character U+2014.) An em dash separating list items is fine; one stitching two clauses into a longer sentence is the tell. Scope the sweep to the lines you added: existing text may carry the same patterns and rewriting it is not the job. Then read the final paragraph and delete it if it only restates the point.

### Make it a command, not a resolution

Eyeballing has failed in practice: a comment went out carrying five em dashes and a self-referential opener while the writing rules sat unloaded. So the sweep is a blocking gate, not a habit. Locally, run:

```bash
python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <file-to-post>
```

Exit 1 means do not post. The gate flags em dashes, spaced en-dash and double-hyphen workarounds, the banned phrase and tell lists below, paragraphs over 420 characters (warning), `@`-mentions, and internal identifiers, and it skips fenced code so quoted material is not punished. Where the original `check-prose.py` is available it can be used instead. Fix or justify each hit, post, then re-fetch the published text and run the gate again: a clean local file proves nothing about the live comment. A hit is a candidate, never a verdict.

The gate does not cover everything. Outcome forecasts and close directives once escaped a clean gate result, so any phrasing the gate does not list must be grepped by hand on every draft and treated as a required gate, not a habit. (The local gate now also matches the common forecast forms: "once this ships", "when this merges", "if this one lands", "should be closed".)

Openers that arrived the hard way and are now banned: "My earlier note was too broad, and this deserves precision." A polite retraction opener is still an opener, so state the corrected fact instead. Also "Two receipts from our side stand on their own" and "One operational note:".

### The worked example

A real case, verbatim, that a reader deleted as AI slop. The writing had already made its point in two paragraphs. This was appended on top:

> Not a request for changes to the branch. The four-axis + clamp + brake design reads as the right shape. Just real-world evidence that the persistence mechanism is not cosmetic: it is what actually keeps a team room running across updates.

Every sentence fails the rule. The first disclaims. The second flatters and adds a hyphenated-pair for no reason. The third restates the point it already made, then uses an em dash to gesture at significance. Nothing in it tells the reader anything new.

Cut version: nothing needed to be added at all. The comment was complete before this paragraph.

### Long documents a human has to read

A longer document is not a licence to spend more of the reader's time; it is more text to cut. Accept the reader's price: they are paying in minutes, and they will stop reading before they admit it.

- **Format for scanning, not continuous reading.** Headers, bullets, tables for comparisons, code blocks for commands, one idea per heading. A dense wall of prose reads as uninviting regardless of how good the content is.
- **Length defaults unless the content earns more:** a PR or issue body fits one screen; a comment is a few lines. First out: restated evidence, investigation narration, "here is why I looked at this", and hedging. Non-negotiable: repro commands, the root-cause line, test evidence and counts.
- **Cut prose, never the template.** Keep the repo's PR sections in order, every checklist box, code fences and links. Take the saving out of paragraphs; a short body that no longer matches the template reads as sloppiness, not concision.
- **One comment per claim.** If a later finding corrects an earlier comment, edit or delete that comment. Stacking a correcting comment leaves a stale claim in the thread that every later reader pays for.
- **Do not restate what the page already shows.** If the issue is closed, the diff carries the change, or another comment supplied the context, do not narrate it again.
- **Editing text a human has already read:** only when the cut is meaningful AND nobody has responded yet, no comments, no reviews. After that, editing looks like rewriting history under discussion.
- **Post markdown with `--body-file`, never an escaped string.** `gh pr edit N --body` with inline `\n` renders one wall of literal `\n` with raw `##` and pipes showing. Write the file, pass `--body-file`, then fetch the body back and compare it to the file.
- **Redundant link / repeated reference.** Do not repeat a link, PR number, or issue number that a sentence in the same piece already states. If the rule is linked inline, drop a trailing "See #N", "Consolidated in #N", or "Ref: #N" sentence. Each external reference (URL, PR #, issue #) appears exactly once in the posted text. A duplicate reference is filler even when reworded; cut it. Enforced by the gate's `--dupes` mode, which counts each URL, `#NNN`, and `PR #NNN` form and fails if any appears more than once.

### Mandatory load before any external post

Every agent that writes text a human reads MUST load this skill before drafting ANY external writing, PR/issue comments, PR bodies, review notes, client deliverables, chat to the user. No exception for "short" comments or "just a link back". The gate is non-negotiable: run the prose gate on the staged file and confirm exit 0 (and, when using `--dupes`, exit 0 as well) BEFORE any `gh` or other publish call. If a dispatch reaches an agent and the skill was not loaded, load it at the first writing step, do not post first. This writing handoff grants no new posting or tool permissions.

## Match the task and the speaker

Folded from the clean-writing personalized handoff rules; they govern how the owner's voice is used without inventing a persona.

- When drafting in the owner's voice, use the owner's own examples from a comparable audience and purpose. When speaking as an agent, retain the agent's identity. Do not turn an agent's status report into a claim that the owner did the work.
- Use the source observations lightly where the task fits. Preserve the intended meaning and natural flow. Do not mechanically copy lowercase typing, spelling slips, message fragments, or every line break. Group related sentences into paragraphs rather than manufacturing emphasis. For drafts, match the intended reader and claim, not a generic promotional voice.

## Allow more than one style

The owner is open to distinct styles for different purposes, either within one skill or as separate versions. Start with this shared discipline and labeled audience/purpose notes. Add a mode only when repeated examples or explicit user direction support it. Do not invent formal, technical, personal, or promotional personas from a small sample. Split into separate skills only when their rules materially differ.

A new mode should record its audience, purpose, supporting examples, date, and confidence. Keep uncertain observations separate from explicit preferences. Direct corrections from the owner take precedence over inferred habits.

## Learn from the right evidence

Learn voice from the owner's own wording. Exclude quotations, borrowed metaphors, assistant prose, and uncertain attribution from evidence of original style. Mark captured drafts as drafts unless publication is verified. Preserve source context privately; do not publish, transfer, or train on the raw reference corpus, and do not authorize further capture of it.

## Tooling when the checker is unavailable

This skill does not bundle external checkers. If the automated checker is unavailable, apply the prose rules and perform a manual sweep while drafting. Say that the automated check was not run; do not invent an exit code or treat manual review as a passed gate. Before an external action that requires that gate, obtain the checker or the owner's explicit approval for an alternative.

## Hard punctuation and pre-publish gates (20 December 2026 correction)

From Raz's explicit 20 December 2026 rejection of a published paper containing em dashes:

- **ZERO em dashes (U+2014, HTML `&mdash;`, LaTeX `---` or `\textemdash`) anywhere in external writing** (papers, abstracts, titles, captions, READMEs, PRs, issues, model cards, posts, emails, websites). `references/source-examples.md` contains zero em dashes; em dashes are an immediate AI-prose failure. Use commas, parentheses, semicolons, colons, or short clean sentences instead (or spaced ASCII hyphens only in informal typed chat).
- **ZERO spaced en dashes (space, U+2013, space) or spaced double hyphens (space, two ASCII hyphens, space) used as em-dash workarounds in prose.** Unspaced en dashes in numeric/identifier ranges (such as `2–9`, `L24–27`) or compound names (`Woodbury–Tikhonov`) are allowed only where typographically standard, never as clause punctuation.
- **Fail-closed mechanical verification required before ANY external push:** Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py"` on every staged source file (`.md`, `.tex`, `.html`) AND rendered `.pdf` (extracting PDF text so TeX `---` ligatures cannot slip through). Any violation blocks publication. The gate enforces rules A1 to A8: dash bans, the banned phrase and tell lists from the clean-writing fold, `@`-mentions, optional duplicate-reference checks (`--dupes`), paragraph-length warnings, and external leak hygiene.
- **PI pre-publish review stop for public papers:** Never push a paper to AlphaXiv, arXiv, or a public research site before Raz reviews and explicitly approves the final gated draft and PDF.

When rewriting, first retain the user's strongest phrases and connective structure. Compress repetition and clarify broken syntax without replacing the argument. A request for a handful of dense sentences is not permission to convert it into three polished application paragraphs.

Avoid the demonstrated failure mode: a generic founder/researcher summary such as "My strength is connecting these questions" followed by generic aspirations to contribute, collaborate and turn ideas into rigorous experiments. This may be fluent and factually safe yet lose Raz's actual reasoning. Also avoid stock introductions, flattering summaries, symmetrical slogan contrasts and forced conclusions that could belong to anybody.

Mark uncertainty economically, often with "could," "i suspect," "I hypothesize" or the investigative verb itself. Do not add a full disclaimer explaining that an open question is not an established capability when the sentence already makes that clear. Caution should not become the main point.

Do not interpret this as a ban on every contrast, every short sentence or every ordinary word. Preserve a real distinction when the thought needs it. Do not exaggerate eccentricity to compensate for the rejected generic voice.

## Profile and identity copy

From the 10 November 2026 correction of an assistant-written GitHub profile README (`ahrazzle/.github`, commit `6dc61c8` "Revise README"). One correction on one public-biography surface; weigh it as such, not as universal law. The maintained register sections above still apply; these notes extend, and do not replace, the composed-prose guidance.

- **Chain antithetical aphorisms with a comma in flowing prose.** "Nothing is definite, everything is interconnected." As display fragments on their own lines he keeps full stops; inside a flowing sentence he joined them with a comma and one trailing full stop.
- **Identity line: no verb, no gloss, no locative.** "**Ahraz Arifuddin** · founder of [ASKA Digital](https://digital.askaconsult.com/)": not "I'm Ahraz Arifuddin", not holding-company stacks ("founder of Aetherean Inc. and CEO of ..."), not the explanatory tail ("the operating company for the work"), and not "in Toronto" unless the place is the point.
- **Render his own aphorisms with `>` on bare bold lines**, never inside prose framing like "my own words for the posture": `**observation > opinion**` and `**execution > credit.**`, each on its own line.
- **"My work is a connected network of endeavours:"** is his frame for the whole. Extend the chain through hardware and infrastructure ("from a personal agent to the languages agents use to the proofs beneath software to the hardware and infrastructure that support it"); do not cap it at software. British spelling, including "endeavours".
- **Cut signpost sentences that narrate the page to itself** ("Four homes on this profile carry it"). The structure below the intro speaks; the intro does not announce what is underneath it.
- **Alt text: one idea per attribute.** He dropped "Toronto" from the banner alt, leaving "Curiosity, creation, interconnection" as the idea; a dangling trailing separator in his edit is an artifact, not a pattern.

## Check the result

Before returning the draft, check:

1. **Meaning:** Are all material claims, relationships and qualifiers retained? Have any achievements, beliefs, commitments or technical results been invented?
2. **Voice:** Does the prose move like the relevant samples, rather than merely mentioning their subjects? Does it fit this audience and length?
3. **Density:** Does every clause add an idea, relation or qualification? Remove phrases whose only purpose is to sound impressive.
4. **Fidelity:** Does uncertainty remain where the user expressed it? Has a hypothesis become a fact, or brainstorming become authorization?
5. **Privacy and independence:** Have unrelated details or distinctive phrases leaked from the examples? Use examples as evidence of form, not reusable biography. Do not paste them into a new draft unless the user requests their content.

Return the requested prose, with commentary separate and brief if needed. Do not append a self-assessed fidelity score. Sending, publishing, data uploads and training remain separate actions requiring the applicable authorization.

## Learn from revisions

Treat an explicit correction as evidence about that draft and context. Compare what Raz kept, removed, added and rearranged. Give user-authored additions and explicit preferences more weight than untouched assistant text. Keep original source, user edit and inference distinct. Do not claim that approval proves unaided authorship, or that a few successful drafts establish a universal voice.
