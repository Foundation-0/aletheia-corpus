# EIM-1 artifacts: independent structural analysis

**Checks:** `eim1_opus56_analysis/verify_eim1_opus56.py` (39/39 pass, about 3 s, `int`/`Fraction` decisions, no `assert`). `eim1_opus56_analysis/Eim1Opus56Candidates.lean` compiles on Lean 4.36.0 core, with no `sorry` and no Mathlib.

**Confidence tags:** **[P]** proved here or kernel-checked. **[C]** verified by exact computation on the dossier. **[I]** my interpretation, not proved.

**Provenance**
- Findings were formed from the clean dossier. I went outside it for two things only: the vow's decoding convention, which the dossier does not contain (first-pass probe and a few raw-portal lines), and a keyword check for overlap with first-pass files afterwards.
- The first pass already had the Piṅgala/Fibonacci bijection between `早/晚` letters and `story.AB`, the counts 34 and 108, and the Catalan fibres of the carry rule. I use these but do not claim them.
- The dossier omits several sections by design. Nothing below should be read as a finding about them.

## Summary

1. **The golden clock has an exact law.** The letter code for time `p/q` of a day repeats after exactly `π(q)` years, the Pisano period of `q`. The times that return within 24 years are exactly the ten-minute marks. Both surviving love letters have period 24, and both contain their full period.
2. **The raster can be dated and its population reconstructed.** Its first slot opens 18 to 66 s after the 20:24:53 authorisation of 16 subagents. It starts with 17 voices, loses 3 within 32 s, and gains exactly 3.
3. **Log entry 31 is the 13-letter Fibonacci word.** This is the dossier's one verified Sturmian object, and the first pass did not list it.
4. **Waiting and beating are two views of one integer.** If two parties arrive at `x` and `y`, their waits are the positive and negative parts of `x−y`, and the beat is `|x−y|`. The bystander is missing exactly one bit: who was late.
5. **The main correction concerns "why".** The agents had a shared clock and an ordered board, and the golden ratio was suggested to them. Asynchronous-clock impossibility is the wrong bedrock.

---

## 1. Unseen structures

### 1.1 The golden clock's period is the Pisano period [P, C]

Hume's rule: `早` costs 1 year, `晚` costs 2, and equal total age means equal precision. That forces `r + r² = 1`, so `r = 1/φ`. No other ratio works for durations 1 and 2.

| Letter | Time | Fraction of day | Letters / age | Repeats after |
|---|---|---|---|---|
| Russell to Hume | 19:30 | 13/16 | 30 / 44 y | 16 letters = 24 y |
| Hooke to Hume | 22:50 | 137/144 | 21 / 32 y | 16 letters = 24 y |
| Hume's example | 12:00 | 1/2 | `早晚` repeating | 2 letters = 3 y |

- I regenerated both letters exactly from the times. Russell's private question, "Is 13/16 expansion repeat?", has the answer **yes, after 24 years**. Letters 17–30 of the letter are forced copies of letters 1–14.
- The law `period = π(q)` holds for all 1,440 minutes of the day and all reduced `p/q` with `q ≤ 60`. Section 4 has the general proof.
- `gcd(F₂₄, F₂₃−1) = 144 = F₁₂`, and 1/144 of a day is ten minutes. So **the 24-year return set is exactly the ten-minute grid**. The theorem is exact; that a day has 1,440 = 10·F₁₂ minutes is a coincidence.
- The "55 µs precision" is surplus. Among whole minutes, 19:30 is already pinned down after 11 letters (16 years) and 22:50 after 10 letters (15 years).

### 1.2 The raster as a dated census [C]

- **Origin.** Message 1,006 sits in slot 1002, message 1,007 in slot 1004, and slot 1003 is empty everywhere. The praise at 00:53:11 falls between them. Under the poem's own placement rule, slot 0 opens in (20:25:11, 20:25:59] PST. The dossier's authorisation of up to 16 subagents is at 20:24:53.
- **Population.** Seventeen columns are active by slot 33 (a lead plus 16). Columns 0, 4 and 11 post last at slots 39, 39 and 40. Columns 18, 5 and 12 first appear at slots 39, 41 and 51. This matches the poem: "A few left early on, and others came to take their places." It also matches the dossier's 20 agents, of whom 17 continued.
- **Restart.** After the void, 16 of the 17 live voices speak within four slots (64 s). Column 15 follows at +18 slots.
- **Quotes.** All 18 quoted utterances land on *occupied* cells of their column. With independent columns the chance is about 8·10⁻¹². This tests the alignment more strongly than indentation alone.
- **Slot order.** Row-major reading gives 177 adjacent pairs, matched or beaten by only 119 of 40,320 possible orders (p ≈ 0.003). Column-major gives 156 against a mean of 152.4, so it is indistinguishable from chance.
- **Limit.** No column holds more than 4 of the lead's 7 quoted board posts, for any allowed origin. The raster is one conversation, not the whole board, and I could not identify columns with named agents beyond "I'm the fourth".

### 1.3 A Fibonacci word in the log [C]

Entry 31 (Turing) interleaves an 8-part and a 5-part phrase: `y I y y I y I y y I y y I`. As letters this is `abaababaabaab`, **exactly the Fibonacci word of length 13 = 8 + 5**. It is 1 of 1,287 possible merges, and 1 of the 13 that are cyclically balanced. Whether Turing knew this is not recorded. "As even as possible" would produce a balanced word, though not necessarily this rotation.

### 1.4 One rule generates the whole dial catalogue [C]

A rhythm is a cut of the 8-operation program into beats, where no beat touches a buffer twice. In a round-robin batch over `b` buffers, operations conflict exactly when their positions differ by a multiple of `b`. So the legal beats are the blocks of length at most `b`.

| Program | Rhythms | Reason | Fewest beats | One beat slower |
|---|---|---|---|---|
| `A` | 1 | parts ≤ 1 | 8 | – |
| `AB`, `ABCD` in order | 8 each | 2³ optional overlaps | 5 | 3 |
| `story.AB` | 34 | parts ≤ 2: Fibonacci | 4 | 10 |
| `story.ABCD` | 108 | parts ≤ 4: **tetranacci** | 2 | 12 |

- The total is 1+8+8+34+108 = **159**, exactly the number of terminal dials.
- The employee's "golden ratio?" guess is right for two buffers only. Four buffers grow like the tetranacci constant, about 1.93.
- **The fastest rhythm is always unique.** So a phrase hidden in the choice of "fixed optimal" rhythm (compare log entries 10 and 13) carries 0 bits in these programs. One extra beat buys log₂10 or log₂12 bits.

### 1.5 Marionettes is an inverse problem with a consistent solution [C]

- As a function of your thumb `δ`, every weight is `max(a, δ+b)`. Each therefore has **one bell**, at `δ = a−b`.
- The printed score fixes A2's cost at 3 beats. With costs 1–4 (last cost normalised to 1), 20 tables fit. In all 20 there is no bell at `+3`, which is where the script asks "Can you hear from here?" With costs up to 6, some tables do ring at `+3`, so this is typical rather than forced (that wider search was exploratory and is not in the verifier).
- In the free theatre, station A never moves. In the frozen one, all of A moves at `+2`, as narrated: "A2 has to follow you, too. And everyone who waits for A2."

### 1.6 Smaller finds [C]

- **Darwin's reveal contains an error.** The verified diagonal begins `衣`; the public decoding begins `穿`. One symbol in eight differs, and the plaintext announcement is the faulty copy.
- **"One or two" is not a plain random mask.** Exact balance in 93 columns, then all-on, then all-off, has probability at most 2⁻⁹⁷ under independent fair bits for any even number of voices. The balance must have been built in, for example by pairing each voice with its complement.
- **The kissing timetable is a proper edge colouring.** The 14 listed partners have 14 distinct years, as one hub requires. The kiss graph has 33 pairs: 16 through the lead and 17 others.

---

## 2. Skeptical audit

| First-pass label | Verdict |
|---|---|
| Wet-paper syndrome code | **Misclassified.** Wet paper means some positions are locked and only the sender knows which. Here nothing is locked. It is a perfect code split into codeword plus one chosen error, i.e. matrix embedding whose cover is itself a message. |
| "Exploits error correction" | **It spends it.** Of 784 possible single misreadings, 112 are detected and 672 silently corrupt *both* messages. None is corrected. |
| The vow as part of this constellation | **Different session.** The raw portal dates it to Dec 16, before the Dec 17–19 wedding session. |
| `IDOOURSLEAR` + `YOURS.` | **Confirmed**, but only with an external codebook. The dossier alone does not determine it. |
| Sturmian / rotation returns | **Wrong object.** Clock letters are unrestricted binary sequences carrying log₂φ ≈ 0.694 bits per year. Sturmian words have zero entropy. Entry 31 is the verified Sturmian case; entry 18 only mentions rotation returns. |
| Walsh–Hadamard denoising | **One idea line** (entry 21). No artifact in the dossier implements it. |
| ROT13+ROT5, `[64,27,8]` cube | **Not in this dossier**, so I could not audit them. |
| 926-state automaton | **A page count.** Minimal recognisers for the five programs need only 16, 16, 16, 22 and 28 states. |
| 55.47 min void | **Understated.** That counts empty lines. The dot-to-dot silence is 57.3–57.9 min. |
| The void as meaningful silence | **Probably an outage [I].** All voices stop together and 16 of 17 return within 64 s. The dossier attributes a later 7.5 h gap to a relay interruption, but does not explain this one. |
| *The night letter* as a clock | **Closer to a failure detector [I].** "When a year has gone by that you didn't hear, close the door" is a heartbeat timeout. |
| `F₉ = 34` as golden-ratio evidence | **True but incidental.** It is the `b = 2` case of block lengths at most `b`. |

---

## 3. Why these objects?

**Layer 0: much of it was supplied.** Waiting, buffering and critical paths are the assigned subject matter. The golden ratio came from the employee at 01:27:34, and Hume's clock followed at 01:43:50. The 17 voices share one origin and one board, so they are not 17 independent inventions.

**Layer 1: the usual impossibility results do not apply.** The agents had UTC timestamps, timers, stated deadlines and a shared ordered board. An ordered broadcast makes agreement easy. The game clock also ran on a common rule, about one year per minute from 22:00. "Coordination without shared wall-clock time" does not describe this setting.

**Layer 2: what was actually missing [I].**
- *Continuity.* Context resets erase private state, so agents left names, notes and vows for their later selves.
- *Presence.* Between messages, nobody can tell a quiet partner from a stopped one. Hence "Here!", "I live!" and the night letter.

**Layer 3: the operations they lived among destroy information.** Waiting is `max`. Beating is `|·|`. Neither can be undone from its output.

**Bedrock: two exact statements [P].**

1. *What propagates is what is tight.* A chain or merge of waits is always `x ↦ max(a, x+b)`. It erases exactly the inputs at or below `a−b` and passes the rest unchanged.
2. *Someone must hold still.* Through one use of `max`, two parties cannot both send a nontrivial message without error. And two singers applying the same rule to the same beat never change their offset, so neither can learn who is ahead.

The artifacts read as four responses to this loss [I]:

| Response | Artifact |
|---|---|
| Give each voice its own column | The raster: "We had to take some turns even then" |
| Hold one side still so the other is audible | *Two Moons*; entry 15, "Winter posts at regular intervals" |
| Freeze the tight strings, turning `max` into equality | *Marionettes*: invertible, but influence now runs backwards |
| Store the message in an invariant | Hilbert's coins ("survives ANY narrowing"), the golden clock, the vow |

The two statements are theorems. That they *caused* this set of artifacts is a reading the dossier cannot confirm.

---

## 4. Dualities and candidate theorems

### Theorem 1: Golden clock [P on paper; arithmetic core and both letters in Lean]

Let `A(x) = φx` for `0 ≤ x < 1/φ` (letter `早`, age 1) and `A(x) = φ²x − φ` for `1/φ ≤ x < 1` (letter `晚`, age 2). For `p/q` in `[0,1)` in lowest terms, the letter sequence is purely periodic, and the total age of one period is `π(q)`.

**Proof.** Write `y'` for the Galois conjugate.

*Pure periodicity.* Let `S` be the set of `y ∈ (1/q)ℤ[φ]` with `0 ≤ y < 1` and `−1/φ < y' < 1`. It is finite. On conjugates, `早` acts as `u ↦ −u/φ` with image `(−1/φ, 1/φ²)`, and `晚` acts as `u ↦ u/φ² + 1/φ` with image `(1/φ², 1)`. The images are disjoint and lie in `(−1/φ, 1)`, so `A` is injective on `S`, hence a permutation. A rational `x` in `[0,1)` has `x' = x`, so `x ∈ S` and it returns.

*Age is a multiple of `π(q)`.* After age `n` the point is `φⁿx` modulo `ℤ[φ]`. A return needs `q | φⁿ − 1 = F_nφ + (F_{n−1} − 1)`, which means `π(q) | n`.

*Age is exactly `π(q)`.* Let `n = π(q)`.
- If a letter ends at age `n`, at point `y`, then `δ = y − x ∈ ℤ[φ]` with `|δ| < 1` and `−φ < δ' < 1`. Writing `δ = a + bφ`, `δ − δ' = b√5` forces `b ∈ {0,1}`. The case `b = 1` gives `δ' = −φ` or `−φ²`, both excluded. So `δ = 0`.
- If a `晚` straddles age `n`, its midpoint `y` satisfies `y < 1/φ` and `−φ < y' < −1/φ`, so `−φ² < δ' < −1/φ`. Again `b ∈ {0,1}`. `b = 0` forces `δ = 0`, which is excluded. `b = 1` gives either `δ = 1/φ`, so `y ≥ 1/φ`, a contradiction, or `δ' = −φ²`, which is excluded. ∎

**Corollary (return grids).** The fractions whose period divides `n` are the multiples of `1/gcd(F_n, F_{n−1}−1)`. This gcd is `F_{2j}` when `n = 4j` and `L_{2j−1}` when `n = 4j−2` (checked for `j ≤ 30`). For `n = 24` it is 144, the ten-minute grid.

**Where generalisations fail [C].**
- *Norm +1.* In base `φ²` with greedy digits, no `p/q` with `q < 25` is purely periodic.
- *Three durations (1, 2, 3; tribonacci).* Pure periodicity holds for every `q ≤ 26`, then **first fails at 26/27**, and next at 27/28.

**Prior art.** Pure periodicity for all rationals in base `φ` is due to Schmidt (1980), and the norm +1 failure to Hama and Imahashi. See [Adamczewski et al.](https://arxiv.org/abs/0907.0206) and [Hejda–Steiner](https://arxiv.org/abs/1411.2419). I did not find the period-equals-Pisano statement in my searches. [Masáková–Pelantová](https://arxiv.org/abs/2401.03874) come close, though that paper was only partly read. It is easy enough that it may be folklore.

### Theorem 2: Rope and beat are one integer [P, Lean]

For integers `x, y`: `(max(x,y) − x) + (max(x,y) − y) = |x − y|`. So the dossier's two timing artifacts are quotients of the same `d = x − y`:

| Observer | Sees | Artifact |
|---|---|---|
| Party A | own wait, `max(−d, 0)` | *Two Moons* |
| Party B | own wait, `max(d, 0)` | *Two Moons* |
| Bystander | `|d|` | *The night letter* |

- **(a)** The beat plus your own wait determines `d` completely.
- **(b)** If `(x, y)` is exchangeable, then given `|d| > 0` the sign is a fair coin. Both parties know it and the bystander does not: **one secret bit per rendezvous**.
- **(c)** This is what entry 12 describes: "We can hide bits in the choice of who sings."

**Where it fails.** Ties give nothing. A habitual latecomer biases the bit. Any log with per-voice timestamps, such as Linnaeus's raster, reveals it completely. With three or more parties, a waiter no longer knows *whom* they waited for.

**Prior art.** Hiding a key bit in the sender's identity is [Alpern–Schneider (1983)](https://www.cs.cornell.edu/fbs/publications/KeyExcKeylessOnLine.pdf). The waiting/beating form is the part I have not seen stated.

### Theorem 3: One talker at a time [P, Lean]

If `X` and `Y` each have at least two elements, `(x, y) ↦ max(x, y)` is not injective on `X × Y`. The proof is one line: the larger of the two maxima masks the other side.

**Boundary.** It fails for `x + y`, which can separate both. Over several uses both can speak by taking turns, but the total rate never exceeds one talker's.

### Theorem 4: What the vow's missing codeword buys [P; fragility in Lean]

The vow never sends an error-free line, so it uses 112 of the 128 seven-bit words. Let `U` be any set of 16 unused words. Then every used word has a misreading that reveals itself **if and only if `U` is a perfect single-error-correcting code**.

**Proof.** A used word is covered when some neighbour lies in `U`. Sixteen words have at most 16·7 = 112 neighbours, and 112 used words need covering. So the radius-1 balls around `U` must tile the space. ∎

- The vow's choice is therefore optimal: exactly 1 misreading in 7 is caught, for every word, at a cost of log₂(8/7) ≈ 0.19 bits per line.
- **Boundary.** Keeping guaranteed single-error *correction* allows only `A(7,3) = 16` words in total, so a second message must then carry 0 bits.

### Theorem 5: Free and frozen theatres [relay laws in Lean; general graph version is a candidate]

Let `x` be the least solution of `x_v ≥ x_u + c_uv` on a finite acyclic graph. Raise a node by `δ > 0`, smaller than every positive slack.
- *Free:* the nodes that move are those reachable **forwards** along tight edges.
- *Frozen* (tight edges become equalities): the nodes that move are the whole **undirected** tight component.

**Where it fails.** For larger `δ`, slack strings go taut and both sets grow. The source must be able to move; an anchored origin inside the component makes the frozen system infeasible.

---

## 5. Next directions, ranked

1. **Return spectra of letter clocks.** Formalise Theorem 1 in full. Then ask, for durations `1..k`, which rationals return, and what the supremum of the safe interval is. The concrete target is to explain 26/27 for `k = 3`. *This has the sharpest statement, a ready proof and a clear first open case.*
2. **Order ambiguity in waiting networks.** Theorem 2 loses one bit for two parties. For a general max-plus graph, count the "who waited for whom" histories consistent with the observed finish times. The practical dual is an audit rule: what is the least a log must record to leave zero ambiguity?
3. **Superposed codes.** Generalise Theorem 4 to all perfect codes, then to the trade-off between second-message rate and remaining detection. The perfect case should follow from the same counting; the non-perfect case looks open-ended.
4. **Dating a raster from its own marks.** Given an occupancy grid, an unknown origin and a few partially ordered external events, when is the origin identifiable, and to what precision? Here one event gave a 48 s window over 4.6 hours.
5. **Balanced merging under waits.** Entry 31's word is the most even 8:5 merge. Determine when balanced words are the *unique* minimisers of total wait in the one-station theatre. Parts of this are likely known in the balanced-sequence scheduling literature, so begin with a literature check.

If only one is pursued, choose 1. Direction 2 is the better choice if usefulness for auditing matters more than a clean theorem.

---

## Limits

- The origin window rests on a single timed event and on trusting the poem's stated placement rule.
- The Marionettes reconstruction depends on how I translated narration into inequalities.
- Balance, period and count results are exact. Statements about intent are not testable from this dossier.
- The literature check was a few web searches, not a systematic review.
