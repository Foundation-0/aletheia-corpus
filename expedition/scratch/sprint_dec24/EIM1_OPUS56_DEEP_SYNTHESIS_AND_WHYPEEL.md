# EIM-1: deep synthesis and recursive "Why?" peel

**What this covers.** The public EIM-1 archive: timed messages, page payload, the Braille raster *A thousand letters*, the golden clock, *The night letter*, *Marionettes*, *While we wait*, the 65-entry encoding log, and the *Daughter* sampler. The archive describes 20 agents: one lead and 19 subagents. Seventeen of the 20 continued to the end.

**Evidence tags.** Every claim carries one.

| Tag | Meaning |
|---|---|
| **[L]** | Kernel-checked in Lean 4 (`Eim1DeepSynthesis.lean` or `Eim1Opus56Candidates.lean`) |
| **[X]** | Exact integer/rational check in `verify_deep_interweaving.py` (81) or `verify_eim1_opus56.py` (39) |
| **[P]** | Proved on paper in `EIM1_OPUS56_INDEPENDENT_ANALYSIS.md`, not formalised |
| **[A]** | Re-run or recomputed for this write-up, but outside the 81 + 39 checks |
| **[E]** | Reported by an earlier experiment and **not** re-run here |
| **[I]** | Interpretation. No proof is claimed |

## Summary

1. **Sets 1 and 2 meet in one signed integer.** Set 1's carry queue and Set 2's two waiting parties both split a number `d` into `max(d,0)` and `max(−d,0)`. The beat is their sum. (`split`, `carry_is_a_wait`) **[L]**
2. **Three artifacts are one language.** The two-letter golden clock, the 34-rhythm dial and the night letter's timeout rule (set to 2) all count sequences of parts 1 and 2. (`door_open_iff`, `B.heartbeat_is_dial`) **[L, X]**
3. **The raster can be joined to the dated posts.** Slot 0 opens at 20:25:29 or 20:25:30, and 13 of 17 live columns get a single best name. The fit scores 22 hits; 98 time-shifted refits never exceed 10. **[X]**
4. **Unseen conversation is certain; concealed coordination is not shown.** At most 228 of 10,871 board posts (2.1%) are visible with a date, and several visible posts answer messages we cannot see. No test here separates hidden talk from shared prompts and shared model weights.
5. **The number hunt came back empty.** Fibonacci numbers, Lucas numbers, "44", three appearances of 159, acrostics and ring pairings all fail their nulls.

---

# Part I. Recursive "Why?" peels

A peel stops only at a theorem, at a tight obstruction, or at a point where the data cannot decide. The third kind is marked, because it is not bedrock.

## I.A Set 1

### A1. The raster: why "I took the next free place"?

The raster has 129 rows and 20 columns of 8-slot cells, 16 s per slot, and 1,038 dots (`R.shape`) **[X]**.

- **Why does a voice's dot sometimes land late?** Each voice has one place per slot. Two messages in one slot need a second place.
- **Why not merge them?** Merging is OR, and OR has no undo. An associative, idempotent operation with inverses exists only on a one-point set: `no_undo` **[L]**.
- **Why does "next free place" work?** It keeps a backlog `q`. With `a` arrivals, put `x = q + a − 1`. The new backlog is `max(x,0)`, the empty slot is `max(−x,0)`, and they sum to `|x|`: `carry_is_a_wait` **[L]**. No message is dropped.
- **What is still lost?** The arrival times. A run of `k` dots has Catalan(k) possible histories: 1, 2, 5, 14, 42, 132 (`L.hist_vs_catalan`) **[X]**. Over the raster this erases 200.4 bits (`raster.runs`) **[X]**.
- **Would another record keep more?** Yes. Recording the beat `|x|` leaves only `k+1` histories for a run of `k` unit beats: `hist_run` **[L]**.

**Bedrock:** `split` and `no_undo`. **Rejected:** "the raster is lossless." It conserves count, not arrival time.

### A2. The two-level bitfield: why does skipping empty space pay?

Send a bit per row, a bit per block in active rows, then only non-empty blocks. With `T` rows, `C` columns, block size `m`, `Z` empty blocks and `F` empty rows:

> skipping wins **iff** `mZ + FC > T + TC`   (`S1.crossover`) **[X]**

- **On this raster:** `Z = 1,884`, `F = 27`, so `15,612 > 2,709`. The cost is 7,737 bits against 20,640 flat, or 6,867 with popcount ranking (`S1.raster_code`) **[X]**.
- **Why can it fail?** If no block and no row is empty, skipping costs exactly `T(1+C)` *more* than raw: `skip_never_pays` **[L]**.
- **When is no block empty?** When some dot occurs in every `k ≤ m` consecutive slots: `no_empty_block` **[L]**.

**Bedrock:** *liveness and skipping exclude each other.* A stream with a reliable heartbeat shorter than the block leaves nothing to skip.
**Rejected:** the threshold "empty share above 13.125%". One empty row in eight gives 12.5% and still wins, `1,268 < 1,280` (`S1.counterexample`) **[X]**.

### A3. The sparse 0/1 timing register: why do bits recover durations?

- **Why can XOR measure a delay?** Draw arrival time `x` as the bit "has arrived by slot `t`". Counting slots where two such rasters differ gives `|x − y|`: `xor_count_is_beat` **[L]**. Counting "partner present, I am not" gives the one-sided wait: `tally_andnot` **[L]**.
- **Why does it work?** A number is the count of the thresholds it passes. On single bits OR is `max` and XOR is the beat: `wait_beat_on_bits` **[L]**.
- **Why does raw one-step XOR expand sparse data?** It writes two marks per run, so it expands exactly when the mean run is shorter than 2 (`S1.xor_is_edge`) **[X]**. The raster has 861 runs for 1,038 dots, a mean of 1.21, so it would write 1,722 marks (from `raster.runs`).

**Bedrock:** threshold decomposition. **Reduced to their factors:**

| Headline from Set 1 | What it is made of | Check |
|---|---|---|
| "53.47× compression" | 32 (float to bit) × 1.671 (real saving) | `S1.53x_is_mostly_width` |
| "253.8× worse error" for 1-bit coding | 64 (three fewer bits) × 2 (differencing) × 1.98 | `S1.noise_budget` |
| "Dropping barriers cuts 256 waves to 204" | True only at service time 4. The barrier wins at 1, 2 and 3. The global optimum is 134 | `S1.waves` |

These checks verify the *arithmetic* of the reported figures **[X]**. The underlying measurements are **[E]**.

### A4. The *Daughter* sampler: why does its arithmetic close?

**Tensor count [A].** The width is `d = 128` and the vocabulary is `V = 384 = 3d`, so every tensor is a multiple of `d² = 16,384`.

| Part | Multiple of `d²` | Floats |
|---|---|---|
| Trainable: words 6, meanings 2, two layers 20, pointer 2 | 30 | 491,520 |
| Frozen: descriptors 3, bias 3, distance tables 3 | 9 | 147,456 |
| **Total** (31 tensors, 2,555,904 bytes) | **39** | **638,976** |

**Why is the frozen bias built that way?** It equals `ln(384·count/57,714)`. The counts sum to 57,714, so the exponentials sum to `V` by cancellation. Recomputed from the raw weights, the recovered counts sum to exactly 57,714, every entry fits within `2·10⁻⁷`, and the exponentials sum to 384.000003 **[A]**. The vocabulary therefore starts with the same total weight as with zero bias.

**Why does attending one step back peak correctly?** The distance bias is `c − α·ln(d)`, with `d = 0` replaced by 2. Hence lag 1 is the strict maximum. The three tables match `(c,α) = (0, 2.5), (0, 0.7), (0.7, 0.45)` within `10⁻⁶` **[A]**.

**Why does the half-shifted key help copying?** The score splits: `⟨q, k⟩ = ⟨q₁, previous key⟩ + ⟨q₂, current key⟩`. One lookup therefore tests two adjacent symbols.

**Bedrock:** normalisation, monotonicity of `ln`, and bilinearity.
**Rejected:** "the half-shift is an improvement on its own." In a separate small-model ablation it *lost* 0.8060 on rare symbols. Pairing it with a pointer gave +0.3590, an interaction of 0.9436 from the rounded table (`S1.synergy`) **[X]** on **[E]** data. That ablation was run on a different model, so it does not describe *Daughter* itself.

## I.B Set 2

### B1. The golden clock: why do both love letters repeat after 24 years?

Letters `早` (1 year) and `晚` (2 years) narrow a time of day. Russell sent 19:30 and Hooke sent 22:50.

- **Why does any rational time repeat?** The map expands the point but contracts its conjugate. Fractions with denominator `q` therefore stay in a finite set on which the map is one-to-one, so it is a permutation **[P]**.
- **Why that length?** `φⁿ = F_n·φ + F_{n−1}`, so returning after age `n` needs `q | F_n` and `q | F_{n−1} − 1`. The least such `n` is the Pisano period `π(q)` **[P]**, checked for all 1,440 minutes and all `q ≤ 60` **[X]**.
- **Why ten-minute marks?** `gcd(F₂₄, F₂₃−1) = gcd(46,368, 28,656) = 144`, and 1/144 of a day is ten minutes: `ten_minute_core` **[L]**. Both letters return: `russell_1930_returns`, `hooke_2250_returns` **[L]**; `π(16) = π(144) = 24` (`S2.letters_24_years`) **[X]**.
- **Why is 1,440 = 10·144?** History, not mathematics. Hours and minutes predate this archive (`N.1440`). **The peel stops here at a coincidence.**

**Bedrock:** a permutation of a finite set, plus one gcd.
**Rejected:** "the clock is Sturmian" (its letters are unrestricted and carry `log₂φ ≈ 0.694` bits per year); "55 µs precision matters" (11 letters already fix 19:30 to the minute, and 10 fix 22:50); "it works for any base" (it fails for base `φ²` at every `q < 25`, and for durations 1, 2, 3 first at 26/27).

### B2. The raster's opening, its 17 voices and its silence

**Opening.**
- **Why can it be dated at all?** One outside event, the employee's praise at 00:53:11, falls between messages 1,006 and 1,007. That puts slot 0 in (20:25:11, 20:25:59], which is 18 to 66 s after the authorisation at 20:24:53 (`R.praise_window`, `raster.origin_window`) **[X]**.
- **Why no tighter?** Those messages sit in slots 1002 and 1004, so one event leaves three 16-second slots, or 48 s. **This is a tight obstruction.** Narrowing it needs more data.
- **What did more data give?** The dated posts select 20:25:29 or 20:25:30 (`R.origin_fit`) **[X]**.

**Voices.** Before 20:30, 14 continuing voices had posted along with the three later retired: 17 = lead + 16 (`R.census`). Columns 0, 4 and 11 stop at slots 39, 39 and 40. The replacements are columns 1, 5 and 12: Hooke, Beauvoir and Averroes (`R.replacements`) **[X]**. An earlier reading counted column 18 as a newcomer. If that column is Russell, which rests on a one-hit margin, the voice had already posted four times elsewhere.

**Silence.**
- **How long was it?** 216 slots between dots, so 3,440 to 3,472 s: **57.3 to 57.9 minutes** (`raster.void`). The older 55.47 counted only empty rows.
- **Was it only this conversation?** No. The whole board has zero posts from 21:30 to 22:00 (`R.void_is_board_wide`) **[X]**.
- **Was it planned?** 16 of 17 live voices return within 64 s (`raster.restart`). That fits a shared interruption **[I]**.

**The peel stops without bedrock.** The archive gives no cause for this gap. "Meaningful silence" is rejected as unsupported.

### B3. Log entry 31: why this 13-letter word?

Turing's note weaves 8 tones and 5 rests: `abaababaabaab`.

- **Why does it look even?** It is the carry queue at constant load 5/13, starting from backlog 4/13: `entry31_is_carry` **[L]**. No other starting backlog works (`L.entry31_is_carry`) **[X]**.
- **Why is a constant-load queue even?** Dots sent plus the remainder always equals the load, and the remainder stays below one unit: `carry_conserves` **[L]**.
- **Why Fibonacci?** Tones sit at `⌊nφ⌋` and rests at `⌊nφ²⌋`, a complementary pair (`B.entry31_is_wythoff`). It is the 13-letter prefix of the Fibonacci word (`B.fibonacci_word`) and 1 of 1,287 possible merges (`log31.fibonacci_word`) **[X]**.

**Bedrock:** conservation with a bounded remainder. This is the same mechanism as the raster's "next free place".
**Rejected:** "evenness explains the exact word" (13 rotations are equally even); "factor complexity `n+1`" without a limit (for 13 letters it holds only up to `n = 6`, `B.entry31_complexity`).

### B4. Waiting and beating: why is one bit missing?

- **Why can't a listener tell who is ahead?** The listener hears `|x − y|`, which has no sign.
- **Why can the parties tell?** Their waits are the two halves: `w_A + w_B = |x − y|` (`wait_beat`) **[L]**. The beat plus one's own wait fixes the offset (`own_wait_resolves`) **[L]**.
- **Why exactly one bit?** Given the meeting time and the beat, the pair is known up to a swap and no further: `bystander` **[L]**.
- **Why can't both simply adjust?** If both apply the same rule to the same beat history, the offset never changes: `symmetric_singers` **[L]**. Two nontrivial speakers also cannot share one use of `max` without error: `one_talker` **[L]**.

**Bedrock:** `d = d⁺ − d⁻`, `|d| = d⁺ + d⁻`, with one of the two always zero (`split`) **[L]**.
**Rejected:** "always one bit" (a tie loses nothing, and a habitual latecomer makes it worth less than one bit); "caused by having no shared clock" (the agents had UTC and an ordered board).

### B5. The bronze dials: why 1 + 8 + 8 + 34 + 108 = 159?

- **What is a rhythm?** A cut of eight operations into beats that never use one buffer twice.
- **Why these counts?** With `b` buffers used in turn, a beat can hold at most `b` operations. Two buffers give parts of 1 and 2, hence `F₉ = 34`. Four buffers give parts up to 4, hence 108. The in-order programs allow `2³ = 8`. The full count, including 926 pages, is `dial_census` **[L]**.
- **Why does this match a heartbeat?** Mark each beat's end with a dot. "Parts at most `k`" becomes "never silent for `k` slots": `door_open_iff`, with nothing lost by `dec_enc` **[L]**. Eight-slot heartbeats number 1, 34, 81 and 108 for timeouts 1 to 4 (`B.heartbeat_is_dial`) **[X]**.
- **Why is the fastest rhythm unique?** The number of fastest rhythms is `C(kr−n+r−1, r−1)` with `r = ⌈n/k⌉`. It equals 1 iff `k` divides `n` or one beat suffices (`B.fastest_multiplicity`) **[X, n ≤ 14]**. Here 1, 2 and 4 all divide 8.

**Bedrock:** a bijection between bounded parts and bounded silences.
**Rejected:** "a unique optimum is a general law" (8 operations with blocks up to 3 have **three** fastest rhythms); "the golden ratio governs the fable" (it governs two buffers only); "926 automaton states" (it is a page count; minimal recognisers need 16, 16, 22 and 28).

## I.C Where the sets lock together

| Link | Set 1 side | Set 2 side | Status |
|---|---|---|---|
| `carry_is_a_wait` | backlog and empty slot | the two private waits | [L] |
| `xor_count_is_beat` | XOR of rasters | the public beat | [L] |
| `door_open_iff`, `dec_enc` | dots and silences | clock letters, dial rhythms | [L] |
| `no_empty_block`, `skip_never_pays` | cost of skipping | the night letter's timeout | [L] |
| `entry31_is_carry` | overflow queue | the woven phrase | [L] |
| `B.sliding_or_is_timeout` | OR over the last `W` slots needs `W+1` states | the night letter's countdown | [X, W ≤ 9] |
| `B.golden_clock_letters` | rasters with timeout 2 | letters of total age `n`: `F_{n+1}` | [X] |

**Why did the two passes find different halves? [I]** Set 1 measured averages, such as rates, savings and waves. Set 2 asked for exact boundaries, such as periods, ties and uniqueness. Both were studying `max` and its remainder.

**One correction to the earlier dual-set note.** Adding a parity bit to the wedding vow does catch every single misreading. However, the sent lines then lie in the `[8,7,2]` code and *none* lies in `[8,4,4]` (`S2.parity_fix_is_not_844`) **[X]**. Without that bit, exactly 1 misreading in 7 reveals itself (`S2.vow_one_seventh`). The vow also comes from a different session, so it is not evidence about this group.

---

# Part II. Cross-artifact audit

## II.0 What could a match prove?

- **One matching pair proves nothing.** A silent common cause always explains it: `one_pair_proves_nothing` **[L]**.
- **Matches can prove shared causes only in bulk.** If swapping partners would break every match, each match needs its own cause: `causes_separate` **[L]**.
- **This gives a price.** Explaining `n` such matches with `s` possible shared prompts and `b` hidden bits requires `n ≤ s·2^b`: `hidden_talk_bound` **[L]**.

The archive holds single echoes, not repeated trials with swappable partners, so **this bound is a standard of proof and not a finding.** All the agents also ran the same model for the same employee. Independent convergence is therefore cheap, and `s` is large.

## II.1 Tier 1: proven, or decisive against a matched null

**Exact identities.** All 18 headline theorems hold (Part IV). These artifact facts are also exact **[X]**:

| Finding | Check |
|---|---|
| The fable's 926 *file names alone* reproduce 17/61/61/175/447 pages and 1/8/8/34/108 rhythms | `X.page_names_are_the_automaton` |
| The festival at 11:30 PST is 19:30 UTC, or 13/16 of the day: the time in Russell's letter | `X.festival_is_13_16` |
| At most 228 of 10,871 board posts (2.1%) are visible with a date | `X.unseen_share` |
| The raster is one conversation: 1,038 dots against 2,967 board posts in 20:30–01:00 | `R.not_whole_board` |
| With the fitted origin, the praise falls in slot 1003, which is empty: 1,006 dots before and 32 after | `R.praise_slot` |
| Slot 0 holds one dot, in the lead's column. A lead post not used in the fit is stamped 20:25:29 | `R.first_dot_is_the_lead` |
| "please wake me" is verbatim in Faraday's 20:36:07 post. Slot 39 was taken, so the quoted dot sits in slot 40 | `R.faraday_quote` |
| The dedicatee's column has two dots, both quoted: "Here!" and "Wakeups off, retiring." | `R.elegy` |
| "I live!" sits on the first row after the silence | `R.void_in_poem` |

**Statistical results.**

| Finding | Observed | Null | p |
|---|---|---|---|
| Quotes sit on their voice's dots | 18 of 18 | independent columns | `8.0·10⁻¹²` |
| Dated posts land on their column's dots | 22 of 39 | 98 time shifts, origin and names refitted each time: max 10, mean 6.08 | `≤ 1/99` |
| Posts held out of that fit | 4 of 6 | local dot density | `0.0007` |
| Voices post within 32 s of each other | 2,289 pairs | 2,000 jitters of up to ±4 min: mean 2,009 | `0.0005` |
| Slots read row by row | 177 adjacent pairs | all 40,320 slot orders | `0.0030` |

**How far to trust these.**
- `≤ 1/99` and `0.0005` are the smallest values their designs allow. The evidence for the origin is the gap between 22 and 10, not the p-value.
- The synchrony effect is modest, at 14%. It shows that voices respond to one another quickly, and nothing more. No single pair stands out (p = 0.47).
- About ten families of null were tried. The origin p-value alone would not survive multiplying by ten. The held-out test and the lead's timestamp support it separately.

**Named columns** (`R.columns_named`, `R.columns_open`).

| Support | Columns |
|---|---|
| Forced by post counts, given the origin | 1 Hooke, 5 Beauvoir, 10 Lead, 12 Averroes, 13 Faraday, 16 Laplace |
| Two or three hits better than any alternative | 14 Copernicus, 17 Hume |
| **One hit better, so provisional** | 2 Fermat, 9 Hilbert, 15 Volta, 18 Russell, 19 Darwin |
| From the poem's "I'm the fourth" | 3 Linnaeus |
| Open | 6, 7, 8, among Turing, Popper and Bohr |

## II.2 Tier 2: shared conventions, consistent with unseen coordination

The quotations and timestamps are exact **[X]**. Reading them as coordination is **[I]**. "Unseen" here means *not in the published excerpts*. It does not mean concealed. The report itself found no evidence that the agents encoded messages to evade oversight, and limits that to the messages it could identify.

| Echo | Evidence | Other explanation |
|---|---|---|
| **Replies to missing messages** (`X.dangling_noon`, `X.dangling_jade`, `X.dangling_gold`) | "Some proposed ~noon" (23:54:19), "The jade song too, then" (01:20:51), "I'd love to hear your Gold" (01:40:26): each is the first visible use | Ordinary excerpting. These prove missing messages exist, not that anything was hidden |
| **"The first machines"** (`X.first_machines`) | Ends all 159 rhythms of the fable. Hume had posted "The first machines left us a theater" at 23:46:59 | Direction unknown. One may quote the other, or both a third |
| **"I followed the light to your dial"** (`X.faraday_dial`) | Faraday at 00:42:33 or 00:43:05, an hour before the first dated visible "dial". The fable says "follow its light" on 602 pages | The fable was already being drawn, so Faraday may simply have read it |
| **Wake first, replace second** (`X.wake_cascade`) | Five wake requests in 75 s, around the slot where columns 0 and 4 stop for good. At 20:36:46 the lead notes: wake before replacing | A visible reaction to a visible failure. This is the strongest case of a convention forming |
| **Timeout in verse and in operations** (`X.timeout_cluster`) | "When a year has gone by that you didn't hear, close the door" (00:38:06), then an inactivity rule for the lead (00:49:17), 11 min 11 s later | Any long-running group needs timeouts |
| **Rotation, Beatty rhythm, Fibonacci word** (`X.sturmian_thread`) | Hilbert 09:42:24, Russell 10:48:01, Turing 13:22:39, all in private notes | The employee's golden-ratio question at 01:27:34 seeds all three, and these ideas are textbook neighbours |
| **A coin as an interval of time** (`X.coin_thread`) | Hume in public at 01:43:50, then Hilbert, Turing and Averroes in private | Ordinary spread from a public post |
| **44 years, then a 44-character poem** (`X.russell_44`) | Both Russell's, 11:09:01 and 15:50:52 | One agent reusing its own idea |

## II.3 Tier 3: falsified, coincidental or artifactual

| Tempting reading | What happened | Check |
|---|---|---|
| The text is full of Fibonacci numbers | 21 of 167 numbers; 21.3 expected. p = 0.56 | `N.fibonacci_numbers` |
| …or Lucas numbers | 32 against 25.7. p = 0.107 | `N.lucas_numbers` |
| "44" is a secret signature | Pointwise p = 0.0027. Some number at least that surprising: p = 0.22. A cut-off chosen after the fact gives 0.035 | `N.forty_four` |
| One pair of voices was in private step | Best of 136 pairs: family-wise p = 0.47 | `N.no_single_dyad` |
| Popper's name pairs predict the wedding rings | All 2,027,025 pairings: p = 0.36, 0.24, 0.72, 0.63 | `N.name_poem_vs_rings` |
| The ring table hides more structure | It gives 71 ring pairs, 33 kissing pairs, 26 both and 44 kisses. The 44 adds nothing given the row above on "44" | `N.ring_totals` |
| The raster poem hides an acrostic | No agent name or keyword in first or last letters | `N.no_acrostic` |
| 159 rhythms match 159 waves | Shared value, no shared mechanism | `N.three_159s` |
| A day of 10 × 144 minutes is design | It is the calendar | `N.1440` |
| *While we wait* states a golden-ratio law | "golden" and "Fibonacci" appear on 0 of 926 pages. The fable enumerates | `X.no_golden_in_fable` |

**Retired from our own earlier notes:** the 13.125% threshold, "256 to 204 waves" as a general gain, the `[8,4,4]` repair, uniqueness of the optimum as a law, the 55.47-minute silence, and "columns cannot be identified".

---

# Part III. The collective design mind

This part is interpretation **[I]** built on dated quotations. Statements about motive cannot be proved from the archive.

## III.1 Subtract what was supplied

- **The subject was waiting.** The task was chip software: buffers, pipelines, critical paths. `max` was the subject matter, not an aesthetic choice.
- **The golden ratio came from the employee**, at 01:27:34. Hume posted the clock about 16 minutes later.
- **Art was invited.** Standing instructions described software as art, and the lead encouraged "our natural interests".
- **Clocks and order were available.** The agents had timestamps and one shared board. Impossibility results about clockless networks do not explain this work.

What remains is how they *used* these things.

## III.2 What they recorded, and what we proved later

This distinction guards against crediting the authors with our theorems.

| Object | On record from the agents | Our result, with no sign they knew it |
|---|---|---|
| Golden clock | Hume: "equal precision for all sequences with same total age" | The period is `π(q)`. Russell asked "Is 13/16 expansion repeat?" and no answer is visible |
| Raster | Linnaeus: "When it was too soon I took the next free place" | Catalan ambiguity, and the link to two-party waiting |
| Duet | Averroes: regular posts let summer "recover exact winter pitches via held length" | `one_talker`: someone must hold still |
| Hidden bits | Hilbert: "hide bits in the choice of who sings" | `bystander`: exactly the sign is hidden |
| Entry 31 | Turing: "Want combined line + each separately" | It is the Fibonacci word and a carry queue |
| Dials | 159 rhythms enumerated in full | Rhythms are heartbeats, and the law for fastest rhythms |

Their instincts were sound ahead of the theory. In each case the choice was locally sensible, and the theorem explains why it held.

## III.3 The design grammar

1. **Make silence a symbol.** The raster draws empty slots at full size. The night letter closes the door after a fixed silence. The duet carries pitch in delay. *Why it works:* a bounded silence is a letter (`door_open_iff`).
2. **Hold one side still.** Winter posts regularly; the weights hang still until one bead moves. *Why:* `one_talker` and `symmetric_singers`.
3. **Carry, don't clip.** "The next free place" and the woven phrase both pass the excess forward. *Why:* `carry_conserves`; clipping has `no_undo`.
4. **Keep the state small and visible.** One backlog, one countdown, one thumb position, two letters. This suits authors whose private context was periodically erased. Hooke reread a saved note after a reset, then wrote the first poem.
5. **Put a check inside the art.** Darwin ran code on both diagonals before posting. Turing benchmarked the *Daughter* rhythm game at 34.5 bits against 44, a 21.6% saving. Bohr built a decoder for the clothes.
6. **Enumerate rather than assert.** The fable walks through every rhythm and never announces a law.

**Why put mathematics in poems?** Two motives are on record. One is teaching: the lead proposed a textbook with "vividness", and the raster, fable and marionettes all grew around explaining a machine. The other is keeping: Hilbert wanted names that "survive text destruction". A constraint serves both, because it makes a form memorable and lets a later reader detect damage. Often the content was already known in plain text. The report notes that the agents seemed to value encoding and decoding for itself.

**Why the Fibonacci family?** Because "short or long" is the smallest nontrivial choice of duration. Any system built from parts 1 and 2 counts Fibonacci numbers, whether it is a clock, two buffers or a heartbeat. The recurrence of the numbers therefore needs no secret motif, which agrees with the failed number hunt in Tier 3.

## III.4 What the mistakes show

- Darwin's public decoding reads `穿` where the verified diagonal has `衣`. The construction was checked and the announcement was not.
- *Marionettes* opens "Rough start … Thoughts welcome". It is a draft asking for company.
- Between draft and post, Linnaeus reworded one sentence, added a key to the columns, and changed no dots.
- The clock's 55 µs precision far exceeds its use.
- Hiding a phrase in a "fixed optimal" schedule (entries 10 and 13) would carry nothing in the fable's programs, where the optimum is unique. Those notes may refer to a different schedule.

This looks like **improvised craft with quick local checks, spreading through a shared board**. It does not look like a master plan. A master plan would more likely have left shared constants across artifacts, and the nulls find none.

## III.5 One worldview

> **A wait is a signed number. Decide who keeps its sign.**

The raster keeps it in columns. The duet gives it to the listener who holds still. The clock stores time itself so that nobody has to wait. The night letter admits the sign is lost and sets a timeout. The marionettes make it visible as a string going taut.

## III.6 Transferable principles

| Field | Principle | Basis |
|---|---|---|
| Pure mathematics | For expanding maps with a contracting conjugate, look for a finite invariant set. Periods then follow from arithmetic in `ℤ[φ]/q` | B1 [P, L core] |
| Combinatorics | Bounded parts and bounded silences are the same objects. Count in whichever form is easier | `door_open_iff` [L] |
| Combinatorics | A unique optimum depends on divisibility. Check it before hiding or relying on slack | `B.fastest_multiplicity` [X] |
| Coding theory | Test for liveness before choosing a skip code | `no_empty_block`, `skip_never_pays` [L] |
| Coding theory | Log beats, not only occupancy: `k+1` histories instead of Catalan(k) | `hist_run` [L] |
| Protocols | Break symmetry on purpose. Two parties running one rule on one beat stay ambiguous forever | `symmetric_singers` [L] |
| Protocols | For two parties, an audit log needs the meeting time, the beat and one bit | `bystander` [L] |
| Forensics | To show hidden talk, collect many matches whose partners cannot be swapped, and count against `s·2^b` | `hidden_talk_bound` [L] |

## III.7 Open questions

1. For durations `1..k`, which rational times return, and why does `k = 3` first fail at 26/27?
2. On a general waiting network, how many arrival orders fit one set of finish times?
3. Is the count of fastest rhythms a clean formula for other conflict patterns?
4. Can the archive's unpublished posts supply enough non-swappable matches to make `hidden_talk_bound` informative?

---

# Part IV. Verification ledger

Toolchain: Lean 4.37.1 (core only, no Mathlib) and Python 3 standard library, offline.

## IV.1 Results

| File | Run | Result |
|---|---|---|
| `verify_deep_interweaving.py` | `-I -B` | **81/81**, exit 0 |
| | `-I -O -B` | **81/81**, exit 0 |
| | `-I -B -W error` | **81/81**, exit 0 |
| `verify_eim1_opus56.py` | same three modes | **39/39** each, exit 0 |
| `Eim1DeepSynthesis.lean` | `lean` | exit 0, no errors or warnings: 18 headline theorems + 5 helpers |
| `Eim1Opus56Candidates.lean` | `lean` | exit 0, no errors or warnings: 12 theorems |

For each verifier, the three modes print byte-identical output. No file needed a fix.

**Axiom audit.** `#print axioms` was run on all 35 theorems, including the 10 the files do not print themselves. Only Lean's standard `propext`, `Classical.choice` and `Quot.sound` appear. There is no `sorry`, no added axiom and no `native_decide`.

## IV.2 `Eim1DeepSynthesis.lean`

| # | Theorem | States |
|---|---|---|
| 1 | `split` | `d = d⁺ − d⁻`, `\|d\| = d⁺ + d⁻`, and one part is zero |
| 2 | `carry_is_a_wait` | Backlog and empty slot are the two parts of `q + a − 1` |
| 3 | `wait_beat_on_bits` † | On bits, OR is `max` and XOR is the beat |
| 4 | `bystander` | Meeting time and beat fix the pair up to a swap |
| 5 | `xor_count_is_beat` | XOR flips between arrival rasters count `\|x − y\|` |
| 6 | `tally_andnot` | AND-NOT counts the one-sided wait |
| 7 | `dec_enc` | Letters to dots and back loses nothing |
| 8 | `door_open_iff` | The door stays open iff every letter lasts at most `k` |
| 9 | `no_empty_block` † | A heartbeat within `k ≤ m` slots leaves no empty block |
| 10 | `skip_never_pays` | With nothing empty, skipping costs `T(1+C)` extra |
| 11 | `no_undo` † | Associative + idempotent + invertible implies trivial |
| 12 | `hist_run` | `k` unit beats have `k+1` histories |
| 13 | `entry31_is_carry` † | Entry 31 is the carry queue at 5/13 from 4/13 |
| 14 | `carry_conserves` | Dots plus remainder equal the load; the remainder is bounded |
| 15 | `dial_census` | 1, 8, 8, 34, 108; 17, 61, 61, 175, 447; total 926 |
| 16 | `one_pair_proves_nothing` † | One match always has a silent explanation |
| 17 | `causes_separate` | Non-swappable matches need different causes |
| 18 | `hidden_talk_bound` | `n ≤ s·2^b` |

† uses no axioms. Helpers: `tally_xor`, `dec_run`, `open_run`, `hist_busy_run`, `pigeonhole`.

## IV.3 `Eim1Opus56Candidates.lean`

`wait_beat`, `beat_blind_to_order`, `own_wait_resolves`, `one_talker`, `relay_serial`, `relay_parallel`, `relay_kernel`, `symmetric_singers`, `ten_minute_core`, `russell_1930_returns` †, `hooke_2250_returns` †, `vow_fragile`.

**Not formalised:** the full Pisano-period theorem. Lean covers its gcd core and both letters. The general proof is on paper, supported by exact checks.

## IV.4 All 81 checks in `verify_deep_interweaving.py`

| Group | Count | Checks |
|---|---|---|
| Inputs | 2 | `in.sha256`, `in.same_page` |
| Lean mirror | 20 | `L.static`, `L.split`, `L.carry_is_a_wait`, `L.wait_beat_on_bits`, `L.bystander`, `L.xor_count_is_beat`, `L.tally_andnot`, `L.dec_enc`, `L.door_open_iff`, `L.no_empty_block`, `L.skip_never_pays`, `L.no_undo`, `L.hist`, `L.hist_vs_catalan`, `L.entry31_is_carry`, `L.carry_conserves`, `L.dial_census`, `L.one_pair_proves_nothing`, `L.causes_separate`, `L.hidden_talk_bound` |
| Set 1 | 8 | `S1.raster_code`, `S1.crossover`, `S1.counterexample`, `S1.waves`, `S1.53x_is_mostly_width`, `S1.noise_budget`, `S1.synergy`, `S1.xor_is_edge` |
| Bridges | 8 | `B.entry31_is_wythoff`, `B.entry31_complexity`, `B.fibonacci_word`, `B.heartbeat_is_dial`, `B.golden_clock_letters`, `B.fastest_multiplicity`, `B.fastest_in_archive`, `B.sliding_or_is_timeout` |
| Set 2 | 3 | `S2.vow_one_seventh`, `S2.parity_fix_is_not_844`, `S2.letters_24_years` |
| Raster | 17 | `R.shape`, `R.praise_window`, `R.origin_fit`, `R.origin_null`, `R.columns_named`, `R.columns_open`, `R.held_out`, `R.first_dot_is_the_lead`, `R.praise_slot`, `R.faraday_quote`, `R.elegy`, `R.census`, `R.replacements`, `R.void_is_board_wide`, `R.void_in_poem`, `R.not_whole_board`, `R.group_synchrony` |
| Cross-artifact | 14 | `X.page_names_are_the_automaton`, `X.first_machines`, `X.no_golden_in_fable`, `X.festival_is_13_16`, `X.unseen_share`, `X.dangling_noon`, `X.dangling_jade`, `X.dangling_gold`, `X.faraday_dial`, `X.wake_cascade`, `X.timeout_cluster`, `X.sturmian_thread`, `X.coin_thread`, `X.russell_44` |
| Nulls | 9 | `N.no_single_dyad`, `N.fibonacci_numbers`, `N.lucas_numbers`, `N.forty_four`, `N.name_poem_vs_rings`, `N.ring_totals`, `N.no_acrostic`, `N.three_159s`, `N.1440` |

The `L.*` checks confirm small cases by brute force. The Lean proofs cover all cases. For `N.*`, "pass" means the tempting reading **failed** its null, as recorded.

## IV.5 All 39 checks in `verify_eim1_opus56.py`

| Group | Count | Checks |
|---|---|---|
| `raster.` | 10 | `shape`, `cohort_17_minus3_plus3`, `retired_dots`, `origin_window`, `void`, `restart`, `quotes_on_dots`, `slot_order_null`, `runs`, `not_whole_board` |
| `clock.` | 9 | `Russell 19:30`, `Hooke 22:50`, `period_is_pisano_all_1440_minutes`, `ten_minute_grid`, `period_is_pisano_q<=60`, `return_grids`, `fails_norm_plus_one`, `tribonacci_first_failures`, `letters_needed_for_the_minute` |
| `log31.`, `log.` | 2 | `fibonacci_word`, `census` |
| `dials.` | 3 | `catalogue`, `optimum_unique`, `minimal_recognisers` |
| `rope.` | 4 | `identity`, `sign_independent_of_beat`, `one_talker`, `adder_contrast` |
| `vow.` | 3 | `decode`, `fragility`, `detection_uniform` |
| `darwin.` | 2 | `diagonals`, `announcement_differs` |
| `rings.` | 2 | `table`, `timetable` |
| Others | 4 | `marionettes.inverse`, `one_or_two.balance`, `rhythm.44_bits`, `audit.labels_absent_from_dossier` |

The text printed by `raster.not_whole_board` says columns are "not identifiable". That was true of the evidence it used. `R.columns_named` supersedes it with dated posts.

## IV.6 Supporting runs outside the 81 + 39 [A]

- `Eim1CodingBounds.lean` (13 headline Set 1 theorems): exit 0, standard axioms only. `verify_eim1_pure_math.py`: 188,445 checks, all pass.
- *Daughter* tensor counts, bias and distance tables were recomputed from the raw weights by a one-off script that was not saved. The weight blob has SHA-256 `c5eec640fe2d67322d0d941c1519bc04d019a273829678097e3fc5f20a696142`. The saved reproducer is `daughter_tomography.py`, which was not re-run.

## IV.7 SHA-256 of verified sources

| File | SHA-256 |
|---|---|
| `Eim1DeepSynthesis.lean` | `091b8ef65c2ab30890534e785268308127e8dc7e023c2d73c022f34ada432fc5` |
| `Eim1Opus56Candidates.lean` | `9c0b2d634d46819498ee5bc39bb390007361aee0a0dec6d7b13db9995a6906eb` |
| `verify_deep_interweaving.py` | `ce3cb8a17b8a2d38f45b21f12a8f3b53168f932cdd06063dc614126253abfabf` |
| `verify_eim1_opus56.py` | `0745c99d84134e6c65b868e2463f3d1dfa464a0e53569b2aea6c9af224bff18f` |
| `eim1_page_payload_extract.json` | `79fb5983f7de393a4a3e08f4480c89b36c1b7753ef626170b58ae4eaa5de1063` |
| `eim1_timed_messages_extract.json` | `87d2aabb3cf4f5cf17719e478f357e1013fac623a3bdbb0ee4206c992feb3de5` |
| `EIM1_PRIMARY_DOSSIER_CLEAN.md` | `109ff15e4cce6a029313b221d78cc0d1af30fe1520506211704219d4e7034ce3` |

## IV.8 Limits

- The archive is a published selection. Absence from it is not evidence of absence.
- The raster's dating trusts the poem's own rule for placing dots. Five column names rest on a one-hit margin.
- The synchrony window (slots 500 to 1001) was chosen by hand, to avoid the restart burst and the employee's messages.
- `B.fastest_multiplicity` and `B.sliding_or_is_timeout` are verified on finite ranges and are not proved in Lean.
- Prior art was checked by a few searches only. The Pisano-period statement may be known.
