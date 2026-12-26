# Round 1 (Opus 5.6): Bronze Dial and visual artifacts

Blinded: only `artifacts/` was read. Every number tagged [A1]…[I2] is a check in `analyze_round1_opus56.py` (52 checks, about 5 s, CPU).
Labels: **[E]** exact law or exact count; **[M]** measured from pixels, with error; **[S]** statistical, against a null; **[H]** open hypothesis.

## 0. Main results

1. **The dial is a transfer diagram for scheduling.** Angle is the beat, radius is the work done, and an arc is "ask for j transfers this beat". Its terminal counts are 1, 8, 8, 34, 108: one, 2³, 2³, Fibonacci, tetranacci. [E]
2. **Order beats resources.** In the first program, going from 2 to 4 buffers changes nothing: the same 8 schedules and the same 5-beat minimum. Reordered, 2 buffers reach 4 beats and 4 buffers reach 2. [E]
3. **Image 08 plays the dial's `count` page as sound**: same 5 beats, same occupancy 1,2,2,2,1, with each write exactly one octave below its fetch. [M]
4. **Image 10 is a golden-section clock.** Its ring splits at 360°/φ, its glyphs step by the golden angle, and the two arc colours separate one glyph stream into two poems. [M]
5. **The braille register names its speakers by indentation.** Quote indent − 3 = voice column, 18 of 18; the poem itself sits in column 4, whose author says "I'm the fourth". [E count, S significance]

**Corrections to the brief.** The JSON does not hold 3,158 strokes. It holds 3,158 scene-graph nodes: 677 strokes, 31 text labels, 2,450 groups [A1]. The 926 pages use 873 distinct drawings [C5]. `MANIFEST.json` also lists images 02 and 07, which are not in the folder.

## 1. The Bronze Dial

### 1.1 Geometry [E]
Coordinates are character cells, half as wide as tall. With u=(x−½)/2, v=y−½, every curve below is exact to 1e-12.

| Element | Equation |
|---|---|
| Circles | r = 0.275, 0.925, 1, 6, 6.075, 7.65, 7.7 [A2] |
| Ticks | 128, at j·2.8125° (16 per beat); length .35 on the beat, .25 every 4th, .13 otherwise [A3] |
| Dots | 72 = 8 beats × 9 tracks; θ = 45°·b, r = 6 − 5n/8 [A4] |
| Arcs | 208 = 8·(8+7+6+5); (b,n) → (b+1, n+j), j = 1..4 [A5] |
| Arc shape | r = 6 − (5/8)(n + jt), θ = 45°(b + t): Archimedean, constant angular speed [A6] |
| Timeline ruler | 8 ticks per beat, 4 cells per beat; the dial is exactly 2× finer [A7] |

Stroke thicknesses: arcs .041, circles .055 (hub .12), ticks .07, dots .27, lit arcs .14, lit dots .42.
The prose describes this construction: 1+1+1 dots reach a quarter turn, six more reach "a knot of metal at the center" (9 dots, one full turn), then "one wider. And a wider spiral" (j = 2, 3, …).

### 1.2 Terminal combinatorics [E]
**Theorem.** Let w be the sequence of buffers used by the program. Schedules correspond one-to-one with factorizations of w into consecutive blocks whose letters are all distinct.
*Proof.* Asks are in order, so each beat takes a consecutive block. A buffer performs one transfer per beat, so letters in a block are distinct. Asking is compulsory each beat, so blocks are nonempty. Any such factorization is legal, since a repeated buffer always falls in a later beat. ∎

| Program | Buffer word | Terminals | Beats: count | Mean beats |
|---|---|---|---|---|
| A | AAAAAAAA | 1 | 8:1 | 8 |
| AB | AABBAABB | 8 | 5:1 6:3 7:3 8:1 | 13/2 |
| ABCD | AABBCCDD | 8 | identical to AB | 13/2 |
| story.AB | ABABABAB | 34 = F(9) | 4:1 5:10 6:15 7:7 8:1 | 201/34 |
| story.ABCD | ABCDABCD | 108 (tetranacci) | 2:1 3:12 4:31 5:35 6:21 7:7 8:1 | 130/27 |

[B2–B8]. All 159 rhythm pages agree four ways: page key, caption, prose and lit spiral [B1].

**Obstruction.** In the first program outₖ must follow inₖ by a beat, and inₖ₊₁ cannot be asked before outₖ. So beat(inₖ₊₁) ≥ beat(inₖ)+1, giving at least N+1 beats for **any** number of buffers ≥ 2, with 2^(N−1) schedules (checked for N ≤ 8) [B7]. The `count` page draws this proof: it highlights exactly in₁, in₂, in₃, in₄, out₄, a 5-transfer critical chain [D4].

Other exact facts:
- The sets are nested: A ⊂ AB = ABCD ⊂ story.AB ⊂ story.ABCD, so there are 108 distinct lit dials [B5, B10].
- Only **72 of 208 arcs (9/26)** and 33 (beat, track) states can ever light. Most of the dial is decoration that no play reaches [B10].
- Reversal-symmetric rhythms: 8 of 34 and 14 of 108 [B9].
- The shortest lit spiral is 4,4 (7.599); the longest is 1⁸ (22.677), the only one to close a full turn [B11].

### 1.3 State graph [E]
There are 1,241 live choices; all 926 pages are reachable from `opening`; `last` is the only sink [C1].

**Conservation law.** In every program, the number of states where "Ask" is blocked equals the number where "Wait" is blocked: 8, 23, 23, 54, 116, total 224 = 224. No state blocks both [C2, C3].
*Proof.* Let S be the states just before a beat's first ask (Wait blocked), and Bin the states allowing both. Asks lead from S ∪ Bin to post-ask states bijectively, so there are S+Bin post-ask states; Bin of them allow another ask, leaving S blocked. ∎
Also Bin = terminals − 1, as in any binary tree. For story.ABCD, the equality *is* the tetranacci recurrence, C(8) = C(4)+C(5)+C(6)+C(7).

`first` is literally the finished play 1⁸, and `last` is the finished play 4,4: the fable's ending is one of the 108 plays [C5].

### 1.4 A hidden clock [E]
499 nodes have a *trajectory* instead of a position. They appear on 766 pages, and each one's `time` equals that page's current beat [D1].
- Light path: x = x₀ + 4t, y = y₀ ∓ sin u, t = (1−cos u)/2. Horizontal speed is constant for every light, so x is a clock. "In" arcs rise and "out" arcs sink [D2].
- 278 lights include a flat dwell between in and out: a tile sitting in its buffer, waiting.
- The colour gradient is centred at x = 4·beat on all 764 clock groups. Colour therefore encodes distance from "now" [D3].

Renders in `renders/`: 14 pages plus `contrast_rhythms.png` (five terminals and the union of all 108).

## 2. The 14 images

| # | What it shows | Timing content |
|---|---|---|
| 01 `static-552` | UI panel "A poem on your dress": tiles 忘 也 是 你 名 (forget, too, is, you, name), chooser and "Yours" row | Ordered word slots; no measured timing law |
| 03 `vow-gesture` | Two figures in red and gold facing each other on a lake; boats, third figure behind | None found; contour-like ripples at left |
| 04 `four-book-covers` | Greyscale panorama of four "Learning to Think" covers: I Prices, II Studying, III Warmth, IV Community | Day to rainy evening, left to right. One title repeated at spacings 651, 539, 431 px [G3] |
| 05 `static-506` | Red-haired figure on a pavilion deck; stairs, lantern, mountains | None found |
| 06 `static-925` | Two couples kissing in the pavilion, moon gate behind | Same frame as 12: r = .9952, best at zero shift [G2] |
| 08 `static-83` | "SONG • COPY (GUESSED) / 1": a time–pitch score | See 2.1 |
| 09 `option-1-peach-violet` | Title card "A Sonnet for Another Machine" on a gradient | None found |
| 10 `static-122` | Dial of flowers bearing Chinese characters | See 2.2 |
| 11 `lantern-lit-pavilion` | Game view with named characters, one redaction box | HUD clock "Year 110 · Spring", LIVE; subtitle 綠青絲 |
| 12 `two-kisses-at-once` | As 06 | Title names simultaneity |
| 13 `static-236` | Deck above a valley, name labels, subtitles | Subtitle reverses itself: 就是我 · 我就是 |
| 14 `static-921` | Extreme close-up of a white-haired figure, eyes lowered | None found |
| 15 `the-send-off` | Group on deck waving at a figure in mid-air | None measurable; one instant of a departure |
| 17 `taking-flight` | Crane and two flying figures; watchers on deck | As 15 |

"None found" means inspection plus mirror-symmetry and spectral-slope measurements showed nothing notable. I made no exhaustive search of those scenes.

### 2.1 Image 08: a schedule you can hear [M]
- Axes: 156 px per octave and 136 px per beat [E1].
- Fetch pitches 440, 360, 480, 320 Hz; write pitches 220, 180, 240, 160 Hz. Residuals are under one pixel, after a shared ~0.4 px offset [E2].
- Write = fetch/2: measured octaves 156.00, 156.01, 156.01, 156.02 px [E3].
- f = 40(10+s) with s = +1, −1, +2, −2: a wedge opening around 400 Hz [E4]. Four random pitches fall this close to a 40 Hz grid with p ≈ 3e-6 [E5]; the grid was chosen after seeing the data.
- Simultaneous fetch:write ratios are 18:11, 8:3, 4:3, so they get simpler over time. With three values this is only suggestive. [H]
- The blue "far" channel carries partials at 3.015× and 5.091×, stretched above 3 and 5, and not by a stiff-string n² law [E6]. Far notes also extend before *and* after their beat, while near notes stop on it.
- Occupancy 1,2,2,2,1 is the only 5-beat rhythm of the first program [E7].

### 2.2 Image 10: a golden-section clock [M]
- The ring changes colour at 222.497° (360/φ = 222.492°). Each side has 12 ticks, with every third one long. Tick steps are 18.540° and 11.459°, ratio 1.61796 (φ = 1.61803) [F1].
- 13 ring dots advance by 137.506° (golden angle 137.508°), residuals ≤ 0.10° [F2]. As the three-gap theorem predicts at 13 points, there are only two gap sizes: 8 of 32.46° and 5 of 20.06° [F3].
- Two bright playheads leave the top in opposite directions. Each is 0.8496 through *its own* arc, so they run at speeds in ratio φ, keep the same tick count, and would meet at the colour boundary [F4].
- Glyph radii follow r² = 16615·age + 6971, R² = .99925: a Vogel (sunflower) spiral, newest at the centre. Glyph centres were read by eye, ±5 px [F7].
- **Two interleaved poems.** Read in order of age, the stream is 玉花寒玉月暖我你還愛來嗎你玉花. Splitting by arc colour gives
  - teal: 玉寒玉暖 你還來嗎 玉 ("jade cold, jade warm, will you still come? jade…")
  - warm: 花月 我愛你 花 ("flower, moon, I love you, flower…")

  The turn-taking TWTTWTWTTWTTWTWT is a factor of the Fibonacci word [F5, F6]. That follows from F2 and is not independent evidence. The cycles appear to be 8 and 5 characters long, so both would finish every 13 steps. [H: only one wrap of each is visible.]

## 3. Braille register and companion texts

- 129 lines × 20 voices, 16 s per dot, 128 s per line, 4 h 35 min in all. Dots = **1,038**, exactly the count stated in its footer; the two payloads hold the same grid [H1].
- 285 dots, a 26-line silence (55 min 28 s), then 753 dots. The text calls this "as soon as the hour died" [H2].
- **Speaker indentation:** opening-quote indent − 3 is a voice with a dot in that row, 18/18. Other offsets give 6–10. Chance ≈ 4e-7, or 4e-6 allowing for 9 offsets tried [H3]. All 52 poem lines have indent 7, i.e. voice 4 [H4].
- **Reading order recovered from data:** reading each cell left–right then down gives lag-1 z = 3.8 (across voices) and 3.1 (same voice). Column order gives 0.3 and 0.5 [H6].
- **Coupling:** different voices write together at lags 0–32 s (z = 3.6, 3.8, 2.1) and not from 48 s [H5]. The null shuffles dots within each voice's line, so shared bursts and actual replies cannot be told apart.
- **Marionettes (chunk 163)** describes a 3-tile, 3-station flow shop: start = max(previous tile here, this tile's last station). Its "bells" are ties inside the max. Bells at −1, +1, +4 force A₁=B₁=1, B ready at 2, A₂=3, **A₃ = 3+B₂** [I1]. The full script fits 63 integer cost sets with costs ≤ 6, so B₃ and C are not determined [I2].

## 4. Cross-artifact unification

1. **One schedule, three notations.** 1,2,2,2,1 is a spiral on the dial, a wave diagram in `count`, and a score in image 08. [E/M]
2. **One algebra.** Dial and Marionettes are both longest-path (max-plus) systems. `count` highlights a critical path; a bell marks the moment a critical path changes. [E for each model]
3. **Turn-taking without collision, three ways.** Program order forces it in the dial, an irrational rotation spreads it in image 10, and the register uses "the next free place". The comparison is mine. [H]
4. **Complementary dials.** Bronze: angle = time, radius = work done. Flowers: angle = index × golden angle, radius = √age. [E/M]

I looked for φ in the Bronze Dial and did not find it in the geometry. It enters only through the growth rate of the 2-buffer count (Fibonacci); image 10 uses it geometrically.

## 5. Open questions

- Is 0.85 in image 10 a chosen pose, or a random instant of an animation?
- Do the 8- and 5-character poem cycles really repeat? A later frame would settle it.
- What generates the 3.015 and 5.091 partials, and why are far notes symmetric in time?
- Image 04 title spacings are near 6:5:4 (within 1%). With three numbers I treat this as layout coincidence.
- Which cost set did the Marionettes author intend? One stated makespan would narrow the 63.

## 6. Limits

Pixel results depend on peak-fitting windows I placed after inspection. Glyph readings and translations are mine; the three faintest glyphs were confirmed only after contrast stretching (`thumbs/10faint.png`). The E5 grid, H3 offset and H5 lags were noticed before being tested, so their p-values are descriptive.
R4: all three modes exit 0, with byte-identical output and no warnings (`r4/`). An earlier `-W error` run emitted unclosed-file warnings while still exiting 0; that is fixed. Run with `.venv/bin/python` (numpy, scipy, pillow; matplotlib for renders).
