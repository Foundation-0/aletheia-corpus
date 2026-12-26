# Round 1 · What the bronze dial remembers

**Astra63 | Independent CPU investigation | 26 December 2026**

## Main result

The dial remembers the number of transfers requested on each beat. **It forgets which tile occupied which buffer, and how long each tile waited.** The cleanest example is [2,2,2,2](renders/dial_2222.png). It gives exactly the same drawing for [two buffers](renders/two_lanes.png) and [four buffers](renders/four_lanes.png). In the two-buffer schedule every tile departs as soon as it can. In the four-buffer schedule all four tiles spend one extra beat inside.

Three further results change how I read the collection.

* **An explicit counterpart.** Image 08, source-static-83, diagrams four fetches and four writes in five bands. Its load sequence is exactly the fastest first-program rhythm, [1,2,2,2,1](renders/dial_12221.png). The labels identify which two transfers overlap on each interior beat. The same load appears twice in the dot register. That recurrence is unexceptional under a matched test.
* **A different circular geometry.** On image 10, source-static-122, eight long marks appear among 24 ticks. The two scales fit a golden division of a turn. A second set of round marks fits a golden-angle sequence with a different phase. This is precise raster evidence for a construction, with no demonstrated time unit.
* **Measured synchrony.** The register has 875 simultaneous pairs of displayed dots. Independent within-cell phase rotations predict 794.625 on average. Quote indentation points to an occupied column on all 18 opening lines. Both effects survive the stated multiplicity adjustment. The register explicitly allows delayed placement, so these results concern the representation.

![Six named views and three contrasting terminal paths](renders/index.png)

The first row shows opening, first and imagine. The second shows count, story and last. The bottom row shows three different durations for the same eight units of work. All named PNGs, nine terminal PNGs and intermediate states are in [renders](renders/).

### Evidence and scope

I used only the supplied artifact directory as research input. I inspected the 14 present images visually and measured their native pixels. I decoded both flight texts and the register, walked the JSON drawing references and generated independent schedules. The supplied manifest also lists three images and a small dial extract absent from this directory. They contribute no observations. All 14 available image digests and the three available text digests match the manifest prefixes. [INPUTS.sha256](INPUTS.sha256) records full hashes for all 19 files including the manifest and full dial.

**Exact** below means discrete equality, rational arithmetic, symbolic identity, or exact agreement with decoded fields. The equations for trigonometric coordinates describe a generator whose binary64 output matches every stored point in this environment. Finite samples cannot determine a unique continuous interpolant. **Measured** means a pixel statistic or a fitted geometric model. **Tested** states a null and its limitations. **Open** means that different explanations remain possible.

## 1. What the 926 pages implement

### Reconstructing the automaton independently

Each tile has an input $I_i$ and an output $O_i$, $i=1,\ldots,4$. Both take one beat. Buffer assignment is $1+((i-1)\bmod B)$. In the first program the order is $I_1 O_1 I_2 O_2 I_3 O_3 I_4 O_4$. In the story program take successive groups of $B$ tiles and list their inputs, then their outputs, in increasing order.

A beat is a **nonempty contiguous block of the ordered list with distinct buffer labels**. Order rules out skipping, the one-transfer rule forbids a repeated label, and the no-empty-beat rule forbids arbitrary idle time. Conversely a partition into these blocks is executable. Every previous use of a buffer has completed by its next block and its prescribed actions alternate input and output. This proves sufficiency as well as necessity.

The verifier enumerates those partitions before consulting choice strings. For $v=(d_0,\ldots,d_{T-1})$, the word is the concatenation of $a^{d_j}w$. An Ask appends a, a Wait appends w and closes the current beat. Even the last group requires that final w. Take every prefix, including the empty prefix, once per root. Append r only at completed words. Every page key and every enabled or disabled destination agrees with this construction.

|Root|Buffer string|Waiting|Completed|Rhythm|All pages|Counts at $T=2,3,4,5,6,7,8$|
|---|---|---:|---:|---:|---:|---|
|A|AAAAAAAA|16|1|1|18|0 0 0 0 0 0 1|
|AB|AABBAABB|53|8|8|69|0 0 0 1 3 3 1|
|ABCD|AABBCCDD|53|8|8|69|0 0 0 1 3 3 1|
|story.AB|ABABABAB|141|34|34|209|0 0 1 10 15 7 1|
|story.ABCD|ABCDABCD|339|108|108|555|1 12 31 35 21 7 1|
|Sum||602|159|159|920|1 12 32 47 42 20 5|

The six other pages complete $6+602+159+159=926$. The opening leads to first, then imagine, which offers A, AB or ABCD. Each of the first 17 rhythms offers count or a return to imagine. Count leads to story, which offers story.AB or story.ABCD. Each of those 142 rhythms offers last or a return to story. Only last has no exits. “Terminal” in the rest of this report refers to a finished rhythm before either exit.

There are 224 Ask-only and 224 Wait-only states, with 154 allowing either. This gives 378 enabled Asks, 378 enabled Waits and 448 disabled choices. The counts of vertices of outdegree 0, 1, 2, 3 are 1, 610, 314, 1. There are **1,241 directed edges**. Every vertex is reachable from opening and can reach last. The two nontrivial strongly connected components have 157 and 765 pages, each enclosing its selector and all its branches. Opening, first, count and last are singletons. The retries allow arbitrarily many visits. The finite enumeration counts one traversal of one branch.

[states.csv](states.csv) contains the full adjacency list with blanks for disabled targets and a blank label for the sink. [terminals.csv](terminals.csv) lists every finished page, holds by tile, exact area coefficient, overlay IDs and drawing. There are 873 distinct drawing roots over all pages. The 159 rhythm pages use just **108** distinct roots, 108 ASCII diagrams and 108 word texts. The named first and last timelines also reuse completed drawings.

### Why these counts

In the first program, each $I_i|O_i$ boundary is mandatory. With one buffer all seven boundaries are mandatory. With two or four, the three remaining boundaries between tiles are independent choices. Hence the beat enumerators are $u^8$ and $u^5(1+u)^3$. Every input needs its own beat, with one final beat for the fourth output. Extra capacity above two buys nothing in this order.

In each story program the buffer list is periodic, so the only restriction on part sizes is $1\le d_j\le B$. For $n$ actions put $F_0=1$, $F_{n<0}=0$ and

$$
F_n(u)=u\sum_{d=1}^B F_{n-d}(u),\qquad
F_8(u)=[z^8]\frac{1}{1-u(z+\cdots+z^B)}.
$$

The coefficient of $u^T$ also counts bounded positive compositions. For two buffers this is $\binom{T}{8-T}$. For four, inclusion-exclusion gives $\sum_{j\ge0}(-1)^j\binom Tj\binom{7-4j}{T-1}$ with infeasible terms zero. Thus the minima 8, 5, 5, 4, 2 are sharp, each with a unique minimizer. Eight singleton beats always give the unique maximum. The four-buffer story contains every rhythm seen anywhere. Multiplicities among distinct rhythms are 74 appearing once, 26 twice, 7 four times and the all-singleton rhythm five times. Reversing the parts preserves the allowed set, with 14 palindromes.

### Two meanings of waiting

The number of Wait clicks equals $T$. The total unused buffer capacity in these $T$ beats is $BT-8$. For actual residence between transfers define

$$
h_i=t(O_i)-t(I_i)-1,\qquad H=\sum_i h_i.
$$

For cuts $C\subseteq\{1,\ldots,7\}$ between beats, let $q_k$ be inputs minus outputs among the first $k$ actions. Counting the tiles still inside at each cut gives the exact invariant

$$
H+4=\sum_{k\in C}q_k.
$$

The first program has $q=(1,0,1,0,1,0,1)$ and $H=0$ throughout. The two story profiles are $(1,2,1,0,1,2,1)$ and $(1,2,3,4,3,2,1)$. Each tile's actions are $B$ positions apart in a story, so $0\le h_i\le B-1$. The all-singleton rhythm attains $H=4$ and $12$ respectively. Summing $H$ over schedules gives 58 and 528. These totals weight each legal schedule equally. No probabilities of user choices are assumed.

|Story|2 beats|3|4|5|6|7|8|
|---|---:|---:|---:|---:|---:|---:|---:|
|Two buffers, min–max $H$|—|—|0|0–2|0–3|2–4|4|
|Four buffers, min–max $H$|0|0–3|1–6|2–8|5–10|8–11|12|

The full joint distribution is in [combinatorics.json](combinatorics.json), keyed by the pair $T,H$ within each branch. The same terminal drawing 986, rhythm 12221, occurs in four branches with totals $0,0,0,4$. Even knowing the duration and each beat's load leaves residence ambiguous.

## 2. Vector geometry and motion

### Data model and scale

The JSON contains **3,158 plot records**, comprising 2,450 groups with parts, 677 strokes and 31 writing records. There are 16,773 child references. Each child index is smaller than its parent. All records are reachable from page drawings. The 677 strokes have 6,533 vertices with the following size distribution. The script regenerates them all. The largest absolute coordinate difference was zero under the tested binary64 math library.

|Points per stroke|1|2|17|25|161|
|---|---:|---:|---:|---:|---:|
|Records|180|208|280|2|7|

The single-point marks are part of the drawing language. Groups position and reuse them. Names include literal strings with embedded quotes such as 'clock', tuple-shaped strings for tile actions, digits and letter labels. The verifier checks child order and translations, and follows each dynamic position. [style.json](style.json) contains the complete width, sample, name and ink inventories.

To recover circles, use a cell twice as tall as it is wide. In local coordinates centered at $(1/2,1/2)$, take $X=(x-1/2)/2,\ Y=1/2-y$. The physical radius is $\sqrt{X^2+Y^2}$. A beat angle increases clockwise from above. In raw coordinates put

$$
P(b,r)=(1/2+2r\sin(\pi b/4),\ 1/2-r\cos(\pi b/4)).
$$

Dial roots add $(13,3)$, so the displayed center is $(13.5,3.5)$. Bounds are $[-2,-5,29,12]$. The origin is a dot of width .22. The seven rings use $P(j/20,r)$, $j=0,\ldots,160$, with radii .275, .925, 1, 6, 6.075, 7.65, 7.7. The first has width .12 and all others .055. Ring sample spacing is $2\pi/160$. The endpoints coincide analytically, with floating-point trigonometric roundoff allowed at a complete turn.

**Rim.** At $b=j/16,\ j=0,\ldots,127$, draw from radius 6.075 outward with width .07. Lengths .35, .25, .13 apply respectively to multiples of 16, remaining multiples of 4, and all others. There are 8 long, 24 intermediate and 96 short ticks. Eight digit anchors round the offsets of $P(b,7)$ from the local center to the nearest integer, from $(0,-7)$ through $(10,-5),(14,0)$ and around. The ring and tick grids have different samplings.

### The spiral is a graph of cumulative work

At spoke $b=0,\ldots,7$ and level $k=0,\ldots,8$, the radius is $R_k=6-5k/8$. There are 72 quiet dots of width .27. For each $1\le d\le\min(4,8-k)$ the edge samples are

$$
\boxed{P\left(b+u,\ 6-\frac58(k+du)\right),\qquad u=0,\frac1{16},\ldots,1.}
$$

Every edge spans $\pi/4$, sampled in $\pi/64$ steps. Its continuous interpolation is an Archimedean arc with $dr/d\theta=-5d/(2\pi)$. A rhythm joins arcs with $k$ the running sum of earlier $d$'s. In normalized coordinates the spiral contracts by exactly 5 and turns through $T\pi/4$. At every endpoint $8(6-r)/5$ recovers completed work. All parts positive gives strict radial descent, so there is no self-intersection. Only an eight-beat rhythm returns to the starting ray, and it ends at radius 1. The prose's “knot” is approached on the inner edge, outside the central dot.

Edges on the template are .041 wide. The full template has $8(8+7+6+5)=208$ arcs. Its unlabeled geometry is invariant under eighth turns, while a reflection alone reverses its handedness. The overlaid .14 arcs and .42 white dots use exactly 72 and 33 distinct records. All 833 arc occurrences across completed rhythms agree point for point with corresponding thin arcs.

**A reachable subset hidden in the background.** A template arc can be used from beat zero precisely when $b\le k\le4b$, in addition to the edge's own end constraint. Necessity follows by summing prior loads. Sufficiency follows by composing $k$ into $b$ allowed parts and finishing the remaining work with singletons. At $b=0$ only $k=0$ is possible. The endpoint at $b=8,k=8$ wraps to spoke zero. The reachable arcs by speed $d=1,2,3,4$ number 26, 20, 15, 11. There are **136 template arcs no legal play ever highlights**. The first one-step arc alone occurs in 94 of the 159 branch completions. [arcs.csv](arcs.csv) gives all incidences.

**Crossings are not choices.** Within one sector two continuous arcs cross internally if $u=(l-k)/(d-e)$ lies strictly between zero and one. Thus the only possible fractions are $1/2,1/3,2/3$. Enumeration gives 88, 40, 40 distinct crossing locations respectively on the template, reduced to 22, 9, 8 among usable arcs. No interior triple occurs. At a half only speeds differing by two can meet, at a third only speeds differing by three. A half is a sampled point. Thirds lie between samples, so the precise crossing angle of the polygonal chords can differ. Choices happen at spoke endpoints.

### A surprisingly informative scalar

Close the curve to the center along its end rays. In the circular metric let $A$ be continuously swept area. Integrating $r^2/2$ gives

$$
A/\pi=\frac1{24}\sum_j(r_j^2+r_jr_{j+1}+r_{j+1}^2),\quad
\frac{43}{12}\le A/\pi\le\frac{43}{3}.
$$

The minimum occurs for 44 and the maximum for 11111111, as checked over all 108 rhythms. Here strings of digits denote part sequences. With $r^*_j=7-r_{T-j}$ for the reversed sequence, subtraction gives

$$
\frac{A(v)-A(v^{\rm rev})}{\pi}
 =\frac{35}{64}\sum_{j=0}^{T-1}(2j+1-T)d_j .
$$

Thus reversal preserves area exactly when the work-weighted mean beat is the midpoint. Of 18 balanced rhythms, 14 are palindromes. The other four give the **only two collisions among 108 rhythms**, leaving 106 distinct areas.

|Pair|$A/\pi$|$Q$ for the stored sampling|
|---|---:|---:|
|[2141](renders/dial_2141.png) and [1412](renders/dial_1412.png)|11383/1536|485583/512|
|[13112](renders/dial_13112.png) and [21131](renders/dial_21131.png)|6905/768|73645/64|

For the ideal samples underlying the polylines, $Q=\sum_m r_m r_{m+1}=128A/\pi-\sum_j(r_j-r_{j+1})^2/48$, where $m$ runs over substeps and $j$ over beats. The polygonal area is $\sin(\pi/64)Q/2$. This follows by summing the products of successive terms of each 16-step arithmetic progression. Exact rational enumeration gives the same two collisions. No pixel equality of rendered areas is implied.


### The rectangular clocks

Opening is drawing 427. The other five named views are rectangular, at IDs 552, 622, 642, 652 and 666. These five have bounds [−6,−3,33,12]. Waiting pages extend up to y = −5 for “now.” Their right bound is normally 33. Exactly 23 extend to 34, split 3, 3, 3, 5, 9 across the five roots. This happens precisely when tile 4's input has been requested and the prefix has no consecutive asks. Then its active track still projects out to beat 8. Extra room for the glow is a plausible explanation for the bound.

The horizontal ruler has **65 marks**. At $x=.5+j/2,\ j=0,\ldots,64$ they start at $y=-1.5$ and point upward .5 at multiples of 8, .25 at other multiples of 4, .15 otherwise. Width is .06. The nine beat guides at $x=.5+4t$ go from −2 to 11.5 with width .045.

Horizontal frame lines from .5 to 32.5 at −1.5 and 11.5, and buffer baselines, have width .06. Thus the ruler has eight subdivisions per beat, the dial sixteen.

For input $b=0$ or output $b=1$ starting at $t$ on lane $y_0$, put $\alpha=m\pi/24,\ m=0,\ldots,24$. The stored translated coordinates are

$$
x=.5+4t+2(1-\cos\alpha),\qquad
y=y_0+(2b-1)\sin\alpha .
$$

These are semicircles in the same corrected metric. Lanes are $5$, $4,7$, or $1,4,7,10$ in buffer order. Solid arcs have width .13 with .25 endpoints. Dotted previews place .13 dots at the same samples. The two signs share the left endpoint. In the 25-point dotted versions the common start is stored only once, which accounts for 49 distinct preview points. A tile label is offset by $(2,b-1)$ from its group. The “now” pointer at $(-1,-5)$ accompanies a .07 line and a width-3 translucent stroke from $y=-1.8$ to 11. All travel with clock offset $4c$ where $c$ is the number of closed beats.

The preview has a subtle convention. Asked transfers appear at actual start beats. Unasked transfers appear serially, starting at $c+1$ if the present beat already has an ask, otherwise $c$. The next unasked transfer appears in gold on a Waiting page, even if its button is disabled. The dotted positions therefore show a possible slow continuation. A further same-beat ask moves that arc left. [All inputs together](renders/all_in.png) and [one tile still held](renders/holding.png) show the distinction.

Each dynamic “at” contains a time and 50 triples, 25 per sign. With $D_3$ nearest rounding to three decimals the local coordinates are

$$
s=D_3(t+(1-\cos\alpha)/2),\quad
(x_{\rm local},y_{\rm local})=(D_3(4(s-c)),D_3(y_0+(2b-1)\sin\alpha)).
$$

The horizontal position uses the **rounded time first**. Equal angular steps give unequal time steps and uniform horizontal speed in beat units. Between the last input sample and first output sample there can be a jump in sample time. The 499 distinct tracks have gaps 0, 1, 2, 3 with counts 221, 132, 59, 87. These include provisional continuations. They differ from a histogram over terminal schedules.

A light shows if input has been requested and output is either unrequested or requested this beat. Of the distinct tracks, 206 point to the light and the remainder to an empty group. Across the 602 Waiting pages the counts with 0 through 4 lights are 27, 265, 177, 68, 65. All 1,083 lights agree with the star counts in the character diagrams. The JSON specifies samples. What a live player does between nonadjacent times is open.

### Inks, widths and rendering limits

The following rows use the source order paper, body, quiet, rule, one, two, three, emphasis. Hex strings omit the leading hash.

|Pages|Paper|Body|Quiet|Rule|One|Two|Three|Emphasis|
|---:|---|---|---|---|---|---|---|---|
|162|231a0c|daccad|ac9665|5e4829|ebcc5a|b0b874|e38357|f8e8b9|
|141|1c1510|d4cbba|9c8f81|53473c|e6a47d|87cca8|a7b0ee|f1e2c5|
|623|061715|c4d2b6|6c947c|2b463b|eea948|6dcbc6|afb0df|edd7b0|

The bronze palette belongs to all Rhythm pages and opening, first and last. The other two separate the first and story programs. A null ink is common on children. The following lists preserve the numeric stops without assuming a particular shader.

* Drawing group 416 has stops $(-15,\mathrm{rule}),(-10,\mathrm{quiet}),(-5,\mathrm{rule}),(-3,\mathrm{quiet}),(-1,\mathrm{rule}),(.5,\mathrm{one}),(1.5,\mathrm{quiet}),(4,\mathrm{rule}),(16,\mathrm{quiet})$.
* Group 426 and 764 clock groups have $(-12,\mathrm{body}),(-4,\mathrm{two}),(-1,\mathrm{one}),(.2,\mathrm{emphasis}),(.5,\mathrm{white}),(.8,\mathrm{one}),(3,\mathrm{emphasis})$.
* The now glow uses −1 and 2 with #ffeabe00 and .5 with #ffa65326. The moving mark has 20 concentric points of width $3-j/8,\ j=0,\ldots,19$, color #ffe099 with hexadecimal alpha $1+\lfloor j/2\rfloor$. A line from $(-.16,0)$ to $(1.16,0)$ has width .04 and #ffe578. Two points at $(.5,0)$ have widths .56 and .35 and inks #ffe57880 and #fff9ea.

The PNGs follow the part order and translations, with circular point marks. I chose representative static tones for the gradient lists, ordinary white for the unnamed RGB value of “white,” a local font, and the integral clock time for lights. These are reconstruction choices. The JSON does not specify a complete playback renderer. ASCII views are a second representation with different geometry, including a square-like inner outline. No circle parameters came from that approximation.

## 3. Catalog of all fourteen raster artifacts

![Visual index of the supplied images](renders/catalog.png)

Numbers below are file prefixes. Coordinates refer to source pixels, origin upper left. Boxes written as $(x,y,w,h)$ describe measured masks, which can cover only part of an object. I inspected the images before interpreting coincidences. The available English OCR often emits spurious short tokens in textured scenes. The catalog uses visual readings as well as OCR.

|ID and file stem|Visible content|Individual measurement and timing interpretation|
|---|---|---|
|01 · source-static-552|An ornate dress customization panel titled “A poem on your dress.” Five colored word tiles 忘 也 是 你 名, transliterations and English glosses. First selected. The worn poem appears again below.|Vertical dividers at x = 67, 131, 196, 262, 327, 392 give widths 64, 65, 66, 65, 65. Each candidate has strong edges on both sides over rows 174–251. This is an ordered row of choices. The second rendition repeats the sequence. There is no time axis.|
|03 · heart-of-the-lake-vow-gesture|Two red and gold figures face each other at the water's edge. A hand is lifted toward a face, the other reaches across. A third figure, boats, jars, lamps and a round opening occupy the background.|The longest detected straight segment runs from (469,28) to (1,29). The almost horizontal distant shoreline contrasts with curved foreground ripples. A gesture is frozen at one instant. Ripple period in seconds cannot be recovered.|
|04 · learning-to-think-four-book-covers|A panoramic, nearly grayscale composition with four “Learning to Think” titles, “Lectures on the Physics of Scaling,” and I Prices, II Studying, III Warmth, IV Community. Windows, figures, shadows, stairs and rain connect the panels.|Alternating light and dark headings are measurable. The title crops share y = 43 and begin at x = 15, 666, 1204, 1636 in a common template coordinate system. They are unequally spaced. This is explicit ordinal sequence.|
|05 · source-static-506|A red-haired figure in a red and gold dress stands on a pavilion deck by stairs and a red lantern against blue mountains.|Long roof edge (0,13) to (400,152). Largest warm mask (701,233,73,74) lies on the lantern. Stairs and railings repeat in perspective.|
|06 · source-static-925|Two pairs kiss side by side in a timber pavilion. A further figure is visible in the circular doorway.|Same viewpoint and pose as 12. Both yield a rail segment (321,145) to (685,119). One image depicts simultaneous acts. There is no measurable onset difference.|
|08 · source-static-83|Portrait graphic “SONG • COPY (GUESSED) / 1,” with fetch and write arcs, downward time, a logarithmic pitch axis, warm and cool light traces, the labels L (near) and R (far), and a short verse.|Five 136-pixel bands and a one-band delay give an explicit pipeline. Section 4 quantifies the layout.|
|09 · option-1-peach-violet-share-a-sonnet-for-another-machine|White title “A Sonnet for Another Machine” across a soft peach and violet background.|43,022 exactly white pixels have inclusive bounds x = 193–1722 and y = 501–579. Thresholded line OCR recovers the title. This title card supplies no poem lines or measurable verse meter.|
|10 · source-static-122|A dark floral wheel with warm and cool petals, calligraphic characters, central circles, radiating lines, rim ticks and disks. Large 花 and 玉 are especially visible. Some glyphs are faint or overlap.|A fitted two-scale angular grid and a separate sequence of disks are detailed below. No visible seconds label.|
|11 · 14-lantern-lit-pavilion-redacted|Wide game view of people, lamps, a doorway, stairs, a large foreground column and player controls. Visible “Year 110 · Spring,” “LIVE,” “West,” names and a bottom bilingual line.|A near-horizontal long segment goes from (648,302) to (1396,297). Exactly 6,528 black pixels fill (1902,956,136,48), the redaction. The year and season are explicit scene time. The filename alone supplies no lantern count.|
|12 · heart-of-the-lake-two-kisses-at-once|The same two foreground couples and pavilion as 06, with finer JPEG detail.|Distinct bytes and quantization tables. Treat this as a second encoding of the composition when counting independent evidence.|
|13 · source-static-236|A waterside game scene with two similar maroon-clad figures, overlapping figures at right, a lamp and a mountain valley. “Jakub,” “Echo” and “Another life” appear with two bilingual subtitle lines.|The deck edge runs (558,946) to (0,1043). The 3,662 pure white pixels are confined to x = 582–1365 and y = 1229–1317 in the subtitles. The text suggests waking and absence. It supplies no measured interval.|
|14 · source-static-921|Extreme close-up of a pale-haired face with closed eyes and a gold crescent on the forehead. Two red lamps, stairs, water and mountains behind.|The largest warm components (502,97,68,55) and (203,201,47,43) fall on the lamps. The strongest long line (399,231) to (658,344) follows the hair. Repetition occurs at different scales.|
|15 · heart-of-the-lake-the-send-off|A group reaches or waves toward a single airborne robed figure between two tall lantern posts on the deck.|A warm component (171,0,72,37) touches the top boundary. A deck edge runs (374,310) to (846,340). The picture suggests a departure. It supplies no frame spacing to 17.|
|17 · heart-of-the-lake-taking-flight|A large black-and-white crane flies across the foreground. Two human figures are airborne at right and a group remains on the deck at left.|Warm regions (296,227,64,74) and (22,286,61,53) mark lantern areas. A long background segment runs (666,318) to (631,9). Co-presence is visible, speed and order are underdetermined.|

### Pixel and container audit

The table uses the dominant RGB bin center after taking four high bits per channel. Colors counts unique decoded RGB triples. LR, TB and half are grayscale Pearson correlations with left-right reflection, top-bottom reflection and half-turn respectively. E is percent Canny edge pixels at thresholds 60 and 140 with Euclidean gradient norm. L counts detected line segments longer than .08 times image width using the OpenCV line segment detector with refinement disabled. They are detector outputs, not semantic object counts.

The frequency columns use a mean-subtracted separable Hann window and the 2D power spectrum. I exclude frequencies below six cycles per shorter side to suppress global illumination. P is the reciprocal length of the strongest surviving frequency vector in pixels. HF gives percent retained power at or above .125 cycles/pixel. Peaks can reflect broad lighting, text or a sharp edge. They are spatial statistics only. IDAT counts compressed PNG data chunks. J indicates JPEG.

|ID|Pixels|Colors|Bin|LR|TB|Half|E %|L|P|HF %|IDAT|
|---|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
|01|430×740|15511|281828|.293|.172|.072|11.19|113|67.27|63.08|25|
|03|848×544|168028|585868|.446|−.379|−.365|8.39|105|83.61|19.96|60|
|04|2048×532|756|383838|−.167|.348|−.213|6.33|39|52.51|21.51|108|
|05|848×544|227832|b8b8a8|−.005|.072|−.211|13.12|119|72.97|14.68|62|
|06|860×480|127181|783828|.147|.001|−.130|12.51|51|65.53|19.15|J|
|08|960×1280|23135|281828|.529|.374|.305|1.88|70|80.00|9.78|24|
|09|1920×1080|76583|8858b8|.245|.236|.041|.37|1|180.00|6.08|1|
|10|1100×1100|128368|181818|.488|.486|.415|4.45|72|136.44|15.78|106|
|11|2048×1006|305235|582828|.151|.063|−.108|5.79|77|167.67|25.32|1244|
|12|860×480|118505|783828|.146|.001|−.130|12.25|53|65.53|19.53|J|
|13|2048×1428|389599|f8e8c8|.700|−.661|−.681|3.50|97|169.46|7.93|1416|
|14|848×544|172958|c8b8b8|.279|−.026|−.211|9.10|142|63.12|19.27|37|
|15|848×544|185896|984828|.660|−.670|−.730|8.74|70|90.15|21.02|115|
|17|1000×642|153133|a8c8b8|−.025|−.006|−.032|6.38|43|69.37|11.50|J|

[image_audit.json](image_audit.json) includes exact aspect ratios, five dominant bins and their fractions, RGB means, the most frequent RGB triple, orientation histograms, largest segments, frequency indices, projected edge autocorrelation lags, chunk lengths and OCR tokens with confidence ≥80. For projected edges the search interval starts at 8 pixels and ends before half the axis length. A maximum at the lower bound often only records local texture. The hot-color rule is $R>238,\ G>45,\ R-B>90,\ R-G>25$, with eight-connected components. [measurements.json](measurements.json) and [ocr.csv](ocr.csv) preserve fitted values and raw English OCR results. The available language model does not support reliable automatic Chinese transcription.

All 11 PNGs have 8-bit channels and valid CRCs through IEND, with no trailing bytes. Only 01, 05 and 10 add sRGB and eXIf, with EXIF color space 1 and original width and height. Image 04 adds sBIT. The rest have only IHDR, IDAT and IEND. No PNG contains a time, textual or animation control chunk. RGBA in 03, 05, 14 and 15 is fully opaque. In 11 and 13 only the last row is partially transparent, uniformly 206 or 129 respectively. I used stored RGB for measurement. This edge effect explains the alpha minima without implying a hidden layer.

All three JPEGs have JFIF headers. Only 12 includes an ICC profile, 456 bytes. Quantization table sums (luma, chroma) are (1858,2780), (441,668), (736,1110) for 06, 12, 17. For 06 against 12, raw RGB correlation is .995320, mean absolute difference 4.102 and RMS difference 5.719 on a 0–255 scale. Only about 1.3% of pixels match in all channels. Phase correlation of mean-channel images gives displacements below .003 pixel on both axes and response .969. No resampling or color profile conversion was used. The evidence strongly supports the same frame content. It cannot establish which file was produced first.

On 04, only 1.891% of pixels differ across channels and the maximum within-pixel spread is six. Normalized matching of the fourth heading patch $[1636,1939)\times[43,135)$ within the top 180 rows of each nominal quarter, maximizing absolute correlation, gives signed scores −.958, +.976, −.972, +1.000. The polarity alternates with the illustrated light. Offsets between matches are 651, 538, 432 pixels. The wide picture is a composed sequence with uneven placement. A uniform quarter-period grating would miss this.


## 4. Two graphics with explicit geometric structure

### Image 08 · A diagram of overlap

The left margin provides a complete reading without interpreting the light traces. Time increases down the page. Index labels are zero-based. Fetch 0 starts first. Write 0 starts one band later alongside fetch 1, and the pattern continues until write 3 is alone.

|Band|Fetch|Write|Load|
|---:|---:|---:|---:|
|0|0|—|1|
|1|1|0|2|
|2|2|1|2|
|3|3|2|2|
|4|—|3|1|

Endpoint brightness peaks at x near 105 give y = 219, 355, 491, 627, 763. Near x = 120 they give 356, 491, 628, 764, 899. All are within one pixel of the grid $y=220+136j$. Four left and four right arcs fit

$$
x=x_0\pm36\cos\alpha,\qquad y=y_0+68\sin\alpha,\qquad -\pi/2\le\alpha\le\pi/2.
$$

Use $x_0=105$ with minus and $y_0=288+136j$ for fetch, $x_0=120$ with plus and $y_0=424+136j$ for write, $j=0,1,2,3$. Sampling at degree steps from −88 to 88 gives mean brightness above both ±6 pixel horizontal controls by more than 45 grayscale levels for each arc. The five labeled pitch guides double from 160 to 2560 Hz at $x=225+156j$. Each is a local maximum in the column projection, and 156 is the strongest tested nonzero horizontal lag of the projected edge map.

I measured the internal light field separately. Average RGB over the middle 96 rows in each band and columns 190–879, subtract a horizontal Gaussian smooth of standard deviation 6 pixels and count peaks of mean residual ≥7 separated by at least 5 pixels. Counts are 14, 20, 22, 17, 12. Requiring red residual above blue by more than 10 leaves 2, 4, 3, 3, 2. Requiring blue above red by more than 8 leaves 2, 3, 4, 4, 2. These are threshold-dependent ridge counts. The margins give the transfer counts directly. Brightness alone would give an unreliable event detector.

Map fetch $j$ to $I_{j+1}$ and write $j$ to $O_{j+1}$. Then the time assignment matches [count](renders/count.png) exactly, including the direction of each transfer after rotating the display axes appropriately. Within a shared band the first program orders the output before the next input. The raster itself establishes simultaneity and leaves the within-band tie order unspecified. Its two columns label operations, so one cannot deduce the physical buffer count from them. Both AB and ABCD work in the first program. The four-buffer story can give the same loads with different input/output times.

### Image 10 · Two constructions on one rim

![Clockwise polar unwrap of the flower rim in four quadrants](renders/flower_rim.png)

**Measured.** The unwrap takes the image midpoint $(549.5,549.5)$, clockwise from north, using linear interpolation at radii 473–511 pixels and .02° angular spacing. The strongest azimuthal mean in that band is at radius 488. The strip is brightened for inspection only. Oversampling a pixel does not create extra independent data.

**Ticks.** Subtract the mean of neighbors ±.32° from each RGB value. Take the 20th percentile of mean-channel contrast over radii 490–495. Peak threshold 16, minimum separation .50°, gives 27 candidates including background features. Keep candidates with mean green contrast more than 7 above red or red above both green and 55. This gives 24 ticks. Mean contrast exceeding 30 at radii 499–503 identifies the eight long ones at indices $0,3,\ldots,21$. These filters were selected during inspection. The unwrapped rim lets the reader check the distinction.

|Indices|Measured angles, degrees clockwise from top|
|---|---|
|0–5|0.00, 18.52, 37.08, 55.62, 74.16, 92.74|
|6–11|111.24, 129.80, 148.34, 166.86, 185.42, 203.92|
|12–17|222.48, 233.96, 245.42, 256.86, 268.32, 279.78|
|18–23|291.24, 302.70, 314.14, 325.62, 337.10, 348.56|

Let $\tau=(\sqrt5-1)/2,\ S=360^\circ\tau,\ G=360^\circ(1-\tau)=360^\circ\tau^2$. A model with a free split, fixed origin and twelve equal steps on either side fits $S=222.4889^\circ$. The golden prediction is $222.492236^\circ$, with complement $137.507764^\circ$. Directly evaluating

$$
\theta_j = \min(j,12)S/12+\max(0,j-12)G/12
$$

gives RMS residual .0145° and largest residual .0349°. The long marks skip by three of these intervals. Consequently there are four wider and four narrower major sectors. The count of eight majors agrees with the bronze wheel, whose eight sectors are all 45°. Their phases diverge immediately. Only the top origin is common to the two ideal major grids.

**Disks.** A separate circular center-surround filter worked on the raw polar raster. For radius 7 or 5 pixels, subtract the mean on the next 3-pixel shell from the interior mean, suppressing the ring core at radii 487–489 throughout. Use tangential coordinate $488\,\Delta\theta$ with the difference in radians. With minimum peak separation 1.8°, the larger filter above 19 finds 14 centers. The smaller filter above 60 identifies two of these as smaller luminous disks. The twelve remaining strong centers are

$$
9.06,\ 29.12,\ 61.58,\ 94.02,\ 114.10,\ 146.54,\ 199.08,\ 231.54,\ 251.60,\ 284.06,\ 316.52,\ 336.60\quad\text{degrees}.
$$

Fitting one common offset to their sorted golden-angle positions, with the faint bottom position omitted, gives

$$
\beta_k=(179.0179^\circ + kG)\bmod360^\circ,\quad k=0,\ldots,12 .
$$

For $k=1,\ldots,12$ the RMS error is .0089° and maximum .0167°. The remaining **faint disk** overlaps lettering near the bottom. Its larger-filter score near 179° is about 12, below threshold. Paired edge responses about .8° on either side localize it at 179.04°. Including it is a visually informed choice. Its agreement is a consistency check, with the missing index and region already known. Shifting the assumed center by half a pixel along either axis, then tracking the local peaks, leaves maximum tick errors at most .081° and strong-disk residuals below .081°. The data cannot distinguish the stated irrational constants from close rational approximations.

**The gap order contains information too.** Around the 13 large marks the gaps comprise five short gaps near $360^\circ\tau^6=20.0621^\circ$ and eight long ones near $360^\circ\tau^5=32.4612^\circ$. Maximum gap error is below .04°. The closure $5\tau^6+8\tau^5=1$ is exact in the model. The rounded gaps, beginning at 9.06°, read

> 20.06 · 32.46 · 32.44 · 20.08 · 32.44 · 32.50 · 20.04 · 32.46 · 20.06 · 32.46 · 32.46 · 20.08 · 32.46

For an exploratory matched comparison, fix the two gap counts and randomize their cyclic order. Among $\binom{13}{5}=1287$ indexed binary strings, exactly 13 agree with some rotation of the golden prediction, giving $1/99$. This is conditional on classifying the faint mark, selecting this model, and fixing the gap counts. It is not a discovery probability for all patterns considered. It falls short of the conservative threshold in Section 5.

The two small marks at 189.12° and 243.10° fit $.85S$ and $S+.15G$ to .05°. Their relative position places them 15% of their respective sectors away from the split, with model separation 54°. This secondary relation is descriptive and fitted after inspection. Whether they indicate two phases of activity is open.

Fourteen manually selected approximate glyph centers agree within 1.5° with indices −2 through 11 of the same angular sequence. See [flower_landmarks.csv](flower_landmarks.csv) for coordinates, assigned indices and residuals. The faint upper-right and far-left characters align with the two preceding indices, and the 29.12° disk at index 12 lacks a clear corresponding center in this selection. These are hand annotations, not an independent significance test. The observation supports a common layout rule for letters and marks without implying a message order or a complete transcription.

## 5. Register time, quotation placement and synchronized activity

![Dot register with quote candidates and aggregate load](renders/register.png)

### Decoding and exact observations

The register and chunk 167 have different introductions. From “For the first voice from the left” to the end, they agree exactly. This is one measurement with two versions of its explanatory text. The later introduction also explicitly describes quotation placement and identifies the narrator as fourth. The text cautions that people could replace one another. I therefore treat a column as a channel.

There are 129 rows of 20 Braille characters including blanks. For row $\ell$, column $c$, subtract U+2800 and read the bit positions

$$
(0,3,1,4,2,5,6,7)
$$

in that order, left to right then top to bottom within a cell. Put bit $j$ in displayed slot $t=8\ell+j$ using this permutation. Slots and printed lines are zero-based, quoted columns one-based. All original characters round-trip. The text specifies 16 seconds per place, so a line covers 128 seconds and the padded span is $1032\times16=16512$ seconds, or 4 h 35 min 12 s. The last dot is in slot 1028. Absolute time and the alignment of a wall-clock hour remain unknown.

* 696 cells are nonempty. **1,038 dots** occupy 534 of 1,032 slots. Channel totals in order are 2, 32, 43, 30, 3, 40, 39, 108, 54, 56, 96, 4, 37, 134, 87, 52, 75, 48, 59, 39.
* Loads 0 through 9 occur 498, 246, 160, 75, 36, 8, 4, 2, 2, 1 times. Slot 7 has nine simultaneous dots. The other slots with at least seven are 227, 444, 445 and 565.
* Printed lines 29–54 are all empty, as is isolated line 19. The longest silence extends from slot 229 through 443, **215 empty places = 3,440 seconds**. The occupied slot starts at 228 and 444 are 216 slots or 3,456 seconds apart. The distinction matters for any claim about an hour.
* There are 285 messages through 228 and 753 from 444 onward. Slots 444 and 445 have seven each, the unique maximum adjacent sum 14. Across 444–447 there are 17 dots in 16 different channels. Column 14 then fills every slot 448–460, a unique longest run of 13 places covering 208 seconds.
* Phase totals modulo eight are 134, 124, 130, 128, 119, 135, 141, 127. Nothing here requires a special eighth beat.
* The text reports 1,006 before praise and 32 after. The displayed cumulative sum reaches 1,006 at slot 1002 and remains there through 1003. The ratio rounds to 96.9%. This locates a compatible split only if display order tracks the intended cutoff. Independently delayed columns can reorder messages.

[register.csv](register.csv) gives every slot, relative seconds, load and occupied columns. A minimal reading of “next free place” is a per-column queue $s_i=\max(a_i,s_{i-1}+1)$ for intended slot $a_i$ and displayed slot $s_i$. A consecutive run can come from regularly spaced messages or from collisions. The displayed pattern alone cannot uniquely undo that queue.

### Quote positions

For each opening curly quote, count spaces $p$ after the 20 Braille characters. The predicted channel is $c=p-3$. Four spaces therefore select the first voice. All 18 openings hit an occupied channel on that line. Fifteen locate a unique slot. The three exceptions are “valid bit” at 225, 227 or 228, “And who will say our names” at 818 or 823 and the line mentioning a dial at 964 or 966. A continuation of the multiline quote is not a second opening. See [quotes.csv](quotes.csv).

Column 1 has exactly the two dots corresponding to “Here!” at 4 and retirement at 39. The request to wake appears in column 14 at 40, the adjacent displayed place on the next line. “I live!” is column 6 at 444, at the restart. The textual mention of a dial establishes a shared word. The observed data cannot identify a particular vector page for that letter.

### Statistical tests and limits

**Quote null.** Keep the full binary matrix and all 18 opening lines fixed. Randomly assign the same multiset of quoted column labels to those lines. This preserves frequent speakers and differences in line occupancy. A dynamic program uses remaining label multiplicities as its state and accepts only columns occupied in the current line. Of 11,115,232,128,000 distinct assignments, 20,174,574 align perfectly. The exact upper-tail probability is approximately $1.81504\times10^{-6}$. This tests the stated indentation rule. The column offset is anchored by the first voice and both extremes of the observed range. Prose semantics need no randomization claim.

**Timing null.** Independently rotate the eight bits of every nonempty line-column cell by a uniform shift 0–7. Each draw preserves the exact line envelope, each channel's count on each line, all silent lines, and the circular order of pulses within each cell. It destroys alignment between columns and may break runs across line boundaries. The four upper-tail comparisons below use 9,999 draws, NumPy default generator seed 6301, with $p=(1+\#\{\text{draw}\ge\text{observed}\})/10000$. Let $L_t$ denote slot load and $n_j$ the total at phase $j$.

|Statistic|Observed|Null mean|Central 95% of draws|At least observed|p|
|---|---:|---:|---|---:|---:|
|$\sum_t\binom{L_t}2$|875|794.483|753–838|6|.0007|
|Maximum adjacent sum|14|10.984|9–13|169|.0170|
|Number of exact contiguous 12221 load windows|2|.840|0–3|2051|.2052|
|$\sum_j(8n_j-1038)^2$|21216|49393.794|11872–111968|8859|.8860|

The exact null mean of the pair count is $\sum_\ell\sum_{c<d}m_{\ell c}m_{\ell d}/8=6357/8$, using the dot count $m_{\ell c}$ of each cell. Under independent rotations each pair has probability $1/8$ of coinciding. The coincidence excess is about 80 displayed pairs. [register_tests.json](register_tests.json) includes simulation standard deviations.

For a conservative comparison across these four statistics, quotation alignment and the flower gap order, use $.05/6=.00833\ldots$. Only quotation placement and aggregate coincidences pass. This correction covers six stated tests. The investigation was exploratory and includes visual selection, so these p-values cannot quantify a search over all conceivable interpretations. The synchrony test addresses alignment at displayed resolution, with no causal or identity inference. Because the null holds the slow envelope fixed, it says nothing about how likely the long pause itself was.

The two matches to the chart loads start at slots **79 and 747**. They use five and four distinct columns respectively. The last printed line has loads 1,2,1,3,1,0,0,0. Dropping its padding produces another legal four-buffer story composition. The large number of allowed compositions makes such matches weak evidence. Eight places in a line, eight transfers in a copy and eight angular sectors admit comparisons of shape. No supplied rule ties one dial beat to 16 seconds.


## 6. The theater in flight chunk 163

The draft “A Study in Pearl / Marionettes” describes three tiles crossing stations A, B, C in order. Its proposed time chart rises vertically, in contrast with downward time in 08 and the register. The written rule says each job starts when the later of two predecessors is ready. Write $F_{i,s}$ for finish time and $w_{i,s}$ for its work.

$$
F_{i,s}=w_{i,s}+\max(F_{i-1,s},F_{i,s-1}).
$$

This is a longest-path recurrence on the station-by-tile grid. Expanding the recurrence gives a maximum of path sums. As only the B boundary time changes by $\delta$, every path either uses this boundary or does not. A downstream finish therefore has the form $\max(K,L+\delta)$ with possibly an absent term. Its response has slope zero or one. A tie can make two strings taut. The draft itself leaves open which arrivals should sound a bell.

### One feasible timing example, with assumptions exposed

The draft specifies A1 takes one beat and describes turning points. It leaves the full cost matrix and several stage directions open. I chose the following **witness**, with initial availability $(A_0,B_0,C_0)=(0,2+\delta,5)$, all tiles available to enter A.

|Tile|A work|B work|C work|
|---|---:|---:|---:|
|1|1|1|1|
|2|3|1|1|
|3|4|2|1|

Then A finishes at 1, 4, 8. The other finish times follow directly.

|Tile|B finish|C finish|
|---|---|---|
|1|$\max(2,3+\delta)$|$\max(6,4+\delta)$|
|2|$\max(5,4+\delta)$|$\max(7,5+\delta)$|
|3|$\max(10,6+\delta)$|$\max(11,7+\delta)$|

The first tile cannot benefit from readiness earlier than $\delta=-1$. At +1 B1 catches A2 and B2 has two tight predecessors. At +2 B2 catches C1. At +4 B2 catches A3. At +5 the final output is one beat later than at baseline. The verifier substitutes all nine integer settings −2 through +6. Multiple cost matrices could produce similar cues.

The second movement freezes the baseline tight strings. If baseline edges are equalities, the two ends must shift equally. In this witness the three groups are $B_0,B_1$, the whole A chain with B2, B3, C3, and $C_0,C_1,C_2$. Permit station readiness times to move as the draft suggests. For $\delta\ge0$, the minimal nonnegative shifts are

$$
\delta,\qquad x=\max(0,\delta-1),\qquad y=\max(0,\delta-2).
$$

Indeed B1 must still finish before B2 starts, which forces $x\ge\delta-1$. C1's and C2's starts require $y\ge\delta-2$ and $y\ge x-1$. The other constraints hold at those minima. Thus +2 carries the A chain and +3 all three groups. A frozen equality allows a downstream job to pull an earlier station later. The free recurrence had only forward dependence. The draft's exact lock implementation, including the behavior on lowering, cannot be inferred uniquely.

## 7. What links the artifacts, and what remains open

|Object|Ordering and time|What the representation discards|
|---|---|---|
|Bronze schedule|Sequential instructions, distinct buffers within a beat, 1-beat transfers|Time between user actions|
|Terminal spiral|Angle counts beats and radial descent counts work|Tile labels, buffer assignments and residence|
|Image 08|Five bands, fetch followed one band later by write|Order of tied asks and absolute beat duration|
|Register|Twenty channels, 16-second places, collision displacement|Pre-displacement timing and possibly speaker identity|
|Marionettes|Maximum of station and tile readiness, then optional rigid equalities|Most numerical costs in the supplied draft|
|Flower wheel|Nonuniform angular divisions, golden-angle disk order fits|Any link to an actual clock or playback rule|
|Other pictures|Simultaneous poses, UI state, ordinal headings or a named season|Inter-frame timing and event order beyond visible labels|

Three distinctions matter for further work.

1. **Can the observed output identify its cause?** The terminal graph permits an exact count of the ambiguity. A timing record that retains the branch name would restore the missing program. For the register, reconstructing original arrival times would require the displaced timestamps or a collision log.
2. **Is the flower wheel animated by a clock?** The strongest evidence concerns layout. Even the small glowing pair could be compositional highlights. A second image of the same wheel with changed positions, underlying drawing data or an explicit reading instruction could distinguish motion from design. Eight major marks alone cannot identify the bronze program.
3. **Does simultaneous depiction imply measured concurrency?** The chart and the dial encode explicit bands of work. The register's synchrony concerns occupied places. The paired kisses and airborne figures provide visual examples of shared instants. They do not supply comparable clocks. Counting two JPEG encodings or both copies of the register as independent repetitions would overstate the evidence.

## 8. Reproduction and audit trail

The [CPU verifier](analyze_round1_astra63.py) uses its own location for output and its sibling artifacts directory for research input. It sets CUDA_VISIBLE_DEVICES empty, disables OpenCL and limits numerical and OCR threads. When invoked by the bare system Python without the numerical packages, the script re-enters the local virtual environment with the same interpreter flags. The local environment is CPython 3.14.8 with [pinned packages](requirements.txt) and Tesseract 5.5.3 with English data. No external research input is used. The script performs strict regression checks, including exact binary64 agreement in this environment. Different libm, JPEG, OpenCV or OCR versions can affect strict comparisons.

From this directory the three checks are

~~~bash
export CUDA_VISIBLE_DEVICES=""
python -I -B analyze_round1_astra63.py
python -I -O -B analyze_round1_astra63.py
python -I -B -W error analyze_round1_astra63.py
sha256sum -c verification/products-1.sha256
~~~

All three runs passed. The [ordinary](verification/r4-1.log), [optimized](verification/r4-2.log) and [warnings-as-errors](verification/r4-3.log) logs record the flags and results. All three [product manifests](verification/products-1.sha256) agree byte for byte. Source checks raise explicit exceptions, with zero bare assertions. The verification covers the analytical counts, all coordinate arrays and tracks, graphical measurements, exact and simulated tests and table digests. Human recognition of figures and lettering, choice of visual hypotheses, and suggested meaning are identified as observations or interpretation. Automated equality checks cannot establish authorial intent.

