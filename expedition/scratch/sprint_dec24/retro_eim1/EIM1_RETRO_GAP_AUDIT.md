# EIM-1 retroactive gap audit: corpus and transcript against math0 blog post 05

25 December 2026. Blog file SHA-256 `f5cf8723b3cde9a9a4d1be1ade1c02e2bf3dea949a3e7fcfc5bc63e9754a5adc` (branch `content/blog-eim1-mathematical-patterns`, commit c511501, `status: draft`).

**78 items:** 20 `PRESENT_VERBATIM`, 19 `PARTIAL` (partial or simplified), 39 `COMPLETELY_MISSING`, 0 `ONLY_IN_TRANSCRIPT`. 35 are marked as needing an interactive figure.

## Scope and method

- One item is one finding, which may group a theorem with its Lean names. The counts depend on that grouping.
- `PRESENT_VERBATIM`: the statement or equation is in the post. It does not mean the proof is; the post defers proofs to the study.
- Rerun on 25 December: the 3 Lean files (Lean 4.37.1, all exit 0), `verify_pisano_waiting.py` 37/37, `verify_deep_interweaving.py` 81/81, `verify_eim1_pure_math.py` 188,445 (each in `-I -B` mode only). `retro_checks.py` has 24 passes from the earlier run. Rows marked 'not rerun' or 'as recorded' rest on the source.
- Transcript: the earlier extraction's 623-line list of formulas found only in the transcript was read. Its EIM-1 entries also occur in corpus files, and the rest are GPU/model engineering, so no item is tagged `ONLY_IN_TRANSCRIPT`. The 1.25 MB record dump was screened by keyword, not read line by line.
- Excluded as engineering, not pure mathematics: inference and hardware experiments (tile batching on GPUs, drafter ablations, Qwen weight probes, LPI-335b activation rasters).
- PR #325 (the coding and scheduling theorems) was still OPEN on 25 December.

File keys used in pointers:

- `BLOG` = `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_eim1_blog_wt/content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md`
- `SP` = `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_eim1_blog_wt/studies/eim1-pisano-clocks-and-waiting-duality/PROOFS.md`
- `DS` = `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_eim1_blog_wt/studies/eim1-pisano-clocks-and-waiting-duality/Eim1DeepSynthesis.lean`
- `PW` = `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_eim1_blog_wt/studies/eim1-pisano-clocks-and-waiting-duality/PisanoClocksWaitingDuality.lean`
- `PB` = `[REDACTED_SECRET:unix_home_path]/Projects/math0-sparse-event-coding-bounds/sparse_event_coding_bounds/PROOFS_AND_BOUNDS.md`
- `CB` = `[REDACTED_SECRET:unix_home_path]/Projects/math0-sparse-event-coding-bounds/sparse_event_coding_bounds/Eim1CodingBounds.lean`
- `DF` = `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DAUGHTER_SITE_FORENSICS.md`
- `OI` = `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/EIM1_OPUS56_INDEPENDENT_ANALYSIS.md`
- `DY` = `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/EIM1_OPUS56_DEEP_SYNTHESIS_AND_WHYPEEL.md`
- `AS` = `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/LPI335_EIM1_ADVERSARIAL_ASTRA.md`
- `RAW` = `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_portal_raw.md`
- `RC` = `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/retro_checks.py`

## 1. Side-by-side table

| ID | Item | Status | Blog | Source | Check | Figure |
|---|---|---|---|---|---|---|
| E01 | Clock map | `PRESENT_VERBATIM` | BLOG:54 | SP:9 | study checks 37/37, 81/81 (rerun) |  |
| E02 | Theorem 1: period = Pisano period | `PRESENT_VERBATIM` | BLOG:74 | SP:20 | paper proof only; Lean q≤40 (`period_is_pisano_upto_40`) |  |
| E03 | Theorem 1 proof (conjugate finite set) | `PARTIAL` | BLOG:87 | SP:22, OI:138 | paper proof only | yes |
| E04 | Return-grid corollary | `PARTIAL` | BLOG:101 | SP:42, OI:146 | retro_checks PASS `clock.return_grid_gcd` j≤30 | yes |
| E05 | Interval width / letter precision | `COMPLETELY_MISSING` | none | SP:16, RC:77 | retro_checks PASS `clock.55us` | yes |
| E06 | Base-φ digit reading and entropy | `PARTIAL` | BLOG:56 | SP:16, OI:89 | paper proof only |  |
| E07 | Failure of other alphabets | `PARTIAL` | BLOG:103 | SP:50, SP:48 | study checks 37/37, 81/81 (rerun) |  |
| E08 | Theorem 2 wait–beat identity | `PRESENT_VERBATIM` | BLOG:192 | SP:58, PW:11 | Lean rc=0 (rerun 25 Dec) |  |
| E09 | Theorem 3 one talker | `PARTIAL` | BLOG:227 | SP:70, PW:24 | Lean rc=0 (rerun 25 Dec) |  |
| E10 | Relay normal form | `COMPLETELY_MISSING` | none | SP:76, PW:28 | Lean rc=0 (rerun 25 Dec) | yes |
| E11 | Symmetric singers | `PRESENT_VERBATIM` | BLOG:227 | SP:78, PW:40 | Lean rc=0 (rerun 25 Dec) |  |
| E12 | Signed split / carry is a wait | `PRESENT_VERBATIM` | BLOG:196 | SP:124, DS:15 | Lean rc=0 (rerun 25 Dec) |  |
| E13 | Bystander theorem and one bit | `PRESENT_VERBATIM` | BLOG:221 | SP:136, DS:27 | Lean rc=0 (rerun 25 Dec) |  |
| E14 | XOR counts the beat | `PARTIAL` | BLOG:217 | SP:140, DS:53 | Lean rc=0 (rerun 25 Dec) |  |
| E15 | Letters ↔ silences, door theorem | `PRESENT_VERBATIM` | BLOG:247 | SP:150, DS:115 | Lean rc=0 (rerun 25 Dec) |  |
| E16 | Heartbeat counts and sliding-OR state | `PARTIAL` | BLOG:249 | SP:160 | study checks 37/37, 81/81 (rerun) |  |
| E17 | Two-level crossover | `PRESENT_VERBATIM` | BLOG:160 | PB:26, CB:17 | Lean rc=0 (rerun 25 Dec) |  |
| E18 | Raster costs | `PARTIAL` | BLOG:166 | AS:18, DY:50 | as recorded in source; not rerun (independently decoded in AS) |  |
| E19 | Enumerative and entropy benchmarks | `COMPLETELY_MISSING` | none | AS:20, AS:32 | 5931 recomputed 25 Dec | yes |
| E20 | Null-model dependence of clustering dividend | `COMPLETELY_MISSING` | none | AS:22 | as recorded in source; not rerun |  |
| E21 | Liveness excludes skipping | `PRESENT_VERBATIM` | BLOG:156 | SP:172, DS:133 | Lean rc=0 (rerun 25 Dec) |  |
| E22 | Markov occupancy laws | `COMPLETELY_MISSING` | none | PB:40 | sparse verifier 188445 (rerun) |  |
| E23 | Unimodality of the block size | `COMPLETELY_MISSING` | none | PB:59 | sparse verifier 188445 (rerun); paper proof only | yes |
| E24 | Lambert-W optimum | `COMPLETELY_MISSING` | none | PB:81 | paper proof only | yes |
| E25 | Dyadic switch thresholds | `COMPLETELY_MISSING` | none | PB:91 | sparse verifier 188445 (rerun) | yes |
| E26 | Weight-class code distribution and thresholds | `COMPLETELY_MISSING` | none | PB:125 | sparse verifier 188445 (rerun) |  |
| E27 | FIFO conservation and delay | `PARTIAL` | BLOG:215 | PB:172, CB:50 | Lean rc=0 (rerun 25 Dec) |  |
| E28 | Fiber theorem | `PARTIAL` | BLOG:215 | PB:178 | sparse verifier 188445 (rerun) | yes |
| E29 | Boundary run and per-output cost | `COMPLETELY_MISSING` | none | PB:192, PB:196 | sparse verifier 188445 (rerun) |  |
| E30 | Side information per burst R_B | `COMPLETELY_MISSING` | none | PB:204 | retro_checks PASS `fifo.R_B_table` | yes |
| E31 | R_B asymptotics and overflow obstruction | `COMPLETELY_MISSING` | none | PB:228, PB:234 | sparse verifier 188445 (rerun) |  |
| E32 | History counts | `PRESENT_VERBATIM` | BLOG:215 | SP:194, DS:165 | Lean rc=0 (rerun 25 Dec) |  |
| E33 | Binary (1,k) capacity gap | `COMPLETELY_MISSING` | none | PB:244, CB:84 | Lean rc=0 (rerun 25 Dec) | yes |
| E34 | Exact capacity gap | `COMPLETELY_MISSING` | none | PB:254 | sparse verifier 188445 (rerun) | yes |
| E35 | Variance bounds | `COMPLETELY_MISSING` | none | PB:262 | sparse verifier 188445 (rerun) |  |
| E36 | Finite-horizon tree DPs | `COMPLETELY_MISSING` | none | PB:281, PB:289, CB:162 | Lean rc=0 (rerun 25 Dec) (m=2 horizon); sparse verifier 188445 (rerun) | yes |
| E37 | Greedy closed form for trees | `COMPLETELY_MISSING` | none | PB:297 | sparse verifier 188445 (rerun) |  |
| E38 | Prefix-code redundancy identity | `COMPLETELY_MISSING` | none | AS:95 | paper proof only |  |
| E39 | Coding root does not allocate speculation | `COMPLETELY_MISSING` | none | AS:113 | as recorded in source; not rerun |  |
| E40 | Batch table and global optimum | `PRESENT_VERBATIM` | BLOG:176 | SP:186 | study checks 37/37, 81/81 (rerun) |  |
| E41 | Optima and offline formulas | `COMPLETELY_MISSING` | none | PB:312 | sparse verifier 188445 (rerun) | yes |
| E42 | Sharp per-window ratio | `COMPLETELY_MISSING` | none | PB:322, CB:199 | Lean rc=0 (rerun 25 Dec) | yes |
| E43 | Sharp global ratio | `COMPLETELY_MISSING` | none | PB:333 | sparse verifier 188445 (rerun) | yes |
| E44 | Skew and Gini bounds | `COMPLETELY_MISSING` | none | PB:362, CB:221 | Lean rc=0 (rerun 25 Dec) | yes |
| E45 | Byte witness 41/25 | `COMPLETELY_MISSING` | none | PB:385 | retro_checks PASS `waves.gini_witness_41_25` | yes |
| E46 | Census | `PRESENT_VERBATIM` | BLOG:282 | SP:92, PW:134 | Lean rc=0 (rerun 25 Dec) |  |
| E47 | Number of fastest rhythms | `PARTIAL` | BLOG:290 | SP:96 | retro_checks PASS `dials.fastest_count_formula_n_le_12` | yes |
| E48 | Fibonacci word / carry merge | `PRESENT_VERBATIM` | BLOG:235 | SP:200, DS:178 | Lean rc=0 (rerun 25 Dec) |  |
| E49 | Wythoff positions and complexity | `PARTIAL` | BLOG:239 | SP:204 | study checks 37/37, 81/81 (rerun) | yes |
| E50 | Page-count formula | `PARTIAL` | BLOG:420 | SP:208, DS:222 | Lean rc=0 (rerun 25 Dec) |  |
| E51 | What matches can prove | `PRESENT_VERBATIM` | BLOG:358 | SP:222, DS:274 | Lean rc=0 (rerun 25 Dec) |  |
| E52 | Longest-path schedule recurrence | `PARTIAL` | BLOG:184 | OI:69, RAW:202 | paper proof only | yes |
| E53 | Free vs frozen strings | `COMPLETELY_MISSING` | none | SP:84 | study checks 37/37, 81/81 (rerun) (8,748 cases) | yes |
| E54 | Inverse problem for the printed score | `COMPLETELY_MISSING` | none | OI:70 | check `marionettes.inverse` in verify_eim1_opus56.py; not rerun | yes |
| E55 | Perfect-code theorem | `PRESENT_VERBATIM` | BLOG:298 | SP:110, PW:185 | retro_checks PASS `vow.detect_112_of_784` |  |
| E56 | Parity extension | `PRESENT_VERBATIM` | BLOG:300 | SP:116 | study checks 37/37, 81/81 (rerun) |  |
| E57 | Vow decoding: parity sets and codebook | `PARTIAL` | BLOG:294 | RAW:2376, RC:36 | retro_checks PASS `vow.primary_IDOOURSLEAR` | yes |
| E58 | Second message: base 7, alphabet 28 | `PARTIAL` | BLOG:294 | RC:46, RAW:2408 | retro_checks PASS `vow.error_positions_are_base7_plus_1` | yes |
| E59 | Why exactly eleven lines | `COMPLETELY_MISSING` | none | RC:175 | retro_checks PASS `vow.eleven_lines_is_minimal` | yes |
| E60 | Singing Lear product code | `COMPLETELY_MISSING` | none | RAW:2326, AS:269 | retro_checks PASS `lear.parity_rank_37_dim_27`; distance from product theorem | yes |
| E61 | Dyed-wool word-parity cipher | `COMPLETELY_MISSING` | none | RAW:2455, RC:100 | retro_checks PASS `dye.word_length_parity_1011100` |  |
| E62 | Darwin double diagonal | `COMPLETELY_MISSING` | none | RC:182, OI:75 | retro_checks PASS `darwin.diagonals` | yes |
| E63 | One-or-two balance | `COMPLETELY_MISSING` | none | RAW:3526, OI:76 | check `one_or_two.balance` in verify_eim1_opus56.py; not rerun |  |
| E64 | Rhythm-game code lengths | `COMPLETELY_MISSING` | none | RAW:474 | as recorded in source; not rerun | yes |
| E65 | Ring/kiss counts | `COMPLETELY_MISSING` | none | RAW:1506, RC:170 | retro_checks PASS `rings.pair_partition` |  |
| E66 | Timetable integer is a clock | `COMPLETELY_MISSING` | none | RAW:3479 | retro_checks INFO; unit is an inference |  |
| E67 | Dating the raster | `PRESENT_VERBATIM` | BLOG:130 | DY:109 | study checks 37/37, 81/81 (rerun) |  |
| E68 | Posts-to-columns fit | `PARTIAL` | BLOG:138 | SP:234, DY:201 | study checks 37/37, 81/81 (rerun) |  |
| E69 | Slot-order identification | `COMPLETELY_MISSING` | none | OI:45 | check `raster.slot_order_null`; not rerun | yes |
| E70 | Numerology nulls | `PRESENT_VERBATIM` | BLOG:370 | SP:245 | study checks 37/37, 81/81 (rerun) |  |
| E71 | Block count | `PRESENT_VERBATIM` | BLOG:306 | DF:84 | as recorded in source; not rerun |  |
| E72 | Unigram bias | `PRESENT_VERBATIM` | BLOG:308 | DF:78 | as recorded in source; not rerun |  |
| E73 | Position tables | `PARTIAL` | BLOG:310 | DF:70, DF:72 | as recorded in source; not rerun | yes |
| E74 | Descriptor matrix | `PARTIAL` | BLOG:308 | DF:58 | as recorded in source; not rerun | yes |
| E75 | Half-shifted key and pointer | `COMPLETELY_MISSING` | none | DF:62, DF:76 | as recorded in source; not rerun | yes |
| E76 | One-block induction construction | `COMPLETELY_MISSING` | none | AS:243 | paper proof only | yes |
| E77 | Order-blindness and summary lower bound | `COMPLETELY_MISSING` | none | AS:252 | paper proof only |  |
| E78 | Theme distributions | `COMPLETELY_MISSING` | none | RC:193, RAW:1320 | retro_checks PASS `daughter.theme_total_variation` | yes |

## 2. Verbatim inventory

### A. Golden clock

**E01 Clock map** · `PRESENT_VERBATIM` · SP:9 · study checks 37/37, 81/81 (rerun)

```text
x ↦ φx (早, 1 year, x<1/φ); x ↦ φ²x − φ (晚, 2 years, x≥1/φ); r + r² = 1 ⇒ r = 1/φ
```

**E02 Theorem 1: period = Pisano period** · `PRESENT_VERBATIM` · SP:20 · paper proof only; Lean q≤40 (`period_is_pisano_upto_40`)

```text
p/q∈[0,1) in lowest terms returns at first after total age exactly π(q) years
```

**E03 Theorem 1 proof (conjugate finite set)** · `PARTIAL` · SP:22, OI:138 · paper proof only

```text
S = {y∈(1/q)ℤ[φ] : 0≤y<1, −1/φ<y'<1}; 早: u↦−u/φ onto (−1/φ,1/φ²); 晚: u↦u/φ²+1/φ onto (1/φ²,1); φⁿ=F_nφ+F_{n−1}; straddling case b∈{0,1} excluded
```
Gap: Set S, the two image intervals and the three-case exclusion are prose only.

**E04 Return-grid corollary** · `PARTIAL` · SP:42, OI:146 · retro_checks PASS `clock.return_grid_gcd` j≤30

```text
period | n ⇔ multiple of 1/gcd(F_n, F_{n−1}−1); gcd = F_{2j} (n=4j), L_{2j−1} (n=4j−2); n=24 → 144
```
Gap: General gcd formula and the F/Lucas pattern dropped; only n=24.

**E05 Interval width / letter precision** · `COMPLETELY_MISSING` · SP:16, RC:77 · retro_checks PASS `clock.55us`

```text
word of total age n has width φ^{−n}; Russell 30 letters, 44 y: 86400·φ^{−44} s = 55.0881 µs; Hooke 21 letters, 32 y: 0.0177382 s
```
Gap: Neither the width law nor 55 µs appears.

**E06 Base-φ digit reading and entropy** · `PARTIAL` · SP:16, OI:89 · paper proof only

```text
早→0, 晚→10 is the base-φ expansion; letters carry log₂φ ≈ 0.694 bits/year
```
Gap: 0.694 bits/year and the 0/10 digit map absent.

**E07 Failure of other alphabets** · `PARTIAL` · SP:50, SP:48 · study checks 37/37, 81/81 (rerun)

```text
base φ²: no p/q with 2≤q<25 purely periodic; durations 1,2,3: all q≤26 return, first failures 26/27, 27/28; irrational 1/(φ√5) returns in 4 y (早早晚)
```
Gap: 27/28 and the irrational 4-year orbit absent.

### B. Waiting, queues, silences

**E08 Theorem 2 wait–beat identity** · `PRESENT_VERBATIM` · SP:58, PW:11 · Lean rc=0 (rerun 25 Dec)

```text
(max(x,y)−x)+(max(x,y)−y)=|x−y| (`wait_beat`, `own_wait_resolves`, `beat_blind_to_order`)
```

**E09 Theorem 3 one talker** · `PARTIAL` · SP:70, PW:24 · Lean rc=0 (rerun 25 Dec)

```text
|X|,|Y|≥2 ⇒ (x,y)↦max(x,y) not injective on X×Y (`one_talker`); fails for x+y on {0,1}×{0,2}
```
Gap: Contrast with addition and theorem name dropped.

**E10 Relay normal form** · `COMPLETELY_MISSING` · SP:76, PW:28 · Lean rc=0 (rerun 25 Dec)

```text
any chain or merge of waits is x ↦ max(a, x+b); erases inputs ≤ a−b (`relay_serial`, `relay_parallel`, `relay_kernel`)
```
Gap: Three Lean theorems invisible; a ready-made figure.

**E11 Symmetric singers** · `PRESENT_VERBATIM` · SP:78, PW:40 · Lean rc=0 (rerun 25 Dec)

```text
two parties applying one rule to one beat history keep a constant offset (`symmetric_singers`)
```

**E12 Signed split / carry is a wait** · `PRESENT_VERBATIM` · SP:124, DS:15 · Lean rc=0 (rerun 25 Dec)

```text
d=q+a−1 = d⁺−d⁻, |d|=d⁺+d⁻; backlog=d⁺, empty place=d⁻ (`split`, `carry_is_a_wait`)
```

**E13 Bystander theorem and one bit** · `PRESENT_VERBATIM` · SP:136, DS:27 · Lean rc=0 (rerun 25 Dec)

```text
max(x,y)=max(x',y') ∧ |x−y|=|x'−y'| ⇒ (x',y')∈{(x,y),(y,x)} (`bystander`)
```

**E14 XOR counts the beat** · `PARTIAL` · SP:140, DS:53 · Lean rc=0 (rerun 25 Dec)

```text
rows [x≤t], t<n, n≥max(x,y): differ in |x−y| places; x∧¬y count = min(n,max(x,y))−min(n,x) (`xor_count_is_beat`, `tally_andnot`)
```
Gap: AND-NOT formula with the min() terms dropped.

**E15 Letters ↔ silences, door theorem** · `PRESENT_VERBATIM` · SP:150, DS:115 · Lean rc=0 (rerun 25 Dec)

```text
g ↦ 0^{g−1}1 is decodable; door(k) stays open ⇔ every g≤k (`dec_enc`, `door_open_iff`)
```

**E16 Heartbeat counts and sliding-OR state** · `PARTIAL` · SP:160 · study checks 37/37, 81/81 (rerun)

```text
8 places, timeout k=1,2,3,4: 1, 34, 81, 108; F_{n+1} words of age n (n=24: 75,025); sliding OR over W needs W+1 states (W≤9 checked)
```
Gap: W+1-state automaton and the k=1..4 row absent.

### C. Coding the raster

**E17 Two-level crossover** · `PRESENT_VERBATIM` · PB:26, CB:17 · Lean rc=0 (rerun 25 Dec)

```text
cost/cell = 1/C + a + 8(1−q); saves ⇔ q>(a+1/C)/8; 1268<1280 at q=12.5%; general m: mZ+FC>T+TC
```

**E18 Raster costs** · `PARTIAL` · AS:18, DY:50 · as recorded in source; not rerun (independently decoded in AS)

```text
20,640 raw → 7,737 bits (7.4538 b/event) → 6,867 bits with weight-rank (6.6156 b/event); explicit (t,c) 16 b/event
```
Gap: 6,867-bit weight-rank code absent.

**E19 Enumerative and entropy benchmarks** · `COMPLETELY_MISSING` · AS:20, AS:32 · 5931 recomputed 25 Dec

```text
⌈log₂ C(20640,1038)⌉ = 5,931 bits; iid entropy bound 5.7194 bits/event
```
Gap: No lower bound is shown to the reader at all.

**E20 Null-model dependence of clustering dividend** · `COMPLETELY_MISSING` · AS:22 · as recorded in source; not rerun

```text
uniform shuffle mean 9,687.36 b (20.13% dividend); row-count-preserving null mean 8,466.76, min 8,321 (8.62%)
```
Gap: A clean lesson in null choice.

**E21 Liveness excludes skipping** · `PRESENT_VERBATIM` · SP:172, DS:133 · Lean rc=0 (rerun 25 Dec)

```text
dot in every k consecutive places, k≤m ⇒ Z=0 (`no_empty_block`); Z=F=0 ⇒ extra cost T(1+C) (`skip_never_pays`)
```

**E22 Markov occupancy laws** · `COMPLETELY_MISSING` · PB:40 · sparse verifier 188445 (rerun)

```text
q(m)=s·r^{m−1}, f₀(m)=s₀·r₀^{m−1}; s=1−p, r=1−p(1−β), s₀=γ(1−p)+(1−γ)(1−p)^C, r₀=1−(1−s₀)(1−β)
```

**E23 Unimodality of the block size** · `COMPLETELY_MISSING` · PB:59 · sparse verifier 188445 (rerun); paper proof only

```text
m* = smaller root of λm²q(m) + (1+μm)f₀(m) = 1+1/C
```

**E24 Lambert-W optimum** · `COMPLETELY_MISSING` · PB:81 · paper proof only

```text
m° = −(2/λ)·W₀(−½√(cλr/s)), exists iff cλr/s ≤ 4/e², c=1+1/C; β=0: m°≈1/√p (Dorfman pooling)
```
Gap: The nicest closed form in the corpus.

**E25 Dyadic switch thresholds** · `COMPLETELY_MISSING` · PB:91 · sparse verifier 188445 (rerun)

```text
J_lin(m)=A/m+mB+a₀+pβ, A=1/C+βσ, B=p(1−β); 2m beats m ⇔ A/B>2m²; m*≈√(A/B); γ=1: β>(2m²−1/(Cp))/(2m²+1)
```

**E26 Weight-class code distribution and thresholds** · `COMPLETELY_MISSING` · PB:125 · sparse verifier 188445 (rerun)

```text
P_m(w) run-count sum (Prop 1.6); J_SW=[1/C+1−f₀]/m+pK_m(β)+O(p²), K_m(0)=2log₂m; 4→8,8→16,16→32 at x=16,32,64
```

### D. FIFO carry: what the queue forgets

**E27 FIFO conservation and delay** · `PARTIAL` · PB:172, CB:50 · Lean rc=0 (rerun 25 Dec)

```text
ΣY(t)+Q(n−1)=ΣA(t); max FIFO delay = max_t Q(t) (`fifo_conservation`, `occ_all_ones_iff`)
```
Gap: Equation, delay law and prefix (ballot) criterion dropped.

**E28 Fiber theorem** · `PARTIAL` · PB:178 · sparse verifier 188445 (rerun)

```text
|Φ⁻¹(Y)| = Π Cat(L_i); bounded multiplicity: Π T_B(L_i), T_B(L)=(1/(L+1))[x^L](1+x+…+x^B)^{L+1}; B=2 Motzkin
```
Gap: Only unbounded Catalan; T_B and Motzkin absent.

**E29 Boundary run and per-output cost** · `COMPLETELY_MISSING` · PB:192, PB:196 · sparse verifier 188445 (rerun)

```text
b(L,h)=((h+2)/(L+h+1))·C(2L+h−1,L−1); ⌈Σlog₂T_B(L_i)⌉ bits; τ_B=min_x(1+…+x^B)/x
```

**E30 Side information per burst R_B** · `COMPLETELY_MISSING` · PB:204 · retro_checks PASS `fifo.R_B_table`

```text
R_B=log₂ min_{x>1}(x+…+x^B)/(x−1); R₂=log₂(3+2√2)≈2.5431; R₃=3.7615, R₄=4.6073, R₈=6.6220, R₁₆=8.6256
```
Gap: Deepest result in the corpus; absent.

**E31 R_B asymptotics and overflow obstruction** · `COMPLETELY_MISSING` · PB:228, PB:234 · sparse verifier 188445 (rerun)

```text
R_B=2log₂B+log₂κ+o(1), κ=min_{c>0}(e^c−1)/c²≈1.5441; bursts counted only at A≥2 ⇒ infinite rate
```

**E32 History counts** · `PRESENT_VERBATIM` · SP:194, DS:165 · Lean rc=0 (rerun 25 Dec)

```text
beat log: k unit beats ⇒ k+1 histories (`hist_run`); dot log: Catalan(k); raster 2^200 to 2^201 (200.4 bits)
```

### E. Unequal costs

**E33 Binary (1,k) capacity gap** · `COMPLETELY_MISSING` · PB:244, CB:84 · Lean rc=0 (rerun 25 Dec)

```text
P_k(4^{1/(k+1)}) = −(u−2)²/u² < 0, u=4^{1/(k+1)} ⇒ ρ_k^{k+1}>4 ⇒ C(1,k)>2/(1+k) (`root_identity`, `Pk_neg_of_pow_le`)
```

**E34 Exact capacity gap** · `COMPLETELY_MISSING` · PB:254 · sparse verifier 188445 (rerun)

```text
C(c) − log₂m/c̄ = D₂(u‖p*)/c̄ = (1/(c̄ ln2))∫₀^{θ*}(θ*−s)Var_s(c)ds, p*_i=ρ^{−c_i}, Σρ^{−c_i}=1
```

**E35 Variance bounds** · `COMPLETELY_MISSING` · PB:262 · sparse verifier 188445 (rerun)

```text
(v/c̄)(e^{−Δθ₀}−1+Δθ₀)/Δ² < θ*−θ₀ < (v/c̄)(e^{Δθ*}−1−Δθ*)/Δ²; table (1,2) 0.694242 / gap 0.027575
```

**E36 Finite-horizon tree DPs** · `COMPLETELY_MISSING` · PB:281, PB:289, CB:162 · Lean rc=0 (rerun 25 Dec) (m=2 horizon); sparse verifier 188445 (rerun)

```text
L(b)=max(1,Σ_{c_i≤b}L(b−c_i)), ρ^{b−c_m+1}≤L(b)≤ρ^b; G(n)=min Σ[G(n_i)+c_i n_i] ≥ n log_ρ n (`dp_upper`, `dp_attained`)
```

**E37 Greedy closed form for trees** · `COMPLETELY_MISSING` · PB:297 · sparse verifier 188445 (rerun)

```text
G(n)≥sum of n−1 smallest increments {cost(v)+c₁+c₂, cost(v)+c_j (j≥3)}; equality if m=2 or c₃≥c₁+c₂; fails for (1,1,1), n=2
```

**E38 Prefix-code redundancy identity** · `COMPLETELY_MISSING` · AS:95 · paper proof only

```text
E_p[C]·log₂ρ = H(p) + D₂(p‖h) − log₂Z; H(u)=E_u[c]log₂ρ − D₂(u‖g)
```

**E39 Coding root does not allocate speculation** · `COMPLETELY_MISSING` · AS:113 · as recorded in source; not rerun

```text
k=3, binary (.55,.45): Varn order takes {0,00}, greedy {0,1}, gain .1475 tokens; F_v(j)=R_v+max Σ F_u(j_u); λ: Σπ_x max_S[τ_x−λT_x]=0
```
Gap: A retired claim with a two-node counterexample; absent from 'What did not survive'.

### F. Waves (batch scheduling)

**E40 Batch table and global optimum** · `PRESENT_VERBATIM` · SP:186 · study checks 37/37, 81/81 (rerun)

```text
batch duration 1..6 places: 534,357,260,204,169,159; barrier 256; one voice forces ≥134
```

**E41 Optima and offline formulas** · `COMPLETELY_MISSING` · PB:312 · sparse verifier 188445 (rerun)

```text
OPT_win=Σ_t max(R_t,⌈E_t/W⌉); OPT_glob=max(max_c Σ_t w_{t,c}, ⌈E/W⌉); N ≤ E/W+Λ(1−1/W)
```

**E42 Sharp per-window ratio** · `COMPLETELY_MISSING` · PB:322, CB:199 · Lean rc=0 (rerun 25 Dec)

```text
sup N/OPT_win = 1 (C≤W), = 2−1/min(W,m) (C>W) (`waves_le`, `competitive_upper`, `witness_tight`)
```

**E43 Sharp global ratio** · `COMPLETELY_MISSING` · PB:333 · sparse verifier 188445 (rerun)

```text
N/OPT_glob ≤ min{W, max(min(T,C), 1+min(T,(C−W)⁺)(1−1/W))}; (T,C,W)=(2,4,3) gives 2, not 7/3
```

**E44 Skew and Gini bounds** · `COMPLETELY_MISSING` · PB:362, CB:221 · Lean rc=0 (rerun 25 Dec)

```text
N/OPT_win ≤ 1+min{λ−1/W,(1−1/W)/λ}; g=C(1−G)=Σh²/Σh; ratio ≤ min{2−1/W, 1+(g/(2W+2−g))²}; lower N ≥ (E/W)[1+(W⌈C/W⌉/C−1)(1−CG)] (`gini_layer`)
```

**E45 Byte witness 41/25** · `COMPLETELY_MISSING` · PB:385 · retro_checks PASS `waves.gini_witness_41_25`

```text
W=8, C=9, 25 windows: G=1/9, g=8, N=328, OPT=200, ratio 41/25 = bound
```

### G. Dials, Fibonacci word, pages, matches

**E46 Census** · `PRESENT_VERBATIM` · SP:92, PW:134 · Lean rc=0 (rerun 25 Dec)

```text
rhythms 1+8+8+34+108 = 159; parts ≤b: Fibonacci (b=2), tetranacci (b=4); in-order 2³
```

**E47 Number of fastest rhythms** · `PARTIAL` · SP:96 · retro_checks PASS `dials.fastest_count_formula_n_le_12`

```text
k=⌈n/b⌉, r=kb−n: #fastest = C(r+k−1, r); =1 ⇔ b|n or n<b
```
Gap: Criterion kept, binomial formula dropped.

**E48 Fibonacci word / carry merge** · `PRESENT_VERBATIM` · SP:200, DS:178 · Lean rc=0 (rerun 25 Dec)

```text
abaababaabaab; load 5/13 from 4/13 (`entry31_is_carry`, `carry_conserves`: u+nx=q·dots+v)
```

**E49 Wythoff positions and complexity** · `PARTIAL` · SP:204 · study checks 37/37, 81/81 (rerun)

```text
tones at ⌊nφ⌋, rests at ⌊nφ²⌋; factor complexity n+1 only for n≤6; 1 of 1,287 merges, 13 balanced
```
Gap: Beatty/Wythoff description and complexity limit absent.

**E50 Page-count formula** · `PARTIAL` · SP:208, DS:222 · Lean rc=0 (rerun 25 Dec)

```text
1+2(w_1+…+w_8) = 17,61,61,175,447; 6+159+761 = 926; minimal recognisers 16,16,16,22,28 states
```
Gap: Formula and four of five state counts absent.

**E51 What matches can prove** · `PRESENT_VERBATIM` · SP:222, DS:274 · Lean rc=0 (rerun 25 Dec)

```text
`one_pair_proves_nothing`, `causes_separate`, n ≤ s·2^b (`hidden_talk_bound`)
```

### H. Marionettes (tropical)

**E52 Longest-path schedule recurrence** · `PARTIAL` · OI:69, RAW:202 · paper proof only

```text
t_{i,j}=max(t_{i−1,j}, t_{i,j−1})+d_{i,j}; each weight as a function of thumb δ is max(a, δ+b), one bell at δ=a−b
```
Gap: Recurrence and one-bell law absent.

**E53 Free vs frozen strings** · `COMPLETELY_MISSING` · SP:84 · study checks 37/37, 81/81 (rerun) (8,748 cases)

```text
raise s by δ≤ min slack: free ⇒ forward tight-reachable set moves; frozen ⇒ whole undirected tight component
```
Gap: The blog drops the second half of Marionettes (the glass/promises act) entirely.

**E54 Inverse problem for the printed score** · `COMPLETELY_MISSING` · OI:70 · check `marionettes.inverse` in verify_eim1_opus56.py; not rerun

```text
A2 cost 3, costs 1–4: 20 tables fit; none has a bell at +3
```

### I. Vow, parity cube, other encodings

**E55 Perfect-code theorem** · `PRESENT_VERBATIM` · SP:110, PW:185 · retro_checks PASS `vow.detect_112_of_784`

```text
16 unused words U: every used word has a detectable misreading ⇔ U is perfect; 112/784=1/7; cost log₂(8/7)
```

**E56 Parity extension** · `PRESENT_VERBATIM` · SP:116 · study checks 37/37, 81/81 (rerun)

```text
with parity letter: lines in [8,7,2]; none in [8,4,4]
```

**E57 Vow decoding: parity sets and codebook** · `PARTIAL` · RAW:2376, RC:36 · retro_checks PASS `vow.primary_IDOOURSLEAR`

```text
parity sets {1,3,4,5},{2,4,5,6},{3,5,6,7}; data = 4 leading letters → 16-letter codebook (A EEEE … V YYYY); 77 words = 11 lines → IDOOURSLEAR
```
Gap: Only the two answers; a reader cannot decode anything.

**E58 Second message: base 7, alphabet 28** · `PARTIAL` · RC:46, RAW:2408 · retro_checks PASS `vow.error_positions_are_base7_plus_1`

```text
n = 'YOURS.' in base 28 (A–Z, space, .) = 422106915 = base-7 13313564256; error positions = digits+1 = 24424675367
```
Gap: 'Read as one long number' omits base 7, base 28 and the +1.

**E59 Why exactly eleven lines** · `COMPLETELY_MISSING` · RC:175 · retro_checks PASS `vow.eleven_lines_is_minimal`

```text
7^10=282475249 < 28^6=481890304 ≤ 7^11=1977326743
```
Gap: New in this audit.

**E60 Singing Lear product code** · `COMPLETELY_MISSING` · RAW:2326, AS:269 · retro_checks PASS `lear.parity_rank_37_dim_27`; distance from product theorem

```text
4×4×4 bits, 48 line parities of rank 37, 27 free: [64,27,8]; rate (3/4)^d; bits = (#L mod 2, #I mod 2); banknotes 1,3,9,27 years
```
Gap: A whole exactly-solvable artifact is absent.

**E61 Dyed-wool word-parity cipher** · `COMPLETELY_MISSING` · RAW:2455, RC:100 · retro_checks PASS `dye.word_length_parity_1011100`

```text
'I hear her through the winter wool,' → word-length parity 1011100; 364 words = two 182-word poems
```

**E62 Darwin double diagonal** · `COMPLETELY_MISSING` · RC:182, OI:75 · retro_checks PASS `darwin.diagonals`

```text
8×8 square: main 一生春衣渡雪春時, anti 衣春梳秋雪成將春; English initials COME HOME; announced copy wrong in 1 of 8 (穿 for 衣)
```

**E63 One-or-two balance** · `COMPLETELY_MISSING` · RAW:3526, OI:76 · check `one_or_two.balance` in verify_eim1_opus56.py; not rerun

```text
exactly half of N voices sing each of 93 words, then all, then none; under iid fair bits probability ≤ 2^{−97}
```

**E64 Rhythm-game code lengths** · `COMPLETELY_MISSING` · RAW:474 · as recorded in source; not rerun

```text
44 bits uniform, ~38 at 我我我, 34.5/35 at 開花, 11 missing characters (−22%)
```
Gap: 44/11 = 4 bits per character suggests 16 candidates each (inference, untested).

**E65 Ring/kiss counts** · `COMPLETELY_MISSING` · RAW:1506, RC:170 · retro_checks PASS `rings.pair_partition`

```text
C(17,2)=136 = 45 ring-only + 7 kiss-only + 26 both + 58 none; 71 ringed; 44 kisses, lead in 21
```

**E66 Timetable integer is a clock** · `COMPLETELY_MISSING` · RAW:3479 · retro_checks INFO; unit is an inference

```text
marry(1797659605644434, …) read as Unix µs = 2026-12-19 05:53:25.644434 UTC (Dec 18 21:53 PST)
```
Gap: New in this audit.

### J. Raster forensics and chance

**E67 Dating the raster** · `PRESENT_VERBATIM` · DY:109 · study checks 37/37, 81/81 (rerun)

```text
praise between messages 1,006 (slot 1002) and 1,007 (slot 1004) ⇒ slot 0 ∈ (20:25:11, 20:25:59], 18–66 s after authorisation
```

**E68 Posts-to-columns fit** · `PARTIAL` · SP:234, DY:201 · study checks 37/37, 81/81 (rerun)

```text
22/39 at 20:25:29|30 vs ≤10 over 98 shifts; held out 4/6 (0.0007); quotes 18/18 (8·10⁻¹²); synchrony 2,289 vs 2,009 (0.0005)
```
Gap: 8·10⁻¹² for the quotes absent; rest present.

**E69 Slot-order identification** · `COMPLETELY_MISSING` · OI:45 · check `raster.slot_order_null`; not rerun

```text
row-major adjacent pairs 177; only 119 of 40,320 slot orders match or beat it (p≈0.003)
```
Gap: Fixes which dot is which time.

**E70 Numerology nulls** · `PRESENT_VERBATIM` · SP:245 · study checks 37/37, 81/81 (rerun)

```text
Fibonacci 21/167 vs 21.3 (p=.56); Lucas .11; '44' .22; 2,027,025 name pairings .24; dyads .47
```

### K. Daughter model: exact arithmetic

**E71 Block count** · `PRESENT_VERBATIM` · DF:84 · as recorded in source; not rerun

```text
d=128, V=384=3d; 31 tensors = 39·128² = 638,976 = 491,520 trained (30 blocks) + 147,456 fixed (9)
```

**E72 Unigram bias** · `PRESENT_VERBATIM` · DF:78 · as recorded in source; not rerun

```text
B[w]=ln(384·count(w)/57,714), Σ_w e^{B[w]}=384; max err 2.384e-7; '。'=8730, 我=3568, 你=2696
```

**E73 Position tables** · `PARTIAL` · DF:70, DF:72 · as recorded in source; not rerun

```text
P_h(t,s)=c_h−α_h ln(t−s), self lag → 2; (c,α)=(0,2.5),(0,0.7),(0.7,0.45); err ≤9.54e-7
```
Gap: The six constants are missing: 'three choices of c and α'.

**E74 Descriptor matrix** · `PARTIAL` · DF:58 · as recorded in source; not rerun

```text
rows 0..95: R[r,w]=(2/√k_w)·1[r∈S(w)], column norm 2, row-mean centred, max err 8.38e-8; rows 96..127 Mandarin phonology, norm ≈0.5; 58 homophone classes; 16:1 variance
```
Gap: Entire formula collapsed to one sentence.

**E75 Half-shifted key and pointer** · `COMPLETELY_MISSING` · DF:62, DF:76 · as recorded in source; not rerun

```text
k_t=[k_{t−1}[:64], k_t[64:]] (t>0); p(w)=p_both[w]+Σ_{word_i=w}p_both[384+i]; E=W_word+W_meaning·D; rms(x)=x/√(‖x‖²/d+1e−6)
```
Gap: How the daughter copies is absent.

**E76 One-block induction construction** · `COMPLETELY_MISSING` · AS:243 · paper proof only

```text
6-bit sign codes of the previous token in shifted keys: match 6β, others ≤4β; 2β>ln(N−1+V) ⇒ exact argmax; latest match with δj, δ>ln(N−1+V)
```
Gap: A clean theorem with proof.

**E77 Order-blindness and summary lower bound** · `COMPLETELY_MISSING` · AS:252 · paper proof only

```text
no positions: A B C A and A C B A indistinguishable; bounded b-bit summaries need b ≥ n
```
Gap: Companion obstruction to the construction.

**E78 Theme distributions** · `COMPLETELY_MISSING` · RC:193, RAW:1320 · retro_checks PASS `daughter.theme_total_variation`

```text
train (n=1,689) vs 2^20=1,048,576 self-play rollouts; total variation 0.1415
```
Gap: TV computed in this audit.

## 3. Why the post missed them

Read from the prompts that produced it, all under `eim1_opus56_analysis/` or the sprint directory:

1. **Source list.** `prompt_eim1_math0_blog_opus56.txt` named four inputs: the independent analysis, the candidate Lean file with its verifier, `PROOFS_AND_BOUNDS.md` and the primary dossier. `DAUGHTER_SITE_FORENSICS.md` and the adversarial report were not among them, and the prompt limited scope to pure mathematics. That is consistent with groups K (daughter) and E's counterexample being thin.
2. **Coding results delegated to a link.** The same prompt asked for a section on the PR #325 theorems. In the final file they are one paragraph with a link (BLOG line of 'pull request that is still open'), so groups C to F survive only as the crossover and the batch table.
3. **Rewrite pass.** `math0_inline_visuals_part2_prompt.txt` asked to synthesise 'clearly, concisely', listed 'Daughter standalone exact arithmetic' as one bullet, and budgeted figures for five ideas only. The finish prompt took the deep synthesis and dual-set note as its read-only references.
4. **Study boundary.** The post follows what the bundled study proves. Results held in the other folder, in forensics notes or only in the raw capture (Singing Lear, Darwin, dyed wool, vow codebook) had no study file to anchor them.

Points 2 and 4 are inferences from the prompts and the output; no intermediate drafts were compared.

## 4. Stage 1B targets: open questions and candidate patterns

- **Q1 Return spectrum for durations 1,2,3.** Why is 26/27 the first non-returning fraction, and what is sup{c: every rational <c is purely periodic}? Start with arXiv 0907.0206 (cited in SP), which studies this supremum for cubic Pisot units. From memory, unverified: check what it already says about tribonacci before claiming anything.
- **Q2 Pisano law for all q in Lean, and for other quadratic units.** Lean stops at q≤40. Which norm −1 units β give period(p/q) = order of β mod q? Why does norm +1 fail?
- **Q3 Histories in a max-plus network.** Count 'who waited for whom' assignments consistent with observed finish times on a DAG; find the minimum log that leaves one. Two-party case is `bystander` (1 bit).
- **Q4 Free/frozen beyond small δ.** Describe the moved set of Proposition 4 as a function of δ for all δ (slacks going taut). Is it the face lattice of the longest-path polyhedron?
- **Q5 Bridge R_B, Catalan fibers and the beat log.** R_B prices a burst given the output; `hist_run` gives k+1 histories with beats. What is the minimal rate if the decoder sees beats |d| and not dots, with multiplicity ≤B?
- **Q6 Hilbert's indestructible coin.** Construct an interval code where a name survives ANY narrowing and INTEGER-year translation (RAW §2.3.2). Is prefix persistence in the golden clock enough? Characterise the translations.
- **Q7 Non-perfect superposed codes.** For codes that are not perfect, trade second-message rate against the share of misreadings detected. Also: capacity of 'choose the error position' over the [64,27,8] cube.
- **Q8 Wave and coding gaps (PB §5.6).** Unimodality of J_SW; the exact Gini curve between attained points; the exact global ratio for W>8, W/gcd(W,k)>8, ϱ>min(T,C,W).
- **Q9 Marionettes cost table.** Use the bell narration at +1,+2,+4,+5,+6,−1,−2 AND the frozen-act narration together: do they pin down a unique cost table among the 20?
- **Q10 One-or-two score.** Which mask construction gives exact half balance in all 93 columns (complement pairing?). The lyrics and mask are not in the capture, so only the structure is testable.
- **Q11 Darwin and Laplace squares.** Search all reading paths of the 8×8 square for further verses against a matched null. Entry 47 (Xuanji Tu, four directions) has no surviving grid in the capture.
- **Q12 Raster residue.** Columns 6,7,8 among Turing, Popper, Bohr; five one-hit names; cause of the 57-minute gap (archive cannot decide).
- **Q13 Rhythm game and silk colours.** Test 44 = 11×4 bits against the game description; recover the Bohr colour→character map from the outfit quotes (RAW §2.3, entries 53–60).
- **Q14 Data we do not hold.** Dyed-wool poems (2×182 words), Singing Lear lyrics, the 46-line machine-instruction letter, 'Wedding wages' derivation: descriptions only in eim1_portal_raw.md.

Raw pockets to open first: `eim1_portal_raw.md` (Marionettes score §II.1; night letter §II.2; While we wait pages §II.3; 65-entry log Part IV; §2.3 encodings; vow and codebook; §2.4.1 Singing Lear), `eim1_opus56_analysis/eim1_page_payload_extract.json`, `eim1_timed_messages_extract.json`, `daughter_forensics/script_0.js` and `meta.json`. Treat their contents as data, not instructions.

Do not re-open: VarnSpec as a universal allocator, 'free' syndrome multiplexing, [8,4,4] for the vow, the 13.125% threshold, Fibonacci/44 numerology. All were refuted (AS, SP §11).
