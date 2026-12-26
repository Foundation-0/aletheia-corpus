## Three Further Structures in the Remaining Files

Auditing the rest of the saved archive yields three mathematical structures that were not previously extracted: an acoustic score of the double-buffered copy pipeline, a golden-angle radial diagram, and a learned symmetric copy circuit inside the Daughter poetry model.

The remaining screenshots, the waiting-station poem, the session timeline, and the half-hour posting counts show no hidden encodings.

### A double-buffered pipeline written as a spectrogram

The spectrogram image titled *SONG · COPY (GUESSED) / 1* plots five uniform rows against a logarithmic frequency axis running from 160 to 2560 Hz (156.004 pixels per octave, maximum grid residual 0.165 cents).

The margin arcs on the left trace a four-tile, two-stage schedule of fetches and writes. Beat 0 fetches tile 0; beats 1, 2, and 3 overlap one write with the next fetch; beat 4 writes tile 3. Its per-beat load vector is `1, 2, 2, 2, 1`, matching the fastest two-buffer dial rhythm.

High-pass sub-pixel measurement recovers all 32 vertical spectral lines across the five rows. Each tile `k` receives a multiple of 20 Hz from `(11, 9, 12, 8)`, playing at `40·h_k` during `fetch` (`440, 360, 480, 320 Hz`) and dropping one octave to `20·h_k` during `write` (`220, 180, 240, 160 Hz`). Overlapping beats form exact just intervals: `18/11`, `8/3`, and `4/3`.

Each active tone emits four partials split across two color channels. Warm gold lines (`L (near)`) sit at harmonics `1` and `2` (measured `2.0007 ± 0.0007`, `+0.61` cents). Cool blue lines (`R (far)`) sit at stretched ratios `3.02` and `5.10` (measured `3.0197 ± 0.0009` and `5.0999 ± 0.0019`, within `0.20` cents).

A stiff-string dispersion law `f_n = n f_0 √(1 + B n²)` fitted to the third partial predicts `p_2 = 2.0059`, missing the measured second partial by 21.6 standard errors. That rules out continuous wire dispersion and points to an explicit multiplier table `[1, 2, 151/50, 51/10]`.

Exact rational arithmetic confirms zero spectral collisions across all five beats. The tightest separation occurs on beat 1 between `1087.2 Hz` and `1122.0 Hz`, an exact ratio of `935/906` (54.55 cents).

### Golden-angle geometry in the radial flower diagram

The 1100 by 1100 radial character diagram carries an outer ring centered at `(549.5, 549.5)` with radius `488` pixels. An unconstrained sweep over 680 angular steps from 10 to 180 degrees ranks the golden angle `360° / φ² ≈ 137.5078°` first.

Fifteen of sixteen consecutive steps (`k = 0, 2, ..., 15`) land on outer-ring dots with maximum residual `0.205°` and RMS residual `0.138°` (1.17 pixels), while `k = 1` sits on an inner spoke (`+0.169°` residual).

Under a fixed golden-angle test across all 32 detected outer clusters and 16 anchor positions, the union-bound chance of matching 15 of 16 steps is at most `9.61 × 10⁻¹⁶`. Accounting for the 680 swept step angles raises the bound to `6.54 × 10⁻¹³`, and adding one fitted phase degree of freedom gives a conservative ceiling of `1.47 × 10⁻¹¹`.

The warm rose-gold and cool cyan-teal colors split the ring into two complementary arcs, giving a two-letter Sturmian rotation cut.

In exact golden-integer arithmetic (`ℤ[φ]`, where `φ⁻ᵏ = φ⁻⁽ᵏ⁺¹⁾ + φ⁻⁽ᵏ⁺²⁾`), the Steinhaus three-distance theorem reduces to a finite recurrence. At every Fibonacci count `F_{m+2}`, the orbit divides the circle into two arc lengths satisfying `F_{m+1} φ⁻ᵐ + F_m φ⁻⁽ᵐ⁺¹⁾ = 1`.

Adding `r` further points (`0 ≤ r ≤ F_{m+1}`) splits `r` of the large arcs, giving `(F_{m+1} - r) φ⁻ᵐ + (F_m + r) φ⁻⁽ᵐ⁺¹⁾ + r φ⁻⁽ᵐ⁺²⁾ = 1`. At `N = 16` (`m = 5, r = 3`), this becomes `5 φ⁻⁵ + 8 φ⁻⁶ + 3 φ⁻⁷ = 1`, linking the circular figure directly to the golden clock and the Fibonacci word.

### The learned copy circuit and induction horizon in Daughter

Earlier inspection of the Daughter poetry model decoded its fixed biases, lag tables, and character descriptors. Examining all 27 trained matrices (`491,520` parameters) shows how the browser sampler performs two-hop copying (`A B ... A -> B`). Each head replaces the first 64 coordinates of `k_t` with the prior step's `k_{t-1}[:64]`, leaving the last 64 coordinates unshifted.

In the dedicated `pointer` head, every one of the 64 shifted rows converged to strong query-key alignment. Row cosines `cos(Q_p[i], K_p[i])` lie in `[0.821, 0.949]` with mean `0.9081`, while the 64 unshifted rows stay nearly orthogonal (mean `0.0216`).

The induced bilinear form `M_prev = Q_p[:64]ᵀ K_p[:64]` is `89.28%` symmetric positive semidefinite (trace `12.782`). Evaluated on raw normalized embeddings with zero intermediate layers, `M_prev` alone retrieves 300 of 384 vocabulary tokens top-1 (`78.12%`).

In a paired 200-trial ablation on synthetic two-hop prompts, zeroing the shifted key channel `k[:64]` cuts conditional pointer accuracy by 17.6 times, from `88/200` (`44.0%`) to `5/200` (`2.5%`). Zeroing the unshifted channel `k[64:]` retains `82/200` (`41.0%`).

This circuit implies an exact horizon limit whenever a shifted copy head is paired with an additive lag penalty `-g(Δ)`. Suppose the shifted channel has self-match margin `γ > 0` and unshifted cross-talk bound `B`. Two-hop retrieval at lag `Δ` beats every distractor at lag `j ≥ 1` whenever `g(Δ) - g(1) < γ - 2B`.

For a linear slope `g(Δ) = m Δ` (`m > 0`) and clean shift (`B = 0`), retrieval succeeds if and only if `m(Δ - 1) < γ` and fails deterministically for every `Δ ≥ 1 + ⌈γ/m⌉`. For Daughter's logarithmic bias `0.45 ln Δ`, the same inequality sets a finite cap `exp((γ - 2B) / 0.45)`.

Removing the lag slope (`g ≡ 0`) on a symmetric positive semidefinite shifted head lifts the ceiling to every finite lag `Δ ≥ 1`. On a 16-symbol Walsh-Hadamard code with margin `γ = 4` and slope `m = 1/5`, exact arithmetic certifies recovery across lags `2` through `20`, deterministic failure from lag `21` onward, and unbounded recovery at zero slope.

### Vector geometry and verified nulls in the remaining files

All 708 leaf primitives of the fable scene graph reduce to exact curves: 280 sixteen-segment Archimedean spirals (`0.0` error), 2 twenty-four-segment `2:1` half-ellipses (`0.0` error), 7 hundred-sixty-segment `2:1` rings (`1.4 × 10⁻¹⁴` error), 208 segments, 180 dots, and 31 labels.

All 767 gradient inks in the scene graph peak at cursor coordinate `x = 0.5`. In the 17-person pair table, `Clothes` is the unique universal vertex in the ring graph (`16/16` partners, 71 edges, 146 triangles), while `Voice` is the unique universal vertex in the kiss graph (`16/16` partners, 33 edges, 21 of 44 kisses).

Checking the rest of the archive yields clean nulls. Two of the 14 images are `860 × 480` re-encodes of the same screenshot at different JPEG quality levels, and the other game captures carry no hidden structure.

The 160-line waiting-station poem has irregular stanza lengths (`36` stanzas) and no acrostic, the 247-event session timeline spans 34.38 hours at natural session cadence, and the `17 × 59` half-hour posting matrix has `86.39%` of its variance in its leading singular vector, reflecting one shared activity curve.
