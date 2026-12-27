# Blueprint of `Wd.WaveBd` (packages W1-W7)

Target: `WaveBd`, `MLC/WdH.lean`, section 3, exact form. Statements: `notes-review/tests/BlueV.lean` (compiled). Sources: [W] = `DL-waves.md`, [Br] = `DL-bridge.md`, [Dep] = `DL-depth.md`, [W4] = `W4-blueprint.md`, [Ch] = `W4-check.md`.
**In Lean:** `crossing` (WvG), `far_arcs` (WvH), `loc_le` (WvI), and in `BlueV` the last step `waveBd_of : Series → Lem1 → WaveArcs → WaveBd`. **Everything else here is a statement with a hand proof.** No reader yet.

## 1. Answer
`WaveBd` is not refuted in any case; I found none that fails, also not `J = 0`, `J = l`, `l = 1`. For `b ≤ 1` it is empty, as `n (k+1) ≥ 2 n k`.

**The point that decides the design.** `J ≤ l` is arbitrary, so `p = n l / n (J-1)` has no bound in terms of `b`, but `A` depends on `b` only. So nothing with a constant `2^m`, `m = s p`, may be used, and the Wave Lemma cannot be used in the given tower. Three surfaces:
* `U m`: the curves and the series law live here.
* `D → U m`, at ONE time `m`: the annular cover of `U m ∖ f^{-M}(𝔅^{l-1})` at the bush of level `l-1`, filled in (`Snd`; from `Fl.fillExists`). No dynamics on it.
* `U'^k`: the tower with base `J' = l` over the bush `a` of level `l-1` in the plane (`Low`; from `tower_exists`). One step is `f^{n (l-1)}`; all periods are `≤ b, b², b³`, `M' = s n l / n (l-1) ≤ 4b² + 4b`. The Wave Lemma is proved here only.

[Dep, Lemma 5] takes a second TOWER over `𝕍`. That is not needed: `D` and `U'^{M'}` are both over `f^{-M}(V)`, so there is a holomorphic `D → U'^{M'}`, injective near the filled set (`lift_filled`), and `Pw.side_mono` gives `W(upstairs) ≤ W(downstairs)` for pairs of intervals without injectivity. For whole families of curves this direction would be false; it is used for pairs of intervals only (A1).

## 2. What was unchecked
1. **The bound `w_{l-1} + v`: proved, `Wv.loc_le`.** For all `J ≤ m + 1`, the width at a bush of level `m` in `U 0` is `≤ w_m + v` (and `≥ w_m / 2`). `J = 0` (base `K(f)`) and `J = l`, `m = l - 1` (the bush is the base) are not special.
2. **`Out`:** only `v = 1/g` for the filled cover at time 0 is used, through `loc_le`. In step 3 `v` occurs with `w'`: `w' + v ≤ 2 max (w + v) w'`.
3. **`A = 1 / (200 C₀)`**, `C₀` from `WaveArcs` (compiled). `C₀` is a bound for the coefficients of `8(ω₂ + 6M') + 4(ω₃ + 6M') + 2^{M'}(w + v) + 2·2^s (w' + v)`. The value in [Dep] is not needed.
4. **The trees.** `T* = K' ∩ f^{-M}(T)` in `D`. Of `Tree` only facts on `T` itself are used. For `T*`: `Side` passes to subsets of `f^{-M}(T)`. Compact, connected, full: not from `Tree`, but from the tower `U'`: step by step the preimage of a continuum that contains the critical value is connected (`conn_pre`),
   and full by the maximum principle; the critical orbit is in petals, so in `T` (`Tree`, sixth clause). `T ⊆ T*`: `T` is in the bush, and `f^{n k}(T) ⊆ T`; for the thin tree this needs `q ∣ s` ([Ch, R3]): true for `s₀`, and `s = 1` uses the fat tree only.
5. **[Ch, R1]** is `Words`, `Gap`, `GapEx`. **[Ch, R2]:** all statements take `Nst c (l+3)`; `Lvs` gives it.

**Two errors of mine that compiled and would have made statements empty** (both corrected): the two rays at `x_j` end at ONE point of the line over the flower, since their sector misses it, so a "gap" `a₂ < a₁` does not exist; and the sides `X j ε` exist for `j < s` only.
Test of the corrected angle statements (exact, 276 chains, 5648 marks, 39536 sides, 0 failures): the marks at time `s` go to those at time 0; the sides exist, are in their range, and have the class of the tree; `Words`. Not tested: everything that is not about angles.

**Indices.** `Nst.K k ∋ c`, `Kn ∋ 0`: `f^i (K k)` is the petal `i + 1` of the tower. So `i + 1 ≡ n (J-1) e`, and the bush is `a = i + 1`.

## 3. The statements

| | statement | proof |
|---|---|---|
| A0 | `far_arcs`, `crossing` | **done** |
| A1 | `PairMono` | `side_mono` for open intervals; curves that land at one given point have width 0 |
| A2 | `OverLe` ([W], Lemma 2) | at most `2^k` turns, so `2k` dyadic pairs of intervals; A1 and `far_arcs` for each |
| A3 | `Series` ([W], Lemma 4) | metric `|dφ|` on `Q`, plus `h ρ_Γ` near `∂Q` and outside. Independent of the rest |
| C1 | `LowEx` | `bush_chain_all`, `tower_exists`; the flower 0 is the one with the critical point `c₀` |
| C2 | `WaveLem` ([W], Theorem B) | section 4 |
| D1 | `SndEx` | `fillExists` |
| D2 | `EscW` | the lift of `𝐟^m` to the strips is a conformal isomorphism `T`, `T(z+1) = T z + d` (`FlO.strip_inv`), so `1/h₃ = |d| / h₀`; `|d| ≤ 2^{M'}`, since each `n (l-1)` steps meet the critical point once; `loc_le` for `h₀` |
| D3 | `IslW` | the same at the island; it stays in the petal of level `l`, so `|d| ≤ 2^s`; `loc_le` with `m = l + 1` |
| D4 | `OverW` | `D ∖ T* → U'^{M'} ∖ T'* → U'^0 ∖ T`; the second one is a covering of degree `2^{M'}`, so one turn upstairs is `2^{M'}` turns; A2 and C2 |
| E1 | `Words` | `h₀`, `h₁` increasing with disjoint images |
| E2 | `GapEx` | `f^{sP}` maps the rays at `x (s+1)` to those at `x 1`; the turn is fixed by the last crossing of a curve of the class with the rays: proof in `GapEx.md` (`Lifted.near` alone does not fix it) |
| E3 | `BaseLe` | `P e ∘ Φ` is injective, so the base meets no translate |
| E4 | `EndPos` | E1, `Pos` with `l = s₀ - 3`, `Behind`. Only the start of `γ''` is used, not `Good.left` |
| E5 | `Case1` | **done**: `Wr5.case1` (`MLC/Wr5K.lean`), section 5 |
| E6 | `Case2` | section 5 |
| F1 | `Lem1` ([Br], Lemma 1) | (W3) for `ι^m`; `k` with an end at distance `≤ 2` from a vertical side: width `≤ 6 ≤ δW`. Needs: the height of `Φ⁻¹` tends to 0 and 1 at the two sides, which `Rect` gives only along vertical lines |
| F2 | `WaveArcs` | the base has length `≤ 1` (E3), so it is in `[a₀ - 6, a₀ + 6]` (`s = s₀`, E4, E5) or beyond `a₀ ± 5` (`s = 1`, E6); then D2-D4 |
| F3 | `waveBd_of` | **done** |

E5 also needs `Obst`, `ObstSide`, `Separ`, `Island` of [W4] (WvD-WvF); C2 needs `WaveSide`.

## 4. The Wave Lemma
As in [W], section 4, in `U'`, `F' = f^{n (l-1)}`, `N = 2 n k / n (l-1)`. `Σ = S h` covers `U'^0 ∖ T`, `K = om h u v`; if `K < 5` there is nothing to prove.
* *Core* ([W], Lemma 3): in the rectangle of the pair, `{Re φ > 4}` is disjoint from its integer translates.
* *Vertical part:* the lift of a leaf by `ι^N` leaves `U'^N`: width `≤ 2^N W(U'^0 ∖ T) ≤ 2^N w`. Here `W(U'^0 ∖ T) ≤ W(U'^0 ∖ Y'^0)` is `Wd.ac_in`, and `W(U'^0 ∖ Y'^0) ≤ w` is `Cyc.width_level`.
* *Horizontal part:* `WaveSide` and `crossing` give two arcs over `X_a`, `X_b ⊂ I`; `f^N` maps both sides onto `I`, in different turns; A2 for the bad ones, and the metric `(ρ_a + ρ_b)/2` for the rest.

## 5. The two cases
`α` = `g` before the time `u`. Lift it to `D` from its start at the flower. If the lift is not complete it leaves every compact set, and contains a curve from `K'` to `∂D`: D2. Now let `α̂` be the full lift. Preimages of `S ⊆ f^i(K_l)` in `D` are one copy.

**Case 1 (done: `MLC/Wr5A.lean` - `Wr5K.lean`, `Wr5.case1`).** Everything is done in the strip of `D ∖ T*`; the strip of `D ∖ S` and its embedding, planned here before, are not needed.
(1) *One obstacle* (`pass`). Let `α̂` miss `S`. The complement of `S` and the first rays of its two sides is cut into the components that meet `Gs i j₁` and the others; by `Separ` (`no_pass`) `α̂` starts in the first part and ends in the second one. The points of `T*` in the two parts are disjoint relatively closed sets, so some part of `α̂` is an arc of `D ∖ T*` from one to the other. Near its two ends the arc is low in the strip.
Let `x`, `y` be its two ends on the line. If no mark of the two first rays lies between them, the arc can be closed up low in the strip without crossing a lift of these rays (`mark_off`), and its ends are in the same part. So there is such a mark `v`, and with it a mark `u` of the second ray of the same side, `u < v < u + 1` (`mark_side`). By `Side` no end is strictly between `u` and `v` (`end_side`, from `in_side`, `between`), and no end is `v` (`mark_end`). So the arc is over the side. It is at most one turn wide (`arc_le'`), since it does not meet its translate.
(2) *Assembly* (`stp`, `case1`). `Wy.lift_or`: the lift is complete, or a part of `α` is nontrivial for `E` (`esc_nt`). Then the four fat obstacles, each between the start and the end of `α̂`; then the thin ones at `q` and `2q`, between the hits of the fat neighbours; then the islands (`isl_step`).
In step 3 the first island that is met can be the one at `2q`; the curve is then read backwards from the island at `q`. So one family is enough, and `Case1` has the reversed curve.

**Case 2.** `α` avoids the flower, so also `S = f^i(P_0)`. Let `x = ξ₀ - a₀ ≥ 5`, `k = ⌈(x+1)/2⌉`. In the strip over the complement of the flower the lift of `α̂` starts at `x ≥ k + 1` and ends on the part of the island attached at a point `≤ k`. Between them is the side `X₂` of `S`.
*Two things to watch.* (a) That `α̂` ends on this part of the island uses `Good.left`; there can be infinitely many pieces, so it is a connectedness argument like `crossing`, not an induction. (b) That it is in the right turn uses the whole leaf: `γ''` ends over `J̃`, and the rest of `g` is trivial, so **`Good.right` is needed too**.

## 6. Order and size (sizes are guesses)
1. `Series` (300-500 lines), A1, A2 (300). Independent.
2. WvD-WvF: `Obst`, `WaveSide`, `ObstSide`, `Separ`, `Island`, `Behind` (1500-2500).
3. D1-D3, C1 (600-900). 4. C2 with the core (900-1500). 5. D4 (400-700). 6. E1-E4 (600-1000). 7. E5, E6 (1000-1800). 8. F1, F2 (600-900).

Least certain: E6 (a), (b); D4 (the marks upstairs and downstairs); the regularity of `Φ` in F1. **To be read first:** section 5, and the statements `Gap`, `Case1`, `Case2`, `OverW`.

**Corrections after the first cold reading (agent Wx).** (1) Marks run against the angles, so in `WaveLem`, `OverW`, `Ar` the mark of `I.2` is `u` and that of `I.1` is `v`; in E4 the integer of an access is minus the number of its word. (2) `Case1`, `Case2` assume that `X` is a `Side` of the obstacle (from `ObstSide`); range and `Onto` alone do not say this. (3) `Ar` allows the reversed curve: the two sides of an obstacle are passed in opposite directions. A1-A3 are proved: `MLC/WvJ.lean`, `MLC/WvK.lean`.
