# The proof of `∀ b, Wr.DLFib b` as one chain of statements

By af82…. **Statements only**, with quantifiers, place of the proof, and readers; then every joint, compared literally. All steps between (AL) and `PartB` are hand proofs; nothing of them is in Lean, except where a Lean name is given. Notes are in `notes-review/`. [Br] = `DL-bridge.md`, [W] = `DL-waves.md`, [Dep] = `DL-depth.md`, [Fr] = `DL-frame.md`, [PW] = `PartB-widths.md`, [B2] = `PartB-proof-2.md`, [PB] = `PartB-blueprint.md`, [2R] = `Second-readings.md`.

**Verdict.** The chain closes. I found no joint where a conclusion is weaker than the next hypothesis. Four joints need a sentence or a lemma that is written nowhere, or only in passing: **J2** (one (AL), not two), **J8** (existence of the annular cover), **J9** (the bush in Lean is the flower; periods are the levels), **J10** (`c'` satisfies the hypotheses of `c`). They are proved or repaired in section 3; J8 is a citation, not a proof.

## 1. Notation, fixed for the whole chain

* `f = f_c`, `G = G_c`, `V = {G < 1}`, `U_k = f^{-k}(V)`. **The same `V` everywhere** in 2.1-2.8.
* `E_b` = the `c ∈ M` that are infinitely renormalizable, all levels satellite, `P_{k+1} ≤ b P_k` for **all** `k ≥ 0`, `P_0 = 1`. No condition `c ∈ ∂M`.
* `𝔅^n = ⋃_{i ∈ ℤ/P_n} B^n_i`, `n ≥ 0`: `B^n_i` = the union of the `P_{n+1}/P_n` little filled Julia sets of level **`n+1`** in `K^n_i`; `0 ∈ B^n_0`. Always *filled* little sets; each `B^n_i` is a full continuum; those of one level are disjoint.
* `w_n` = `1/h`, `h` the height of the annular cover (circumference 1) of `V∖𝔅^n` at `B^n_0`. For an annulus `1/h` is the extremal width of the paths between its boundary circles.
* For `0 ≤ j < n` and a bush `B` of level `j`: `p = P_n/P_j`; `𝕍` = the annular cover of `V∖𝔅^j` at `B`, filled in at `B`; `𝕌^k, 𝐟^k, ι^k` as in [Br, 1], **one step `𝐟` = `f^{P_j}`**; `C = 𝔅^n ∩ B = C_0 ∪ … ∪ C_{p-1}`; `C_i^{(t)}` = the component of `(𝐟^t)⁻¹(C)` that contains `C_i`; `W_i(𝕍)` = width of the annular cover of `𝕍∖C` at `C_i`.

## 2. The chain

Readers: A = author; "second" = somebody else who redid the steps.

**2.1 (GR).** `∀ b ≥ 2 ∃ Δ(b) ∀ c ∈ E_b ∀ n ≥ 0 : w_n ≤ 2πΔ(b)ⁿ`.
*Proof:* [Fr, 2.1, 2.2]. *Readers:* `DL-frame-check.md` ("holds"), coordinator.

**2.2 (widths of one level).** `∀ c ∈ E_b ∀ n ≥ 0 ∀ i` : the annular cover of `V∖𝔅^n` at `B^n_i` has width in `[w_n/2, w_n]`.
*Proof:* upper bound [Br, (1.1), Correction]. Lower bound: only quoted, from [DL, (3.24)]; proof in J3 below. *Readers:* upper: A + second (`DL-bridge` author and `DL-waves-check.md`, R1). Lower: my proof, no reader.

**2.3 (widths in `𝕍`; [Dep, Lemma 2]).** `∀ c ∈ E_b, 0 ≤ j < n, B, i : w_n/2 ≤ W_i(𝕍) ≤ w_n + w_j`. Also `W(𝕍∖B) ≤ w_j`.
*Proof:* [Dep, Lemmas 1, 2]. *Readers:* `DL-depth-check.md` (its repair), [2R, 3].

**2.4 (maximum; [Dep, Lemma 3]).** Let `w_n ≥ 0`, `limsup w_n^{1/n} ≤ Δ`, `λ > max(1,Δ)`, `K₁ > w_0`, some `w_k ≥ K₁`. Then `∃ n ≥ 1`, `K := w_n ≥ K₁`, `w_k ≤ K` for `k < n`, `w_{n+i} ≤ λ^i K` for `i ≥ 1`.
*Readers:* [2R, 3].

**2.5 ([KL, 3.1.4], form with `Z'`).** `∀ p, d, ξ, D ≥ d ∃ K(p,D,ξ)`: for `f : U → V` a branched cover of disks of degree `D`, disjoint hulls `B_1..B_p ⊂ V` that contain all critical values, `Λ_i` a component of `f⁻¹(B_i)`, `deg(f|Λ_i) ≤ d`, `Z'` = sum of the widths of the annular covers of `V∖⋃B` at the `B_i`, `Y = ΣW(U,Λ_i)`, `X = W(V,⋃B_i)`: if `Z' ≤ ξY`, `Y > K(p,D,ξ)`, then `Y ≤ 2ξd²X`.
*Proof:* published; form with `Z'`: `DL-depth-check.md`, section 2. *Readers:* two for `Z'`; the paper was read by a68c….

**2.6 (no escape; [Dep, Lemma 4]).** `∀ T ∈ ℕ, δ₁ ∈ (0,1)`; `p₀ := 12·4^{T+1}/δ₁²`. `∀ p ≥ p₀ ∃ K(p,T,δ₁) ∀ c ∈ E_b, 0 ≤ j < n` with `P_n/P_j = p`, `B` of level `j`: if `w_j ≤ w_n` and `w_n ≥ K(p,T,δ₁)`, then for all `i` the paths in `𝕌^{Tp}` from `C_i^{(Tp)}` to `∂𝕌^{Tp}` have width `< δ₁w_n`.
*Readers:* `DL-depth-check.md` (first version), [2R, 3] (present version).

**2.7 (AL).** `∀ b ≥ 2, δ ∈ (0,1)`, with `T = 4b²+157b+3`, `δ₁ = δ²/(1600b²2^{4b+4})`: `∀ m ∃ K₀(b,δ,m) ∀ c ∈ E_b, n ≥ 1, j = max(n-m,0)`, `B` of level `j`, `K ≥ K₀`, **with `p ≥ 100` or `j = 0`**: if
(i) `K/2 ≤ W_i(𝕍) ≤ 2K ∀ i`; (ii) the paths of 2.6 have width `≤ δ₁K ∀ i`; (iii) `W(𝕍∖B) ≤ K`;
then there are a flower of level `n-1` in `B` and two neighbouring flowers `C_a, C_{a'}` of level `n` in it, such that the canonical rectangle `R` in `𝕍∖C` of the arc through their common centre has `W(R) ≥ K/6`, and there is a set `𝒢` of leaves of `R`, `W(𝒢) ≥ (1-δ)W(R)`, so that for `s = 1` **and** `s = s₀` each `γ ∈ 𝒢` lifts fully by `ι^{sp}` and the lift is `α_a # γ'' # α_{a'}`: `γ''` a path of `𝕌^{sp}∖(𝐟^{sp})⁻¹(C)` from `C_a^{(sp)}` to `C_{a'}^{(sp)}` in the class of the periodic lift of `R`; all components of `α_a∖C_a^{(sp)}`, `α_{a'}∖C_{a'}^{(sp)}` trivial. (`s₀` = the least multiple of `q = P_{n+1}/P_n` that is `≥ 3q+5`.)
*Proof:* `AL-proof.md`. *Readers:* its section 11; summary in section 4 here.

**2.8 (waves).** (a) Wave Lemma [W, Theorem B]; series law [W, Lemma 4]; crossing [W, Lemma 5]; combinatorics [W, 2]. (b) **[Br, Theorem A′], in the form [Dep, Lemma 5]:** `∀ b ≥ 2, 0 < δ < 1/8`, `C_δ := 2^{-6b³}/(2δ) - 1`. `∀ c ∈ E_b, 0 ≤ j < n, B`: if `R, 𝒢` have the properties in the conclusion of 2.7 (for this `δ`, without the bound `K/6`) and `W(R) ≥ 6/δ`, then `max(w_{n-1} + w_j, w_{n+1}) ≥ C_δ W(R)`.
*Readers:* [W, 1-5, 7], [Br, 1-3]: `DL-waves-check.md`, `DL-bridge-check.md`. [W, 2], new parts: [2R, 1], with repairs W1-W5. Changes in Lemma 5: `DL-depth-check.md`, section 4. [W, (2.2), (2.3), (2.5), (2.8)]: only `DL-waves-check.md`.

**2.9 (bounded widths; [Dep, Prop. 6]).** `∀ b ≥ 2 ∃ K₁(b) ∀ c ∈ E_b ∀ n ≥ 0 : w_n < K₁(b)`.
*Proof:* 2.1-2.8. *Readers:* `DL-depth-check.md`, [2R, 3]; the present joint with 2.7: here.

**2.10 (`BddW`).** `∀ b ∀ c ∈ M : SatFrom 0 c → FeigType (renPeriods c) b → BddW c`, where in Lean ([PB, 6], compiled)
`BddW c := ∃ K, ∀ p ∈ renPeriods c, ∃ w ≤ K, WidthAt (Vg c) (Lit c p) (Bu c p) w`; `WidthAt V 𝒦 B w := ∃ h P, Height.AnnularCover V 𝒦 B h P ∧ w = 1/h`; `Lit c p = ⋃_{i<p} f^i(Tun.Kn c p)`; `Bu c p` = its component at `0`; `Vg c = {G_c < 1}`.
*Proof:* 2.9 and J7-J9. *Readers:* none (written here).

**2.11 (`PartB'`).** `∀ b ∀ c, c' ∈ M`, both in `∂M` : `SatFrom 0 c → FeigType (renPeriods c) b → SameCopies c c' → BddW c → BddW c' → c' = c`.
*Proof:* [PW] (Theorem B′) with [B2, 4.1, 4.2, 5-7]; for Lean [PB, 2-8]. *Readers:* [B2]: [PW, 7]. [PW]: `PartB-widths-check.md`. [PB, 2]: `PartB-blueprint-check.md`. [PB, 8.6]: [2R, 2]. Its links, by package: section 4.

**2.12 (`PartB`).** `∀ b : (∀ c ∈ M : SatFrom 0 c → FeigType (renPeriods c) b → BddW c) → Wr.DLFib b`; `Wr.DLFib b := ∀ c c' : M, SatFrom 0 c → FeigType (renPeriods c) b → SameCopies c c' → c' = c` (`MLC/WrC.lean`).
*Proof:* 2.11 and [B2, 1.2 (a), (b)]; package B15. *Readers:* [PW, 7]; see J10.

**2.13 (top).** `mlc_of_rigid : (∀ b, Wr.DLFib b) → LocallyConnectedSpace M`. **Lean, proved**, `MLC/LyTop2.lean`. (`mlc_one_bound`: one `b` is enough.)

## 3. The joints

**J1. 2.1 → 2.4.** Same `w_n`, same `V = {G < 1}`, all `c ∈ E_b`, `n ≥ 0`. `limsup w_n^{1/n} ≤ Δ(b)`: from `(2πΔⁿ)^{1/n}`. `K₁ > w_0`: `w_0 ≤ 2π < 7`, since `B^0 ⊂ K(f)`. The bush at which `w_n` is measured is that of `0` in both. ✓.

**J2. 2.7 was not the (AL) of [Dep, 4].** *Done since: [Dep, 4] now has the statement 2.7, and [Dep, Prop. 6] uses it (`K/6`, `C_δ/6 > max(2,λ)`, `K₁ ≥ 36/δ`).* The differences were:

| | [Dep, 4] | `AL-proof.md` | effect |
|---|---|---|---|
| range of `p` | none | `p ≥ 100` or `j = 0` | 2.9 uses only: `n ≥ m`, then `p ≥ 2^m ≥ p₀ ≥ 100`; or `n < m`, then `j = 0`. ✓ |
| hypothesis (iv) (`w_n = K`, `w_k ≤ K`, growth) | yes | not used | stronger statement ✓ |
| `W(R)` | `≥ K/20` | `≥ K/6` | stronger ✓ |
| `T, δ₁` | exist, depend on `b, δ`; `T ≥ 10b` | explicit, `T > 10b`; `T` does not depend on `δ` | ✓. `T ≥ s₀` is needed for lifts at time `s₀p`: `s₀ ≤ 4b+4` ✓ |
| index in the conclusion | `C_a^{(s)}` | `C_a^{(sp)}` | notation. In [Br] and [W] `B_a^{(s)}` counts steps of `f^{P_n}`; here steps of `f^{P_j}`; `sP_n = (sp)P_j` ✓ |

The strict and non-strict inequalities of 2.6 and (ii) fit.

**J3. 2.2, 2.3 → (i), (iii).** With `K = w_n` and `w_j ≤ K` (2.4, `j < n`): `K/2 ≤ W_i(𝕍) ≤ 2K`, `W(𝕍∖B) ≤ w_j ≤ K` ✓, for every `B` of level `j` and every `i`.
The lower bound uses `W_i(V) ≥ w_n/2`, which [Dep] states without proof. *Proof.* Let `0 ≤ i < P_n`, `Y` the component of `f^{-i}(𝔅^n)` that contains `B^n_0`. For `i = 0` nothing is to show. For `i ≥ 1` `f^i : Y → B^n_i` has degree 2: the sets `f^l(Y)`, `0 ≤ l < i`, lie in `K^n_l`, and only the first contains `0`. So the annular cover of `U_i∖f^{-i}(𝔅^n)` at `Y` covers that of `V∖𝔅^n` at `B^n_i` twice, and has width `2W_i(V)`. A loop around `Y` is in `V∖𝔅^n` homotopic to one around `B^n_0`, since `Y ⊂ K^n_0` contains no other bush of level `n`. So the inclusion `U_i∖f^{-i}(𝔅^n) ⊂ V∖𝔅^n` lifts to a map of degree 1 of the annular covers, and by Schwarz `w_n ≤ 2W_i(V)`. ∎

**J4. 2.5 → 2.6 → (ii).** Same family (paths from `C_i^{(Tp)}` to `∂𝕌^{Tp}` in `𝕌^{Tp}`), same `T`, same `δ₁`, all `i` ✓. The hulls `C_i` are whole filled flowers, disjoint, with more than one point; the critical values of all `𝐟^t` are in `C` ✓. `Y ≥ pδ₁K` must exceed `K(p, 2^{(T+1)p}, 2/δ₁)`: included in "`w_n ≥ K(p,T,δ₁)`" ✓. For `n < m` 2.6 is not used: `j = 0`, `𝕌^{Tp} = U_{Tp}`, width `≤ 2^{Tp}·2π`, `p = P_n ≤ b^m` ✓.

**J5. 2.7 → 2.8.** The same surface `𝕍∖C`; the same `R`: in both the canonical rectangle, width `Ŵ - 2`, without the two 1-buffers ([Br, (H1)], `AL-proof.md`, 2) ✓. "`𝒢` a set of leaves, `W(𝒢) ≥ (1-δ)W(R)`" is (H2): in (AL) `W` is the mass; for leaves of a rectangle it is equal to the width ✓. Full lift by `ι^{sp}` is (H3) ✓. (H4′) asks for trivial components of `α_a` only ✓. The class of `γ''` is that of the periodic lift, not "contained in `R^{(s)}`": this is what (H4′), as opposed to (H4) of [W], allows ✓. One `𝒢` for both `s`: needed, because the case (`s = 1` or `s = s₀`) is chosen after `R` ✓. "Neighbouring" and "flower of level `n-1`" agree ✓. (AL) allows `δ < 1`, 2.8 needs `δ < 1/8` ✓. `W(R) ≥ K/6 ≥ 6/δ`: `K₁ ≥ 36/δ` ✓.
*Obstacles.* 2.8 uses three systems: `C` (level `n`), `𝔅^{n-1} ∩ B` (for `𝕍'`), `𝔅^{n+1} ∩ B` (for the petals): all are full systems of disjoint bushes ✓. The level 1, 2, 3 objects of [W] are little sets of level `n`, `n+1`, `n+2` of `f`; these exist, since `c ∈ E_b` ✓.
*A trap that is avoided:* [Br, Theorem A′] itself has the conclusion `max(w_{n-1}, w_{n+1}) ≥ C_δK` for rectangles **in `V`**. For rectangles in `𝕍` it must be quoted in the form of 2.8, with `w_{n-1} + w_j`.

**J6. 2.8 → 2.9.** `C_δ/6 > max(2,λ)`. `w_{n-1} + w_j ≤ 2K` (both levels are `< n`) and `w_{n+1} ≤ λK` contradict `C_δW(R) > max(2,λ)K` ✓. *Order of the constants:* `b → Δ → λ → δ → (T, δ₁) → p₀ → m → K₁ ≥ max(7, 36/δ, K₀(b,δ,m), K(p,T,δ₁) for p ≤ b^m, 2π2^{Tb^m}/δ₁)`. None depends on `c` or `n` ✓. 2.7 is used with `n ≥ 1` ✓ (2.4).

**J7. `E_b` and the Lean hypotheses.** `SatFrom 0 c ∧ FeigType (renPeriods c) b ⟺ c ∈ E_b`, for `b ≥ 2`. `FeigType R b := ∀ m ∈ insert 1 R, ∃ m' ∈ R, m < m' ∧ m' ≤ b·m`. (⇒) `R` is infinite, so `c` is infinitely renormalizable, although `DLFib` does not say it. `R = {P_1 < P_2 < …}` (J9), so the next element is `≤ m' ≤ bP_k`, for `k = 0` too, since `1` is inserted ✓. **For `b ≤ 1` `FeigType` is false for every `R`** (`m = 1`), so `DLFib 0`, `DLFib 1` hold trivially, and "`b ≥ 2`" in 2.1-2.9 loses nothing ✓. Interior points of `M` are in `E_b` too; 2.1-2.9 never use `c ∈ ∂M` ✓ (2.1 uses that `E_b`, not `E_b ∩ ∂M`, is compact).

**J8. 2.9 → 2.10: the cover exists. Not in any package.** `BddW` asserts `∃ h P, Height.AnnularCover …`; 2.9 speaks of `w_n` as given. Needed: *for `𝒦 ⊂ V` compact with finitely many components, all full and not points, `V` a bounded simply connected domain, `B` a component: there are `h > 0` and `P` with `AnnularCover V 𝒦 B h P`.* Standard: the cover of `V∖𝒦` that belongs to the loop around `B`; it is an annulus of finite modulus because the loop is hyperbolic. If `𝒦 = B` (`n = 0`), it is `V∖B` itself. In the library covers of this kind are a hypothesis (`FunnelFacts` gives the others in a cycle from a given one; `FillExists` in `Bounds-blueprint.md` assumes `P`); **Now proved in Lean:** `Pw.exists_annular`, `Pw.exists_annular_family` (`MLC/PwE.lean`), for `V` open, connected and bounded, without open hypotheses.
*Normalization:* strip `0 < Im z < h`, translation `z ↦ z+1`, `w = 1/h`: the same as in section 1 ✓. `Gr` in Lean is `lim 2^{-j} log max(1,|f^j|)`, so `G∘f = 2G`, and `V∖K(f)` has width `2π` ✓.

**J9. 2.9 → 2.10: periods and bushes.** (a) `renPeriods c = {P_k : k ≥ 1}`: `Lit.ren_copy`, `level_mem` (Lean) ✓; `1 ∉ renPeriods c`, as `Renorm` asks `1 < p`. So `p = P_{n+1}` ↔ `w_n`, `n ≥ 0`, and `BddW` contains the bound for `w_0` ✓. (b) `Lit c P_{n+1} = 𝔅^n` as sets ✓ by definition. (c) `Bu c P_{n+1} = B^n_0`: the flowers `B^n_i` are finitely many disjoint compact connected sets, so they are the components. That they are connected and disjoint is (J1) of `AL-proof.md`, 3.1, for the levels `n` and `n+1`: two sets of level `n+1` in different `K^n_i, K^n_l` could meet only in the `β`-point of `K^n_i`, which is in no set of level `n+1`: it has period `P_{n-1}`, so it would be in two of them and be their `β`-point, which has period `P_n`. Package B7 has this ("reader"). It is needed on the side of the bounds as well.

**J10. 2.10, 2.11 → 2.12.** Let `c ≠ c'` as in `DLFib b`, `F` = the intersection of the copies around `c`. [B2, 1.2] gives `d ≠ d'` in `∂F ⊂ ∂M`. To apply 2.11 to `d, d'` one needs: `SatFrom 0 d`, `FeigType (renPeriods d) b`, `SameCopies d d'`, `BddW d`, `BddW d'`. The last two come from the hypothesis of 2.12, which is for **all** `c ∈ M` — after the first two are known for `d` **and** `d'`. *They follow from:* `d ∈ F` ⟹ `d` and `c` are in the same copies. *Proof.* `d` is in every copy around `c`. Let `C'` be a copy of period `n` around `d`. `c` has a copy `C` of period `≥ n`, and `d ∈ C ∩ C'`; by `Tun.Nest` (proved, `Tn.nest`) `C ⊂ C'`, so `c ∈ C'`. ∎ (Or by itineraries: `sameCopies_iff`, Lean.) So `renPeriods d = renPeriods c`, by `ren_copy` ✓. Without "`SameCopies` is symmetric for infinitely renormalizable `c`" the step would be a gap: `SatFrom 0 d` speaks of all copies around `d`.
`F` is compact and connected: the copies are continuous images of `M` (`Tuned.img`) and nested ✓. `∂F` has two points if `F` has ✓.

**J11. 2.10 → 2.11: which hypothesis Part B uses.** [PW] assumes `W(c)`: `w_n ≤ K` for `n ≥ 1`; `BddW` is stronger ✓. `K` may depend on `c, c'`; 2.9 gives more ✓. [PW, 3] works with **all** bushes of a level: by 2.2 their widths are `≤ w_n` ✓. [PW] measures in `ℂ∖𝔅^n`, 2.9 in `V∖𝔅^n`: `V ⊂ ℂ`, so the annular cover for `V` maps into that for `ℂ`, and widths for `ℂ` are smaller ✓. [PB] uses `V`; one of the two should be fixed. [PW] needs lower bounds for heights, `h ≥ 1/K`, only ✓; the upper bounds for `h` come from its own 2(b), with constants that depend on `c` for `n = 0` (allowed).
"There is a width" against "for the width": with `∃ w ≤ K` the hypothesis is usable, as the cover is given with it. If a proof has another cover of the same end, one needs that `h` is unique (conformal invariance of the modulus); [PB, 3] avoids it by taking the given `P`.
*No interior:* [PW, 2, 7] uses `int K(f_c) = ∅` for `c, c' ∈ ∂M`: `Pc.no_interior_ren` (Lean) ✓. 2.1-2.9 do not use it.

**J12. 2.12 → 2.13.** `mlc_of_rigid` takes `∀ b, Wr.DLFib b`; 2.12 with 2.10 gives it for each `b` ✓. Same definition (`MLC/WrC.lean`) ✓. No other hypothesis.

## 4. Statements with one reader or none

"None" = only the author. Order: importance for the chain.

| statement | place | readers |
|---|---|---|
| no centre in a strip; (J5); the rest of (J1), (J2) | `AL-proof.md`, 3.1 | cold referee (`AL-check-4.md`), no error. In Lean: `MLC/RgA.lean`-`RgI.lean` |
| 3.2, step (2) and `Ω_1`, in the new form | `AL-proof.md`, 3.2 | cold referee; coordinator. In Lean in the form `Rg.nestAng`, `Rg.nestEx` |
| (S3), (S4) of Theorem T | `AL-proof.md`, 7 | coordinator only |
| 6.3, 6.3′ in the present wording | `AL-proof.md`, 6 | coordinator only; earlier wording a657… |
| 5, 8-10 with threshold 5 and the present `T` | `AL-proof.md` | a694…, in the earlier wording (threshold 1); (LA) for 9.2, 10.1: a68c… |
| cover exists (J8) | `Pw.exists_annular`, `MLC/PwE.lean` | Lean |
| `W_i(V) ≥ w_n/2`; 2.10 | here, J3, J7 | **none** |
| periods = levels, bushes = flowers (J9); `SameCopies` symmetric (J10) | `Ck.periods_eq`; `Rg.bsh_comp`, `Rg.bu_eq`; `Rg.same_symm`, `Rg.same_periods`, `Rg.same_feig`, `Rg.same_satFrom` | Lean |
| repairs W1-W5 in [W, 2] | [2R, 1] | **none**. Most important: W5, (2.0′) for `E` = the tree |
| repairs P1 (collar radius), P2 (start of the isotopy) in [PB, 8.6] | [2R, 2] | **none**; P1 changes the statement `PieceQc` |
| (2.0), (2.0′), (2.0″), (2.4), (2.7), (6.3) | [W, 2, 6] | one ([2R]) |
| Lemma 5 in `𝕍` | [Dep, 5] | one (`DL-depth-check.md`) |
| 2.4, 2.6, 2.9 in the present version | [Dep] | one ([2R]) |
| Lemma L, marks, rounds | [PW, 4] | two (repair by the reader, checked by the author) |
| 3.2-3.7, 5 | [PW] | one (`PartB-widths-check.md`) |
| B7 (bushes, accesses, recursion), B8, B9, B10, B13, B14 | [PB, 4] | hand proofs in [PW], [B2] with one reader; the *forms for Lean* have **none** |
| B4, lemma by lemma | [PB, 7] | **none**, except the parts that were taken from `PartB-blueprint-check.md` |
| B12 except 8.6 | [PB, 8] | **none** |
| (GR) | [Fr, 2] | two |

Outside the chain, not needed: [Fr, 3-5], [Br, 4, 5], `ClaimA-*`, `DL-width.md`, (R4) in the uniform form.

## 5. What rests on literature that nobody here proved

[KL, 3.1.4] (read by a68c…); the facts on canonical arc diagrams (CD) and (Jas 3.2) (`AL-proof.md`, 2; a Lean proof of (CD) is reported in `AL-blueprint-A.md`); measurable Riemann mapping, Koebe, Grötzsch, uniformization of plane domains (Lean where named in the blueprints); [Mil00b, 1.2, 2.3(3), 2.7] for (J1) (the parts used in the library are proved there). No use of [DL, Theorem A, Theorem B, Theorem 4.1, Lemma 2.2].
