module

public import AbcConjecture.Foundations.Tiling.PowerParts.Defs
public import AbcConjecture.Foundations.Tiling.DefectBound
import AbcConjecture.Foundations.Tiling.PowerParts.AffineBound
import AbcConjecture.Foundations.Tiling.PowerParts.RowSums

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
open PowerParts
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I : Finset Bit} {E : Finset ℝ}

set_option linter.unusedSectionVars false

omit [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] in
theorem tileWt_eq (s : Sys Bit ρ κ) (j : ℕ) : tileWt s I E j = fun v a => idxWt s I E j v a.1 := by
  funext v ⟨a, _⟩
  rcases v with (_ | _) | _ <;> rcases a with _ | _ <;> rfl

theorem tile_ne_zero [Nonempty ρ] {s : Sys Bit ρ κ} {Q : LeveledPartitionParty Bit → Prop} (hs : s.Valid Q) {j : ℕ} (hj : #I ≤ j) :
    tile s I E j ≠ 0 := by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  obtain ⟨ω⟩ := Words.nonempty hj
  refine Function.ne_iff.2 ⟨tileLetters s I E j r i ω, ?_⟩
  simp [tile_letters, hi]

theorem tile_integral (s : Sys Bit ρ κ) (j : ℕ) : Integral (tile s I E j) := integral_tile

theorem tilePart_counts {s : Sys Bit ρ κ} {j n : ℕ} {τ} (h : tilePart s I E j n τ ≠ 0) :
    ∑ i, colCount τ i = n ∧ ∑ r, rowCount τ r = n := by
  obtain ⟨r, i, -, ho⟩ := exists_occurs h
  exact ⟨ho.col ▸ sum_cnt i, ho.row ▸ sum_cnt r⟩

private def levelBound (E : Finset ℝ) : ℝ := ∑ e ∈ E, |e|

private theorem levelBound_nonneg (E : Finset ℝ) : 0 ≤ levelBound E := sum_nonneg fun _ _ => abs_nonneg _

private theorem le_levelBound {e : ℝ} (he : e ∈ E) : e ≤ levelBound E :=
  (le_abs_self e).trans (single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he)

theorem V1_tilePlace (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), 0 ≤ L →
    L ≤ Flat.V1 (tilePlace E j L) ∧ Flat.V1 (tilePlace E j L) ≤ L + K * wd j := by
  refine ⟨Real.pi * levelBound E, fun j L hL => ?_⟩
  have hd : dist (0 : E2) !₂[0, L] = L := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hL]
  have hb := (Set.finite_range (tilePlace E j L)).isBounded
  have hδ : 0 ≤ levelBound E * wd j := mul_nonneg (levelBound_nonneg E) (wd_pos j).le
  rw [V1_eq_halfPerimeter]
  refine ⟨hd.ge.trans (dist_le_halfPerimeter hb ⟨.inl false, rfl⟩ ⟨.inl true, rfl⟩), ?_⟩
  have h := firstIntrinsicVolume_le_add_pi_mul_of_dist_le (K := Set.range (tilePlace E j L)) (Set.finite_range ![(0 : E2), !₂[0, L]]).isBounded hδ ?_
  · rwa [← V1_eq_halfPerimeter ![(0 : E2), !₂[0, L]], V1_pair, hd, ← mul_assoc] at h
  rintro _ ⟨(_ | _) | e, rfl⟩
  · exact ⟨0, ⟨0, rfl⟩, by simpa [tilePlace] using hδ⟩
  · exact ⟨_, ⟨1, rfl⟩, by simpa [tilePlace] using hδ⟩
  · have he : 0 ≤ e * wd j := mul_nonneg (hE e e.2).le (wd_pos j).le
    refine ⟨0, ⟨0, rfl⟩, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_levelBound e.2) (wd_pos j).le)⟩
    simp [tilePlace, EuclideanSpace.norm_eq, Real.sqrt_sq he]

section bounds
variable {s : Sys Bit ρ κ} {j n : ℕ} {τ : TileParty E → κ ⊕ ρ → ℕ}

private theorem chainTile (hs : s.Valid (Local I E)) (hn : 0 < n) (h : tilePart s I E j n τ ≠ 0) :
    ChainTile (tilePart s I E j n τ) (fun e : E => e * wd j) (levelBound E * wd j)
      (letterStabilizer (tilePart s I E j n τ)) (letterStabilizerLegAction _) := by
  obtain ⟨-, ⟨i⟩, -⟩ := nonempty_of_ne_zero hn h
  exact chainTile_tilePart (fun c => (hs.1 c).2.1.mono) (levelBound_nonneg E)
    (fun e he => ⟨((hs.1 i).2.2.1 e he).le, le_levelBound he⟩) h

private theorem in_le_out (hn : 0 < n) (h : tilePart s I E j n τ ≠ 0) : legLog (tilePart s I E j n τ) (.inl false) ≤
    legLog (tilePart s I E j n τ) (.inl true) + n * Real.log (Fintype.card κ) :=
  (legLog_o_le hn h).trans (add_le_add_left (le_legLog_t h) _)

private def sqConst (ρ κ : Type) [Fintype ρ] [Fintype κ] (I : Finset Bit) (E : Finset ℝ) : ℝ :=
  levelBound E ^ 2 * (2 * (Real.log (Fintype.card (Cube I)) + Real.log (Fintype.card ρ) + Real.log (Fintype.card κ)))

private theorem sqConst_nonneg : 0 ≤ sqConst ρ κ I E := by
  unfold sqConst
  positivity

private theorem legLog_mul_sq_le (hn : 0 < n) (h : tilePart s I E j n τ ≠ 0) (b : Bool) :
    legLog (tilePart s I E j n τ) (.inl b) * (levelBound E * wd j) ^ 2 ≤ sqConst ρ κ I E * n := by
  have hρ : 0 ≤ Real.log (Fintype.card ρ) := Real.log_natCast_nonneg _
  have hκ : 0 ≤ Real.log (Fintype.card κ) := Real.log_natCast_nonneg _
  have h1 : legLog (tilePart s I E j n τ) (.inl b) ≤
      n * (Lam I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) := by
    rcases b with _ | _
    · linarith [legLog_o_le hn h, mul_nonneg n.cast_nonneg hρ]
    · linarith [legLog_t_le_log hn h, mul_nonneg n.cast_nonneg hκ]
  have h2 : (Lam I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) * wd j ^ 2 ≤
      2 * (Real.log (Fintype.card (Cube I)) + Real.log (Fintype.card ρ) + Real.log (Fintype.card κ)) := by
    linarith [Lam_mul_wd_sq I j, mul_le_mul_of_nonneg_left (wd_sq_le j) (add_nonneg hρ hκ)]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg n.cast_nonneg (sq_nonneg (levelBound E)))
  rw [sqConst]
  linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (levelBound E * wd j))]

private theorem latArea_tilePart_le (hs : s.Valid (Local I E)) (hn : 0 < n) (h : tilePart s I E j n τ ≠ 0) :
    latArea (tilePart s I E j n τ) (fun e : E => e * wd j) ≤
      ∑ c, colCount τ c * latWt (s.x c) I j + levelBound E * Real.log (Fintype.card κ) * n :=
  latArea_le (fun c => (hs.1 c).2.1) (levelBound_nonneg E) (fun _ => le_levelBound) hn h

private theorem thick_tilePart (hs : s.Valid (Local I E)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (j n : ℕ) (L D f : ℝ) τ, 2 ≤ L → 0 < n →
    0 ≤ D → tilePart s I E j n τ ≠ 0 →
    n * L * (Lam I j + Real.log (Fintype.card ρ)) + ∑ i, colCount τ i * latWt (s.x i) I j - D ≤ f →
    Thick (tilePart s I E j n τ) (tilePlace E j L) (f - 1)
      (legLog (tilePart s I E j n τ) (.inl true) - K * (D + n) / L) := by
  set c := Real.log (Fintype.card κ)
  have hc : 0 ≤ c := Real.log_natCast_nonneg _
  have hMc : 0 ≤ levelBound E * c := mul_nonneg (levelBound_nonneg E) hc
  have hq := sqConst_nonneg (ρ := ρ) (κ := κ) (I := I) (E := E)
  refine ⟨4 * (1 + (levelBound E * c + c + sqConst ρ κ I E)), by positivity, fun j n L D f τ hL hn hD h hf => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hth := (chainTile hs hn h).thick (D := D + levelBound E * c * n + 1) hL (by positivity) (by positivity)
    (in_le_out hn h) (legLog_mul_sq_le hn h)
  rw [← tilePlace_eq] at hth
  intro G hG A _ _ _ k
  have hout := mul_le_mul_of_nonneg_left (legLog_t_le_log hn h) (by linarith : 0 ≤ L)
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) (V1_nonneg k)) _)
    (hth G (by linarith [latArea_tilePart_le hs hn h]) A k)
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  linarith [mul_nonneg hD (add_nonneg (add_nonneg hMc hc) hq)]

end bounds

theorem tilePart_le {s : Sys Bit ρ κ} (hs : s.Valid (Local I E)) : ∃ K : ℝ, ∀ (G : Flat) (j n : ℕ) (L : ℝ) τ,
    #I ≤ j → 1 ≤ L → 0 < n → tilePart s I E j n τ ≠ 0 →
    G.val (at' (tilePart s I E j n τ) (tilePlace E j L)) ≤
      n * L * (Lam I j + ∑ r, Real.negMulLog (rowCount τ r / n)) +
        ∑ i, colCount τ i * latWt (s.x i) I j + K * n := by
  refine ⟨Real.log (Fintype.card κ) + levelBound E * Real.log (Fintype.card κ) + sqConst ρ κ I E / 4,
    fun G j n L τ _ hL hn h => ?_⟩
  rw [tilePlace_eq]
  linarith [(chainTile hs hn h).le_out G hL, in_le_out hn h, latArea_tilePart_le hs hn h,
    legLog_mul_sq_le hn h false, mul_le_mul_of_nonneg_left (legLog_t_le_ent hn h) (zero_le_one.trans hL)]

open Classical in
private theorem deficit_legLog (C : LiouvilleClass) {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type}
    [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) {y : Bool ⊕ E → E2} {j h : ℝ}
    (hj : 0 ≤ j) (hy : 0 < Flat.V1 y) (hth : Thick T y (C.F.val (at' T y) - 1) (legLog T (.inl true) - j))
    (hh : ∀ a (W : Finset (∀ v, X v)), (∀ x ∈ W, x (.inl true) = a) → ∑ x ∈ W, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (at' T y) - decompositionValueHat C.F.toPFun ℓ (Flat.V1 y) T y) ≤ h + j :=
  sum_log_mul_val_sub_cHat_le C hT h0 y (.inl true) {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a} (fun x hx => by simpa using ⟨x, hx, rfl⟩)
    one_pos hj le_rfl hy hth (fun a => hh a _ (by simp)) S hS

theorem tilePart_deficit (C : LiouvilleClass) {s : Sys Bit ρ κ} (hs : s.Valid (Local I E)) :
    ∃ K : ℝ, ∀ (j n : ℕ) (L D : ℝ) τ, #I ≤ j → 2 ≤ L → 0 < n → 0 ≤ D → tilePart s I E j n τ ≠ 0 →
      n * L * (Lam I j + Real.log (Fintype.card ρ)) + ∑ i, colCount τ i * latWt (s.x i) I j - D ≤
        C.F.val (at' (tilePart s I E j n τ) (tilePlace E j L)) →
      ∃ π : ρ → κ → ℕ, (∀ r i, s.v r i = 0 → π r i = 0) ∧ (∀ r, ∑ i, π r i = rowCount τ r) ∧
        (∀ i, ∑ r, π r i = colCount τ i) ∧ ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) →
        ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (at' (tilePart s I E j n τ) (tilePlace E j L)) -
          decompositionValueHat C.F.toPFun ℓ (Flat.V1 (tilePlace E j L)) (tilePart s I E j n τ) (tilePlace E j L)) ≤
        n * (∑ r, ∑ i, (π r i / n * Real.log |(s.v r i : ℝ)| + Real.negMulLog (π r i / n)) -
          ∑ r, Real.negMulLog (rowCount τ r / n)) + K * Real.log (n + 1) + K * (D + n) / L := by
  obtain ⟨K, hK, hth⟩ := thick_tilePart hs
  refine ⟨K + Fintype.card ρ * Fintype.card κ, fun j n L D τ _ hL hn hD h hf => ?_⟩
  obtain ⟨r, i, ho, hrow⟩ := exists_joint_bound hn h
  have hν (a : ρ) : ∑ c, joint r i a c = rowCount τ a := (sum_joint_row r i a).trans (congrFun ho.row a)
  refine ⟨joint r i, fun a c h0 => joint_eq_zero_iff.2 fun k ha hc => ho.ne k (by rw [ha, hc, h0]), hν,
    fun c => (sum_joint_col r i c).trans (congrFun ho.col c), fun S hS => ?_⟩
  obtain ⟨-, ⟨c⟩, -⟩ := nonempty_of_ne_zero hn h
  obtain ⟨_, hV⟩ := V1_tilePlace (hs.1 c).2.2.1
  have hL0 : 0 < L := by linarith
  have hA := deficit_legLog C integral_tilePart h (by positivity) (hL0.trans_le (hV j L hL0.le).1)
    (hth j n L D _ τ hL hn hD h hf) hrow S hS
  have hlog : 0 ≤ K * Real.log (n + 1) := mul_nonneg hK (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)]))
  have hrest : 0 ≤ (Fintype.card ρ * Fintype.card κ : ℝ) * (D + n) / L := by positivity
  simp only [rowCost, hν] at hA
  rw [add_mul, add_mul, add_div]
  linarith

end AbcFoundations.Tiling
