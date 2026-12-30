module

public import AbcConjecture.Foundations.Tiling.Frobenius
public import AbcConjecture.Foundations.Tiling.IteratedLimits
import AbcConjecture.Foundations.Preliminaries.Ends.Flip

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling.ScaleFree

section unique
variable {F : Flat} {S C R : Type} {𝒰 : Filter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {s s' : ℝ}
  {u : C → ∀ σ, End (𝒜 σ)} {t : R → ∀ σ, End (𝒜 σ)} {r r' : HeightedRankFunction C R}

theorem N_eq_of_isRk [𝒰.NeBot] (h : IsRk F 𝒰 s u t r) (h' : IsRk F 𝒰 s u t r') {ι κ : Type} [Fintype ι]
    [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) : (r.N b a m : ℝ) = r'.N b a m :=
  tendsto_nhds_unique (h b a m) (h' b a m)

theorem isRk_transfer [𝒰.NeBot] (h : IsRk F 𝒰 s u t r) (h' : IsRk F 𝒰 s u t r') (h'' : IsRk F 𝒰 s' u t r') :
    IsRk F 𝒰 s' u t r := by
  intro ι κ _ _ b a m
  rw [N_eq_of_isRk h h']
  exact h'' b a m
end unique

attribute [local irreducible] IsRk

structure ScaleFreeSourceData (F : Flat) {S C : Type} (𝒱 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (u : C → ∀ σ, End (𝒜 σ)) (c₀ : C) (r : HeightedRankFunction C Unit) : Prop where
  nonempty : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)
  rad : RadBdd (𝒱 : Filter S) u
  pairs : PairBdd F (𝒱 : Filter S) u fun (_ : Unit) σ => End.plain (𝒜 σ)
  plain : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).Plain
  isRk : IsRk F (A := fun z : ℕ × S => 𝒜 z.2) (iter hy 𝒱 : Filter (ℕ × S)) 1 (scaled u)
    (fun _ z => End.plain (𝒜 z.2)) r

section ends
variable {A B : Type} [Fintype A] [Fintype B]

theorem rad_plain : (End.plain A).rad = 0 := by simp [End.rad, End.plain]

theorem plain_scale {e : End A} (h : e.Plain) {t : ℝ} (ht : 0 ≤ t) : (e.scale t).Plain :=
  ⟨(h.1.scale ht).trans (End.plain_scale t).1, (End.plain_scale t).2.trans (h.2.scale ht)⟩

theorem plain_mul {e : End A} {e' : End B} (h : e.Plain) (h' : e'.Plain) : (e.mul e').Plain :=
  ⟨(h.1.mul h'.1).trans End.plain_mul.1, End.plain_mul.2.trans (h.2.mul h'.2)⟩

theorem ex_pair_of_plain (F : Flat) [Nonempty A] {e : End A} (h : e.Plain) :
    (pair 1 (End.plain A) e).ex F 1 = 1 :=
  (le_antisymm ((pair_img (.refl _) h.1).ex_le F one_pos) ((pair_img (.refl _) h.2).ex_le F one_pos)).trans
    (ex_pair_plain F zero_le_one 1)
end ends

variable {F : Flat} {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, End (𝒜 σ)} {c₀ : C} {r : HeightedRankFunction C Unit}

theorem exists_rk (hF : F.Homog) (hu : RadBdd (𝒱 : Filter S) u)
    (hb : PairBdd F (𝒱 : Filter S) u fun (_ : Unit) σ => End.plain (𝒜 σ)) : ∃ r : HeightedRankFunction C Unit, r.Shifts ∧
      ∀ s > (0 : ℝ), IsRk F (A := fun z : ℕ × S => 𝒜 z.2) (iter hy 𝒱 : Filter (ℕ × S)) s (scaled u)
        (fun _ z => End.plain (𝒜 z.2)) r := by
  obtain ⟨r, hr, h⟩ := exists_isRk_scaled hF hu (fun _ => ⟨0, Eventually.of_forall fun _ => rad_plain.le⟩) hb
  exact ⟨r, hr, fun s hs => IsRk.congr F hs (h s hs) (fun _ => Eventually.of_forall fun _ => ⟨.refl _, .refl _⟩)
    fun _ => Eventually.of_forall fun _ => End.plain_scale _⟩

namespace ScaleFreeSourceData
variable (hF : F.Homog) (W : ScaleFreeSourceData F 𝒱 u c₀ r)
include W

include hF in
theorem isRk_all {s : ℝ} (hs : 0 < s) : IsRk F (A := fun z : ℕ × S => 𝒜 z.2) (iter hy 𝒱 : Filter (ℕ × S)) s
    (scaled u) (fun _ z => End.plain (𝒜 z.2)) r := by
  obtain ⟨r', -, h⟩ := exists_rk hF W.rad W.pairs
  exact isRk_transfer W.isRk (h 1 one_pos) (h s hs)

include hF in
theorem N_height {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag Unit) (a : ι → C) (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (fun i => ⟨a i, c⟩) m : ℝ) = Real.exp c * r.N b (fun i => ⟨a i, 0⟩) m := by
  obtain ⟨r', shifts, h⟩ := exists_rk hF W.rad W.pairs
  rw [N_eq_of_isRk W.isRk (h 1 one_pos), N_eq_of_isRk W.isRk (h 1 one_pos), ← shifts.col]
  simp only [Function.comp_def, Tag.up, zero_add]

theorem nonempty_scaled : ∀ᶠ z in (iter hy 𝒱 : Filter (ℕ × S)), Nonempty (𝒜 z.2) :=
  eventually_iter.2 (Eventually.of_forall fun _ => W.nonempty)

theorem plain_scaled : ∀ᶠ z in (iter hy 𝒱 : Filter (ℕ × S)), (scaled u c₀ z).Plain :=
  eventually_iter.2 (Eventually.of_forall fun _ => W.plain.mono fun _ h => plain_scale h (by positivity))

theorem one_eq : r.one ⟨(), 0⟩ ⟨c₀, 0⟩ = 1 := by
  refine tendsto_nhds_unique (W.isRk.one F c₀ ()) (tendsto_const_nhds.congr' ?_)
  filter_upwards [W.plain_scaled, W.nonempty_scaled] with z hz hA
  exact (ex_pair_of_plain F hz).symm

include hF in
theorem bernoulli {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    l * (r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
      r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)) ≤
      r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  classical
  have frob := frobenius F W.nonempty_scaled W.rad.shrinks W.plain_scaled h0 h1 (W.isRk_all hF h0)
    W.isRk a v
  have hD : (0 : ℝ) ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) -
      r.N (fun _ : ρ => ⟨(), 0⟩) a v := by
    have := r.col (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) a (Matrix.fromCols v 1)
      (Matrix.fromRows 1 0) (by
        rintro (i | r) i' hi
        · obtain rfl : i = i' := not_not.1 fun hne => hi (Matrix.one_apply_ne hne)
          exact le_rfl
        · exact absurd rfl hi)
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at this
    exact sub_nonneg.2 (NNReal.coe_le_coe.2 this)
  have mean := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 h1.le) h0.le
    (Nat.cast_nonneg (Fintype.card ρ)) hD (sub_add_cancel 1 l)
  rw [div_one] at frob
  linarith

include hF in
theorem exists_sq : ∃ r₂ : HeightedRankFunction (C × C) Unit,
    ScaleFreeSourceData F 𝒱 (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ)) (c₀, c₀) r₂ ∧
    ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C) (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C) (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r.N (fun _ => ⟨(), 0⟩) a' v' := by
  have rad : RadBdd (𝒱 : Filter S) fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ) := fun c => by
    obtain ⟨B, hB⟩ := W.rad c.1
    obtain ⟨B', hB'⟩ := W.rad c.2
    exact ⟨max B B', (hB.and hB').mono fun σ h => (End.rad_mul ..).trans_le (max_le_max h.1 h.2)⟩
  have pairs : PairBdd F (𝒱 : Filter S) (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ))
      fun (_ : Unit) σ => End.plain (𝒜 σ × 𝒜 σ) := fun c _ => by
    obtain ⟨B, hB⟩ := W.pairs c.1 ()
    obtain ⟨B', hB'⟩ := W.pairs c.2 ()
    refine ⟨B * B', fun η hη => ((hB η hη).and (hB' η hη)).mono fun σ h => ?_⟩
    refine le_trans ?_ (mul_le_mul h.1 h.2 (WeightedPlacedTensor.ex_nonneg ..) ((WeightedPlacedTensor.ex_nonneg ..).trans h.1))
    rw [← ex_pair_mul, EndAlg.scale_mul]
    exact (pair_img ((End.plain_scale η).1.trans (plain_mul (End.plain_scale η) (End.plain_scale η)).2)
      (.refl _)).ex_le F one_pos
  obtain ⟨r₂, -, h₂⟩ := exists_rk hF rad pairs
  refine ⟨r₂, ⟨W.nonempty.mono fun _ _ => inferInstance, rad, pairs, W.plain.mono fun _ h => plain_mul h h,
    h₂ 1 one_pos⟩, fun a v a' v' => ?_⟩
  have shrinks : Shrinks (A := fun z : ℕ × S => 𝒜 z.2) (iter hy 𝒱 : Filter (ℕ × S))
      fun (_ : Unit) z => End.plain (𝒜 z.2) := fun _ => by simpa only [rad_plain] using tendsto_const_nhds
  have pulled : IsRk F (A := fun z : ℕ × S => 𝒜 z.2 × 𝒜 z.2) (iter hy 𝒱 : Filter (ℕ × S)) 1
      (fun (c : C × C) z => (scaled u c.1 z).mul (scaled u c.2 z))
      (fun (_ : Unit × Unit) z => (End.plain (𝒜 z.2)).mul (End.plain (𝒜 z.2)))
      (r₂.pull (Tag.mapHom id) (Tag.mapHom fun _ => ())) := by
    refine IsRk.congr F one_pos ((h₂ 1 one_pos).pull F id fun _ => ())
      (fun c => Eventually.of_forall fun z => ?_)
      fun _ => Eventually.of_forall fun _ => ⟨End.plain_mul.2, End.plain_mul.1⟩
    rw [scaled, scaled, ← EndAlg.scale_mul]
    exact ⟨.refl _, .refl _⟩
  have product := IsRk.mul F one_pos W.isRk W.isRk pulled
    W.rad.shrinks shrinks W.rad.shrinks shrinks (W.nonempty_scaled.mono fun _ h => ⟨h, h⟩)
    (fun _ => ⟨(), 0⟩) a v (fun _ => ⟨(), 0⟩) a' v'
  exact (congrArg (fun h => r₂.N (fun _ => ⟨(), h⟩) _ _) (add_zero 0).symm).trans product
end ScaleFreeSourceData

end AbcFoundations.Tiling.ScaleFree
