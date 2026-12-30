module

public import AbcConjecture.Foundations.Tiling.FiltrationPartyEnds
public import AbcConjecture.Foundations.Tiling.Pencil
import AbcConjecture.Foundations.Tiling.ScaleConvexity.Scale

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling

variable {D S C R : Type}

private theorem tendsto_iter_of {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S} {f : D × S → ℝ} {g : D → ℝ} {a : ℝ}
    (h : ∀ᶠ m in (𝒟 : Filter D), Tendsto (fun σ => f (m, σ)) 𝒱 (𝓝 (g m))) (hg : Tendsto g 𝒟 (𝓝 a)) :
    Tendsto f (iter 𝒟 𝒱) (𝓝 a) := by
  refine (nhds_basis_opens a).tendsto_right_iff.2 fun U hU => eventually_iter.2 ?_
  filter_upwards [h, hg (hU.2.mem_nhds hU.1)] with m hm hmU
  exact hm (hU.2.mem_nhds hmU)

def scaled {𝒜 : S → Type} (u : C → ∀ σ, End (𝒜 σ)) (c : C) (z : ℕ × S) : End (𝒜 z.2) :=
  (u c z.2).scale (1 / (z.1 + 1))

def RadBdd (𝒱 : Filter S) {𝒜 : S → Type} (u : C → ∀ σ, End (𝒜 σ)) : Prop :=
  ∀ c, ∃ B, ∀ᶠ σ in 𝒱, (u c σ).rad ≤ B

def PairBdd (F : Flat) (𝒱 : Filter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] (u : C → ∀ σ, End (𝒜 σ))
    (t : R → ∀ σ, End (𝒜 σ)) : Prop :=
  ∀ c k, ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in 𝒱, (pair 1 ((t k σ).scale η) ((u c σ).scale η)).ex F 1 ≤ B

variable {F : Flat} (hF : F.Homog) {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, End (𝒜 σ)} {t : R → ∀ σ, End (𝒜 σ)}

private theorem tendsto_scale : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) hy (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop

theorem RadBdd.shrinks (h : RadBdd (𝒱 : Filter S) u) :
    Shrinks (A := fun z : ℕ × S => 𝒜 z.2) (iter hy 𝒱 : Filter (ℕ × S)) (scaled u) := by
  intro c
  obtain ⟨B, hB⟩ := h c
  have hlim : Tendsto (fun z : ℕ × S => (1 : ℝ) / (z.1 + 1) * B) (iter hy 𝒱) (𝓝 0) :=
    tendsto_iter_of (g := fun m : ℕ => (1 : ℝ) / (m + 1) * B) (.of_forall fun _ => tendsto_const_nhds)
      (by simpa only [zero_mul] using tendsto_scale.mul_const B)
  refine squeeze_zero' (.of_forall fun _ => End.rad_nonneg _) (eventually_iter.2 (.of_forall fun m => ?_)) hlim
  filter_upwards [hB] with σ hσ
  have hδ : (0 : ℝ) ≤ 1 / (m + 1) := by positivity
  exact ((u c σ).rad_scale hδ).trans_le (mul_le_mul_of_nonneg_left hσ hδ)

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem RadBdd.uniform (h : RadBdd (𝒱 : Filter S) u) {ι : Type} [Fintype ι] (c : ι → C) :
    ∃ B, ∀ᶠ σ in (𝒱 : Filter S), ∀ i, (u (c i) σ).rad ≤ B := by
  choose B hB using h
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => B (c i)
  exact ⟨M, eventually_all.2 fun i => (hB (c i)).mono fun _ hσ => hσ.trans (hM i)⟩

private theorem PairBdd.uniform (h : PairBdd F (𝒱 : Filter S) u t) {ι κ : Type} [Fintype ι] [Fintype κ]
    (c : ι → C) (r : κ → R) : ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), ∀ k i,
      (pair 1 ((t (r k) σ).scale η) ((u (c i) σ).scale η)).ex F 1 ≤ B := by
  choose B hB using h
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : κ × ι => B (c p.2) (r p.1)
  exact ⟨M, fun η hη => eventually_all.2 fun k => eventually_all.2 fun i =>
    (hB (c i) (r k) η hη).mono fun _ hσ => hσ.trans (hM (k, i))⟩

section Pencil
variable (F u t) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ)

private def val (η : ℝ) (σ : S) : ℝ :=
  (ScaleConvexity.pen (fun k => t (b k).c σ) (fun k => (b k).h) (fun i => u (a i).c σ) (fun i => (a i).h) m η).ex F 1

variable {F u t}

private theorem val_bdd (hu : RadBdd (𝒱 : Filter S) u) (ht : RadBdd (𝒱 : Filter S) t)
    (hb : PairBdd F (𝒱 : Filter S) u t) :
    ∃ B, ∀ η ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ σ in (𝒱 : Filter S), val F u t b a m η σ ≤ B := by
  obtain ⟨Ru, hRu⟩ := hu.uniform fun i => (a i).c
  obtain ⟨Rt, hRt⟩ := ht.uniform fun k => (b k).c
  obtain ⟨B, hB⟩ := hb.uniform (fun i => (a i).c) fun k => (b k).c
  exact ⟨_, fun η hη => (hRu.and (hRt.and (hB η hη))).mono fun σ ⟨h1, h2, h3⟩ =>
    ScaleConvexity.ex_unitPencil_le_of_pair_bounds F _ _ _ _ m (R := max 0 (max Ru Rt)) hη (le_max_left ..)
      (fun k => le_max_of_le_right (le_max_of_le_right (h2 k)))
      (fun i => le_max_of_le_right (le_max_of_le_left (h1 i))) h3⟩

private theorem exists_val_limit (hu : RadBdd (𝒱 : Filter S) u) (ht : RadBdd (𝒱 : Filter S) t)
    (hb : PairBdd F (𝒱 : Filter S) u t) : ∃ (G : ℝ → ℝ) (L : ℝ),
      (∀ η ∈ Set.Ioc (0 : ℝ) 1, Tendsto (val F u t b a m η) 𝒱 (𝓝 (G η))) ∧ Tendsto G (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨B, hB⟩ := val_bdd b a m hu ht hb
  have h0 (η σ) : 0 ≤ val F u t b a m η σ := WeightedPlacedTensor.ex_nonneg ..
  have hG (η) (hη : η ∈ Set.Ioc (0 : ℝ) 1) : Tendsto (val F u t b a m η) 𝒱 (𝓝 (ulim 𝒱 (val F u t b a m η))) :=
    tendsto_ultralimit_of_bounded 𝒱 ((hB η hη).mono fun σ hσ => (abs_of_nonneg (h0 η σ)).trans_le hσ)
  have hconv : ConvexOn ℝ (Set.Ioc 0 1) fun η => ulim 𝒱 (val F u t b a m η) := by
    refine ⟨convex_Ioc 0 1, fun x hx y hy p θ hp hθ hpθ => ?_⟩
    obtain rfl : p = 1 - θ := eq_sub_of_add_eq hpθ
    exact le_of_tendsto_of_tendsto' (hG _ (convex_Ioc 0 1 hx hy hp hθ hpθ))
      (((hG x hx).const_mul (1 - θ)).add ((hG y hy).const_mul θ))
      fun σ => ScaleConvexity.ex_unitPencil_convex_scale F _ _ _ _ m x y ⟨hθ, sub_nonneg.1 hp⟩
  obtain ⟨L, hL⟩ := ScaleConvexity.exists_tendsto_of_convexOn (B := B) hconv fun η hη =>
    ⟨ge_of_tendsto' (hG η hη) (h0 η), le_of_tendsto (hG η hη) (hB η hη)⟩
  exact ⟨_, L, hG, hL⟩

include hF in
private theorem exists_common_limit (hu : RadBdd (𝒱 : Filter S) u) (ht : RadBdd (𝒱 : Filter S) t)
    (hb : PairBdd F (𝒱 : Filter S) u t) : ∃ L : ℝ, ∀ s > (0 : ℝ),
      Tendsto (fun z : ℕ × S => (pencil s (fun k => (scaled t (b k).c z).up (-(s * (b k).h)))
        (fun i => (scaled u (a i).c z).up (s * (a i).h)) m).ex F s) (iter hy 𝒱) (𝓝 L) := by
  obtain ⟨G, L, hG, hL⟩ := exists_val_limit b a m hu ht hb
  refine ⟨L, fun s hs => ?_⟩
  have hη : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1) / s) hy (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa only [zero_div] using tendsto_scale.div_const s,
      .of_forall fun n => show (0 : ℝ) < 1 / (n + 1) / s by positivity⟩
  refine tendsto_iter_of ?_ (hL.comp hη)
  filter_upwards [hη (Ioc_mem_nhdsGT one_pos)] with n hn
  exact (hG _ hn).congr fun σ => (ScaleConvexity.ex_pencil_eq_ex_unitPencil_div F _ _ _ _ m hF hs _).symm

end Pencil

include hF in
theorem exists_isRk_scaled (hu : RadBdd (𝒱 : Filter S) u) (ht : RadBdd (𝒱 : Filter S) t)
    (hb : PairBdd F (𝒱 : Filter S) u t) : ∃ r : HeightedRankFunction C R, r.Shifts ∧ ∀ s > (0 : ℝ),
      IsRk F (A := fun z : ℕ × S => 𝒜 z.2) (iter hy 𝒱 : Filter (ℕ × S)) s (scaled u) (scaled t) r := by
  have hδ (n : ℕ) : (1 : ℝ) / (n + 1) ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (le_add_of_nonneg_left n.cast_nonneg) (by positivity)⟩
  have hpair (c k) : ∃ B : ℝ, ∀ᶠ z in (iter hy 𝒱 : Filter (ℕ × S)),
      (pair 1 (scaled t k z) (scaled u c z)).ex F 1 ≤ B := by
    obtain ⟨B, hB⟩ := hb c k
    refine ⟨B, eventually_iter.2 (.of_forall fun n => ?_)⟩
    filter_upwards [hB _ (hδ n)] with σ hσ
    exact hσ
  obtain ⟨r, hr, hshift⟩ := exists_isRk F (𝒜 := fun z : ℕ × S => 𝒜 z.2) (iter hy 𝒱) one_pos (scaled u) (scaled t)
    hu.shrinks ht.shrinks hpair
  refine ⟨r, hshift, fun s hs ι κ _ _ b a m => ?_⟩
  obtain ⟨L, hL⟩ := exists_common_limit hF b a m hu ht hb
  rw [tendsto_nhds_unique (hr b a m) (hL 1 one_pos)]
  exact hL s hs

end AbcFoundations.Tiling
