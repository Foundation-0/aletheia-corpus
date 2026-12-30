import PCurvature.Hull.Infinity.Core
import PCurvature.Hull.Descent.Main

noncomputable section
namespace PCurvatureTheory.Hull.Infinity
open GaussianFoundations GaussianFoundations.Places Lin.Sub Filter Topology MeasureTheory GaussianVarieties Setting Ground NumberField RankTwoForms.Planes
open Arakelov.Places (Over powers)
open Maass.Reduction.ValuationRanks.Valuations (isProj pol_ofMat rk_comp_le_left rk_comp_le_right smul_comp comp_smul smul_def)
open Fintype (card)
variable [Ground] {F ι κ μ Λ σ : Type} [Field F] [NumberField F] [Finite ι] [Finite κ] [Finite μ] [Fintype Λ] [Fintype σ] [DecidableEq σ]
  {e : F →+* Qbar} {w : InfinitePlace F} {s t θ η : ℝ} {u : (L.Map Unit Unit)ˣ} {A A' : L.Map ι κ} {T T' : L.Map ι μ} {X X' : L.Sub κ}

theorem rk_add (a b : L.Map ι κ) : rk (a + b).range ≤ rk a.range + rk b.range := by
  simpa using Lin.Map.rk_image_add_le (f := a) (f' := b) (X := ⊤)

@[simp] theorem each_inv (u : (L.Map Unit Unit)ˣ) (y) : each ι u.1 (each ι u⁻¹.1 y) = y := congr(each ι $u.mul_inv y)
@[simp] theorem inv_each (u : (L.Map Unit Unit)ˣ) (y) : each ι u⁻¹.1 (each ι u.1 y) = y := each_inv u⁻¹ y

theorem dist_inv (h : dist ((each κ u.1).image X) X' ≤ η) : dist ((each κ u⁻¹.1).image X') X ≤ η := by
  have k := (Lin.Map.dist_image_le (f := each κ u⁻¹.1) ..).trans h
  rwa [show (each κ u⁻¹.1).image ((each κ u.1).image X) = X by ext; simp, dist_comm] at k

theorem ht_inv (b : Bdl u.1.graph) : Bdl u⁻¹.1.graph ∧ ht u⁻¹.1.graph = ht u.1.graph := by
  rw [Maass.Reduction.ValuationRanks.Valuations.graph_inv, show u.1.graph.relSymm = u.1.graph.reindex (.sumComm _ _) by
    ext; simp [relSymm, Lin.Map.mem_graph]]
  simp [b, ht_reindex]

theorem meanRk_each (u) : meanRk e w s (each ι u) ≤ Nat.card ι * meanRk e w s u := by
  rw [meanRk, meanRk, ← integral_const_mul]
  refine integral_mono_ae (integrable_rkBelow ..) ((integrable_rkBelow ..).const_mul _) ((ae_above e w).mono fun v h => ?_)
  rw [show each ι u = .comp (.ofMat (.pull (·, ()))) ((u.right ι).comp (.ofMat (.pull Prod.fst))) by ext; simp [Pascal.diag_apply]]
  let ϖ := powers h.infinite
  exact ((ϖ.r_comp_left _ (pol_ofMat _).le).trans (ϖ.r_comp_right _ (pol_ofMat _).le)).trans (ϖ.r_right ..).le

variable (u η A A') in
def Takes : Prop := rk ((each κ u.1).comp A - A'.comp (each ι u.1)).range ≤ η

theorem Takes.symm (h : Takes η u A A') : Takes η u⁻¹ A' A := by
  refine le_trans ?_ ((rk_comp_le_left _ (each ι u⁻¹.1)).trans ((rk_comp_le_right (-each κ u⁻¹.1) _).trans h))
  refine (congrArg (fun a : L.Map ι κ => rk a.range) ?_).le
  ext1; simp

theorem Takes.smul (h : Takes η u A A') (c : Maass.Adic.Scalars L) : Takes η u (c • A) (c • A') := by
  rw [Takes, comp_smul, smul_comp, ← smul_sub]; exact (rk_comp_le_right _ _).trans h

theorem Takes.sum {A A' : Λ → L.Map ι κ} (h : ∀ l, Takes η u (A l) (A' l)) (c : Λ → Maass.Adic.Scalars L) :
    Takes (card Λ * η) u (∑ l, c l • A l) (∑ l, c l • A' l) := by
  rw [Takes, comp_sum, sum_comp, ← Finset.sum_sub_distrib]
  exact (Finset.le_sum_of_subadditive (fun a : L.Map ι κ => rk a.range) (by simp) rk_add ..).trans <|
    (Finset.sum_le_sum fun l _ => (h l).smul (c l)).trans (by simp)

theorem Deep.mono {θ'} (h : Deep e w s θ A T X) (l : t ≤ s) (l' : θ ≤ θ') : Deep e w t θ' A T X :=
  have ⟨B, C, b, c, m⟩ := h; ⟨B, C, by grw [l, b, l'], by grw [l, c, l'], m⟩

theorem Deep.carry {n : ℝ} (h : Deep e w s θ A T X) (a : Takes (n * η) u A A') (t : Takes η u T T') (x : dist ((each κ u.1).image X) X' ≤ η)
    (mild : meanRk e w (-η) u.1 ≤ η) (mild' : meanRk e w (-η) u⁻¹.1 ≤ η) :
    Deep e w (s - 2 * η) (θ + (Nat.card ι + Nat.card κ + Nat.card μ + n + 2) * η) A' T' X' := by
  obtain ⟨B, C, hB, hC, mem⟩ := h
  obtain ⟨v, -⟩ := (ae_above e w).exists
  obtain ⟨p, proj⟩ : ∃ p, Maass.Reduction.ValuationRanks.Valuations.IsProj v X' p := ⟨_, isProj v X'⟩
  have pos := dist_nonneg.trans x
  have conj {ι : Type} [Finite ι] {B : L.Map ι κ} (b : meanRk e w s B ≤ θ) :
      meanRk e w (s - 2 * η) (((each κ u.1).comp B).comp (each ι u⁻¹.1)) ≤ Nat.card κ * η + θ + Nat.card ι * η := by
    grw [meanRk_comp e w (s := s - η) (t := -η) _ _ (by linarith), meanRk_comp e w (s := -η) (t := s) _ _ (by linarith), b, meanRk_each, mild,
      meanRk_each, mild']
  let C' := ((each κ u.1).comp C).comp (each μ u⁻¹.1)
  let Y := ((each κ u.1).comp (A - B - C.comp T)).comp (each ι u⁻¹.1)
  have out : rk ((1 - p).comp Y).range ≤ η := by
    refine le_trans (rk_mono (show _ ≤ (1 - p).image ((each κ u.1).image X) from fun y m => ?_)) ?_
    · obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 m
      exact Lin.Map.mem_image.2 ⟨_, Lin.Map.mem_image.2 ⟨_, mem (each ι u⁻¹.1 y), rfl⟩, rfl⟩
    · rw [Lin.Map.rk_image, show (1 - p).ker = X' by ext y; simpa [sub_eq_zero] using ⟨(· ▸ proj.mem y), fun m => (proj.fix m).symm⟩]
      exact (excess_le_dist₂ ..).trans x
  have sizes (ι : Type) : 0 ≤ Nat.card ι * η := by positivity
  refine ⟨A' - C'.comp T' - p.comp Y, C', ?_, (conj hC).trans (by linarith [sizes ι, (rk_nonneg _).trans a]), fun y => ?_⟩
  · have eq : A' - C'.comp T' - p.comp Y - ((each κ u.1).comp B).comp (each ι u⁻¹.1) =
        (each κ u.1).comp ((each κ u⁻¹.1).comp A' - A.comp (each ι u⁻¹.1)) +
          (-(each κ u.1).comp C).comp ((each μ u⁻¹.1).comp T' - T.comp (each ι u⁻¹.1)) + (1 - p).comp Y := by ext1; simp [C', Y]; abel
    grw [meanRk_le_add_rk e w _ _ (((each κ u.1).comp B).comp (each ι u⁻¹.1)), conj hB, eq, rk_add, rk_add, out,
      (rk_comp_le_right _ _).trans a.symm, (rk_comp_le_right _ _).trans t.symm]
    linarith [sizes μ]
  · convert proj.mem (Y y) using 1; simp; abel

open GaussianFoundations.Motives (GalQ) in
theorem Graded.of_descends [Algebra F Qbar] [IsGalois ℚ F] {x : Λ → τ → F} {d} (h : Graded w x d) {A : Λ → Board σ → GalQ → L.Map ι κ}
    {T : Board σ → GalQ → L.Map ι μ} {X : Board σ → GalQ → L.Sub κ} (dA : ∀ l, Descends F fun B g => (A l B g).graph)
    (dT : Descends F fun B g => (T B g).graph) (dX : Descends F X) {B g} (pos : 0 < θ) (lt : t < s)
    (sum : Deep (algebraMap F Qbar) w s θ (∑ l, coeff (x l) • A l B g) (T B g) (X B g)) (k) :
    Deep (algebraMap F Qbar) w t ((4 * loss Λ (card Λ) + 1) * θ) (coeff (x k) • A k B g) (T B g) (X B g) := by
  have small (c) {b : ℝ} (p : 0 < b) : ∀ᶠ η in 𝓝 (0 : ℝ), c * η < b := ((continuous_const_mul c).tendsto' 0 0 (by simp)).eventually_lt_const p
  obtain ⟨η, η0, depth, rank⟩ := ((small 5 (sub_pos.2 lt)).and (small (Nat.card ι + Nat.card κ + Nat.card μ + card Λ + 2) pos)).exists_gt
  obtain ⟨H, H0, mild⟩ := exists_meanRk_le_of_ht (algebraMap F Qbar) w η0
  obtain ⟨M, ⟨fine, ex⟩, hA, ⟨T₀, mT, hT⟩, X', mX, hX⟩ := ((frequently_carries F σ (div_pos H0 B.pos)).and_eventually <|
    (eventually_all.2 fun l => (dA l).exists_map η0).and <| (dT.exists_map η0).and (dX η η0)).exists
  obtain ⟨u, carries⟩ := ex B
  choose A₀ mA hA using hA
  choose A' eA hA using fun l => hA l B g u (carries g)
  obtain ⟨T', eT, hT⟩ := hT B g u (carries g)
  specialize hX B g u (carries g)
  have bij := (carries g).bijective
  obtain ⟨bdl, le⟩ := Arakelov.Places.smallHeight_zero_iff.1 (carries g).cheap
  replace le := le.trans ((le_div_iff₀ B.pos).1 fine)
  obtain ⟨u, rfl⟩ : IsUnit u := ⟨⟨u, u.inv bij, u.comp_inv bij, u.inv_comp bij⟩, rfl⟩
  have mild' := mild _ (ht_inv bdl).1 ((ht_inv bdl).2.trans_le le)
  have there := (sum.carry (Takes.sum hA _) hT hX (mild _ bdl le) mild').mono (θ' := 2 * θ) le_rfl (by linarith)
  have term := h.deep (t := t + 2 * η) (fun l => show KF F _ from eA l ▸ mem_translate (mA l) ..) (show KF F _ from eT ▸ mem_translate mT ..)
    (mem_translate mX ..) (by linarith) (by linarith) there k
  have : η ≤ card Λ * η := le_mul_of_one_le_left η0.le (mod_cast Fintype.card_pos_iff.2 ⟨k⟩)
  exact (term.carry (n := card Λ) (u := u⁻¹) (le_trans (Takes.smul (hA k) _).symm this) (Takes.symm hT) (dist_inv hX) mild' (mild _ bdl le)).mono
    (by linarith) (by linarith)

end PCurvatureTheory.Hull.Infinity
