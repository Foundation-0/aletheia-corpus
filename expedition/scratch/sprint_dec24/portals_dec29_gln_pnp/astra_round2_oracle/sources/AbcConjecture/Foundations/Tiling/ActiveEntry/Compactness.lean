module

public import AbcConjecture.Foundations.Tiling.Bodies
public import AbcConjecture.Foundations.Tiling.ActiveEntry.Object

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.ActiveEntry
set_option linter.unusedSectionVars false
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] {D : CapData B} {ε γ₀ G : ℝ} {R : Set E2}

def hold (D : CapData B) (t : D.J → ℝ) : Hold D → E2 := Sum.elim (fun a => D.pos a) fun j => D.along j (t j)

theorem body_hold (t : D.J → ℝ) (b : B) : body (holderNode D) (hold D t) b = D.shrunk t b := by
  ext p
  simp [body, CapData.shrunk, holderNode, hold, and_assoc]

theorem intrinsicVolume_shrunk (t : D.J → ℝ) (b : B) : HalfPerimeter (D.shrunk t b) = Flat.V1 fun h : {h // holderNode D h = b} => hold D t h := by
  rw [V1_eq_halfPerimeter, ← body_hold, body, Set.image_eq_range]
  rfl

theorem holderNode_surjective (hD : D.Good ε γ₀) (hγ : 0 < γ₀) : Function.Surjective (holderNode D) := fun b => by
  obtain ⟨a, rfl⟩ := hD.onto b
  rcases hc : D.capOf a with _ | i
  · exact ⟨.inl ⟨a, hc⟩, rfl⟩
  · obtain ⟨j, hj⟩ := nonempty_of_sum_ne_zero (hγ.trans_le (hD.γ_ge i)).ne'
    refine ⟨.inr j, (hD.cap_node _ _ (hD.capOf_pairVertex_eq j)).trans ?_⟩
    rw [(mem_filter.1 hj).2, hD.cap_node a i hc]

section mem
variable (hD : D.Good ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.vert b ⊆ R)

include hR in
theorem pos_mem (a : D.A) : D.pos a ∈ R := hR (D.node a) ⟨a, rfl, rfl⟩

include hD hc hR in
theorem pairPoint_mem (j : D.J) : D.xp j ∈ R := convexHull_min (hR _) hc (hD.pairPoint_mem j)

include hD hc hR in
theorem hold_mem (t : D.J → Set.Icc (0 : ℝ) 1) : ∀ h, hold D (fun j => t j) h ∈ R
  | .inl a => pos_mem hR a
  | .inr j => hc.lineMap_mem (pos_mem hR _) (pairPoint_mem hD hc hR j) (t j).2

def holderPlaceInRegion (t : D.J → Set.Icc (0 : ℝ) 1) (h : Hold D) : R := ⟨hold D (fun j => t j) h, hold_mem hD hc hR t h⟩

def excess (ψ : NodeObjectPoint R B G) (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : ℝ :=
  (ψ.I b fun h : {h // holderNode D h = b} => holderPlaceInRegion hD hc hR t h) - HalfPerimeter (D.shrunk (fun j => t j) b)

end mem

def deficit (D : CapData B) (t : D.J → ℝ) : ℝ := ∑ b, (HalfPerimeter (D.vert b) - HalfPerimeter (D.shrunk t b))

def shift (D : CapData B) (t t' : D.J → ℝ) : ℝ := ∑ h, dist (hold D t h) (hold D t' h)

theorem shift_nonneg (t t' : D.J → ℝ) : 0 ≤ shift D t t' := sum_nonneg fun _ _ => dist_nonneg

theorem continuous_shift (t' : D.J → ℝ) : Continuous fun t => shift D t t' := by
  refine continuous_finsetSum _ fun h _ => Continuous.dist ?_ continuous_const
  rcases h with a | j
  · exact continuous_const
  · exact (AffineMap.lineMap_continuous).comp (continuous_apply j)

theorem shift_self (t : D.J → ℝ) : shift D t t = 0 := by simp [shift]

theorem abs_halfPerimeter_shrunk_sub_le (t t' : D.J → ℝ) (b : B) :
    |HalfPerimeter (D.shrunk t b) - HalfPerimeter (D.shrunk t' b)| ≤ Real.pi * shift D t t' := by
  have h : ∀ h, dist (hold D t h) (hold D t' h) ≤ shift D t t' := fun h =>
    single_le_sum (f := fun h => dist (hold D t h) (hold D t' h)) (fun _ _ => dist_nonneg) (mem_univ h)
  rw [intrinsicVolume_shrunk, intrinsicVolume_shrunk, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨V1_le_of_dist _ _ (shift_nonneg t t') fun v => h v,
    V1_le_of_dist _ _ (shift_nonneg t t') fun v => dist_comm (hold D t v) _ ▸ h v⟩

theorem continuous_halfPerimeter_shrunk (b : B) : Continuous fun t : D.J → ℝ => HalfPerimeter (D.shrunk t b) := by
  refine continuous_iff_continuousAt.2 fun t' => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun t => abs_halfPerimeter_shrunk_sub_le t t' b) ?_
  simpa [shift_self] using ((continuous_shift t').tendsto t').const_mul Real.pi

theorem continuous_deficit : Continuous (deficit D) :=
  continuous_finsetSum _ fun b _ => continuous_const.sub (continuous_halfPerimeter_shrunk b)

theorem deficit_le (t : D.J → ℝ) : deficit D t ≤ ∑ b, HalfPerimeter (D.vert b) :=
  sum_le_sum fun b _ => sub_le_self _ (intrinsicVolume_shrunk t b ▸ V1_nonneg _)

variable (F : Flat) (hD : D.Good ε γ₀) (hc : Convex ℝ R) (hR : ∀ b, D.vert b ⊆ R)

theorem extends_comap {ψ : NodeObjectPoint R B G} (hψ : ψ.Extends F.toPFun Subtype.val id) :
    ψ.Extends (F.toPFun.comap Subtype.val) id id := fun T y => hψ T y

theorem excess_nonneg (hγ : 0 < γ₀) {ψ : NodeObjectPoint R B G} (hψ : ψ.Extends F.toPFun Subtype.val id)
    (t : D.J → Set.Icc (0 : ℝ) 1) (b : B) : 0 ≤ excess hD hc hR ψ t b := by
  obtain ⟨h, hh⟩ := holderNode_surjective hD hγ b
  have : Nonempty {h // holderNode D h = b} := ⟨⟨h, hh⟩⟩
  have h1 := ψ.g_le_I (extends_comap F hψ) b fun h : {h // holderNode D h = b} => holderPlaceInRegion hD hc hR t h
  rw [PFun.comap_g, F.g_eq_V1] at h1
  rw [excess, intrinsicVolume_shrunk, sub_nonneg]
  exact h1

theorem I_holderPlaceInRegion_le_add_shift (hG : 0 < G) {ψ : NodeObjectPoint R B G} (hψ : ψ.Extends F.toPFun Subtype.val id)
    (t t' : D.J → Set.Icc (0 : ℝ) 1) (b : B) :
    (ψ.I b fun h : {h // holderNode D h = b} => holderPlaceInRegion hD hc hR t' h) ≤
      (ψ.I b fun h : {h // holderNode D h = b} => holderPlaceInRegion hD hc hR t h) + shift D (fun j => t j) fun j => t' j := by
  refine (ψ.I_move hG (extends_comap F hψ) b _ _).trans (add_le_add le_rfl ?_)
  simp only [PFun.comap_d, F.eucl]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset (holderNode D · = b) univ)
    fun _ _ _ => dist_nonneg)
  exact (sum_subtype _ (by simp) fun h => dist (hold D (fun j => t j) h) (hold D (fun j => t' j) h)).symm

theorem exists_weight (hγ : 0 < γ₀) (hG : 0 < G) (T : Fam B Z W V X) (y : V → R) {κ e₀ η : ℝ} (hκ : 0 ≤ κ)
    (hη : 0 < η) (h : ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : NodeObjectPoint R B G),
      Adm F (fun b => convexHull ℝ (D.shrunk (fun j => t j) b)) ψ → e₀ + κ * deficit D (fun j => t j) ≤ ψ.val T y) :
    ∃ lam : ℕ, ∀ (t : D.J → Set.Icc (0 : ℝ) 1) (ψ : NodeObjectPoint R B G), ψ.Extends F.toPFun Subtype.val id →
      e₀ - η + κ * deficit D (fun j => t j) ≤ ψ.val T y + lam * ∑ b, excess hD hc hR ψ t b := by
  by_contra hcon
  push Not at hcon
  choose t ψ hψ hlt using hcon
  let 𝒰 : Ultrafilter ℕ := .of atTop
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ψ', hψ'⟩ := NodeObjectPoint.exists_lim hG 𝒰 ψ
  obtain ⟨t', -, ht'⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map t) (by simp)
  have ht : Tendsto (fun n j => (t n j : ℝ)) 𝒰 (𝓝 fun j => (t' j : ℝ)) :=
    ((continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)).tendsto t').comp ht'
  have hext : ψ'.Extends F.toPFun Subtype.val id := fun S y' =>
    tendsto_nhds_unique (hψ' _ _) (tendsto_const_nhds.congr fun n => (hψ n S y').symm)
  have hnn := fun n => excess_nonneg F hD hc hR hγ (hψ n) (t n)
  have hsmall : ∀ b, Tendsto (fun n => excess hD hc hR (ψ n) (t n) b) 𝒰 (𝓝 0) := fun b => by
    have hlim := (tendsto_const_div_atTop_nhds_zero_nat (e₀ + κ * ∑ b, HalfPerimeter (D.vert b))).mono_left h𝒰
    refine squeeze_zero' (Eventually.of_forall fun n => hnn n b) (h𝒰 ?_) hlim
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 := single_le_sum (fun b _ => hnn n b) (mem_univ b)
    have h2 := mul_le_mul_of_nonneg_left (deficit_le (D := D) fun j => t n j) hκ
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
    rw [le_div_iff₀ (by exact_mod_cast hn)]
    linarith [hlt n, (ψ n).nonneg T y]
  have hI : ∀ b, (ψ'.I b fun h : {h // holderNode D h = b} => holderPlaceInRegion hD hc hR t' h) ≤
      HalfPerimeter (D.shrunk (fun j => t' j) b) := fun b => by
    have h1 := ((hsmall b).add (((continuous_halfPerimeter_shrunk b).tendsto _).comp ht)).add
      (((continuous_shift fun j => (t' j : ℝ)).tendsto _).comp ht)
    rw [shift_self, zero_add, add_zero] at h1
    refine le_of_tendsto_of_tendsto' ((hψ' _ _).div_const _) h1 fun n => ?_
    have h2 := I_holderPlaceInRegion_le_add_shift F hD hc hR hG (hψ n) (t n) t' b
    simp only [excess, Function.comp, sub_add_cancel]
    exact h2
  have hadm := adm_hull F hG hext (holderNode_surjective hD hγ) (holderPlaceInRegion hD hc hR t') fun b =>
    (hI b).trans_eq (congrArg HalfPerimeter (body_hold _ b).symm)
  have hbody : ∀ b, body (holderNode D) (Subtype.val ∘ holderPlaceInRegion hD hc hR t') b = D.shrunk (fun j => t' j) b :=
    body_hold _
  simp only [hbody] at hadm
  have hle : ψ'.val T y ≤ e₀ - η + κ * deficit D fun j => t' j := by
    refine le_of_tendsto_of_tendsto' (hψ' T y)
      ((((continuous_deficit.tendsto _).comp ht).const_mul κ).const_add _) fun n => ?_
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sum_nonneg fun b (_ : b ∈ univ) => hnn n b)
    simp only [Function.comp]
    linarith [hlt n]
  linarith [h t' ψ' hadm]

end AbcFoundations.Tiling.ActiveEntry
