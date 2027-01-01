import Foundations.BlendSite

/-! Retain the increasing family of levels, so one fragment can
recover any two earlier fragments. -/
namespace UniversalDet.Foundations.Blend
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda
variable {Γ Δ σ τ u v : Z}

structure Cuts (M U J : Z) : Prop where
  levels : Levels M U
  count : J ∈ CountableIn M U
  cover : ∀ x ∈ U, ∀ y ∈ U, ∃ t ∈ J, x ∈ t ∧ y ∈ t
  upper : ∀ t ∈ J, ∀ u ∈ J, ∃ v ∈ J, t ⊆ v ∧ u ⊆ v
  inter : ∀ σ ∈ M, ∀ t ∈ J, σ ∩ t ∈ U

theorem cuts_above (m : ModelsZFC M) (sc : SupercompactIn M δ)
    (hx : X ∈ rankIn M δ) (t : X.IsTransitive) (zero : (∅ : Z) ∈ X) :
    ∃ U ∈ rankIn M δ, U.IsTransitive ∧ X ⊆ U ∧ ∃ J, Cuts M U J := by
  obtain ⟨v,h,k,f,e⟩ := power_walk m sc hx
  let J := ZFSet.range v
  let U := ⋃₀ J
  have hj := range_small m.1 sc h k
  have hu := (Magidor.cut m.1 sc).union _ hj
  have tr (i : ℕ) : (v i).IsTransitive := by
    induction i with
    | zero => rwa [f]
    | succ i ih =>
      rw [e]
      exact (power_order m.1 (low (k i)) ih).2
  have inc (i : ℕ) : v i ⊆ v (i+1) := by
    rw [e]
    exact (power_order m.1 (low (k i)) (tr i)).1
  have sub : X ⊆ U := fun _ a => chain_iff.mpr ⟨0,by rwa [f]⟩
  have j (i : ℕ) : v i ∈ J := mem_range.mpr ⟨i,rfl⟩
  have up : ∀ x ∈ J, ∀ y ∈ J, ∃ z ∈ J, x ⊆ z ∧ y ⊆ z := by
    intro x a y b
    obtain ⟨i,rfl⟩ := mem_range.mp a
    obtain ⟨l,rfl⟩ := mem_range.mp b
    exact ⟨_,j _,chain_mono inc (le_max_left i l),chain_mono inc (le_max_right i l)⟩
  have two : ∀ x ∈ U, ∀ y ∈ U, ∃ z ∈ J, x ∈ z ∧ y ∈ z := by
    intro x a y b
    obtain ⟨i,l⟩ := chain_iff.mp a
    obtain ⟨r,s⟩ := chain_iff.mp b
    obtain ⟨_,w,c,d⟩ := up _ (j i) _ (j r)
    exact ⟨_,w,c l,d s⟩
  have power (i : ℕ) {a} (l : a ∈ M) (s : a ⊆ v i) : a ∈ U := by
    refine chain_iff.mpr ⟨i+1,?_⟩
    rw [e]
    exact mem_inter.mpr ⟨mem_powerset.mpr s,l⟩
  have c : J ∈ CountableIn M U := by
    let u : Play (Letter J) := fun i => ⟨_,j i⟩
    refine count_of_lists m.1 (low hj) ?_ ⟨_,h,isFunc_unique (play_isFunc u),?_⟩
    · intro y a
      obtain ⟨i,rfl⟩ := mem_range.mp a
      exact power i (low (k i)) (fun _ a => a)
    intro y a
    obtain ⟨i,rfl⟩ := mem_range.mp a
    exact ⟨_,natZ_in_omega i,(seqZ_apply _ _ _).mpr rfl⟩
  have p (i : ℕ) : prod (v i) (v i) ⊆ v (i+2) := by
    rw [e (i+1),e i]
    exact pair_level m.1 (low (k i))
  refine ⟨_,hu,?_,sub,J,⟨low hu,sub zero,?_,J,c,two,?_⟩,c,two,up,?_⟩
  · intro x a y b
    obtain ⟨i,l⟩ := chain_iff.mp a
    exact chain_iff.mpr ⟨i,tr i _ l b⟩
  · intro z hz
    obtain ⟨x,a,y,b,rfl⟩ := mem_prod.mp hz
    obtain ⟨_,q,l,r⟩ := two _ a _ b
    obtain ⟨i,rfl⟩ := mem_range.mp q
    exact chain_iff.mpr ⟨_,p i (pair_mem_prod.mpr ⟨l,r⟩)⟩
  · intro T a F hf
    obtain ⟨i,rfl⟩ := mem_range.mp a
    exact power (i+2) (m.1.intersection hf (m.1.product (low (k i)) (low (k i))))
      (fun _ r => p i (mem_inter.mp r).2)
  intro σ h T a
  obtain ⟨i,rfl⟩ := mem_range.mp a
  exact power i (m.1.intersection h (low (k i))) (fun _ r => (mem_inter.mp r).2)

end
end UniversalDet.Foundations.Blend
