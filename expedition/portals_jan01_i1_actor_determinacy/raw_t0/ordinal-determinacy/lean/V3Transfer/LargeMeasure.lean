import V3Transfer.Least
import V3Invariant.Hered
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
open UniversalDet.Boundary
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Λ" => κ.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {Z₁ Z₂ Z₃ Z₄ : Z}

theorem no_listing (m : ModelsZF M) (k : Λ ∈ M) (w : Ω₀ < κ)
    (v : ∀ A ∈ powers M Λ, A ∈ U ∨ Λ \ A ∈ U) : ¬ Lists M Λ U := by
  rintro ⟨F,f,u,r⟩
  have h := m.omega_mem
  have y := m.power _ k
  have l : omegaZ ∈ Λ := Ordinal.toZFSet_mem_toZFSet_iff.mpr w
  have j : (0 : UniversalDet.Ord).toZFSet ∈ omegaZ := Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
  have t : ∅ ∈ omegaZ := by rwa [← Ordinal.toZFSet_zero]
  let φ := fun (z A : Z) => ∃ i ∈ Λ, ∃ b ∈ Λ, ∃ D ∈ powers M Λ, z = pair i b ∧ pair i D ∈ F ∧
    ∀ x ∈ Λ, (x ∈ A ↔ ((b ∈ omegaZ ∧ x ∈ D) ∨ (b ∉ omegaZ ∧ x ∉ D)))
  have d : Lists M (prod Λ Λ) (powers M Λ) := by
    refine list_by m (m.product k k) y (φ := φ) (by unfold Pred₂ φ; zf) ?_ ?_
    · rintro _ _ A a B c ⟨i,_,b,_,D,_,rfl,q,z⟩ ⟨i',_,b',_,D',_,w',q',z'⟩
      obtain ⟨rfl,rfl⟩ := pair_inj.mp w'
      obtain rfl := u q q'
      exact ext_bound (mem_powers.mp a).2 (mem_powers.mp c).2 (fun _ n => (z _ n).trans (z' _ n).symm)
    intro A a
    rcases v _ a with e | e
    · obtain ⟨i,b,z⟩ := r _ e
      have o := (isOrdinal_toZFSet κ).1 _ l t
      exact ⟨_,pair_mem_prod.mpr ⟨b,o⟩,_,b,_,o,_,a,rfl,z,fun _ _ => by simp [t]⟩
    obtain ⟨i,b,z⟩ := r _ e
    have x : Λ \ A ∈ powers M Λ := mem_powers.mpr
      ⟨diff_in m k (mem_powers.mp a).1,fun _ q => (mem_sdiff.mp q).1⟩
    exact ⟨_,pair_mem_prod.mpr ⟨b,l⟩,_,b,_,l,_,x,rfl,z,fun _ g => by simp [mem_sdiff,g,mem_irrefl]⟩
  exact Arithmetic.cantor m k ((square m k w.le).chain d m k (m.product k k) y)

theorem measure_large (m : ModelsZF M) (k : Λ ∈ M) (w : Ω₀ < κ)
    (v : ∀ A ∈ powers M Λ, A ∈ U ∨ Λ \ A ∈ U) :
    U ∉ V3Invariant.Hered M Λ := by
  intro h
  obtain ⟨_,X,_,t,d,e⟩ := mem_sep.mp h
  exact no_listing m k w v (e.adjust (fun _ a => a) (t _ d))

end
end V3Transfer
