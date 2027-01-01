import V3Invariant.Positive
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA
open CanonicalContinuum.Coding
variable {Z' : Z}
local notation "Δ" => δ.toZFSet

open Limit.Packing
variable {r g Q E₀ : Z}
local notation "Ω₀" => Ordinal.omega0

/-- All parameters in a fixed extension. Further extensions are quantified
    inside each clause, so ordinal and parameter witnesses stay aligned. -/
structure All (M : Z) : Prop where
  model : Situation M
  canonical_zf : ModelsZF (J M)
  canonical_dc : DC (J M)
  canonical_ta : Weak.Universal (J M)
  comparison : Integration.Core (J M)
  agrees : ∀ ⦃V⦄, Geology.Ground M V → ∀ φ : Form (Fin 0), Truth M φ ↔ Truth V φ
  empty : Hod M ∅ = HOD (J M)
  hod : ∀ A ∈ J M, ModelsZFC (Hod M A)
  interprets : ∀ ⦃A⦄, IsPayoff (J M) Two A → ∀ ⦃V⦄, Geology.Ground M V →
    (∃! B, Interprets M A V B) ∧
      ∀ ⦃B⦄, Interprets M A V B → IsPayoff (J V) Two B ∧
        (∀ x ∈ M, x ∈ B ↔ x ∈ A) ∧ I M A = I V B ∧
        ∀ ⦃W⦄, Geology.Ground V W → ∀ C, Interprets M A W C ↔ Interprets V B W C
  inner : ∀ ⦃A⦄, IsPayoff (J M) Two A → ModelsZFC (I M A) ∧ I M A ⊆ Hod M A ∧
    (∀ x ∈ M, x.IsOrdinal → x ∈ I M A) ∧
    ∃ R ∈ Hod M A, ∀ x, x ∈ I M A ↔ Computed M R x
  first : ∀ ⦃A⦄, IsPayoff (J M) Two A →
    ∀ ⦃δ : UniversalDet.Ord⦄, OmegaOne M δ.toZFSet →
    Cutoffs.Measurable (Hod M A) δ ∧
    rankIn (Hod M A) δ = rankIn (I M A) δ ∧
    Elem (rankIn (I M A) δ) (I M A) id ∧
    (∃ η, Next (Hod M A) δ η ∧ Next (I M A) δ η) ∧
    Hered (Hod M A) δ.toZFSet = Hered (I M A) δ.toZFSet ∧
    ∀ ⦃V B⦄, Geology.Ground M V → Interprets M A V B → OmegaOne V δ.toZFSet →
      Hered (Hod M A) δ.toZFSet = Hered (Hod V B) δ.toZFSet ∧
      ∃ η, Next (Hod M A) δ η ∧ Next (Hod V B) δ η
  dichotomy : ∀ ⦃A⦄, IsPayoff (J M) Two A → ∀ S ∈ I M A,
    ∀ ⦃V⦄, Geology.Ground M V → ∀ ν : UniversalDet.Ord, ν.toZFSet ∈ V →
    Order.IsSuccLimit ν → ¬ Omega.CofOmega V ν →
      ∃ C, Omega.Club V ν C ∧ (C ⊆ S ∨ ∀ α ∈ C, α ∉ S)
  ramsey : ∀ ⦃A⦄, IsPayoff (J M) Two A →
    ∀ ⦃κ⦄, Omega.Big M κ → Elem (rankIn (I M A) κ) (I M A) id ∧ IsRamsey (I M A) κ

theorem all_of (d : Situation M) (w : Weak.Universal (J M)) : All M := by
  have u := dc d.m d.cnt d.u
  refine ⟨d,d.inner.zf,u,w,Integration.core d.inner.zf u w,?_,fixed_empty d.inner.zf,
    fun _ h=>d.hod h,?_,?_,?_,fun _ a _ h _ v _ z l e=>I.every_club d w a h v z l e,
    fun _ a _ k=>I.ramsey d w a k⟩
  · intro V v
    obtain ⟨_,_,_,b,g,rfl⟩ := v.2
    exact agreement d.m d.cnt d.u b g
  · intro A a V v
    obtain ⟨B,⟨i,t⟩,_⟩ := d.parameter a v
    refine ⟨⟨B,i,fun _ j=>j.unique v i⟩,?_⟩
    intro C j
    obtain rfl := j.unique v i
    exact ⟨t,j.restrict v,I.eq d w a v j,fun _ l _=>d.compose a v l j⟩
  · intro A a
    obtain ⟨_,l⟩ := d.first_exists
    obtain ⟨R,r,_,p⟩ := I.computed d w a l
    exact ⟨I.zfc d w a,I.sub d a,fun _ h o=>I.ordinal d h o,R,r,p⟩
  intro A a δ l
  exact ⟨d.measurable w a.1 l,I.rank d w a l,by rw [← I.rank d w a l]; exact I.elementary d w a l,
    I.successor d w a l,I.hereditary d w a l,fun _ _ v i o=>I.preserve d w a l v i o⟩

theorem on_pair {Ω : Cardinal.{0}} (j : Integration.Joint Ω D K W) :
    ∀ ⦃X⦄, Geology.Ground W X → All X := by
  have d : Situation W := ⟨j.zfc,j.countable,unbounded_supercompacts j.zfc.1 j.exteriorLarge⟩
  have t : Weak.Universal (J W) := by rw [J,← j.identity]; exact j.ta
  exact fun _ v=>all_of (d.up v) (ta d.m d.cnt d.u t v)

end
end V3Invariant
