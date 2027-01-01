import V3Invariant.Hered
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

/-- Uniform definition of the entire intersection in X from one relation on ω₁. -/
def Computed (M R x : Z) := ∃ K ∈ M, CardinalCode.Test M K ∧
    ∃ X ∈ M, CanonicalFact result_code M R K X ∧ x ∈ X

theorem computed_code (r x : ι) :
    Expressible (fun M v=>Computed M (v r) (v x)) := by
  unfold Computed
  apply Expressible.bound
  apply Expressible.conj (CardinalCode.code _)
  apply Expressible.bound
  apply Expressible.conj (canonical_fact_code result_code _ _ _) (by firstOrder)

theorem I.computed (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (l : OmegaOne M Δ) :
    ∃ R ∈ Hod M A, R ⊆ prod Δ Δ ∧ ∀ x, x ∈ I M A ↔ Computed M R x := by
  obtain ⟨R,h,s,F,_,t⟩ := d.presentation w a.1 l
  refine ⟨R,h,s,?_⟩
  intro x
  rw [union d w a]
  constructor
  · rintro ⟨κ,k,X,b,u⟩
    obtain ⟨V,B,j,r⟩ := d.step w a l k
    have eq := r.stage_unique b
    refine ⟨κ.toZFSet,k.2.1.1,CardinalCode.complete d.m.1 d.u k,_,Berkeley.sub _ b.1,?_,u⟩
    rw [eq]
    rw [eq] at b
    exact (canonical_fact result_code d).mpr ⟨Parameters.sub h,
      d.inner.ordinals _ k.2.1.1 (isOrdinal_toZFSet _),b.1,(r.result h s t).1⟩
  rintro ⟨K,y,g,X,_,f,u⟩
  obtain ⟨κ,eq⟩ : ∃ κ : UniversalDet.Ord, κ.toZFSet = K :=
    ⟨_,(Listing.ordinal_iff.mp g.1).toZFSet_rank_eq⟩
  rw [← eq] at y g f
  have k := (CardinalCode.iff_supercompact d.m.1 d.u y).mp g
  obtain ⟨V,B,j,r⟩ := d.step w a l k
  obtain ⟨_,_,p,_⟩ := r.decode h s t
  obtain ⟨_,q,_,b⟩ := (canonical_fact result_code d).mp f
  obtain rfl := b.unique d.inner.zf q p
  exact ⟨κ,k,_,(r.stage w).1,u⟩

/-- The main assertions for the same model I with arbitrary fixed set of reals. -/
theorem invariant (d : Situation M) (w : Weak.Universal (J M))
    (a : IsPayoff (J M) Two A) (l : OmegaOne M Δ) :
    ModelsZFC (I M A) ∧ I M A ⊆ Hod M A ∧ (∀ x ∈ M, IsOrdinal x → x ∈ I M A) ∧
    (∀ ⦃V⦄, Geology.Ground M V → ∃! B, Interprets M A V B ∧ IsPayoff (J V) Two B ∧
      I M A = I V B) ∧
    Cut M A δ = rankIn (I M A) δ ∧ Elem (Cut M A δ) (I M A) id ∧
    (∃ η, Limit.Packing.Next (Hod M A) δ η ∧ Limit.Packing.Next (I M A) δ η) ∧
    Hered (Hod M A) Δ = Hered (I M A) Δ := by
  refine ⟨I.zfc d w a,I.sub d a,fun _ u o=>I.ordinal d u o,?_,I.rank d w a l,
    I.elementary d w a l,I.successor d w a l,I.hereditary d w a l⟩
  intro V v
  obtain ⟨B,⟨i,c⟩,_⟩ := d.parameter a v
  exact ⟨B,⟨i,c,I.eq d w a v i⟩,fun _ b=>b.1.unique v i⟩

end
end V3Invariant
