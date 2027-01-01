import Goldberg.SmallTuple

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}

def tupleOf (n p : Z) (q : Z → Z) := graphOn n (fun i => q (ev p i))

theorem Supplies.tuple {q : Z → Z} (s : Supplies D q R₀) (m : ModelsZF D) (dc : DC D)
    {v : Fin n → Z} (a : ∀ i, R₀ (v i)) :
    ∃ p ∈ hereditary D, tupleOf (natZ n) p q = Language.tuple v := by
  choose w h g using fun i => s.2 _ (a i)
  refine ⟨_,hc_tuple m dc h,?_⟩
  have e (i : Fin n) : ev (Language.tuple w) (natZ i.val) = w i :=
    ev_eq (isFunc_iff.mp (Language.tuple_fn h)).2.1 (Language.tuple_at w i)
  ext x
  constructor
  · intro t
    obtain ⟨_,j,rfl⟩ := mem_graphOn.mp t
    obtain ⟨k,b,rfl⟩ := natZ_cases j
    let i : Fin n := ⟨k,b⟩
    change pair (natZ i.val) (q (ev (Language.tuple w) (natZ i.val))) ∈ Language.tuple v
    rw [e,g]
    exact Language.tuple_at _ _
  intro t
  obtain ⟨i,rfl⟩ := mem_range.mp t
  exact pair_graphOn.mpr ⟨natZ_lt.mpr i.isLt,by rw [e,g]⟩

def decodeName (M G : Z) (q : Z → Z) (x : Z) :=
  ⋃₀ (M.sep (Construct.Extract (ev G (left (right x)))
    (tupleOf (left x) (right (right x)) q) (left x)))

theorem decodeName_fn (m : ModelsZF D) (a : M ∈ D) (b : G ∈ D)
    {q : Z → Z} (e : Fn D q) : Fn D (decodeName M G q) := by
  unfold Fn decodeName Construct.Extract tupleOf left right
  model

theorem decodeNamed (m : ModelsZF D) (dc : DC D) (a : M ∈ D)
    (l : ∀ n, ∀ B ∈ D, Derived D M ∅ (natZ n) B → ∃ i ∈ omegaZ, ev G i = B)
    {q : Z → Z} (s : Supplies D q R₀) (h : Named M R₀ x) :
    ∃ y ∈ hereditary D, decodeName M G q y = x := by
  obtain ⟨j,n,ψ,v,b,t,g⟩ := h
  obtain ⟨A,f,d,r⟩ := Construct.build m a m.empty ψ (fun i => Option.elim i n Fin.val) (n+1)
    (by rintro (_|i); exact Nat.lt_succ_self _; exact Nat.lt_succ_of_lt i.isLt)
  obtain ⟨i,u,k⟩ := l _ _ f d
  obtain ⟨p,y,z⟩ := s.tuple m dc t
  have v' := m.trans _ (Companion.positions_in m a) (Language.tuple_in m a b)
  have eq : M.sep (Construct.Extract A (Language.tuple v) (natZ n)) = ({x} : Z) := by
    ext w
    rw [mem_sep,mem_singleton]
    have w' (e : w ∈ M) := Construct.extract_iff m a f v' (Language.tuple_fn b)
      (v := v) (Language.tuple_at v) r w e
    have e : (fun z : Z => z ∈ (∅ : Z)) = (fun _ => False) :=
      funext fun _ => propext (iff_false_intro (notMem_empty _))
    simp_rw [e] at w'
    exact ⟨fun ⟨a,h⟩ => (g _ a).mp ((w' a).mp h),fun r =>
      ⟨r.symm ▸ j,(w' (r.symm ▸ j)).mpr ((g _ (r.symm ▸ j)).mpr r)⟩⟩
  have k' := objects_trans m m.omega_mem _ (omega_object m) u
  refine ⟨_,hc_pair m dc (ht_index m n) (hc_pair m dc k' y),?_⟩
  simp only [decodeName,left_pair,right_pair,k,z,eq,sUnion_singleton]

end
end VerificationMaster.Goldberg
