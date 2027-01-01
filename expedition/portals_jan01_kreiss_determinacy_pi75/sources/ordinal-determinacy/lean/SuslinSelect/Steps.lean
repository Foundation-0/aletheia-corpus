import SuslinSelect.LastSteps

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
open Stronger.Cone Companion Boundary.ChoiceGame
open Game CodesAD

theorem edge_real (a : z ∈ edges D P x) : z ∈ Cantor D := by
  simp only [edges,mem_sep] at a
  exact a.1

theorem edgesRep (d : Bound D K) (h : Represented D K fun x y => ev P x ∈ ev P y) :
    Represented D K fun x y => y ∈ edges D P x := by
  have t := Represented.union d (fromSecond d 2 h) (fromSecond d 3 (everything d))
  apply (Represented.union d (simple d 1) (Represented.union d (fromFirst d) t)).congr
  intro x _ y b
  simp only [edges,mem_sep,and_iff_right b]
  apply or_congr_right
  apply or_congr_right
  constructor
  · rintro (⟨v,a,c,q⟩|⟨v,a,⟨c,_⟩,q⟩)
    · exact ⟨_,a,.inl c,q⟩
    exact ⟨_,a,.inr c,q⟩
  rintro ⟨v,a,c|c,q⟩
  · exact .inl ⟨_,a,c,q⟩
  exact .inr ⟨_,a,⟨c,trivial⟩,q⟩

def leaves (D : Z) := (prod (Cantor D) (Cantor D)).sep fun z => right z ∈ Sparse.stop D (left z)

def advance (D P A : Z) := (prod (Cantor D) (Cantor D)).sep fun z =>
  ∃ u ∈ edges D P (left z), pair u (right z) ∈ A

theorem leaves_iff (a : x ∈ Cantor D) (b : y ∈ Cantor D) :
    pair x y ∈ leaves D ↔ y ∈ Sparse.stop D x := by
  simp only [leaves,mem_sep,pair_mem_prod,a,b,left_pair,right_pair,true_and]

theorem advance_iff (a : x ∈ Cantor D) (b : y ∈ Cantor D) :
    pair x y ∈ advance D P A ↔ ∃ u ∈ edges D P x, pair u y ∈ A := by
  simp only [advance,mem_sep,pair_mem_prod,a,b,left_pair,right_pair,true_and]

structure Paths (D P : Z) (f : Z → Z) : Prop where
  old : Fn D f
  init : f (natZ 0) = leaves D
  next : ∀ n, f (natZ (n+1)) = advance D P (f (natZ n))

theorem paths (m : ModelsZF D) (hp : P ∈ D) : ∃ f, Paths D P f := by
  have C := m.product (cantor_mem m) (cantor_mem m)
  have k := next_fn m hp
  have l := Sparse.stop_fn m
  have a : leaves D ∈ D := by
    apply Rel.sep m C
    unfold left right
    generalize Sparse.stop D = s at l ⊢
    model
  have b : Fn D (fun z => advance D P (right z)) := by
    unfold advance left right
    generalize edges D P = g at k ⊢
    model
  obtain ⟨p,⟨f,h,t⟩,u,l⟩ := recurse (g := fun _ => advance D P) m a b
  exact ⟨_,h,(t 0).trans u,fun n => by rw [t,t,l]⟩

variable {f : Z → Z}

theorem Paths.finite (h : Paths D P f) (d : Bound D K)
    (r : Represented D K fun x y => ev P x ∈ ev P y) (a : i ∈ omegaZ) :
    Represented D K fun x y => pair x y ∈ f i := by
  obtain ⟨n,rfl⟩ := omegaZ_cases a
  clear a
  induction n with
  | zero =>
    rw [h.init]
    exact (terminal d).congr fun _ a _ b => (leaves_iff a b).symm
  | succ n ih =>
    rw [h.next]
    apply (Represented.compose d (edgesRep d r) ih).congr
    intro x a y b
    rw [advance_iff a b]
    exact ⟨fun ⟨_,_,k,l⟩ => ⟨_,k,l⟩,fun ⟨_,k,l⟩ => ⟨_,edge_real k,k,l⟩⟩

end
end VerificationMaster.SuslinSelect
