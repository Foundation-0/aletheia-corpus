import Boundary.Cones
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

namespace Step
variable (S : Step D I U)

def support : Z := (prod I (⋃₀ im I (ev S.Y))).sep fun z =>
  ∃ i ∈ I, ∃ x ∈ ev S.Y i, z = pair i x

theorem support_old (m : ModelsZF D) : S.support ∈ D := by
  have hi := dom S.base
  have hy := S.hy
  have t := im_mem (f := ev S.Y) m hi (by model)
  apply Rel.sep m (m.product hi (m.union _ t))
  model

theorem in_support (a : i ∈ I) (b : x ∈ ev S.Y i) : pair i x ∈ S.support :=
  mem_sep.mpr ⟨pair_mem_prod.mpr ⟨a,mem_sUnion.mpr ⟨_,im_iff.mpr ⟨_,a,rfl⟩,b⟩⟩,_,a,_,b,rfl⟩

def sum : Z := (powers D S.support).sep fun A => S.big fun i x => pair i x ∈ A

theorem sum_iff (a : A ∈ powers D S.support) :
    A ∈ S.sum ↔ S.big fun i x => pair i x ∈ A :=
  mem_sep.trans (and_iff_right a)

theorem sum_measure (m : ModelsZF D) : IsMeasure D S.support S.sum := by
  have d := S.support_old m
  have w := S.hw
  have u := S.base.internal
  have old : S.sum ∈ D := by
    apply Rel.sep m (m.power _ d)
    unfold Step.big
    model
  apply from_tests m d old sep_subset
  · intro A ha
    by_cases h : S.big fun i x => pair i x ∈ A
    · exact .inl ((S.sum_iff ha).mpr h)
    have a := (mem_powers.mp ha).1
    apply Or.inr
    exact (S.sum_iff (mem_powers.mpr ⟨m.difference d a,fun _ t => (mem_sdiff.mp t).1⟩)).mpr
      (S.mono (S.neg m (by unfold Pred₂; model) h) fun _ r _ t k =>
        mem_sdiff.mpr ⟨S.in_support r t,k⟩)
  · intro s hs
    have good := AE.count m S.base hs (P := fun A i =>
      A ∈ S.sum → AE (ev S.W i) fun x => pair i x ∈ A) (by model) (by
        intro A _
        by_cases a : A ∈ S.sum
        · exact AE.mono (mem_sep.mp a).2 S.base fun _ _ h _ => h
        · exact .of_all S.base fun _ _ h => (a h).elim)
    obtain ⟨i,a,k⟩ := good.get S.base
    have l := m.trans _ (dom S.base) a
    have h := S.fiber i a
    have t := AE.count m h hs (P := fun A x => A ∈ S.sum → pair i x ∈ A) (by model) (by
      intro A b
      by_cases r : A ∈ S.sum
      · exact (k _ b r).mono h fun _ _ e _ => e
      · exact .of_all h fun _ _ e => (r e).elim)
    obtain ⟨x,b,p⟩ := t.get h
    exact ⟨_,S.in_support a b,p⟩

theorem sum_event (m : ModelsZF D) {p : Z → Prop} (hp : Pred D p) :
    AE S.sum p ↔ S.big fun i x => p (pair i x) := by
  constructor
  · rintro ⟨A,a,b⟩
    exact S.mono (mem_sep.mp a).2 fun _ _ _ _ t => b _ t
  · intro t
    exact AE.of_sep ((S.sum_iff (mem_powers.mpr ⟨Rel.sep m (S.support_old m) hp,sep_subset⟩)).mpr
      (S.mono t fun _ a _ b k => mem_sep.mpr ⟨S.in_support a b,k⟩))

/-- A point of the sum is exactly an internal one-variable graph
on the tagged union. The relation below does not choose representatives. -/
def Represents (a : Pt D) (b : Unary D) :=
  ∀ i ∈ I, ∀ x ∈ ev S.Y i, a i x = b (pair i x)

theorem pack (m : ModelsZF D) (a : Pt D) : ∃ b, S.Represents a b := by
  let r := fun z y => ∃ i ∈ D, ∃ x ∈ D, z = pair i x ∧ y = a i x
  have u (z : Z) : ∀ p ∈ D, ∀ q ∈ D, r z p → r z q → p = q := by
    rintro _ _ _ _ ⟨i,_,x,_,rfl,rfl⟩ ⟨j,_,y,_,e,rfl⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    rfl
  have t : Fn D (fun z => pickValue D (r z)) := by
    apply Tm.pickValueOf (p := fun v => r (v ())) m
    · unfold r; pointwise
    · exact fun _ _ => u _
  refine ⟨⟨_,t⟩,?_⟩
  intro i hi x hx
  have l := m.trans _ (dom S.base) hi
  have k := m.trans _ (dom (S.fiber _ hi)) hx
  exact (pickValue_eq (u (pair i x))
    (a.code.closed _ (InModel.cons (v := fun _ => i) (fun _ => l) k)) ⟨_,l,_,k,rfl,rfl⟩).symm

theorem unpack (m : ModelsZF D) (b : Unary D) : ∃ a, S.Represents a b :=
  ⟨⟨fun i x => b (pair i x),b.code.use (Tm.ordered m (Tm.var (some ())) (Tm.var none))⟩,
    fun _ _ _ _ => rfl⟩

theorem transport (m : ModelsZF D) {a c : Pt D} {b d : Unary D}
    (h : S.Represents a b) (k : S.Represents c d) :
    (S.eq a c ↔ Same S.sum b d) ∧ (S.mem a c ↔ Belongs S.sum b d) := by
  unfold Same Belongs
  rw [S.sum_event m (p := fun i => b i = d i) (Tm.eq b.code d.code),S.sum_event m (p := fun i => b i ∈ d i) (Tm.mem b.code d.code)]
  constructor <;> apply AE.congr S.base <;> intro i t <;>
    apply AE.congr (S.fiber _ t) <;> intro x l <;> simp only [h _ t _ l,k _ t _ l]

end Step


end
end UniversalDet.Boundary

