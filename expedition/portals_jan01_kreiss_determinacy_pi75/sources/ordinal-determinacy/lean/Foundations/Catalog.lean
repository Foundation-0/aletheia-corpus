import Foundations.MasterLemma

/-! Internal ground records of canonical functions below an arbitrary
ordinal. The rank in each record is the ordinal represented at every
tower index. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}
open GHCode
variable {H : Z} {α : Ord} (b : Board M Y δ M)

def Catalog (α : Ord) (H : Z) :=
  ∀ a p, pair a p ∈ H ↔ ∃ β < α, a = β.toZFSet ∧
    ∃ f : Probe M Y δ, f.Visible M ∧ p = label f ∧ b.RepresentsAt f β

theorem catalog_exists (hd : δ.toZFSet ∈ M) (r : RepresentsAll b.tower)
    (ha : α.toZFSet ∈ M) : ∃ H ∈ M, Catalog b α H := by
  have m := b.ground
  obtain ⟨B,hb,sp⟩ := make_space m hd b.bound
  obtain ⟨E,he,ed⟩ := make_edges m b.bound hb
  let H := (prod α.toZFSet B).sep fun z =>
    ∃ a ∈ α.toZFSet, ∃ p ∈ B, z = pair a p ∧ Least M omegaZ Y B E ∅ p ∧
      Arena.Minimal M B E ∅ ∅ p a
  have code : Expressible (fun W (v : Option (Fin 6) → Z) =>
      ∃ a ∈ v (some 0), ∃ p ∈ v (some 1), v none = pair a p ∧
        Least W (v (some 2)) (v (some 3)) (v (some 1)) (v (some 4)) (v (some 5)) p ∧
        Arena.Minimal W (v (some 1)) (v (some 4)) (v (some 5)) (v (some 5)) p a) := by
    apply Expressible.bounded
    apply Expressible.bounded
    apply Expressible.conj
    · firstOrder
    apply Expressible.conj (least_code _ _ _ _ _ _) (min_code _ _ _ _ _)
  have h : H ∈ M := code.sep m (m.product ha hb) ![α.toZFSet,B,omegaZ,Y,E,∅] (by
    intro i; fin_cases i; exact ha; exact hb; exact m.omega_mem; exact b.bound; exact he; exact m.empty)
  refine ⟨H,h,?_⟩
  intro a p
  constructor
  · intro u
    obtain ⟨_,w,_,k,e,l,t⟩ := (mem_sep.mp u).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨f,hf,rfl⟩ := (sp.mem m hb).mp k
    have o := (isOrdinal_toZFSet _).mem w
    rw [← o.toZFSet_rank_eq] at w t ⊢
    have v := m.trans _ ha w
    obtain ⟨γ,c⟩ := (least_iff b hb sp he ed hd r hf).mp l
    obtain ⟨⟨i,d⟩,_⟩ := (minimal_iff b hb sp he ed hd r hf v).mp t
    exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mp w,rfl,f,hf,rfl,fun j => (c j).trans ((c i).symm.trans d)⟩
  rintro ⟨β,lt,rfl,f,hf,rfl,v⟩
  have w := Ordinal.toZFSet_mem_toZFSet_iff.mpr lt
  have k := visible m hb sp hf
  obtain ⟨i⟩ := b.some_index
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨w,k⟩,_,w,_,k,rfl,
    (least_iff b hb sp he ed hd r hf).mpr ⟨_,v⟩,
    (minimal_iff b hb sp he ed hd r hf (m.trans _ ha w)).mpr ⟨⟨i,v i⟩,fun j => (v j).ge⟩⟩

theorem Catalog.covers (hd : δ.toZFSet ∈ M) (r : RepresentsAll b.tower)
    (ha : α.toZFSet ∈ M) (h : Catalog b α H) {β : Ord} (lt : β < α)
    (ub : ∀ k, β.toZFSet ∈ (b.tower.images k).map Y) :
    ∃ f : Probe M Y δ, f.Visible M ∧ b.RepresentsAt f β ∧ pair β.toZFSet (label f) ∈ H := by
  obtain ⟨f,hf,v⟩ := represent b hd r (b.ground.trans _ ha
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)) ub
  exact ⟨f,hf,v,(h _ _).mpr ⟨_,lt,rfl,f,hf,rfl,v⟩⟩

end
end UniversalDet.Foundations.Persist
