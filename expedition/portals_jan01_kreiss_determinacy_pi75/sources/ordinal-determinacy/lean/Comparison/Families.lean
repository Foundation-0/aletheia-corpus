import Comparison.Service

/-! Parameterized separation in D and closure under the resulting
operations by naming a single graph for the whole domain. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing
variable {E R : Z} {k : ℕ} {v : Fin k → Z} {P : Binary (Fin k)}

theorem section_mem (m : ModelsZF D) (hb : B ∈ D) (p : Definable P)
    (hv : InModel D v) (ha : a ∈ D) : B.sep (P D v a) ∈ D := by
  let w : Fin (k+1) → Z := Fin.cases a v
  have u : InModel D w := Fin.cases ha hv
  exact (p (fun j => some j.succ) (some 0) none).sep m hb w u

def GraphTest (P : Binary (Fin k)) : Binary (Fin (k+1)) :=
  fun W v a s => (∀ x ∈ v 0, x ∈ s ↔ P W (fun j => v j.succ) a x)

theorem test_code (p : Definable P) : Definable (GraphTest P) := by
  intro β g a s
  unfold GraphTest
  firstOrder
  exact p (fun j => some (g j.succ)) (some a) none

theorem test_eq (hs : s ⊆ B) : (∀ x ∈ B, x ∈ s ↔ P D v a x) ↔ s = B.sep (P D v a) := by
  constructor
  · intro h
    ext x
    rw [mem_sep]
    exact ⟨fun e => ⟨hs e,(h _ (hs e)).mp e⟩,fun e => (h _ e.1).mpr e.2⟩
  · rintro rfl x hx
    exact mem_sep.trans (and_iff_right hx)

theorem Prepare.sets (m : ModelsZF D) (ha : A ∈ D) (hb : B ∈ D)
    (p : Definable P) (hv : InModel D v) :
    Prepare D (fun _ H => ∀ a ∈ A, a ∈ H → B.sep (P D v a) ∈ H) := by
  let w : Fin (k+1) → Z := Fin.cases B v
  have u : InModel D w := Fin.cases hb hv
  have r := internal_pairs m (m.product ha (m.power _ hb)) (test_code (@p)) u
  apply (Prepare.requests m r).refine_of
  intro Y _ _ H _ _ h a e k
  have q : B.sep (P D v a) ∈ powers D B :=
    mem_powers.mpr ⟨section_mem m hb (@p) hv (m.trans _ ha e),sep_subset⟩
  obtain ⟨s,hs,t⟩ := h a k _ (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨e,q⟩,
    fun _ f => mem_sep.trans (and_iff_right f)⟩)
  obtain ⟨d,g⟩ := pair_filterPairs.mp t
  exact (test_eq (P := P) (v := v) (D := D) (a := a)
    (mem_powers.mp (pair_mem_prod.mp d).2).2).mp g ▸ hs

abbrev Ternary (k : ℕ) := Z → (Fin k → Z) → Z → Z → Z → Prop
def Formula3 (P : Ternary k) := ∀ {β : Type} (g : Fin k → β) (a x y : β),
    Expressible (fun W u => P W (u ∘ g) (u a) (u x) (u y))

variable {Q : Ternary k}
def asPairs (Q : Ternary k) : Binary (Fin k) :=
  fun W v a z => ∃ x ∈ W, ∃ y ∈ W, z = pair x y ∧ Q W v a x y

theorem pairs_code (p : Formula3 Q) : Definable (asPairs Q) := by
  intro β g a z
  unfold asPairs
  firstOrder
  exact p (fun i => some (some (g i))) (some (some a)) (some none) none

theorem pairs_eq (m : ModelsZF D) (he : E ∈ D) :
    E.sep (asPairs Q D v a) = filterPairs E (Q D v a) := by
  ext z
  rw [mem_sep,filterPairs,mem_sep]
  refine and_congr_right fun e => ⟨?_,?_⟩
  · rintro ⟨x,_,y,_,k,h⟩
    exact ⟨x,y,k,h⟩
  · rintro ⟨x,y,rfl,h⟩
    exact ⟨x,fst_in m.trans (m.trans _ he e),y,snd_in m.trans (m.trans _ he e),rfl,h⟩

theorem family_mem (m : ModelsZF D) (he : E ∈ D) (p : Formula3 Q)
    (hv : InModel D v) (ha : a ∈ D) : filterPairs E (Q D v a) ∈ D :=
  (pairs_eq m he) ▸ section_mem m he (pairs_code (@p)) hv ha

theorem Prepare.graphs (m : ModelsZF D) (ha : A ∈ D) (he : E ∈ D)
    (p : Formula3 Q) (hv : InModel D v) :
    Prepare D (fun _ H => ∀ a ∈ A, a ∈ H → filterPairs E (Q D v a) ∈ H) := by
  apply (Prepare.sets m ha he (pairs_code (@p)) hv).refine_of
  intro Y _ _ H _ _ h a e k
  rw [← pairs_eq m he]
  exact h _ e k

theorem Prepare.pairs (m : ModelsZF D) (ha : A ∈ D) (hb : B ∈ D) :
    Prepare D (fun _ H => ∀ x ∈ A, x ∈ H → ∀ y ∈ B, y ∈ H → pair x y ∈ H) := by
  apply (Prepare.bound m (m.product ha hb)).refine_of
  intro Y _ tr H _ c b x a k y h l
  exact c.pairing k l (tr _ b (pair_mem_prod.mpr ⟨a,h⟩))

theorem Prepare.of_large (m : ModelsZF D) (h : A ∈ quasi D X) :
    Prepare D (fun _ H => H ∩ X ∈ A) := by
  obtain ⟨_,Y,hy,tr,s,K,hk,p⟩ := quasi_iff.mp h
  refine ⟨Y,hy,K,hk,?_⟩
  intro W _ _ u H hh inc c
  rw [← trace_restrict s H]
  exact p _ (trace_small m hy hh) (fun _ e => mem_inter.mpr ⟨inc e,(countable_parts hk).2 e⟩)
    (c.restrict tr u)

theorem Prepare.some_hull {P : Z → Z → Prop} (m : ModelsZF D) (dc : DC D)
    (h : Prepare D P) : ∃ Y ∈ D, ∃ H ∈ CountableIn D Y, P Y H := by
  obtain ⟨Y,hy,_,_,_,hk,v⟩ := h.realize m m.empty
  obtain ⟨H,hh,t,c⟩ := close m dc hy hk
  exact ⟨_,hy,_,hh,v _ hh t c⟩

end
end UniversalDet.TA
