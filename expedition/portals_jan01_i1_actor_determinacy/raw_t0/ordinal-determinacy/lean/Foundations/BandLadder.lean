import Foundations.BandBounds

/-! An internal table assigning larger transitive ZFC models to
larger ordinal marks. The assignment and its use are transported
through every shift, including at new ordinals in the target. -/
namespace UniversalDet.Foundations.Band
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}

def Ascends (M ω z K B F : Z) := ∀ a ∈ K, Listing.OrdinalTest a →
  ∃ I ∈ K, pair a I ∈ F ∧ B ∈ I ∧ Level ω I ∧ Stretch.Maps M ω I z K z ∧
    ∀ b ∈ a, ∀ J ∈ K, pair b J ∈ F → J ∈ I

theorem ascends_code (ω z k b f : ι) :
    Expressible (fun M v => Ascends M (v ω) (v z) (v k) (v b) (v f)) := by
  unfold Ascends Listing.OrdinalTest
  apply Expressible.boundedAll
  apply Expressible.impl (by firstOrder)
  apply Expressible.bounded
  iterate 2 apply Expressible.conj (by firstOrder)
  apply Expressible.conj (level_code _ _)
  apply Expressible.conj (maps_code _ _ _ _ _)
  firstOrder

structure Ladder (M K B F : Z) : Prop where
  model : ModelsZF M
  top : K ∈ M
  base : B ∈ K
  deep : Deep M K
  table : F ∈ M
  unique : UniqueValues F
  rows : Ascends M omegaZ ∅ K B F

theorem ladder (m : ModelsZFC M) (u : UnboundedSupercompacts M)
    (sc : SupercompactIn M δ) (b : B ∈ rankIn M δ) :
    Ladder M (rankIn M δ) B (index M B δ) := by
  refine ⟨m.1,m.1.rank_mem sc.2.1.1,b,deep_cut m sc,index_mem m sc b,index_unique,?_⟩
  intro a i o
  have l := reaches m u sc b i (Listing.ordinal_iff.mp o)
  obtain ⟨h,k,t,p,_⟩ := mem_sep.mp (Comparison.Hull.uncollapse_spec l).1
  have g : pair a (Comparison.Hull.uncollapse (cuts M B δ) a) ∈ index M B δ :=
    pair_graphOn.mpr ⟨l,rfl⟩
  exact ⟨_,h,g,k,t,p,fun _ r _ _ f => before m.1 sc f g r⟩

structure Rung (M K B F a I : Z) : Prop where
  member : I ∈ K
  entry : pair a I ∈ F
  base : B ∈ I
  deep : Deep M I
  lower : ∀ b ∈ a, ∀ J ∈ K, pair b J ∈ F → J ∈ I

namespace Ladder
variable (d : Ladder M K B F)
include d

theorem select (i : a ∈ K) (o : a.IsOrdinal) : ∃ I, Rung M K B F a I := by
  obtain ⟨I,h,g,b,t,p,v⟩ := d.rows _ i (Listing.ordinal_iff.mpr o)
  exact ⟨I,h,g,b,d.deep.down d.model (d.model.trans _ d.top h) d.top t
    d.model.empty d.model.empty p,v⟩

theorem image (q : ModelsZF Q) (e : Elementary (fun _ => False) M Q j) :
    Ladder Q (j K) (j B) (j F) := by
  have m := d.model
  have b := m.trans _ d.top d.base
  refine ⟨q,e.maps d.top,(e.mem b d.top).mp d.base,d.deep.up m q.trans e d.top,
    e.maps d.table,e.unique m.trans q.trans d.table d.unique,?_⟩
  have p : Ascends Q (j omegaZ) (j ∅) (j K) (j B) (j F) :=
    ((ascends_code (0 : Fin 5) 1 2 3 4).transfer e m.trans q.trans ![omegaZ,∅,K,B,F]
      (by intro i; fin_cases i; exact m.omega_mem; exact m.empty; exact d.top
          exact b; exact d.table)).mp d.rows
  have z := Copy.number e m q.trans 0
  simp only [natZ,Nat.cast_zero,Ordinal.toZFSet_zero] at z
  rwa [Copy.omega e m q.trans,z] at p

theorem cut (t : ModelsZF (rankIn M η)) (k : K ∈ rankIn M η) (f : F ∈ rankIn M η)
    (h : Bounds M E C) (e : E ∈ rankIn M η) (c : C ∈ rankIn M η)
    (s : K ⊆ E) (w : K ∈ E) : Ladder (rankIn M η) K B F := by
  refine ⟨t,k,d.base,d.deep.restrict Preserve.low,f,d.unique,?_⟩
  intro a i o
  obtain ⟨_,l,g,b,r,p,v⟩ := d.rows _ i o
  have z := s d.deep.model.1.empty
  exact ⟨_,l,g,b,r,(absolute d.model t h e c (s l) z w z).mp p,v⟩

end Ladder
end
end UniversalDet.Foundations.Band
