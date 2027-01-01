import Foundations.SeedOrderAbsolute

/-! Define the score of the least condition containing a given set
inside any of the extension models, using only fixed parameters. -/
namespace UniversalDet.Foundations.SeedOrder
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
open Blend
variable {β' ξ : Ord}
open Foundation
open OrderTest

def Samples (M w e U Γ P : Z) :=
  ∃ V ∈ M, ClubCode.Space M w U V ∧ (∀ p ∈ P, p ∈ V) ∧
    ∀ p ∈ V, p ∈ P ↔ e ∈ p ∧ Tower.Closes Γ U p

theorem samples_code (w e u g p : ι) :
    Expressible (fun W v => Samples W (v w) (v e) (v u) (v g) (v p)) := by
  unfold Samples
  apply Expressible.bound
  apply Expressible.conj (ClubCode.space_code _ _ _)
  apply Expressible.conj (by firstOrder)
  apply Expressible.boundedAll
  apply Expressible.iff (by firstOrder)
  apply Expressible.conj (by firstOrder)
  unfold Tower.Closes
  apply Expressible.boundedAll
  apply Tower.closed_code

theorem samples_iff (m : ModelsZF M) (u : U ∈ M) :
    Samples M omegaZ ∅ U Γ P ↔ P = conditions M U Γ := by
  constructor
  · rintro ⟨_,i,c,s,t⟩
    obtain rfl := ClubCode.unique m i c
    ext p
    exact ⟨fun a => condition_iff.mpr ⟨s _ a,(t _ (s _ a)).mp a⟩,
      fun a => (t _ (parts a).1).mpr (condition_iff.mp a).2⟩
  rintro rfl
  exact ⟨_,countable_in m u,ClubCode.space _ _,fun _ h => (parts h).1,
    fun _ i => condition_iff.trans (and_iff_right i)⟩

def Reads (M P R N X A a : Z) :=
  ∃ p ∈ P, Tower.Least P A p ∧ Scores M P R N X p a

theorem reads_code (p r n x b a : ι) :
    Expressible (fun W v => Reads W (v p) (v r) (v n) (v x) (v b) (v a)) := by
  unfold Reads
  apply Expressible.bounded
  apply Expressible.conj (by unfold Tower.Least; firstOrder)
  apply scores_code

theorem reads_iff (b : Base M P R) (cnt : (M : Set Z).Countable) (x : X ∈ M) :
    Reads M P R (filterName P) X A a ↔
      ∃ p, Tower.Least P A p ∧ a = score M P R X p := by
  exact ⟨fun ⟨_,i,t,r⟩ => ⟨_,t,(scores_iff b cnt x i).mp r⟩,
    fun ⟨_,t,r⟩ => ⟨_,t.1,t,(scores_iff b cnt x t.1).mpr r⟩⟩

def Reading (M w e K U Γ X A a : Z) :=
  ∃ P ∈ M, ∃ R ∈ M, ∃ N ∈ M, Samples M w e U Γ P ∧ EndShape K P R ∧
    FilterShape M P N ∧ Reads M P R N X A a

theorem reading_code : Expressible (fun W (v : Fin 8 → Z) =>
    Reading W (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) := by
  unfold Reading
  iterate 3 apply Expressible.bound
  apply Expressible.conj (samples_code _ _ _ _ _)
  apply Expressible.conj (by unfold EndShape EndExtends; firstOrder)
  apply Expressible.conj (shape_code _ _)
  apply reads_code

theorem reading_iff (m : ModelsZF M) (cnt : (M : Set Z).Countable)
    (k : K ∈ M) (u : U ∈ M) (r : Γ ∈ M) (x : X ∈ M) :
    Reading M omegaZ ∅ K U Γ X A a ↔
      ∃ p, Tower.Least (conditions M U Γ) A p ∧ a = localScore M K U Γ X p := by
  have i := conditions_mem m u r
  have b := step_base m k i
  constructor
  · rintro ⟨_,_,_,_,_,_,s,d,f,y⟩
    obtain rfl := (samples_iff m u).mp s
    obtain rfl := end_iff.mp d
    obtain rfl := (shape_iff m i).mp f
    exact (reads_iff b cnt x).mp y
  exact fun y => ⟨_,i,_,b.order.order,_,filterName_mem m i,(samples_iff m u).mpr rfl,
    end_iff.mpr rfl,(shape_iff m i).mpr rfl,(reads_iff b cnt x).mpr y⟩

end
end UniversalDet.Foundations.SeedOrder
