import V3Main.Cohen
import V3Invariant.Escape
import V3Transfer.Many
import Continuum.Relative
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open CanonicalContinuum.Arithmetic CanonicalContinuum.Matrix CanonicalContinuum.Labels
open V3Reflection UniversalDet.OrdinalDefinition
variable {T Y c : Z}
open UniversalDet.Search.Code.Small CanonicalContinuum.Long
variable {L E U V q₀ : Z}
local notation "w₀" => omegaZ

open Tracks

open UniversalDet.Measure UniversalDet.TA UniversalDet.Foundations
open UniversalDet.MitchellChoice.Descent UniversalDet.Search.Code.Foundation
open UniversalDet.Foundations.Berkeley UniversalDet.Expanded
open V3Invariant
variable {W₁ W₂ S₁ : Z}
local notation "Λ" => κ.toZFSet
local notation "J₀" => V3Invariant.J B
namespace Trace

theorem inner (m : ModelsZFC B) (cnt : (B : Set Z).Countable)
    (large : UnboundedExtendibles B) (k : Λ ∈ B) (u : OrdNormal B Λ U) :
    OrdNormal J₀ Λ (U ∩ TA.powers J₀ Λ) := by
  have c := unbounded_supercompacts m.1 large
  have r := V3Invariant.canonical m cnt c
  have a := r.ordinals _ k (isOrdinal_toZFSet _)
  have sub := Berkeley.sub B
  have old : OldPlays J₀ B := by
    intro X b x i
    exact r.closed _ i (fun n => r.zf.trans _ b (x n).property)
  have t := restrictUltra r.zf sub old a u.toIsMeasure
  have y := r.zf.power _ a
  have i := (Berkeley.measures m cnt c Concrete.tower_theorem).absorb κ a _ y
    (fun _ => mem_powers) _ (m.1.intersection u.toIsMeasure.internal (sub y)) t
  exact restrictNormal r.zf sub a u ⟨t.down sub,i⟩ rfl

theorem ordered_rank (m : ModelsZF M) (d : DC M) (k : I ∈ M) (o : I.IsOrdinal)
    (v : WellOrdered (OrdNormal M I) (Mitchell M I)) (u : OrdNormal M I U) :
    ∃ a ∈ M, a.IsOrdinal ∧ AtRank M I U a := by
  have no : NoPath M (normals M I) (Descent.edges M I) := by
    intro f _ steps
    have z (n : ℕ) := (normal_member m k).mp (f n).property
    let P := fun V => ∃ n, (f n).val = V
    obtain ⟨_,⟨n,rfl⟩,h⟩ := v.2 P (by rintro _ ⟨n,rfl⟩; exact z n) ⟨_,0,rfl⟩
    have t := (edge_iff m k o (z (n+1)) (z n)).mp (steps n)
    apply v.1.1 _ (z n)
    rcases h _ ⟨n+1,rfl⟩ with e|e
    · rwa [e] at t
    exact v.1.2.1 _ _ _ (z n) (z (n+1)) (z n) e t
  have h := TA.good m d (normals_in m k) (Descent.edges_mem m k) no ((normal_member m k).mpr u)
  obtain ⟨x,b,t⟩ := (good_iff.mp h).2
  exact ⟨_,m.rankOrdinal b,isOrdinal_toZFSet _,_,b,t,rfl⟩

theorem ordered_def (m : ModelsZF M) (d : DC M) (k : I ∈ M) (o : I.IsOrdinal)
    (v : WellOrdered (OrdNormal M I) (Mitchell M I)) (u : OrdNormal M I U) :
    Def M IsOrdinal U := by
  obtain ⟨a,b,t,q⟩ := ordered_rank m d k o v u
  let j := fun i : Fin 4 => some i
  apply Def.by_unique m u.toIsMeasure.internal (Descent.query_code (j 0) (j 1) (j 2) (j 2) (j 3) none)
    ![I,w₀,∅,a]
  · intro i
    fin_cases i
    · exact parameter k o
    · exact parameter m.omega_mem (isOrdinal_toZFSet Ω₀)
    · exact parameter m.empty isOrdinal_empty
    · exact parameter b t
  intro Y _
  change Descent.Query M I w₀ ∅ ∅ a Y ↔ Y = U
  rw [query_iff m k b]
  constructor
  · rintro ⟨y,_,r⟩
    by_contra ne
    apply mem_irrefl a
    rcases v.1.2.2 Y U y u ne with e|e
    · exact Descent.increase m k o y u r q e
    exact Descent.increase m k o u y q r e
  rintro rfl
  refine ⟨u,?_,q⟩
  ext x
  exact ⟨fun h => (mem_inter.mp h).2,fun h => (notMem_empty _ h).elim⟩

theorem visible (m : ModelsZF B) : Definition.Class B IsOrdinal J₀ := by
  apply (Pred.of_code m (Berkeley.inside_code ())).change
  exact fun _ _ => Berkeley.inside_iff m

theorem view (m : ModelsZFC B) (cnt : (B : Set Z).Countable) (large : UnboundedExtendibles B)
    (ta : Weak.Universal J₀) (k : Λ ∈ B) (u : OrdNormal B Λ U) :
    Def B IsOrdinal (U ∩ TA.powers J₀ Λ) ∧ Def B IsOrdinal (TA.powers J₀ Λ) := by
  have c := unbounded_supercompacts m.1 large
  have r := V3Invariant.canonical m cnt c
  have a := r.ordinals _ k (isOrdinal_toZFSet _)
  have s := Berkeley.sub B
  have d := V3Invariant.dc m cnt c
  have v := mitchell_order r.zf d ta a (isOrdinal_toZFSet _)
  refine ⟨ascend s (visible m.1) (ordered_def r.zf d a (isOrdinal_toZFSet _) v
    (inner m cnt large k u)),ascend s (visible m.1) ?_⟩
  exact (parameter (T := IsOrdinal) a (isOrdinal_toZFSet _)).power r.zf

end Trace
end
end V3Main
