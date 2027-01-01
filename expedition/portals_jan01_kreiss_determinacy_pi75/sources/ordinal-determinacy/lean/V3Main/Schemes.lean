import V3Transfer.Hod
import V3Main.Example
import V3Main.Cantor
import V3Main.Strict
import V3Transfer.Becker
import V3Main.Eventual
import V3Reflection.Perfect
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open UniversalDet.Measure UniversalDet.TA UniversalDet.Foundations UniversalDet.Foundations.Berkeley
open UniversalDet.Expanded UniversalDet.OrdinalDefinition V3Transfer
variable {U V L E T : Z}
local notation "w₀" => omegaZ
open CanonicalContinuum.Binary hiding base top add unused separate generic_split large small_against union_small compatible chain
open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
local notation "E₀" => ε.toZFSet
local notation "𝟚" => natZ 2
local notation "P₀" => CanonicalContinuum.Binary.conditions M w₀ E₀
local notation "R₀" => reverse P₀
local notation "V₁" => extension M G

open V3Invariant

open UniversalDet.MitchellChoice.Descent UniversalDet.Search.Code.Foundation
local notation "J₀" => V3Invariant.J B

def Scheme (M : Z) :=
  ∀ κ : UniversalDet.Ord, κ.toZFSet ∈ M → 0 < κ →
    ∀ s : ℕ → Z, seqZ s ∈ M → (∀ i, (s i).IsOrdinal) →
      ∀ A, IsPayoff M κ.toZFSet A → Def M (Definition.With (seqZ s)) A → WinnerIn M κ.toZFSet A

theorem scheme_iff (p : PairProperties B C) : Scheme C ↔ Scheme B := by
  constructor
  · intro h κ k t s l o A a d
    obtain ⟨b,r⟩ := (p.parameters _ k _ l o A).mpr ⟨a,d⟩
    exact (p.winners _ k _ a).2.2.1.mp (h _ ((p.ordinals _).mpr k) t s ((p.lists s o).mpr l) o A b r)
  intro h κ k t s l o A a d
  have u := (p.ordinals _).mp k
  have v := (p.lists s o).mp l
  obtain ⟨b,r⟩ := (p.parameters _ u _ v o A).mp ⟨a,d⟩
  exact (p.winners _ u _ b).2.2.1.mpr (h κ u t s v o A b r)

theorem five_scheme (f : Five D W) : Scheme W := by
  intro κ k t s l o A a d
  obtain ⟨_,n,φ,v,r,b,e⟩ := def_iff.mp d
  have j (i : ℕ) : s i ∈ W := snd_in f.zfc.1.trans
    (f.zfc.1.trans _ l ((seqZ_apply s i _).mpr rfl))
  exact (f.games.2.2 _ k t A a s l (fun i => ⟨j i,o i⟩) n φ v r b e).2

theorem scheme_od (m : ModelsZF M) (f : Scheme M) : UniversalOD M := by
  let s : ℕ → Z := fun _ => ∅
  have i : seqZ s = graphOn omegaZ (fun _ => ∅) := by
    ext z
    rw [seqZ,mem_range,mem_graphOn]
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨_,natZ_in_omega n,rfl⟩
    rintro ⟨x,t,rfl⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases t
    exact ⟨n,rfl⟩
  have l : seqZ s ∈ M := by rw [i]; exact Boundary.graph_mem m m.omega_mem (by have a := m.empty; model)
  rintro κ k t A a ⟨z,n,φ,v,r,b,e⟩
  exact f κ k t s l (fun _ => isOrdinal_empty) A a
    (Def.intro z φ v r (fun i => Or.inl (b i)) e)

theorem distinct (g : Split D W B C) (f : Five X V) : V ≠ B ∧ V ≠ C :=
  let h := scheme_od f.zfc.1 (five_scheme f)
  ⟨fun e => g.negative.1 (e ▸ h),fun e => g.negative.2.1 (e ▸ h)⟩

def Exterior (B : Z) := ModelsZFC B ∧ (B : Set Z).Countable ∧ UnboundedExtendibles B

theorem reduce_one (Q T : Z → Prop) (u : ∀ ⦃B C⦄, PairProperties B C → (T C ↔ T B)) :
    (∃ B, Exterior B ∧ Canonical.ContinuumTwo B ∧ Q B ∧ T B) ↔
      ∃ B C, Exterior B ∧ Canonical.ContinuumTwo B ∧ Q B ∧ T B ∧
        Chosen B C ∧ PairProperties B C ∧ T C := by
  constructor
  · rintro ⟨B,x,h,q,t⟩
    obtain ⟨C,c⟩ := V3Transfer.companion x.1 x.2.1 x.2.2
    exact ⟨B,C,x,h,q,t,c,c.pair_properties,(u c.pair_properties).mpr t⟩
  rintro ⟨B,C,x,h,q,t,_⟩
  exact ⟨B,x,h,q,t⟩

def Reduction (T : Z → Prop) :=
  ∀ Q : Z → Prop, (∃ B, Exterior B ∧ Canonical.ContinuumTwo B ∧ Q B ∧ T B) ↔
      ∃ B C, Exterior B ∧ Canonical.ContinuumTwo B ∧ Q B ∧ T B ∧
        Chosen B C ∧ PairProperties B C ∧ T C

theorem reductions : Reduction UniversalOD ∧ Reduction Scheme :=
  ⟨fun Q => reduce_one Q _ (fun _ _ h => h.od),fun Q => reduce_one Q _ (fun _ _ h => scheme_iff h)⟩

end
end V3Main
