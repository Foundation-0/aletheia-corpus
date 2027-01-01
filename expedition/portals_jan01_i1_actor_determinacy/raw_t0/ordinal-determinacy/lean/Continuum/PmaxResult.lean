import Continuum.PmaxTransfer

namespace CanonicalContinuum.Star.Pmax
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Referee CanonicalContinuum.Matrix
local notation "Ord" => UniversalDet.Ord
variable {M N K V B W U T H X Y P Q R G F I J D A x y z p i j : Z}
variable {ρ α β γ δ κ : Ord} {ι : Type}
local notation "Ω₀" => Ordinal.omega0
local notation "Λ" => α.toZFSet
local notation "Κ" => ρ.toZFSet
open UniversalDet.Search.Code
open CanonicalContinuum.Star CanonicalContinuum.Star.Iterate
variable {E A₀ Z₀ L O L₁ D₁ B₁ k e q f g a b c t u v w h r S : Z}
variable {Φ : Theory}
variable {C : Z} {φ ψ : Form (Fin 1)} {high : Bool} {χ : Form (Fin 2)}
open CanonicalContinuum.Canonical (ContinuumTwo two_not_ch)
local notation "W₁" => extension K H
local notation "W₀" => extension K G

/-- Exactly the exterior witness used at the specified width. -/
def Input (Φ : Theory) (high : Bool) (V : Z) :=
  if high then Statement Φ V else WithFilter Φ V

theorem transfer (w : ListsFrom K V (Long.targetWidth high α β))
    (v : ListsFrom K B (Long.targetWidth high α β))
    (d : Long.CommonData K V) (b : Long.CommonData K B)
    (a : Next V Ω₀ α) (n : Next V α β) (s : ContinuumTwo V)
    (h : Input Φ high V) : Statement Φ B := by
  cases high
  · exact forget (both (ρ := α) w v d b a le_rfl h)
  exact wide w v d b a n s h

theorem pair (p : Long.Pair91 high V U α β γ φ ψ K G P R H Q T)
    (s : ContinuumTwo V) :
    ContinuumTwo W₁ ∧ ¬ Collapse.CH W₁ ∧ (Input Φ high V → Statement Φ W₁) := by
  have h : ContinuumTwo W₁ ∧ ¬ Collapse.CH W₁ := by
    cases high
    · exact narrow p (two_not_ch p.outer.1 s)
    exact p.split rfl s
  exact ⟨h.1,h.2,transfer p.before p.longLists p.comparison.before p.comparison.right.data
    p.first p.second s⟩

theorem mixed_pair (p : Flat.Shift.Pair91 high V U α β γ φ ψ K G P R H Q T)
    (s : ContinuumTwo V) :
    ContinuumTwo W₁ ∧ ¬ Collapse.CH W₁ ∧ (Input Φ high V → Statement Φ W₁) := by
  have h : ContinuumTwo W₁ ∧ ¬ Collapse.CH W₁ := by
    cases high
    · exact mixed_narrow p (two_not_ch p.outer.1 s)
    exact p.split rfl s
  exact ⟨h.1,h.2,transfer p.before p.longLists p.comparison.before p.comparison.right.data
    p.first p.second s⟩

def Extra (Φ : Theory) (high : Bool) (α β : Ord) (B : Z) :=
  Statement Φ B ∧ (high = true → Reflection.AtContinuum B α β)

theorem complete_match (t : Geology.Compared B C) (u : Canonical.Identity B C)
    (j : ¬ Collapse.CH B) (e : UniversalOD B ↔ Psi K) (f : UniversalOD C ↔ Psi K) :
    Psi K ↔ Canonical.MatchPair B C := by
  refine ⟨?_,fun k => f.mp k.determined⟩
  intro a
  have m := e.mpr a
  refine ⟨t,u,f.mpr a,⟨j,t.ch⟩,
    fun _ x _ p => ⟨(t.outcomes x p).2.1,(t.outcomes x p).2.2.2.1⟩,
    fun _ x _ _ => t.payoffs x,?_⟩
  intro ν x p A g o
  obtain ⟨y,z⟩ := (t.payoffs x).mp ⟨g,o⟩
  rcases m ν x p A y z with i|i
  · exact ⟨.first,((t.outcomes x y).2.1 .first).mpr i,i⟩
  exact ⟨.second,((t.outcomes x y).2.1 .second).mpr i,i⟩

theorem original (r : Reuse.Result93 χ high V K A B C α β γ) (s : ContinuumTwo V)
    (g : Input Φ high V) :
    Extra Φ high α β B ∧
    (Canonical.Long (Extra Φ high α β) B ↔ Psi K) ∧ (Psi K ↔ Canonical.MatchPair B C) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,rfl,rfl⟩ := r.pair
  obtain ⟨t,n,o⟩ := pair p (Φ := Φ) s
  have y : Extra Φ high α β _ := ⟨o g,fun e => (r.size e s).2.2⟩
  have z := r.comparison.right
  refine ⟨y,⟨fun k => r.recovered.test.mp k.2.2.2.2.2,
    fun k => ⟨z.zfc,z.count,z.large,t,y,r.recovered.test.mpr k⟩⟩,?_⟩
  exact complete_match r.two r.identity n r.recovered.test r.test

theorem mixed (r : Flat.Shift.Result96 χ high V K A B C α β γ) (s : ContinuumTwo V)
    (g : Input Φ high V) :
    Extra Φ high α β B ∧
    (Canonical.Long (Extra Φ high α β) B ↔ Psi K) ∧ (Psi K ↔ Canonical.MatchPair B C) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,rfl,rfl⟩ := r.pair
  obtain ⟨t,n,o⟩ := mixed_pair p (Φ := Φ) s
  have y : Extra Φ high α β _ := ⟨o g,fun e => (r.size e s).2.2⟩
  have z := r.comparison.right
  refine ⟨y,⟨fun k => r.recovered.test.mp k.2.2.2.2.2,
    fun k => ⟨z.zfc,z.count,z.large,t,y,r.recovered.test.mpr k⟩⟩,?_⟩
  exact complete_match r.two r.identity n r.recovered.test r.test

end
end CanonicalContinuum.Star.Pmax
