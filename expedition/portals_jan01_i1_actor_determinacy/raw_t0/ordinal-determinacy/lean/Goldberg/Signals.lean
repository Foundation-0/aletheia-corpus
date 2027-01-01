import Goldberg.Observe

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}

def flags (D q s t : Z) := ∀ i ∈ omegaZ, ∀ j ∈ omegaZ,
  (num D i j ∈ col D (natZ 0) q → ev s j ∈ ev s i) ∧
  (num D i j ∈ col D (natZ 1) q → ev s i = ev s j) ∧
  (num D i j ∈ col D (natZ 2) q → ev s i = ev t j)

theorem flags_lim (m : ModelsZF D) {f g h : ℕ → Z} (r : RealLim f q)
    (a : DataLim g s) (b : DataLim h t) (u : Soon fun n => flags D (f n) (g n) (h n)) :
    flags D q s t := by
  intro i w j e
  have l := num_mem m w e
  have k := u.map fun _ v => v _ w _ e
  refine ⟨?_,?_,?_⟩
  · intro v
    obtain ⟨_,⟨⟨d,y⟩,z⟩,p⟩ := (((k.both (a _ w)).both (a _ e)).both (r.column m 0 _ l)).some
    rw [← y,← z]
    exact d.1 (p.mpr v)
  · intro v
    obtain ⟨_,⟨⟨d,y⟩,z⟩,p⟩ := (((k.both (a _ w)).both (a _ e)).both (r.column m 1 _ l)).some
    rw [← y,← z]
    exact d.2.1 (p.mpr v)
  intro v
  obtain ⟨_,⟨⟨d,y⟩,z⟩,p⟩ := (((k.both (a _ w)).both (b _ e)).both (r.column m 2 _ l)).some
  rw [← y,← z]
  exact d.2.2 (p.mpr v)

def tape (D x z y q : Z) :=
  CodesAD.link D (natZ 0) (CodesAD.link D (natZ 0) x z) (CodesAD.link D (natZ 0) y q)

theorem tape_real (m : ModelsZF D) (a : x ∈ Cantor D) (b : z ∈ Cantor D)
    (c : y ∈ Cantor D) (d : q ∈ Cantor D) : tape D x z y q ∈ Cantor D :=
  (CodesAD.links m 0 (CodesAD.links m 0 a b).1 (CodesAD.links m 0 c d).1).1

theorem tape_lim (m : ModelsZF D) {f g h p : ℕ → Z} (a : x ∈ Cantor D) (b : z ∈ Cantor D)
    (c : y ∈ Cantor D) (d : q ∈ Cantor D) (l : RealLim f x) (u : RealLim g z)
    (v : RealLim h y) (w : RealLim p q)
    (r : Soon fun i => f i ∈ Cantor D ∧ g i ∈ Cantor D ∧ h i ∈ Cantor D ∧ p i ∈ Cantor D) :
    RealLim (fun i => tape D (f i) (g i) (h i) (p i)) (tape D x z y q) :=
  RealLim.linked m 0 (CodesAD.links m 0 a b).1 (CodesAD.links m 0 c d).1
    (l.linked m 0 a b u (r.map fun _ j => ⟨j.1,j.2.1⟩))
    (v.linked m 0 c d w (r.map fun _ j => j.2.2))
    (r.map fun _ j => ⟨(CodesAD.links m 0 j.1 j.2.1).1,(CodesAD.links m 0 j.2.2.1 j.2.2.2).1⟩)

end
end VerificationMaster.Goldberg
