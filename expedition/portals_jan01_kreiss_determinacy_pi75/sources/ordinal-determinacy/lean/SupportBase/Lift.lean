import SupportBase.Represent

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

variable {a b c d k l p q u v Y G w t : Z} {r : Family D}

def args (a b c d : Z) := pair (pair a b) (pair c d)
def read (D a b c d t : Z) :=
  args (ev a (Game.col D (natZ 0) t)) (ev b (Game.col D (natZ 1) t))
    (ev c (Game.col D (natZ 2) t)) (ev d (Game.col D (natZ 3) t))
def applyTo (D Y G a b c d : Z) :=
  (prod (Cantor D) Y).sep fun e => ∃ t ∈ Cantor D, ∃ w ∈ Y, e = pair t w ∧
    pair (read D a b c d t) w ∈ G
def curry (D Y G : Z) :=
  graphOn (programs D Y) fun a => graphOn (programs D Y) fun b =>
    graphOn (programs D Y) fun c => graphOn (programs D Y) (applyTo D Y G a b c)

theorem curry_mem (m : ModelsZF D) (hy : Y ∈ D) (hg : G ∈ D) : curry D Y G ∈ D := by
  have i := programs_mem m hy
  have k := cantor_mem m
  have z := natZ_mem m 0
  have o := natZ_mem m 1
  have b := natZ_mem m 2
  have c := natZ_mem m 3
  have w := m.omega_mem
  have g := table_mem m
  unfold curry applyTo read args Game.col num
  apply graph_mem m i
  model

theorem apply_mem (m : ModelsZF D) (hy : Y ∈ D) (hg : G ∈ D)
    (ha : a ∈ programs D Y) (hb : b ∈ programs D Y)
    (hc : c ∈ programs D Y) (hd : d ∈ programs D Y) :
    applyTo D Y G a b c d ∈ programs D Y := by
  have u := curry_mem m hy hg
  have e := snd_in m.trans (m.trans _ u (pair_graphOn.mpr ⟨ha,rfl⟩))
  have f := snd_in m.trans (m.trans _ e (pair_graphOn.mpr ⟨hb,rfl⟩))
  have h := snd_in m.trans (m.trans _ f (pair_graphOn.mpr ⟨hc,rfl⟩))
  exact mem_powers.mpr ⟨snd_in m.trans (m.trans _ h (pair_graphOn.mpr ⟨hd,rfl⟩)),sep_subset⟩

theorem apply_edge : pair t w ∈ applyTo D Y G a b c d ↔ t ∈ Cantor D ∧ w ∈ Y ∧
    pair (read D a b c d t) w ∈ G := by
  constructor
  · intro h
    obtain ⟨_,_,f,_,g,k,p⟩ := mem_sep.mp h
    obtain ⟨rfl,rfl⟩ := pair_inj.mp k
    exact ⟨f,g,p⟩
  exact fun ⟨f,g,h⟩ => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨f,g⟩,_,f,_,g,rfl,h⟩

theorem apply_value (q : UniqueValues G) (e : pair t w ∈ applyTo D Y G a b c d) :
    ev (applyTo D Y G a b c d) t = w :=
  ev_eq (fun _ _ _ p s => q (apply_edge.mp p).2.2 (apply_edge.mp s).2.2) e

end
end VerificationMaster.Support
