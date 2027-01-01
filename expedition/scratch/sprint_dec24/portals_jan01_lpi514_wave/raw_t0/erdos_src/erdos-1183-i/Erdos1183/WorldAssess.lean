import Erdos1183.WorldDivision

/-! Compare the pre-opening law with the reference on a fixed site observation. -/
namespace Erdos1183.World.Lid.Setup
open Finset Law Growth Growth.Time Word Near Near.Schedule Near.Remote Near.Remote.Plane
open scoped Classical
noncomputable section

variable {P : World} {S T L : Finset ℕ} {i j k l m n u A B D J x y : ℕ}
    {G Ω Ξ Y ι : Type*} [Fintype G] [DecidableEq G] (v : Setup P S L J n G)
variable [Fintype Ω] {R : Ω → Record} {μ ν : Law Ω} {k : v.First Ω}
namespace Division
variable {v} (d : v.Division k R μ A B)
    {a b : Ω} {c : ℝ} {ρ : Law (Ω × v.Draws)}

theorem compare (ht : T ⊆ S) (hb : B ≤ J) (ha : 0 < μ.mass a) :
    Dominates (product (k.law a)) (d.target a) Set.univ
      (fun y => P.peek S A B T (v.next R (a,y)))
      (Real.exp (slabFee B J * (((wanted P J ht).card * (Fintype.card G+1) : ℕ) : ℝ))) := by
  have he : SameOn k a d.saved ((R a).before A B) d.fresh (wanted P J ht) :=
    fun w _ => d.compatible _ ha w
  intro f hf hn
  rw [cut_univ]
  have hw : v.plane.Uses (wanted P J ht) f := by
    intro y z h
    exact hf y z (v.write_peek hb ht (r := R a) rfl h)
  have eq := he.compare hw hn
    (slabFee_pos _ _).le (fun g hg => slabFee_le (J := J) (d.clock g hg))
  exact eq

end Division
end
end Erdos1183.World.Lid.Setup
