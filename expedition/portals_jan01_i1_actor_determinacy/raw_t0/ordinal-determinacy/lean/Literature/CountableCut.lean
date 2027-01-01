import Literature.Norm
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Cuts
open Pullback.CutTree
variable {S T E R' U' V' O : Z}
variable {n : ℕ}


def edgeSet (D : Z) := (prod (Cantor D) (Cantor D)).sep
  fun p => ∀ i ∈ right p, ∃ j ∈ left p, j ∈ i

def live (D I F : Z) := (prod (Cantor D) I).sep fun p => ev F (right p) ∈ left p

theorem next_iff (a : s ∈ Cantor D) (b : t ∈ Cantor D) :
    pair s t ∈ edgeSet D ↔ ∀ i ∈ t, ∃ j ∈ s, j ∈ i := by
  simp only [edgeSet,mem_sep,pair_mem_prod,a,b,left_pair,right_pair,true_and]

theorem live_iff (a : s ∈ Cantor D) (b : i ∈ I) :
    pair s i ∈ live D I F ↔ ev F i ∈ s := by
  simp only [live,mem_sep,pair_mem_prod,a,b,left_pair,right_pair,true_and]

theorem last (q : IsFunc omegaZ (Cantor D) Q)
    (e : ∀ n : ℕ, pair (ev Q (natZ n)) (ev Q (natZ (n+1))) ∈ edgeSet D)
    (h : natZ n ∈ ev Q (natZ (n+1))) : False := by
  have stop (m : ℕ) : ∀ i ∈ natZ m, i ∉ ev Q (natZ m) := by
    induction m with
    | zero => intro i k; simp [natZ] at k
    | succ m ih =>
      intro i k y
      obtain ⟨j,b,z⟩ := (next_iff (value q (natZ_in_omega _))
        (value q (natZ_in_omega _))).mp (e m) _ y
      obtain ⟨l,g,rfl⟩ := natZ_cases k
      obtain ⟨a,r,rfl⟩ := natZ_cases z
      exact ih _ (natZ_lt.mpr (show a < m by omega)) b
  exact stop _ _ (natZ_lt.mpr (Nat.lt_succ_self n)) h

theorem win (f : Boundary.Injects I omegaZ F) :
    wins D I (Cantor D) omegaZ (edgeSet D) (live D I F) := by
  intro a k Q _ q t
  have pairAt (j) (v : j ∈ omegaZ) := Fusion.pair_at q v
  have e (n : ℕ) := t _ (natZ_in_omega n) _ (natZ_in_omega (n+1))
    ((succ_iff _ _).mpr rfl) _ (value q (natZ_in_omega _)) _ (value q (natZ_in_omega _))
    (pairAt _ (natZ_in_omega _)) (pairAt _ (natZ_in_omega _))
  obtain ⟨n,z⟩ := omegaZ_cases (f.1 _ k)
  apply last (n := n) q (fun n => (e n).1)
  rw [z]
  exact (live_iff (value q (natZ_in_omega _)) k).mp (e (n+1)).2

end Cuts
end
end UniversalDet.Literature
