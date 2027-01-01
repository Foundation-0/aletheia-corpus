import Sample.Universe
import RealTest.Samples

namespace VerificationMaster.Sample
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Propagation
variable {W D K L I J N U V T F G H A B C X Y S Q P R E M Z' i j a b x y z r s t p q u v w : Z}
set_option maxHeartbeats 1700000
open Exclusion Classical
open Descent

open Literature.CodesAD Literature.Game
theorem real_prod (m : ModelsZF D) (a : ImageOf D (Cantor D) A) (b : ImageOf D (Cantor D) B) :
    ImageOf D (Cantor D) (prod A B) := by
  obtain ⟨F,f,i,a⟩ := a
  obtain ⟨G,g,j,b⟩ := b
  let q := fun z => pair (ev F (col D (natZ 0) z)) (ev G (col D (natZ 1) z))
  have r : Fn D q := by
    have o := m.omega_mem
    have w := table_mem m
    have c := natZ_mem m 0
    have d := natZ_mem m 1
    unfold q col num
    model
  apply image_fn m (cantor_mem m) r
  · exact fun _ l => pair_mem_prod.mpr ⟨value i (RealTest.col_real m 0 l),
      value j (RealTest.col_real m 1 l)⟩
  intro z e
  obtain ⟨x,u,y,v,rfl⟩ := mem_prod.mp e
  obtain ⟨t,p,rfl⟩ := a _ u
  obtain ⟨s,k,rfl⟩ := b _ v
  obtain ⟨a,b,_⟩ := find_cols m p k k
  have l := (mem_powers.mp k).1
  exact ⟨_,triple_old m (mem_powers.mp p).1 l l,by unfold q; rw [a,b]⟩

def tests (D : Z) :=
  let c := Cantor D
  prod c (prod (prod c c) (prod c (CountableIn D c)))

theorem tests_small (m : ModelsZF D) :
    tests D ∈ D ∧ ImageOf D (Cantor D) (tests D) := by
  have c := cantor_mem m
  have a : ImageOf D (Cantor D) (Cantor D) := image_fn m c
    (f := fun x => x) (by model) (fun _ i => i) (fun _ e => ⟨_,e,rfl⟩)
  exact ⟨m.product c (m.product (m.product c c) (m.product c (countable_in m c))),
    real_prod m a (real_prod m (real_prod m a a) (real_prod m a (countable_image m)))⟩

def ask (n : ℕ) (a b c s : Z) := pair (natZ n) (pair (pair a b) (pair c s))

theorem asked (m : ModelsZF D) (n : ℕ) (u : a ∈ Cantor D) (v : b ∈ Cantor D)
    (w : x ∈ Cantor D) (z : s ∈ CountableIn D (Cantor D)) : ask n a b x s ∈ tests D :=
  pair_mem_prod.mpr ⟨mem_powers.mpr ⟨natZ_mem m n,
    (show omegaZ.IsOrdinal from isOrdinal_toZFSet _).subset_of_mem (natZ_in_omega n)⟩,
    pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨u,v⟩,pair_mem_prod.mpr ⟨w,z⟩⟩⟩

end
end VerificationMaster.Sample
