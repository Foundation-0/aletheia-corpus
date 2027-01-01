import RealTest.Tail

namespace VerificationMaster.RealTest
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Search.Code.Listing Classical
variable {W D T X Y I J H K L F G A B C E M R U s i j k x y z d a b u r w v g : Z}
variable {test : Z → Z → Prop} {size : Z → Z}
set_option maxHeartbeats 1400000

def answers (R F x d : Z) := d.sep fun z => pair x (ev F z) ∈ R
def sample (r R F x d : Z) := pair r (pair d (answers R F x d))
def chooseIndex (H X G F R r x d : Z) := witness H X G F R (sample r R F x d)
def approx (H X G F R r x d : Z) := ev (ev G (chooseIndex H X G F R r x d)) r

theorem choose_fn (m : ModelsZF D) (a : X ∈ D) (h : H ∈ D) (f : F ∈ D) (g : G ∈ D)
    (q : R ∈ D) (s : r ∈ Cantor D) (u : x ∈ X) : Fn D (chooseIndex H X G F R r x) := by
  have k := witness_fn m a h f g q
  have e := (mem_powers.mp s).1
  have v := m.trans _ a u
  apply k.use
  unfold sample answers
  model

theorem sample_ok (m : ModelsZF D) (f : F ∈ D) (q : R ∈ D)
    (s : r ∈ Cantor D) (v : x ∈ D) (w : d ∈ degrees D) :
    sample r R F x d ∈ samples D := by
  have e : d ∈ CountableIn D (Cantor D) := by
    obtain ⟨y,z,rfl⟩ := im_iff.mp w
    exact Machine.small_degree m z
  obtain ⟨old,sub⟩ := countable_parts e
  have b : answers R F x d ∈ D := Rel.sep m old (by model)
  exact pair_mem_prod.mpr ⟨s,pair_mem_prod.mpr
    ⟨e,subset_count m e b sep_subset (fun _ k => sub (mem_sep.mp k).1)⟩⟩

theorem match_on (m : ModelsZF D) (a : X ∈ D) (o : H.IsOrdinal) (f : F ∈ D)
    (q : R ∈ D) (l : Bounded D H X G F R size b) (s : r ∈ Cantor D) (u : x ∈ X)
    (j : i ∈ H) (e : ev (ev G i) r = x) (w : d ∈ degrees D) :
    chooseIndex H X G F R r x d ∈ indices D H X G F R ∧
    approx H X G F R r x d ∈ X ∧ size (approx H X G F R r x d) ∈ b ∧
    ∀ z ∈ d, pair (approx H X G F R r x d) (ev F z) ∈ R ↔ pair x (ev F z) ∈ R := by
  have p := sample_ok m f q s (m.trans _ a u) w
  let A := options H X G F R r d (answers R F x d)
  have t : i ∈ A := by
    refine mem_sep.mpr ⟨j,e.symm ▸ u,?_⟩
    intro z k
    rw [e,answers,mem_sep,and_iff_right k]
  have c : chooseIndex H X G F R r x d ∈ A := by
    simp only [chooseIndex,witness,sample,left_pair,right_pair]
    exact Coding.minimum o (show A ⊆ H from sep_subset) ⟨_,t⟩
  obtain ⟨_,v,y⟩ := mem_sep.mp c
  have z : witnessValue H X G F R (sample r R F x d) = approx H X G F R r x d := by
    unfold witnessValue approx chooseIndex sample
    rw [left_pair]
  refine ⟨im_iff.mpr ⟨_,p,rfl⟩,v,?_,?_⟩
  · rw [←z]
    exact l _ p (by rwa [z])
  intro z k
  exact (y _ k).trans (mem_sep.trans (and_iff_right k))

def recover (G E A r j : Z) := ev (ev G (⋃₀ (A.sep fun i => ev E i = j))) r

theorem recover_fn (m : ModelsZF D) (g : G ∈ D) (e : E ∈ D) (a : A ∈ D)
    (s : r ∈ Cantor D) : Fn D (recover G E A r) := by
  have z := (mem_powers.mp s).1
  unfold recover
  model

theorem recover_eq (g : Injects A K E) (a : i ∈ A) :
    recover G E A r (ev E i) = ev (ev G i) r := by
  have k : (⋃₀ (A.sep fun j => ev E j = ev E i)) = i :=
    singleton_union a fun j t => ⟨g.2 j t i a,by rintro rfl; rfl⟩
  rw [recover,k]

end
end VerificationMaster.RealTest
