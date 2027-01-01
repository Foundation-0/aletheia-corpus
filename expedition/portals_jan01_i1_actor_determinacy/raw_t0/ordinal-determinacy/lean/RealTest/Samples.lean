import Exclusion.Bounds
import Literature.Seeds

namespace VerificationMaster.RealTest
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Search.Code.Listing Classical
variable {W D T X Y I J H K L F G A B C E M R U s i j k x y z d a b u r w v g : Z}
variable {test : Z → Z → Prop} {size : Z → Z}
set_option maxHeartbeats 1400000

/-- An internal set of countable observations. The second small set
records the positive answers within the first. -/
def samples (D : Z) := prod (Cantor D)
  (prod (CountableIn D (Cantor D)) (CountableIn D (Cantor D)))

theorem samples_mem (m : ModelsZF D) : samples D ∈ D :=
  m.product (cantor_mem m) (m.product (countable_in m (cantor_mem m)) (countable_in m (cantor_mem m)))

theorem col_real (m : ModelsZF D) (j : ℕ) (h : x ∈ Cantor D) :
    col D (natZ j) x ∈ Cantor D :=
  mem_powers.mpr ⟨(col_fn m (natZ_mem m j)).val (mem_powers.mp h).1,sep_subset⟩

theorem samples_image (m : ModelsZF D) : ImageOf D (Cantor D) (samples D) := by
  obtain ⟨E,h,f,l⟩ := countable_image m
  let read (z : Z) := pair (col D (natZ 0) z)
    (pair (ev E (col D (natZ 1) z)) (ev E (col D (natZ 2) z)))
  have a : Fn D read := by
    have o := m.omega_mem
    have q := table_mem m
    have i := natZ_mem m 0
    have j := natZ_mem m 1
    have k := natZ_mem m 2
    unfold read col num
    model
  apply image_fn m (cantor_mem m) a
  · intro x w
    exact pair_mem_prod.mpr ⟨col_real m _ w,pair_mem_prod.mpr
      ⟨value f (col_real m _ w),value f (col_real m _ w)⟩⟩
  intro z b
  obtain ⟨r,v,t,c,rfl⟩ := mem_prod.mp b
  obtain ⟨s,d,u,p,rfl⟩ := mem_prod.mp c
  obtain ⟨x,q,rfl⟩ := l _ d
  obtain ⟨y,g,rfl⟩ := l _ p
  obtain ⟨i,j,k⟩ := find_cols m v q g
  refine ⟨_,triple_old m (mem_powers.mp v).1 (mem_powers.mp q).1 (mem_powers.mp g).1,?_⟩
  unfold read
  rw [i,j,k]

def same (R F x d u : Z) := ∀ z ∈ d, pair x (ev F z) ∈ R ↔ z ∈ u

def options (H X G F R r d u : Z) :=
  H.sep fun i => ev (ev G i) r ∈ X ∧ same R F (ev (ev G i) r) d u

def witness (H X G F R q : Z) :=
  firstIn (options H X G F R (left q) (left (right q)) (right (right q)))

def witnessValue (H X G F R q : Z) := ev (ev G (witness H X G F R q)) (left q)

def indices (D H X G F R : Z) := im (samples D) (witness H X G F R)

theorem witness_fn (m : ModelsZF D) (a : X ∈ D) (h : H ∈ D) (f : F ∈ D)
    (g : G ∈ D) (q : R ∈ D) : Fn D (witness H X G F R) := by
  unfold witness firstIn options same left right
  model

theorem witnessValue_fn (m : ModelsZF D) (a : X ∈ D) (h : H ∈ D) (f : F ∈ D)
    (g : G ∈ D) (q : R ∈ D) : Fn D (witnessValue H X G F R) := by
  have d := witness_fn m a h f g q
  unfold witnessValue left
  generalize witness H X G F R = w at d ⊢
  model

theorem indices_mem (m : ModelsZF D) (a : X ∈ D) (h : H ∈ D) (f : F ∈ D)
    (g : G ∈ D) (q : R ∈ D) : indices D H X G F R ∈ D :=
  im_mem m (samples_mem m) (witness_fn m a h f g q)

theorem indices_image (m : ModelsZF D) (a : X ∈ D) (h : H ∈ D) (f : F ∈ D)
    (g : G ∈ D) (q : R ∈ D) : ImageOf D (Cantor D) (indices D H X G F R) := by
  apply (samples_image m).comp m (cantor_mem m)
  apply image_fn m (samples_mem m) (witness_fn m a h f g q)
  · exact fun _ k => im_iff.mpr ⟨_,k,rfl⟩
  exact fun _ k => im_iff.mp k

end
end VerificationMaster.RealTest
