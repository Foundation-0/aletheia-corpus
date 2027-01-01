import RealTest.Match

namespace VerificationMaster.RealTest
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Search.Code.Listing Classical
variable {W D T X Y I J H K L F G A B C E M R U s i j k x y z d a b u r w v g : Z}
variable {test : Z → Z → Prop} {size : Z → Z}
set_option maxHeartbeats 1400000

def Approximates (D K X Y : Z) (test : Z → Z → Prop) (size : Z → Z) :=
  ∀ x ∈ X, ∃ M, IsMeasure D K M ∧ ∃ L ∈ D,
    (AE M fun i => ev L i ∈ X ∧ size (ev L i) ∈ i) ∧
    (∀ y ∈ Y, AE M fun i => test (ev L i) y ↔ test x y)

/-- Local version at a prescribed initial ordinal. The bounds
are on the actual least indices and their successful values. -/
theorem at_K (m : ModelsZF D) (ad : AD D) (k : K ∈ D) (o : K.IsOrdinal) (n : Initial D K)
    (a : X ∈ D) (f : F ∈ D) (onto : ∀ y ∈ Y, ∃ z ∈ Cantor D, ev F z = y)
    (h : H ∈ D) (ord : H.IsOrdinal) (g : G ∈ D)
    (present : ∀ x ∈ X, ∃ i ∈ H, ∃ r ∈ Cantor D, ev (ev G i) r = x)
    (q : R ∈ D) (rel : ∀ x ∈ X, ∀ y ∈ Y, pair x y ∈ R ↔ test x y)
    (s : Fn D size) (l : b ∈ K) (bound : Bounded D H X G F R size b)
    (small : Emb D (indices D H X G F R) K) : Approximates D K X Y test size := by
  have old := indices_mem m a h f g q
  obtain ⟨E,e,v,j⟩ := tail m k o n old small l
  let U := Boundary.martin D
  have u : IsMeasure D (degrees D) U := Literature.martin m ad
  intro x t
  obtain ⟨i,hi,r,b',w⟩ := present _ t
  let p := chooseIndex H X G F R r x
  let B := indices D H X G F R
  let L := graphOn K (recover G E B r)
  have z : L ∈ D := graph_mem m k (recover_fn m g e old b')
  have approx_spec (d) (c : d ∈ degrees D) :=
    match_on m a ord f q bound b' t hi w c
  have fp := choose_fn m a h f g q b' t
  let index (d : Z) := ev E (p d)
  have idx : Fn D index := by unfold index p; model
  have hit (d) (c : d ∈ degrees D) : index d ∈ K := v.1 _ (approx_spec d c).1
  have all : AE U (fun d => index d ∈ K) := .of_all u hit
  let M := push D K U index
  have measure : IsMeasure D K M := push_measure m u k idx all
  have read (d) (c : d ∈ degrees D) : ev L (index d) = approx H X G F R r x d := by
    unfold L
    rw [ev_graph (hit _ c)]
    exact recover_eq v (approx_spec d c).1
  have ok : AE M fun i => ev L i ∈ X ∧ size (ev L i) ∈ i := by
    apply (push_event m u k idx all (p := fun i => ev L i ∈ X ∧ size (ev L i) ∈ i) (by model)).mpr
    apply AE.of_all u
    intro d c
    obtain ⟨i',a',b'',_⟩ := approx_spec _ c
    rw [read _ c]
    exact ⟨a',j _ i' b''⟩
  refine ⟨_,measure,_,z,ok,?_⟩
  intro y ty
  obtain ⟨z',hz,rfl⟩ := onto _ ty
  have xold := m.trans _ a t
  have zold := (mem_powers.mp hz).1
  have ae : AE M fun i => pair (ev L i) (ev F z') ∈ R ↔ pair x (ev F z') ∈ R := by
    apply (push_event m u k idx all (p := fun i =>
      pair (ev L i) (ev F z') ∈ R ↔ pair x (ev F z') ∈ R) (by model)).mpr
    exact (martin_fine m u hz).mono u fun d c y => by
      rw [read _ c]
      exact (approx_spec d c).2.2.2 _ y
  exact (ok.and measure ae).mono measure fun _ _ h =>
    (rel _ h.1.1 _ ty).symm.trans (h.2.trans (rel x t _ ty))

end
end VerificationMaster.RealTest
