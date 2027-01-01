import Goldberg.Residual

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

def Envelope (D A K : Z) :=
  K ∈ D ∧ K.IsOrdinal ∧ ∅ ∈ K ∧ ∀ R, R ⊆ prod A A → Order D A R → lengthOf D A R ⊆ K

theorem envelope (m : ModelsZF D) (a : A ∈ D) (l : L ∈ D) (o : L.IsOrdinal) :
    ∃ K, Envelope D A K ∧ L ⊆ K := by
  let C := powers D (prod A A)
  let B := insert L (im C (lengthOf D A))
  have f : Fn D (lengthOf D A) := by
    unfold lengthOf
    apply Tm.image m (Tm.const a)
    apply score_term m a (Tm.var (some ())) (Tm.var none)
  have b : B ∈ D := m.adjoin l (im_mem m (m.power _ (m.product a a)) f)
  have inB {Y : Z} (h : Y ∈ B) (v : Y.IsOrdinal) : Y ∈ B.rank.toZFSet := by
    have t := Ordinal.toZFSet_mem_toZFSet_iff.mpr (rank_lt_of_mem h)
    rwa [v.toZFSet_rank_eq] at t
  have u := isOrdinal_toZFSet B.rank
  have g := inB (mem_insert _ _) o
  refine ⟨_,⟨m.rankOrdinal b,u,?_,?_⟩,u.subset_of_mem g⟩
  · rcases (show (∅ : Z).IsOrdinal by exact isOrdinal_empty).mem_trichotomous u with q|q|q
    · exact q
    · exact (notMem_empty _ (q.symm ▸ g)).elim
    exact (notMem_empty _ q).elim
  intro R s r
  exact u.subset_of_mem (inB (mem_insert_of_mem _ (im_iff.mpr
    ⟨_,mem_powers.mpr ⟨r.edges,s⟩,rfl⟩)) r.ordinal)

theorem marked (m : ModelsZF D) (dc : DC D) (ad : AD D) (a : A ∈ D)
    (v : Envelope D A K) (s : Dense D S) (h : Assign D A K H) (b : x ∈ A) :
    mark D A K S H i x ∈ K := by
  have e := desk_old m v.1 a h.1 (width_nat D i) (view_real s i)
  have g := game_order m dc ad a e (rating m dc v.1 v.2.1 h (width_nat D i) (view_real s i))
  exact v.2.2.2 _ sep_subset g (g.value b)

end
end VerificationMaster.Goldberg
