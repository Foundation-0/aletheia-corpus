import Goldberg.Quantify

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

theorem bottom_test (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (p : Decodable D I P Q) (d : Displays D I P G)
    (a : Positive D A₀) (r : ContinuousAt D A₀ f) :
    DecideOn D A₀ fun z => Bottom D I (ev G (f z)) := by
  obtain ⟨u,j,b,q,t⟩ := p
  have v : RealCover D I P := ⟨u,j,b⟩
  apply forall_cover m dc ad (show RealCover D (powers D I) Q from q)
  have l := extend_pos m (extend_pos m a)
  have s := param_cont (A₀ := extend D A₀) m
  have y := param_cont (A₀ := extend D (extend D A₀)) m
  have e := Cross.pull m t l y (s.shift m)
  apply DecideOn.imp m (exists_cover m dc ad v (p₂ := fun z x => x ∈ ev Q (param D z)) e)
  apply exists_cover m dc ad v
  apply DecideOn.and m e
  apply forall_cover m dc ad v
  have h := extend_pos m l
  have b' := Cross.pull m t h (param_cont m) ((s.shift m).shift m)
  have c := d.2 h (y.shift m) (param_cont m) (((r.shift m).shift m).shift m)
  exact b'.imp m c.neg

theorem proper_test (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (p : Decodable D I P Q) (d : Displays D I P G)
    (a : Positive D A₀) (r : ContinuousAt D A₀ f) :
    DecideOn D A₀ fun z => Proper D I (ev G (f z)) := by
  have v : RealCover D I P := ⟨p.1,p.2.1,p.2.2.1⟩
  apply DecideOn.iff ((law_test m dc ad v d a r).and m (bottom_test m dc ad p d a r))
  intro x _ _
  rw [triple_law,Proper,and_assoc]

def EmbedsDown (I R S B : Z) :=
  ∀ x ∈ I, ∀ y ∈ I, pair x y ∈ B →
    ∀ u ∈ I, pair x u ∈ R → ∃ v ∈ I, pair y v ∈ S ∧ pair u v ∈ B

def LessHeight (D I R S : Z) := ∃ B ∈ powers D (prod I I),
  EmbedsDown I R S B ∧ ∃ y ∈ I, ∀ x ∈ I, ∃ v ∈ I, pair y v ∈ S ∧ pair x v ∈ B

theorem down_witness (r : Order D I R) (s : Order D I S)
    (l : lengthOf D I R ∈ lengthOf D I S) : LessHeight D I R S := by
  let B := (prod I I).sep fun z => score D I R (left z) = score D I S (right z)
  have m := r.model
  have p := m.product r.domain r.domain
  have f := score_fn m r.domain r.edges
  have g := score_fn m s.domain s.edges
  have b : B ∈ powers D (prod I I) := by
    refine mem_powers.mpr ⟨Rel.sep m p ?_,sep_subset⟩
    unfold left right
    model
  have e (x) (i : x ∈ I) (y) (j : y ∈ I) :
      pair x y ∈ B ↔ score D I R x = score D I S y := by
    simp only [B,mem_sep,pair_mem_prod,i,j,left_pair,right_pair,true_and]
  refine ⟨B,b,?_,?_⟩
  · intro x i y j t u k a
    have l' := r.lower i k a
    rw [(e _ i _ j).mp t] at l'
    obtain ⟨v,d,c,w⟩ := s.prior j l'
    exact ⟨_,d,c,(e _ k _ d).mpr w.symm⟩
  obtain ⟨y,j,t⟩ := im_iff.mp l
  refine ⟨_,j,?_⟩
  intro x i
  obtain ⟨v,d,c,w⟩ := s.prior j (t.symm ▸ r.value i : score D I R x ∈ score D I S y)
  exact ⟨_,d,c,(e _ i _ d).mpr w.symm⟩

end
end VerificationMaster.Goldberg
