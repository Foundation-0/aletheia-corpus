import Goldberg.Contest

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000


def Duel (D G X i F : Z) :=
  ∃ j ∈ omegaZ, Succ i j ∧ Beats D G (ev X i) (ev X j) F

theorem duel_pred (m : ModelsZF D) (g : G ∈ D) (e : X ∈ D) :
    Pred₂ D (Duel D G X) := by
  have c := cantor_mem m
  have w := m.omega_mem
  have z := m.empty
  unfold Duel Succ Beats Lip Delayed Prefix pay
  uniform

theorem against_infinite (m : ModelsZF D) (dc : DC D) (ad : AD D) (a : A ∈ D) (g : G ∈ D) :
    NoPath D A (gaps D A G) := by
  intro q e b
  have y (n : ℕ) : ev (playZ q) (natZ n) = (q n).val :=
    ev_eq (isFunc_iff.mp (play_isFunc _)).2.1 ((seqZ_apply _ _ _).mpr rfl)
  have c := cantor_mem m
  let B := powers D (prod (Cantor D) (Cantor D))
  have r (i) (u : i ∈ omegaZ) : ∃ F ∈ B, Duel D G (playZ q) i F := by
    obtain ⟨i,rfl⟩ := omegaZ_cases u
    have x := (q i).property
    have z := (q (i+1)).property
    obtain ⟨F,f,t⟩ := reflects m ad g (m.trans _ a x) (m.trans _ a z) ((gap x z).mp (b i))
    refine ⟨_,mem_powers.mpr ⟨f,t.1.1.1⟩,_,natZ_in_omega (i+1),(succ_iff _ _).mpr rfl,?_⟩
    rw [y,y]
    exact t
  obtain ⟨F,d,_,t⟩ := choices m dc (m.power _ (m.product c c)) (duel_pred m g e) r
  have fight (i : ℕ) : Beats D G (q i).val (q (i+1)).val (ev F (natZ i)) := by
    obtain ⟨j,h,l,p⟩ := t _ (natZ_in_omega i)
    rw [← (succ_iff _ _).mp l,y,y] at p
    exact p
  have cas : Cascade D F := by
    intro i h
    obtain ⟨i,rfl⟩ := omegaZ_cases h
    exact ⟨(fight i).1,Or.inl (fight i).2.1⟩
  obtain ⟨Q,_,f,v⟩ := cascade m d cas
  let y' := fun n => pay G (q n).val (ev Q (natZ n))
  obtain ⟨_,⟨n,rfl⟩,r'⟩ := ZFSet.mem_wf.has_min (Set.range y') ⟨_,0,rfl⟩
  apply r' _ ⟨n+1,rfl⟩
  dsimp [y']
  rw [v n]
  exact (fight n).2.2 _ (value f (natZ_in_omega _))

theorem game_order (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (a : A ∈ D) (g : G ∈ D) (h : Rated D A K G) : Order D A (gaps D A G) := by
  have r := gaps_in m a g
  refine ⟨m,a,r,TA.good m dc a r (against_infinite m dc ad a g),?_,?_⟩
  · intro x b y c z d e f
    rw [gap b c] at e
    rw [gap c d] at f
    exact (gap b d).mpr fun l => f (compose m h c b d ((total m ad a g b c).resolve_left e) l)
  intro x b y c z d
  simp only [gap b c,gap c d,gap b d,not_not]
  exact compose m h b c d

def gameRank (D A G : Z) := score D A (gaps D A G)

theorem game_le (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (a : A ∈ D) (g : G ∈ D) (h : Rated D A K G) (b : x ∈ A) (c : y ∈ A) :
    gameRank D A G x ⊆ gameRank D A G y ↔ Precedes D G x y := by
  have o := game_order m dc ad a g h
  refine ⟨fun t => by_contra fun d => mem_irrefl _ (t (o.lower b c ((gap b c).mpr d))),?_⟩
  exact fun t => o.le b c (fun l => (gap b c).mp l t)

end
end VerificationMaster.Goldberg
