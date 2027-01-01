import Comparison.Tuples

/-! First illegal move loses. Empty starts, Nonempty shrinks, Empty
extends strictly. A win on a legal run needs a single old branch. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
namespace Tuples
variable {R S P n k j x y G : Z}

def Sub (a b : Z) := ∀ z ∈ a, z ∈ b
def Prolong (s t : Z) := Sub s t ∧ s ≠ t
def Grow (I P R S : Z) := ∀ i ∈ I, ∀ t ∈ P, pair i t ∈ S →
  ∃ s ∈ P, pair i s ∈ R ∧ Prolong s t
def shrinkLinks (X : Z) := filterPairs (prod X X) fun R S => Sub S R
def growLinks (I P X : Z) := filterPairs (prod X X) (Grow I P)

theorem link_mem (m : ModelsZF D) (hx : X ∈ D) (hi : I ∈ D) (hp : P ∈ D) :
    shrinkLinks X ∈ D ∧ growLinks I P X ∈ D := by
  have a : Definable (α := Fin 0) (fun _ _ R S => Sub S R) := by
    intro β g r s; unfold Sub; firstOrder
  have b : Definable (α := Fin 2) (fun _ v => Grow (v 0) (v 1)) := by
    intro β g r s; unfold Grow Prolong Sub; firstOrder
  have h : InModel D ![I,P] := by intro i; fin_cases i; exact hi; exact hp
  exact ⟨internal_pairs m (m.product hx hx) (@a) (v := Fin.elim0) (fun i => Fin.elim0 i),
    internal_pairs m (m.product hx hx) (@b) h⟩

def Link (w X L x n : Z) :=
  ∃ j ∈ w, ∃ R ∈ X, ∃ S ∈ X, Succ n j ∧ pair n R ∈ x ∧ pair j S ∈ x ∧ pair R S ∈ L

def FollowsUntil (w X O L x k : Z) :=
  ∀ i ∈ k, i ∈ O → Link w X L x i

def Fits (P i f R : Z) := ∃ t ∈ P, pair i t ∈ R ∧ Sub t f

def Branch (w X I P Y x : Z) :=
  ∃ i ∈ I, ∃ f ∈ Y, ∀ n ∈ w, ∀ R ∈ X, pair n R ∈ x → Fits P i f R

def FirstWins (w X O L G I P Y x : Z) :=
  (∀ j ∈ w, j ∉ O → FollowsUntil w X O L x j → Link w X G x j) ∧
    (FollowsUntil w X O L x w → ¬ Branch w X I P Y x)

def game (D I Y U : Z) :=
  let X := moves D I Y U
  let P := Positions D Y
  (sequences D X).sep (FirstWins omegaZ X (Weak.Device.rounds .first D)
    (shrinkLinks X) (growLinks I P X) I P (sequences D Y))

theorem game_mem (c : Arena D I Y U) : IsPayoff D (moves D I Y U) (game D I Y U) := by
  let X := moves D I Y U
  let P := Positions D Y
  have a := moves_mem c
  have b := positions_in c.zf c.domain
  obtain ⟨l,g⟩ := link_mem c.zf a c.index b
  have p : Expressible (fun _ (v : Option (Fin 8) → Z) =>
      FirstWins (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4))
        (v (some 5)) (v (some 6)) (v (some 7)) (v none)) := by
    unfold FirstWins FollowsUntil Link Succ Branch Fits Sub; firstOrder
  refine ⟨p.sep c.zf (sequences_in c.zf a) ![omegaZ,X,Weak.Device.rounds .first D,shrinkLinks X,
    growLinks I P X,I,P,sequences D Y] (by
      intro i; fin_cases i
      exact c.zf.omega_mem
      exact a
      exact Weak.Device.rounds_mem c.zf _
      exact l
      exact g
      exact c.index
      exact b
      exact sequences_in c.zf c.domain),?_⟩
  intro p h
  unfold game at h
  dsimp only at h
  exact isFunc_iff_play.mp (mem_sep.mp (mem_sep.mp h).1).2

theorem link_iff (x : Play (Letter X)) (n : ℕ) :
    Link omegaZ X L (playZ x) (natZ n) ↔ pair (x n).val (x (n+1)).val ∈ L := by
  constructor
  · rintro ⟨_,_,_,_,_,_,e,a,b,h⟩
    obtain rfl := (succ_iff _ _).mp e
    obtain rfl := (seqZ_apply _ _ _).mp a
    obtain rfl := (seqZ_apply _ _ _).mp b
    exact h
  · exact fun h => ⟨_,natZ_in_omega (n+1),_,(x n).property,_,(x (n+1)).property,
      (succ_iff _ _).mpr rfl,(seqZ_apply _ _ _).mpr rfl,(seqZ_apply _ _ _).mpr rfl,h⟩

def Shrinks (x : Play (Letter X)) :=
  ∀ n, turn n = .first → (x (n+1)).val ⊆ (x n).val

def Grows (I P : Z) (x : Play (Letter X)) :=
  ∀ n, turn n ≠ .first → Grow I P (x n).val (x (n+1)).val

def Realized (D I Y : Z) (x : Play (Letter X)) :=
  ∃ i ∈ I, ∃ f ∈ sequences D Y, ∀ n, Fits (Positions D Y) i f (x n).val

theorem shrink_at (x : Play (Letter X)) (n : ℕ) :
    Link omegaZ X (shrinkLinks X) (playZ x) (natZ n) ↔ (x (n+1)).val ⊆ (x n).val := by
  rw [link_iff,shrinkLinks,pair_filterPairs,and_iff_right
    (pair_mem_prod.mpr ⟨(x n).property,(x (n+1)).property⟩)]
  exact ⟨fun h _ k => h _ k,fun h _ k => h k⟩

theorem grow_at (x : Play (Letter X)) (n : ℕ) :
    Link omegaZ X (growLinks I P X) (playZ x) (natZ n) ↔ Grow I P (x n).val (x (n+1)).val := by
  rw [link_iff,growLinks,pair_filterPairs,and_iff_right
    (pair_mem_prod.mpr ⟨(x n).property,(x (n+1)).property⟩)]

theorem follows_iff (m : ModelsZF D) (x : Play (Letter X)) :
    FollowsUntil omegaZ X (Weak.Device.rounds .first D) (shrinkLinks X) (playZ x) omegaZ ↔
      Shrinks x := by
  constructor
  · exact fun h n a => (shrink_at x n).mp (h _ (natZ_in_omega _) ((Weak.Device.round_iff m n).mpr a))
  · intro h i hi e
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    exact (shrink_at x n).mpr (h _ ((Weak.Device.round_iff m n).mp e))

theorem branch_iff (x : Play (Letter X)) :
    Branch omegaZ X I (Positions D Y) (sequences D Y) (playZ x) ↔ Realized D I Y x := by
  constructor
  · rintro ⟨i,hi,f,hf,e⟩
    exact ⟨_,hi,_,hf,fun n => e _ (natZ_in_omega n) _ (x n).property ((seqZ_apply _ _ _).mpr rfl)⟩
  · rintro ⟨i,hi,f,hf,e⟩
    refine ⟨_,hi,_,hf,?_⟩
    intro n hn r _ h
    obtain ⟨j,rfl⟩ := omegaZ_cases hn
    obtain rfl := (seqZ_apply _ _ _).mp h
    exact e j

theorem first (m : ModelsZF D) {x : Play (Letter (moves D I Y U))}
    (win : playZ x ∈ game D I Y U) (s : Shrinks x) :
    Grows I (Positions D Y) x ∧ ¬ Realized D I Y x := by
  unfold game at win
  dsimp only at win
  obtain ⟨a,b⟩ := (mem_sep.mp win).2
  have f := (follows_iff m x).mpr s
  refine ⟨?_,fun h => b f ((branch_iff x).mpr h)⟩
  intro n no
  exact (grow_at x n).mp (a _ (natZ_in_omega _) (fun e => no ((Weak.Device.round_iff m n).mp e))
    (fun _ h => f _ ((isOrdinal_toZFSet Ordinal.omega0).mem_trans h (natZ_in_omega n))))

theorem second (m : ModelsZF D) {x : Play (Letter (moves D I Y U))} (hx : playZ x ∈ D)
    (win : playZ x ∉ game D I Y U) (g : Grows I (Positions D Y) x) :
    Shrinks x ∧ Realized D I Y x := by
  by_contra h
  apply win
  unfold game
  dsimp only
  refine mem_sep.mpr ⟨all_sequences x hx,?_,fun f b =>
    h ⟨(follows_iff m x).mp f,(branch_iff x).mp b⟩⟩
  intro i hi no _
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  exact (grow_at x n).mpr (g _ (fun e => no ((Weak.Device.round_iff m n).mpr e)))

end Tuples

end
end UniversalDet.TA
