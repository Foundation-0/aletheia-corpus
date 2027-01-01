import Comparison.Reals
import Comparison.Service

/-! Cut presents a subset. Choose uses the whole ordinal as one
and any other letter as zero. Both canonical bit representatives
are present when the ordinal is nonempty. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
namespace Cut
variable {R S P n k j x y p q r l G K W E O : Z} {w : Weak.Program D X}

abbrev Sets (D I : Z) := powers D I

def Survives (ω O X I p a : Z) :=
  ∀ n ∈ O, ∀ j ∈ ω, Succ n j → ∀ A ∈ X, ∀ B ∈ X,
    pair n A ∈ p → pair j B ∈ p → (a ∈ A ↔ B = I)

def game (D I : Z) := (sequences D (Sets D I)).sep fun p =>
  ∃ a ∈ I, Survives omegaZ (Weak.Device.rounds .first D) (Sets D I) I p a

theorem game_mem (m : ModelsZF D) (hi : I ∈ D) : IsPayoff D (Sets D I) (game D I) := by
  have hx := m.power _ hi
  have p : Expressible (fun _ (v : Option (Fin 4) → Z) =>
    ∃ a ∈ v (some 0), Survives (v (some 1)) (v (some 2)) (v (some 3)) (v (some 0)) (v none) a) := by
    unfold Survives Succ; firstOrder
  exact ⟨p.sep m (sequences_in m hx) ![I,omegaZ,Weak.Device.rounds .first D,Sets D I] (by
    intro i; fin_cases i; exact hi; exact m.omega_mem; exact Weak.Device.rounds_mem m _; exact hx),
    fun _ h => isFunc_iff_play.mp (mem_sep.mp (mem_sep.mp h).1).2⟩

def Matches (a I : Z) (x : Play (Letter X)) :=
    ∀ n, turn n = .first → (a ∈ (x n).val ↔ (x (n+1)).val = I)

theorem survives_iff (m : ModelsZF D) {x : Play (Letter C)} (sub : C ⊆ X) :
    Survives omegaZ (Weak.Device.rounds .first D) X I (playZ x) a ↔ Matches a I x := by
  constructor
  · exact fun h n e => h _ ((Weak.Device.round_iff m n).mpr e) _ (natZ_in_omega (n+1))
      ((succ_iff _ _).mpr rfl) _ (sub (x n).property) _ (sub (x (n+1)).property)
      ((seqZ_apply _ _ _).mpr rfl) ((seqZ_apply _ _ _).mpr rfl)
  · intro h n hn j _ s A _ B _ p q
    obtain ⟨i,rfl⟩ := omegaZ_cases (mem_sep.mp hn).1
    obtain rfl := (succ_iff _ _).mp s
    obtain rfl := (seqZ_apply _ _ _).mp p
    obtain rfl := (seqZ_apply _ _ _).mp q
    exact h _ ((Weak.Device.round_iff m i).mp hn)

theorem game_iff (m : ModelsZF D) {x : Play (Letter C)} (sub : C ⊆ Sets D I)
    (h : playZ x ∈ D) : playZ x ∈ game D I ↔ ∃ a ∈ I, Matches a I x := by
  let y : Play (Letter (Sets D I)) := fun n => incl sub (x n)
  have k : playZ x ∈ sequences D (Sets D I) := all_sequences y h
  rw [game,mem_sep,and_iff_right k]
  exact exists_congr fun a => and_congr_right fun _ => survives_iff m sub

theorem bits (m : ModelsZF D) (hi : I ∈ D) : I ∈ Sets D I ∧ (∅ : Z) ∈ Sets D I :=
  ⟨mem_powers.mpr ⟨hi,fun _ k => k⟩,mem_powers.mpr ⟨m.empty,fun _ t => (notMem_empty _ t).elim⟩⟩

def First (W ω P E F l r z : Z) :=
  ∃ k ∈ W, k = pair l r ∧ pair k z ∈ E ∧
    ∃ i ∈ ω, pair i z ∈ F ∧ ∀ j ∈ i, ∀ y ∈ P, pair j y ∈ F → pair k y ∉ E

theorem first_unique (u : UniqueValues F) (hx : x ∈ P) (hy : y ∈ P)
    (h : First D omegaZ P E F l r x) (k : First D omegaZ P E F l r y) : x = y := by
  obtain ⟨_,_,rfl,a,i,hi,b,s⟩ := h
  obtain ⟨_,_,rfl,c,j,hj,d,t⟩ := k
  have o := isOrdinal_toZFSet Ordinal.omega0
  rcases (o.mem hi).mem_trichotomous (o.mem hj) with lt|eq|lt
  · exact (t _ lt _ hx b a).elim
  · subst j; exact u b d
  · exact (s _ lt _ hy d c).elim

theorem first_exists (m : ModelsZF D) (he : E ∈ D) (e : Onto omegaZ P F)
    (h : ∃ z ∈ P, pair (pair l r) z ∈ E) : ∃ z ∈ P, First D omegaZ P E F l r z := by
  obtain ⟨z,hz,k⟩ := h
  obtain ⟨n,hn,t⟩ := e.2 _ hz
  obtain ⟨i,⟨hi,y,hy,r,q⟩,p⟩ := ZFSet.mem_wf.has_min
    {i | i ∈ omegaZ ∧ ∃ y ∈ P, pair i y ∈ F ∧ pair (pair l r) y ∈ E}
    ⟨n,hn,z,hz,t,k⟩
  exact ⟨_,hy,_,fst_in m.trans (m.trans _ he k),rfl,q,_,hi,r,
    fun j hj x hx b a => p j ⟨(isOrdinal_toZFSet Ordinal.omega0).mem_trans hj hi,x,hx,b,a⟩ hj⟩
end Cut

end
end UniversalDet.TA
