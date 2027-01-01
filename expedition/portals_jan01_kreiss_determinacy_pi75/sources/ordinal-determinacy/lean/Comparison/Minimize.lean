import Comparison.Rounds

/-! One internal restriction retaining every minimizer on every fiber.
The parameter p will be the whole tape at the time of the request. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion Tape
namespace Tuples
variable {R S P n k j x y p q r l G O E N : Z} {w : Weak.Program D X}

def Rated (D p F i t k : Z) := ∃ v ∈ D, ∃ u ∈ D,
  v = pair i t ∧ u = pair p v ∧ pair u k ∈ F

def Minimal (D P G F p R i t : Z) :=
  ∃ k ∈ G, Rated D p F i t k ∧
    ∀ j ∈ k, ∀ s ∈ P, pair i s ∈ R → ¬ Rated D p F i s j

def keep (D P G F p R : Z) := filterPairs R (Minimal D P G F p R)

def Keeps (D I P G F p R S : Z) :=
  ∀ i ∈ I, ∀ t ∈ P, pair i t ∈ S ↔ pair i t ∈ R ∧ Minimal D P G F p R i t

theorem keep_mem (m : ModelsZF D) (hp : p ∈ D) (hr : R ∈ D)
    (hP : P ∈ D) (hg : G ∈ D) (hf : F ∈ D) : keep D P G F p R ∈ D := by
  have a : Definable (α := Fin 5) (fun W v => Minimal W (v 0) (v 1) (v 2) (v 3) (v 4)) := by
    intro β g x y; unfold Minimal Rated; firstOrder
  have h : InModel D ![P,G,F,p,R] := by
    intro i; fin_cases i; exact hP; exact hg; exact hf; exact hp; exact hr
  exact internal_pairs m hr (@a) h

theorem rated_iff (m : ModelsZF D) (hf : F ∈ D) :
    Rated D p F i t k ↔ pair (pair p (pair i t)) k ∈ F := by
  constructor
  · rintro ⟨_,_,_,_,rfl,rfl,h⟩; exact h
  · intro h
    have a := fst_in m.trans (m.trans _ hf h)
    exact ⟨_,snd_in m.trans a,_,a,rfl,rfl,h⟩

theorem keep_iff : pair i t ∈ keep D P G F p R ↔ pair i t ∈ R ∧ Minimal D P G F p R i t :=
  pair_filterPairs

theorem keeps_keep : Keeps D I P G F p R (keep D P G F p R) :=
  fun _ _ _ _ => keep_iff

theorem Keeps.sub (h : Keeps D I P G F p R S) (hs : S ⊆ prod I P) : S ⊆ R := by
  intro z hz
  obtain ⟨i,hi,t,ht,rfl⟩ := mem_prod.mp (hs hz)
  exact ((h i hi t ht).mp hz).1

theorem keep_move (c : Arena D I Y U) (hr : R ∈ moves D I Y U) (hp : p ∈ D)
    (hg : G ∈ D) (hf : F ∈ D) (o : G.IsOrdinal)
    (fn : IsFunc (prod N (prod I (Positions D Y))) G F) (inN : p ∈ N) :
    keep D (Positions D Y) G F p R ∈ moves D I Y U := by
  have m := c.zf
  have h := data hr
  apply shrink c hr (keep_mem m hp h.1 (positions_in m c.domain) hg hf)
    (by unfold keep filterPairs; exact sep_subset)
  intro i hi
  obtain ⟨a,t,b,e⟩ := mem_sep.mp hi
  obtain ⟨k,hk,q⟩ := (isFunc_iff.mp fn).2.2 _
    (pair_mem_prod.mpr ⟨inN,pair_mem_prod.mpr ⟨a,b⟩⟩)
  obtain ⟨j,⟨hj,s,hs,r,u⟩,least⟩ := ZFSet.mem_wf.has_min
    {z | z ∈ G ∧ ∃ s ∈ Positions D Y, pair i s ∈ R ∧ Rated D p F i s z}
    ⟨k,hk,t,b,e,(rated_iff m hf).mpr q⟩
  exact ⟨s,hs,keep_iff.mpr ⟨r,_,hj,u,
    fun l lt v hv f g => least l ⟨o.mem_trans lt hj,v,hv,f,g⟩ lt⟩⟩

/-- The first clause handles Empty's actual referee request. The
second responds to the immediately preceding move at the current tape. -/
def minimize : Rule 7 := fun W v n p l r z =>
  (n ∈ v 0 → ∃ u ∈ W, u = pair l r ∧ pair u z ∈ v 1) ∧
  (n ∉ v 0 → ∃ j ∈ n, ∃ R ∈ v 2, ∃ S ∈ v 2, Succ j n ∧ pair j R ∈ l ∧
    z = pair r S ∧ Keeps W (v 3) (v 4) (v 5) (v 6) p R S)

theorem minimize_code : Coded minimize := by
  intro β g n p l r z
  unfold minimize Succ Keeps Minimal Rated; firstOrder

theorem prior (x : Play (Letter X)) {n : ℕ} (e : j ∈ natZ (n+1)) (k : Succ j (natZ (n+1)))
    (h : pair j R ∈ posZ (prefixAt x (n+1))) : R = (x n).val := by
  obtain ⟨i,_,rfl⟩ := natZ_cases e
  have eq := Nat.succ.inj (natZ_inj.mp ((succ_iff _ _).mp k))
  subst i
  exact (isFunc_iff.mp (Match.history x (n+1))).2.1 h (history_at x (Nat.lt_succ_self n))

theorem next_turn (n : ℕ) : turn (n+1) = .first ↔ turn n ≠ .first := by
  simp [turn]; omega

end Tuples

end
end UniversalDet.TA
