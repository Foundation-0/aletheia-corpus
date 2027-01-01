import SupportBase.Arguments

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

variable {fixed : Bool} {Y J : Z}

theorem levels (m : ModelsZF D) (x : X ∈ D) (f : F ∈ D) (a : α.toZFSet ∈ D) :
    Uses D (fun r => ∀ β < α, r.Has β.toZFSet → r.Has (stage X F β)) := by
  obtain ⟨H,h,k⟩ := Recurrence.exists_history Construct.rule_code m (m.ordered x f)
    (isOrdinal_toZFSet _) a
  apply (Uses.one h).gives
  intro r b d β w v
  have t := Ordinal.toZFSet_mem_toZFSet_iff.mpr w
  obtain ⟨y,hy,p⟩ := k.entry m t
  obtain ⟨s,u⟩ := stage_value m x f (m.trans _ a t)
  have e := Recurrence.Value.unique m (isOrdinal_toZFSet β) hy s
    (k.value m (isOrdinal_toZFSet _) a h p) u
  rw [←e]
  obtain ⟨_,_,l,_⟩ := k
  exact b d v (isFunc_iff.mp l).2.1 p

def arena (D J F : Z) :=
  insert F ((J ∪ omegaZ) ∪ (Zone D J ∪ powers D (Zone D J)))

theorem area (m : ModelsZF D) (j : J ∈ D) (f : F ∈ D) :
    Area D J (arena D J F) := by
  have e := m.power _ (m.product m.omega_mem j)
  refine ⟨m.adjoin f (m.un (m.un j m.omega_mem) (m.un e (m.power _ e))),?_,?_,?_,?_⟩
  · exact fun _ h => mem_insert_of_mem _ (mem_union.mpr (.inl (mem_union.mpr (.inr h))))
  · exact fun _ h => mem_insert_of_mem _ (mem_union.mpr (.inl (mem_union.mpr (.inl h))))
  · exact fun _ h => mem_insert_of_mem _ (mem_union.mpr (.inr (mem_union.mpr (.inl h))))
  exact fun _ h => mem_insert_of_mem _ (mem_union.mpr (.inr (mem_union.mpr (.inr h))))

def Sample (fixed : Bool) (D X : Z) :=
  (fixed = true ∧ X = ∅) ∨ (fixed = false ∧ X = Cantor D)

theorem seeds (m : ModelsZF D) (c : Sample fixed D X) (s : X ⊆ Y) :
    Uses D (fun r => ∀ x ∈ X, Represents fixed r Y x) := by
  rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (Uses.one m.empty).gives fun _ _ _ _ h => (notMem_empty _ h).elim
  exact represents_real m s

theorem presentations (m : ModelsZF D) (x : X ∈ D) (f : F ∈ D) (a : α.toZFSet ∈ D)
    (u : Sample fixed D X) :
    ∃ r : Family D, ∃ Y ∈ D, ∀ z ∈ stage X F α, Represents fixed r Y z := by
  let J := stage X F α
  let Y := arena D J F
  have t := area m (stage_value m x f a).1 f
  have j : X ⊆ J := fun _ h => mem_stage.mpr (.inl h)
  have p := (seeds m u (fun _ h => t.inputs (j h))).join
    ((levels m x f a).join ((Uses.one f).join
      ((ops (fixed := fixed) m t.internal).join (represents_ord (fixed := fixed) m t.internal))))
  obtain ⟨r,⟨b,c,d,e,h⟩,_,v⟩ := p.realize m (m.un a m.omega_mem)
    (join_ord (isOrdinal_toZFSet _) (isOrdinal_toZFSet Ordinal.omega0))
  have sf : Seen fixed r Y F := ⟨mem_insert _ _,h _ (mem_insert _ _) d⟩
  have nat (i) : Seen fixed r Y (natZ i) :=
    let q := t.naturals (natZ_in_omega i)
    ⟨q,h _ q (v _ (mem_union.mpr (.inr (natZ_in_omega _))))⟩
  have layer (β : Ord) (l : β < α) : Seen fixed r Y (stage X F β) := by
    have q := t.inputs (mem_stage.mpr (.inr ⟨β,l,self_def _ _⟩))
    exact ⟨q,h _ q (c _ l (v _ (mem_union.mpr (.inl
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)))))⟩
  refine ⟨r,Y,t.internal,?_⟩
  suffices aux : ∀ γ ≤ α, ∀ z ∈ stage X F γ, Seen fixed r Y z from
    fun z hz => (aux α le_rfl z hz).2
  intro γ
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    intro g z hz
    have q := t.inputs (Construct.mono g hz)
    rcases mem_stage.mp hz with k|⟨β,l,k⟩
    · exact ⟨q,b _ k⟩
    have w := lt_of_lt_of_le l g
    exact next_seen m t (Construct.mono w.le) e (layer _ w) sf nat (ih _ l w.le)
      (stage_value m x f (m.trans _ a (Ordinal.toZFSet_mem_toZFSet_iff.mpr w))).1 f q k

end
end VerificationMaster.Support
