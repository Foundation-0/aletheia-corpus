import Standard.Ranks
import UniversalDet.SeedPermit

namespace UniversalDet.Standard
noncomputable section
open ZFSet Limit Order
variable {η ζ a b κ : Ord} {j : Z → Z} {S : Z → Prop}

theorem ord_mem (h : a < η) : a.toZFSet ∈ vonNeumann η :=
  mem_vonNeumann.mpr ((Ordinal.rank_toZFSet _).trans_lt h)

abbrev RankMap (η ζ : Ord) (j : Z → Z) :=
  Elementary (fun _ => False) (vonNeumann η) (vonNeumann ζ) j

namespace RankMap
variable (e : RankMap η ζ j)
include e

theorem image (aη : a < η) : j a.toZFSet = (up j a).toZFSet :=
  (Iteration.maps_ordinal e (isTransitive_vonNeumann _) (isTransitive_vonNeumann _)
    (ord_mem aη) (isOrdinal_toZFSet a)).toZFSet_rank_eq.symm

theorem inside (aη : a < η) : up j a < ζ := mem_vonNeumann.mp (e.maps (ord_mem aη))

theorem strict (ab : a < b) (bη : b < η) : up j a < up j b := by
  have h := (e.mem (ord_mem (ab.trans bη)) (ord_mem bη)).mp
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr ab)
  rwa [e.image (ab.trans bη),e.image bη,Ordinal.toZFSet_mem_toZFSet_iff] at h

theorem number (w : Ordinal.omega0 < η) (n : ℕ) : j (natZ n) = natZ n := by
  have m (i : ℕ) : natZ i ∈ vonNeumann η := ord_mem ((Ordinal.natCast_lt_omega0 i).trans w)
  have u := isTransitive_vonNeumann η
  have v := isTransitive_vonNeumann ζ
  induction n with
  | zero =>
    have c : Expressible (fun _ (v : Fin 1 → Z) => ∀ a ∈ v 0, ¬ a = a) := by firstOrder
    have h := (c.transfer e u v (fun _ => natZ 0) (fun _ => m 0)).mp
      (by intro a i; simp [natZ] at i)
    ext a
    exact ⟨fun i => (h _ i rfl).elim, fun i => by simp [natZ] at i⟩
  | succ n ih =>
    have c : Expressible (fun _ (v : Fin 2 → Z) =>
      (∀ a ∈ v 1, a = v 0 ∨ a ∈ v 0) ∧ v 0 ∈ v 1 ∧ ∀ a ∈ v 0, a ∈ v 1) := by firstOrder
    have h : (∀ a ∈ j (natZ (n+1)), a = j (natZ n) ∨ a ∈ j (natZ n)) ∧
        j (natZ n) ∈ j (natZ (n+1)) ∧ ∀ a ∈ j (natZ n), a ∈ j (natZ (n+1)) :=
      (c.transfer e u v ![natZ n,natZ (n+1)]
        (by intro i; fin_cases i; exact m n; exact m (n+1))).mp
        (by simp [natZ_step,mem_insert_iff]; exact fun _ b => .inr b)
    rw [ih] at h
    ext a
    conv => rhs; rw [natZ_step,mem_insert_iff]
    exact ⟨h.1 _,fun p => p.elim (fun t => t.symm ▸ h.2.1) (h.2.2 _)⟩

theorem first_moved (w : Ordinal.omega0 < η) (h : a < η) (moved : j a.toZFSet ≠ a.toZFSet) :
    ∃ κ ≤ a, Ordinal.omega0 < κ ∧ MovesPast j κ κ := by
  obtain ⟨k,⟨hk,ne⟩,min⟩ := wellFounded_lt.has_min
    {x : Ord | x ≤ a ∧ j x.toZFSet ≠ x.toZFSet} ⟨a,le_rfl,moved⟩
  have fixed (x : Ord) (l : x < k) : j x.toZFSet = x.toZFSet :=
    Classical.byContradiction fun n => min x ⟨l.le.trans hk,n⟩ l
  have big : Ordinal.omega0 < k := by
    by_contra! low
    apply ne
    rcases low.eq_or_lt with rfl|lt
    · exact Seed.omega_iff.mp (((Seed.omega_code (0 : Fin 1)).transfer e
        (isTransitive_vonNeumann _) (isTransitive_vonNeumann _) (fun _ => omegaZ)
        (fun _ => ord_mem w)).mp (Seed.omega_iff.mpr rfl))
    obtain ⟨i,rfl⟩ := Ordinal.lt_omega0.mp lt
    exact e.number w i
  have t := hk.trans_lt h
  refine ⟨k,hk,big,fixed,?_⟩
  rw [e.image t,Ordinal.toZFSet_mem_toZFSet_iff]
  rcases lt_trichotomy k (up j k) with lt|eq|gt
  · exact lt
  · exact (ne ((e.image t).trans (congrArg _ eq.symm))).elim
  have z := e.strict gt t
  have l : up j (up j k) = up j k := by
    change (j (up j k).toZFSet).rank = _
    rw [fixed _ gt,Ordinal.rank_toZFSet]
  exact (z.ne l).elim

end RankMap
end
end UniversalDet.Standard
