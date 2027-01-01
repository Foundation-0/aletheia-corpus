import UniversalDet.Positions

/-! Finite portions of the turn rule are absolute and available in any
transitive ZF model. They will be finite certificates in a definition of
the unique play against two strategies. -/
namespace UniversalDet
noncomputable section
open ZFSet
variable {W : Z}

theorem natZ_step (n : ℕ) : natZ (n+1) = insert (natZ n) (natZ n) := by
  simp [natZ, Ordinal.toZFSet_add_one]

theorem omegaZ_eq : omegaZ = ZFSet.omega := by
  have nat_eq (n : ℕ) : natZ n = ZFSet.mk (PSet.ofNat n) := by
    induction n with
    | zero => rw [natZ, Nat.cast_zero, Ordinal.toZFSet_zero]; rfl
    | succ n ih => rw [natZ_step, ih]; rfl
  ext x
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := omegaZ_cases h
    rw [nat_eq]
    exact ZFSet.mk_mem_iff.mpr ⟨⟨n⟩, PSet.Equiv.rfl⟩
  · intro h
    have hx : ZFSet.mk x.out ∈ ZFSet.mk PSet.omega := by rw [ZFSet.mk_out]; exact h
    obtain ⟨⟨n⟩,hn⟩ := ZFSet.mk_mem_iff.mp hx
    have eq : ZFSet.mk x.out = ZFSet.mk (PSet.ofNat n) := ZFSet.sound hn
    rw [ZFSet.mk_out, ← nat_eq] at eq
    rw [eq]
    exact natZ_in_omega n

theorem ModelsZF.omega_mem (m : ModelsZF W) : omegaZ ∈ W := omegaZ_eq.symm ▸ m.infinity

namespace Match
def alt (zero n c : Z) : Prop :=
  ∀ i ∈ n, (i = zero → i ∈ c) ∧
    ∀ j ∈ i, (∀ r ∈ i, r ∈ j ∨ r = j) → (j ∈ c ↔ ¬ i ∈ c)

def ticks : ℕ → Z
  | 0 => ∅
  | i+1 => if i % 2 = 0 then insert (natZ i) (ticks i) else ticks i

theorem ticks_mem (m : ModelsZF W) (n : ℕ) : ticks n ∈ W := by
  induction n with
  | zero => exact m.empty
  | succ n ih =>
    rw [ticks]
    split
    · rw [ZFSet.insert_eq]
      exact m.un (by simpa only [ZFSet.pair_eq_singleton] using m.pair _ (natZ_mem m n) _ (natZ_mem m n)) ih
    · exact ih

theorem ticks_iff (i n : ℕ) :
    natZ i ∈ ticks n ↔ i < n ∧ i % 2 = 0 := by
  induction n with
  | zero => simp [ticks]
  | succ n ih =>
    rw [ticks]
    split
    · rw [mem_insert_iff,natZ_inj,ih]
      omega
    · rw [ih]
      omega

theorem ticks_alt (n : ℕ) : alt (natZ 0) (natZ n) (ticks n) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := natZ_cases hx
  constructor
  · intro e
    exact (ticks_iff i n).mpr ⟨hi, by rw [natZ_inj.mp e]⟩
  · intro y hy pred
    obtain ⟨j,hj,rfl⟩ := natZ_cases hy
    have s : i = j + 1 := by
      by_contra! ne
      have h := pred (natZ (j+1)) (natZ_lt.mpr (by omega))
      rw [natZ_lt,natZ_inj] at h
      omega
    rw [ticks_iff,ticks_iff]
    omega

theorem alt_iff {n : ℕ} {c : Z} (h : alt (natZ 0) (natZ n) c)
    (i : ℕ) (hi : i < n) : natZ i ∈ c ↔ i % 2 = 0 := by
  induction i with
  | zero => exact iff_of_true ((h _ (natZ_lt.mpr hi)).1 rfl) rfl
  | succ i ih =>
    have e := (h _ (natZ_lt.mpr hi)).2 (natZ i) (natZ_lt.mpr (Nat.lt_succ_self i))
      (fun r hr => by
        obtain ⟨k,hk,rfl⟩ := natZ_cases hr
        rw [natZ_lt,natZ_inj]
        omega)
    rw [ih (by omega)] at e
    have neg : natZ (i+1) ∈ c ↔ i % 2 ≠ 0 := by
      exact (not_not.symm.trans (not_congr e.symm))
    rw [neg]
    omega

end Match
end
end UniversalDet
