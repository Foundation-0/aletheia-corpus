import ForMathlib.Circuit.Logic
later_mathlib

namespace Circuit

variable {γ : Type} [HasCode γ] {ℓ s m t : ℕ} {σ : GrowthScale} {a b : γ → Fin (2 ^ t)}

namespace HasCircuitOfLevel

theorem testBit (ha : HasCircuitOfLevel ℓ σ s a) (i : ℕ) :
    HasCircuitOfLevel ℓ σ s fun x => (a x).1.testBit i := by
  obtain low | high := lt_or_ge i t
  · exact ha.bit ⟨i, low⟩
  · exact (const false).congr fun x => Nat.testBit_lt_two_pow ((a x).2.trans_le (by gcongr))

theorem of_testBit (h : ∀ i < t, HasCircuitOfLevel ℓ σ s fun x => (a x).1.testBit i)
    (short : t ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 1) a :=
  of_bits (fun p => h p.1 p.2) (by simpa)

variable (ha : HasCircuitOfLevel ℓ σ s a) (hb : HasCircuitOfLevel ℓ σ s b) (short : t ≤ σ s)
include ha

include hb in
theorem carry {i} (le : i ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 5) fun x => BitVec.carry i (.ofFin (a x)) (.ofFin (b x)) false := by
  let next (x : γ) (j : ℕ) := Bool.atLeastTwo ((a x).1.testBit j) ((b x).1.testBit j)
  have step (j) : HasCircuitOfLevel ℓ σ (s + 4) fun z : γ × Bool => next z.1 j z.2 :=
    table₂ Bool.atLeastTwo.uncurry (((ha.testBit j).prodMk (hb.testBit j)).comp id.fst) id.snd
  have value (i x) : BitVec.carry i (.ofFin (a x)) (.ofFin (b x)) false =
      (List.range i).reverse.foldr (next x) false := by
    induction i <;> simp_all [next, List.range_succ, BitVec.carry_succ]
  exact (foldr step false _ (by rw [List.length_reverse, List.length_range]; level)).congr (value i)

include short

include hb in
@[fun_prop] theorem add : HasCircuitOfLevel ℓ σ (s + 8) fun x => a x + b x := by
  refine of_testBit (fun i low => ?_) (by level)
  have digits : HasCircuitOfLevel ℓ σ (s + 5) fun x => ((a x).1.testBit i, (b x).1.testBit i) :=
    ((ha.testBit i).prodMk (hb.testBit i)).mono (by omega)
  have carries := ha.carry hb (low.le.trans short)
  exact (table₂ (fun (u : Bool × Bool) c => u.1 ^^ (u.2 ^^ c)) digits carries).congr fun x =>
    BitVec.getLsbD_add low (.ofFin (a x)) (.ofFin (b x))

@[fun_prop] theorem val_lt : HasCircuitOfLevel ℓ σ (s + 7) fun x => (a x).1 < m := by
  obtain rfl | pos := m.eq_zero_or_pos
  · simpa using const False
  let rest : Fin (2 ^ t) := ⟨2 ^ t - m, Nat.sub_lt t.two_pow_pos pos⟩
  have lt_iff (u) : u.1 < m ↔ BitVec.carry t (.ofFin u) (.ofFin rest) false = false := by
    simp [BitVec.carry_width, rest]
    omega
  simpa only [lt_iff] using table₂ Eq (ha.carry (const rest) short) (const false)

omit ha in
@[fun_prop] theorem add_pi {J : Type} [Fintype J] {u v : γ → J → Fin (2 ^ t)}
    (hu : HasCircuitOfLevel ℓ σ s u) (hv : HasCircuitOfLevel ℓ σ s v)
    (few : Fintype.card J ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 12) fun x => u x + v x := by
  simp only [Pi.add_def]
  first_order [hu, hv]

end HasCircuitOfLevel

end Circuit
