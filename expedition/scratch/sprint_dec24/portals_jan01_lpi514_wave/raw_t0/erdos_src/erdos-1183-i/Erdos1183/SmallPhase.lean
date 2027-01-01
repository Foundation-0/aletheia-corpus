import Erdos1183.RotationBad

/-! Fixing the output phase at a small nonzero step allows at most two
choices per coordinate, regardless of the number of distinct primes. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}


def PhaseEq (b : Choice p) (c z : ℤ) : Prop :=
  ((phaseNum b*c : ℤ) : ZMod (radix p)) = z

def SmallFailure (u t : ℕ) (b : Choice p) : Prop :=
  ∃ c : ℤ, c ≠ 0 ∧ c.natAbs ≤ u ∧
    (((phaseNum b*c : ℤ) : ZMod (radix p)).valMinAbs).natAbs ≤ t

theorem phase_alternatives (hp : ∀ i, (p i).Prime) {a b : Choice p} {c z : ℤ}
    (ha : PhaseEq a c z) (hb : PhaseEq b c z)
    (i : Fin m) (hi : c ≠ 0) (hs : c.natAbs < p i) (hinj : Function.Injective p) :
    mult a i = mult b i ∨ mult a i = -mult b i := by
  have : Fact (p i).Prime := ⟨hp i⟩
  have hc : (c : ZMod (p i)) ≠ 0 := by
    intro h
    have hd : p i ∣ c.natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    exact hs.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hi) hd)
  have he := (mod_lower (p := p) ha i).trans (mod_lower (p := p) hb i).symm
  rw [Int.cast_mul,Int.cast_mul,phase_eval hp,phase_eval hp] at he
  exact sq_eq_sq_iff_eq_or_eq_neg.mp
    (mul_left_cancel₀ (cofactor_ne hp hinj i) (mul_right_cancel₀ hc he))

theorem phase_count (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (c z : ℤ) (hc : c ≠ 0) (hs : ∀ i, c.natAbs < p i) :
    (univ.filter (fun b : Choice p => PhaseEq b c z)).card ≤ 2^m := by
  let S := univ.filter (fun b : Choice p => PhaseEq b c z)
  rcases S.eq_empty_or_nonempty with e | ⟨a,ha⟩
  · change S.card ≤ _
    rw [e,card_empty]
    exact Nat.zero_le _
  let g (b : Choice p) := fun i => decide (mult b i = mult a i)
  have hg : ∀ b ∈ S, ∀ i, mult b i = if g b i then mult a i else -mult a i := by
    intro b hb i
    rcases phase_alternatives hp (mem_filter.mp hb).2 (mem_filter.mp ha).2 i hc (hs i) hinj
      with h|h
    · simp [g,h]
    · by_cases h' : mult b i = mult a i
      · simp [g,h']
      · simpa [g,h'] using h
  have hi : Set.InjOn g (↑S) := by
    intro b hb b' hb' h
    funext i
    apply mult_inj hp hinj
    rw [hg b hb i,hg b' hb' i,h]
  have hh := card_le_card_of_injOn g (s := S) (t := univ) (fun _ _ => mem_univ _) hi
  simpa [S] using hh

theorem small_failure_count (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    {u : ℕ} (hu : ∀ i, u < p i) (t : ℕ) :
    (univ.filter (SmallFailure (p := p) u t)).card ≤ (2*u+1)*(2*t+1)*2^m := by
  let B (w : ℤ × ℤ) := univ.filter (fun b : Choice p => w.1 ≠ 0 ∧ PhaseEq b w.1 w.2)
  let S := Icc (-(u:ℤ)) (u:ℤ) ×ˢ Icc (-(t:ℤ)) (t:ℤ)
  have he : S.card = (2*u+1)*(2*t+1) := by
    rw [card_product,Int.card_Icc,Int.card_Icc]; congr 1 <;> omega
  rw [← he]
  calc
    _ ≤ (S.biUnion B).card := by
      apply card_le_card
      intro b hb
      obtain ⟨c,hc,h1,h2⟩ := (mem_filter.mp hb).2
      let z := ((phaseNum b*c : ℤ) : ZMod (radix p)).valMinAbs
      change z.natAbs ≤ t at h2
      apply mem_biUnion.mpr
      refine ⟨(c,z),mem_product.mpr ⟨mem_Icc.mpr (by dsimp; omega),mem_Icc.mpr (by dsimp; omega)⟩,
        mem_filter.mpr ⟨mem_univ _,hc,(ZMod.coe_valMinAbs _).symm⟩⟩
    _ ≤ _ := by
      apply card_biUnion_le_card_mul
      intro w hw
      by_cases hc : w.1 = 0
      · simp [B,hc]
      have h1 := mem_Icc.mp (mem_product.mp hw).1
      have hl : w.1.natAbs ≤ u := by omega
      simpa only [B,hc,ne_eq,not_false_eq_true,true_and] using
        phase_count hp hinj w.1 w.2 hc (fun i => hl.trans_lt (hu i))

end
end Erdos1183.Slot
