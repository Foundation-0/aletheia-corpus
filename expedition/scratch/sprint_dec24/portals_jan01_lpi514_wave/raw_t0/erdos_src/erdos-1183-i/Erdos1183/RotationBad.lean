import Erdos1183.Coordinates

/-! A common finite estimate for a small input gap and a small output phase. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}


abbrev Alphabet (w : ℕ) := ↥(Icc (-(w:ℤ)) (w:ℤ))

def Short (b : Choice p) (w : ℕ) (g : ℤ) : Prop :=
  ∀ i, ∃ x : Alphabet w, coord b i g = x.val

def Test (drift : Bool) (b : Choice p) (x : Fin m → ℤ) (z : ℤ) : Prop :=
  ∀ i, if drift then (z : ZMod (p i)) = (cofactor p i : ZMod (p i))*mult b i*x i
    else mult b i*z = (x i : ZMod (p i))

def Danger (drift : Bool) (w T : ℕ) (b : Choice p) : Prop :=
  ∃ x : Fin m → Alphabet w, ∃ z : ℤ,
    z ≠ 0 ∧ z.natAbs ≤ T ∧ Test drift b (fun i => (x i).val) z

theorem zero_dvd (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    {b : Choice p} {x : Fin m → ℤ} {z : ℤ} {d : Bool} (ht : Test d b x z)
    (i : Fin m) (hx : (x i : ZMod (p i)) = 0) : p i ∣ z.natAbs := by
  have : Fact (p i).Prime := ⟨hp i⟩
  have he : (z : ZMod (p i)) = 0 := by
    specialize ht i
    cases d
    · simp only [Bool.false_eq_true,ite_false,hx] at ht
      exact (mul_eq_zero.mp ht).resolve_left (mult_ne hp hi b i)
    · simpa [hx] using ht
  have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
  simpa using hd

theorem nonzero_recovers (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    {a b : Choice p} {x : Fin m → ℤ} {z : ℤ} {d : Bool}
    (ha : Test d a x z) (hb : Test d b x z)
    (i : Fin m) (hx : (x i : ZMod (p i)) ≠ 0) : a i = b i := by
  have : Fact (p i).Prime := ⟨hp i⟩
  apply mult_inj hp hi
  specialize ha i
  specialize hb i
  cases d
  · simp only [Bool.false_eq_true,ite_false] at ha hb
    have hz : (z : ZMod (p i)) ≠ 0 := by
      intro h
      exact hx (by rw [← ha,h,mul_zero])
    exact mul_right_cancel₀ hz (ha.trans hb.symm)
  · simp only [ite_true] at ha hb
    exact mul_left_cancel₀ (cofactor_ne hp hi i) (mul_right_cancel₀ hx (ha.symm.trans hb))

theorem danger_count (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (d : Bool) (w T : ℕ) :
    (univ.filter (Danger (p := p) d w T)).card ≤ (2*w+1)^m * (2*T) := by
  let F (x : Fin m → Alphabet w) (b : Choice p) := Test d b (fun i => (x i).val)
  let B (x : Fin m → Alphabet w) := univ.filter fun b =>
    ∃ z, z ≠ 0 ∧ z.natAbs ≤ T ∧ F x b z
  have hc : ∀ x, (B x).card ≤ 2*T := by
    intro x
    let s := univ.filter fun i => ((x i).val : ZMod (p i)) = 0
    apply short_witness hp hi s (F x)
    · exact fun _ _ h i he => zero_dvd hp hi h i (mem_filter.mp he).2
    · exact fun _ _ _ ha hb i hn => nonzero_recovers hp hi ha hb i
        (fun hz => hn (mem_filter.mpr ⟨mem_univ _,hz⟩))
  calc
    _ ≤ (univ.biUnion B).card := by
      apply card_le_card
      intro b hb
      obtain ⟨x,hx⟩ := (mem_filter.mp hb).2
      exact mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    _ ≤ (univ : Finset (Fin m → Alphabet w)).card * (2*T) :=
      card_biUnion_le_card_mul _ _ _ (fun x _ => hc x)
    _ = _ := by
      have he : Fintype.card (Alphabet w) = 2*w+1 := by
        rw [Fintype.card_coe,Int.card_Icc]; omega
      rw [card_univ,Fintype.card_fun,Fintype.card_fin,he]

theorem gap_of_avoid {w T : ℕ} {b : Choice p} (hb : ¬ Danger false w T b)
    {g : ℤ} (hg : g ≠ 0) (hs : Short b w g) : T < g.natAbs := by
  by_contra! ht
  choose x hx using hs
  exact hb ⟨x,g,hg,ht,fun i => by simpa [coord] using hx i⟩

theorem phase_unit (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (b : Choice p) {g : ℤ} (he : ((phaseNum b*g : ℤ) : ZMod (radix p)) = 0) :
    (radix p : ℤ) ∣ g := by
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  apply distinct_dvd hp hi
  intro i _
  have : Fact (p i).Prime := ⟨hp i⟩
  have hz : (((phaseNum b*g : ℤ)) : ZMod (p i)) = 0 := by
    simpa using mod_lower (p := p) (x := phaseNum b*g) (y := 0) (by simpa using he) i
  rw [Int.cast_mul,phase_eval hp] at hz
  have hh := (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (cofactor_ne hp hi i) (pow_ne_zero 2 (mult_ne hp hi b i)))
  simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh)

theorem drift_of_avoid (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    {w T : ℕ} {b : Choice p} (hb : ¬ Danger true w T b)
    {g : ℤ} (hg : ¬ (radix p : ℤ) ∣ g) (hs : Short b w g) :
    T < (((phaseNum b*g : ℤ) : ZMod (radix p)).valMinAbs).natAbs := by
  by_contra! ht
  choose x hx using hs
  let z := (((phaseNum b*g : ℤ) : ZMod (radix p)).valMinAbs)
  have he : (z : ZMod (radix p)) = ((phaseNum b*g : ℤ) : ZMod (radix p)) :=
    ZMod.coe_valMinAbs _
  have hz : z ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at he
    exact hg (phase_unit hp hi b he.symm)
  apply hb
  refine ⟨x,z,hz,ht,?_⟩
  intro i
  simp only [ite_true]
  rw [mod_lower he i,Int.cast_mul,phase_eval hp,← hx i,coord]
  ring

end
end Erdos1183.Slot
