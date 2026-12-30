module
public import AbcConjecture.Foundations.WittJets.Definitions.ExactModules

@[expose] public section
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace AbcFoundations.WittJets.ModBox
open JetTheory
variable {p m : ℕ} [Fact p.Prime]

theorem pow_eq_zero {e : ℕ} (h : m + 1 ≤ e) : (p : ZMod (p ^ (m + 1))) ^ e = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow p h

theorem pow_top_dvd {c : ZMod (p ^ (m + 1))} : (p : ZMod (p ^ (m + 1))) ^ (m + 1) ∣ c ↔ c = 0 := by
  rw [pow_eq_zero le_rfl, zero_dvd_iff]

theorem pow_dvd_natCast {a : ℕ} (h : a ≤ m + 1) (v : ℕ) :
    (p : ZMod (p ^ (m + 1))) ^ a ∣ (v : ZMod (p ^ (m + 1))) ↔ p ^ a ∣ v := by
  have := red_eq_iff h (v : ZMod (p ^ (m + 1))) 0
  rw [sub_zero, red_eq_cast h, red_eq_cast h, map_natCast, map_zero, ZMod.natCast_eq_zero_iff] at this
  exact this.symm

theorem pow_dvd_pow_mul {a : ℕ} (h : a ≤ m + 1) (b : ℕ) (c : ZMod (p ^ (m + 1))) :
    (p : ZMod (p ^ (m + 1))) ^ a ∣ (p : ZMod (p ^ (m + 1))) ^ b * c ↔ (p : ZMod (p ^ (m + 1))) ^ (a - b) ∣ c := by
  obtain ⟨v, rfl⟩ := ZMod.natCast_zmod_surjective c
  rw [← Nat.cast_pow p b, ← Nat.cast_mul, pow_dvd_natCast h, pow_dvd_natCast ((Nat.sub_le a b).trans h)]
  rcases le_total a b with le | le
  · rw [Nat.sub_eq_zero_of_le le, pow_zero]
    exact iff_of_true ((pow_dvd_pow p le).mul_right v) (one_dvd v)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_sub_cancel_left, pow_add, Nat.mul_dvd_mul_iff_left (pow_pos (Fact.out : p.Prime).pos b)]

theorem pow_ne_zero_of_le {e : ℕ} (h : e ≤ m) : (p : ZMod (p ^ (m + 1))) ^ e ≠ 0 := by
  rw [← Nat.cast_pow, Ne, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt]
  omega

theorem one_ne_zero' : (1 : ZMod (p ^ (m + 1))) ≠ 0 := by
  simpa using pow_ne_zero_of_le (p := p) (Nat.zero_le m)

theorem digit_zero_eq_zero_iff_dvd {c : ZMod (p ^ (m + 1))} : dig p 0 c = 0 ↔ (p : ZMod (p ^ (m + 1))) ∣ c := by
  have := pow_dvd_natCast (p := p) (a := 1) (Nat.le_add_left 1 m) c.val
  rw [pow_one, pow_one, ZMod.natCast_zmod_val] at this
  rw [dig, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff, this]

theorem addOrderOf_pow {i : ℕ} (hi : i ≤ m + 1) : addOrderOf ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i)) = p ^ i := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  rw [← Nat.cast_pow, ZMod.addOrderOf_coe _ (pow_pos pos _).ne',
    Nat.gcd_eq_right (pow_dvd_pow p (Nat.sub_le _ _)), Nat.pow_div (Nat.sub_le _ _) pos, Nat.sub_sub_self hi]

def box (g : FinitaryGLZModPow p m) (e : ℕ → ℕ) : Sm p m where
  carrier := {a | ∀ l, (p : ZMod (p ^ (m + 1))) ^ e l ∣ g.1.symm a l}
  add_mem' ha hb l := by
    rw [map_add, Finsupp.add_apply]
    exact dvd_add (ha l) (hb l)
  zero_mem' l := by simp
  smul_mem' c a ha l := by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact (ha l).mul_left c

variable {g : FinitaryGLZModPow p m} {e e' : ℕ → ℕ} {N : Sm p m}

theorem mem_box {a : AA p m} : a ∈ box g e ↔ ∀ l, (p : ZMod (p ^ (m + 1))) ^ e l ∣ g.1.symm a l := Iff.rfl

theorem smul_fr_mem_box {c : ZMod (p ^ (m + 1))} {l : ℕ} (h : (p : ZMod (p ^ (m + 1))) ^ e l ∣ c) :
    c • JetTheory.fr g l ∈ box g e := fun k => by
  rw [map_smul, LinearEquiv.symm_apply_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
  rcases eq_or_ne k l with rfl | ne
  · rwa [Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne ne]
    exact dvd_zero _

theorem eq_sum_fr (g : FinitaryGLZModPow p m) (a : AA p m) : a = ∑ l ∈ (g.1.symm a).support, g.1.symm a l • JetTheory.fr g l := by
  conv_lhs => rw [← g.1.apply_symm_apply a, ← (g.1.symm a).sum_single, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem box_le (h : ∀ l, e l ≤ m → (p : ZMod (p ^ (m + 1))) ^ e l • JetTheory.fr g l ∈ N) : box g e ≤ N := fun a ha => by
  rw [eq_sum_fr g a]
  refine N.sum_mem fun l _ => ?_
  obtain ⟨c, hc⟩ := ha l
  rw [hc, mul_comm, mul_smul]
  rcases le_or_gt (e l) m with le | lt
  · exact N.smul_mem c (h l le)
  · rw [pow_eq_zero lt, zero_smul, smul_zero]
    exact N.zero_mem

theorem box_anti (h : ∀ l, e' l ≤ e l) : box g e ≤ box g e' := fun _ ha l => (pow_dvd_pow _ (h l)).trans (ha l)

theorem box_sup : box g e ⊔ box g e' = box g fun l => min (e l) (e' l) := by
  refine le_antisymm (sup_le (box_anti fun _ => min_le_left _ _) (box_anti fun _ => min_le_right _ _))
    (box_le fun l _ => ?_)
  rcases le_total (e l) (e' l) with le | le
  · exact Submodule.mem_sup_left (smul_fr_mem_box (by rw [min_eq_left le]))
  · exact Submodule.mem_sup_right (smul_fr_mem_box (by rw [min_eq_right le]))

theorem box_inf : box g e ⊓ box g e' = box g fun l => max (e l) (e' l) := by
  refine le_antisymm (fun a ha l => ?_)
    (le_inf (box_anti fun _ => le_max_left _ _) (box_anti fun _ => le_max_right _ _))
  rcases le_total (e l) (e' l) with le | le
  · simpa only [max_eq_right le] using ha.2 l
  · simpa only [max_eq_left le] using ha.1 l

theorem box_zero (g : FinitaryGLZModPow p m) : box g (fun _ => 0) = ⊤ := top_unique fun _ _ _ => by simp

theorem box_top (g : FinitaryGLZModPow p m) : box g (fun _ => m + 1) = ⊥ := bot_unique (box_le fun _ h => by omega)

open Classical in
theorem span_eq_box (g : FinitaryGLZModPow p m) (S : Set ℕ) :
    (.span _ (JetTheory.fr g '' S) : Sm p m) = box g fun l => if l ∈ S then 0 else m + 1 := by
  refine le_antisymm (Submodule.span_le.2 ?_) (box_le fun l hl => ?_)
  · rintro _ ⟨l, hl, rfl⟩
    have : (1 : ZMod (p ^ (m + 1))) • JetTheory.fr g l ∈ box g fun l => if l ∈ S then 0 else m + 1 :=
      smul_fr_mem_box (by rw [ite_eq_left hl, pow_zero])
    rwa [one_smul] at this
  · have mem : l ∈ S := by
      by_contra not
      rw [ite_eq_right not] at hl
      omega
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, mem, rfl⟩)

theorem isCompl_span (g : FinitaryGLZModPow p m) (S : Set ℕ) :
    IsCompl (.span _ (JetTheory.fr g '' S) : Sm p m) (.span _ (JetTheory.fr g '' Sᶜ)) := by
  rw [span_eq_box, span_eq_box, isCompl_iff, disjoint_iff, codisjoint_iff, box_inf, box_sup, ← box_top g,
    ← box_zero g]
  constructor <;> refine congrArg _ (funext fun l => ?_) <;> by_cases hl : l ∈ S <;> simp [hl]

theorem far_eq_box (g : FinitaryGLZModPow p m) (d : ℕ) : far g d = box g fun l => if l < d then m + 1 else 0 := by
  rw [far, span_eq_box]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d <;> simp [hl]

theorem diag_eq_box (g : FinitaryGLZModPow p m) {d : ℕ} (j : Fin d → ℕ) :
    diag g j = box g fun l => if h : l < d then m + 1 - j ⟨l, h⟩ else m + 1 := by
  refine le_antisymm (iSup_le fun l => (Submodule.span_singleton_le_iff_mem _ _).2 ?_) (box_le fun l hl => ?_)
  · exact smul_fr_mem_box (by rw [dite_eq_left l.2])
  · have lt : l < d := by
      by_contra not
      rw [dite_eq_right not] at hl
      omega
    rw [dite_eq_left lt]
    exact Submodule.mem_iSup_of_mem (⟨l, lt⟩ : Fin d) (Submodule.mem_span_singleton_self _)

theorem diag_top_eq_span (g : FinitaryGLZModPow p m) (d : ℕ) :
    (diag g fun _ : Fin d => m + 1) = .span _ (JetTheory.fr g '' Set.Iio d) := by
  rw [diag_eq_box, span_eq_box]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d <;> simp [hl]

theorem exists_move (s : ZMod (p ^ (m + 1))) :
    ∃ t : FinitaryGLZModPow p m, JetTheory.fr t 0 = eA 0 + s • eA 1 ∧ ∀ l, l ≠ 0 → JetTheory.fr t l = eA l := by
  let u : ZMod (p ^ (m + 1)) → AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m := fun c =>
    LinearMap.id + (Finsupp.lapply 0).smulRight (c • eA 1)
  have u_apply : ∀ c a, u c a = a + a 0 • c • eA 1 := fun _ _ => rfl
  have inv : ∀ c, (u c).comp (u (-c)) = LinearMap.id := fun c => LinearMap.ext fun a => by
    rw [LinearMap.comp_apply, u_apply, u_apply]
    simp
  have inv' : (u (-s)).comp (u s) = LinearMap.id := by simpa using inv (-s)
  have off : ∀ l, l ≠ 0 → u s (eA l) = eA l := fun l hl => by
    rw [u_apply, Finsupp.single_eq_of_ne hl.symm, zero_smul, add_zero]
  refine ⟨⟨LinearEquiv.ofLinearMap (u s) (u (-s)) (inv s) inv', ?_⟩, ?_, off⟩
  · exact (Filter.eventually_ne_atTop 0).mono off
  · change u s (eA 0) = _
    rw [u_apply, Finsupp.single_eq_same, one_smul]

end AbcFoundations.WittJets.ModBox
