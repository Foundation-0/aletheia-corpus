module

public import AbcConjecture.Foundations.JetTheory.Variables
import AbcConjecture.Foundations.JetTheory.LinearForms.Action
import AbcConjecture.Foundations.JetTheory.LinearForms.ReductionOfMaps
import AbcConjecture.Foundations.JetTheory.LinearForms.ParabolicRowReduction

@[expose] public section

open Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace AbcFoundations.JetTheory

section Digits
variable (p : ℕ)
def red (j : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ j) := (x.val : ZMod (p ^ j))
def dig (i : ℕ) {q : ℕ} (x : ZMod q) : ZMod p := ((x.val / p ^ i : ℕ) : ZMod p)
def hiD (j : ℕ) (x : ZMod (p ^ (j + 1))) : ZMod (p ^ j) := ((x.val / p : ℕ) : ZMod (p ^ j))
def up (j : ℕ) (x : ZMod (p ^ j)) : ZMod (p ^ (j + 1)) := ((p * x.val : ℕ) : ZMod (p ^ (j + 1)))
variable {p} [Fact p.Prime]
private theorem red_cast {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    red p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := by
  rw [red, ZMod.natCast_val, ZMod.castHom_apply]
private theorem pos : 0 < p := (Fact.out : p.Prime).pos
private theorem red_natCast {j n : ℕ} (h : j ≤ n) (v : ℕ) : red p j (v : ZMod (p ^ n)) = v := by
  rw [red_cast h, map_natCast]
private theorem val_red (j : ℕ) {q : ℕ} (x : ZMod q) : (red p j x).val = x.val % p ^ j := ZMod.val_natCast _ _
private theorem val_digit (i : ℕ) {q : ℕ} (x : ZMod q) : (dig p i x).val = x.val / p ^ i % p := ZMod.val_natCast _ _
private theorem val_hiD (j : ℕ) (x : ZMod (p ^ (j + 1))) : (hiD p j x).val = x.val / p :=
  ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact x.val_lt))
private theorem digit_natCast₂ {i n : ℕ} (h : i < n) (v : ℕ) : dig p i (v : ZMod (p ^ n)) = (v / p ^ i : ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [dig, ZMod.val_natCast, add_assoc, pow_add, Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p k.succ_ne_zero)]
private theorem hiD_natCast (j v : ℕ) : hiD p j (v : ZMod (p ^ (j + 1))) = (v / p : ℕ) := by
  rw [hiD, ZMod.val_natCast, pow_succ', Nat.mod_mul_right_div_self, ZMod.natCast_mod]
private def firstDigitHom (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod p := ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)
private theorem digit_zero_eq_firstDigitHom {n : ℕ} (x : ZMod (p ^ (n + 1))) : dig p 0 x = firstDigitHom p n x := by
  rw [dig, pow_zero, Nat.div_one, ZMod.natCast_val, firstDigitHom, ZMod.castHom_apply]
private theorem balanced_of_bijective {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {e : Γ → Δ} {f : Δ → Θ}
    (he : Function.Bijective e) (hf : Balanced f) : Balanced fun a => f (e a) := fun c => by
  rw [Fintype.card_of_bijective he, ← hf c]
  exact congrArg (· * _) (Nat.card_congr ((Equiv.ofBijective e he).subtypeEquiv fun _ => Iff.rfl))
private theorem injective_digit_hiD (j : ℕ) :
    Function.Injective fun x : ZMod (p ^ (j + 1)) => (dig p 0 x, hiD p j x) := fun x y h => by
  have low := congrArg (fun z => z.1.val) h
  have high := congrArg (fun z => z.2.val) h
  simp only [val_digit, val_hiD, pow_zero, Nat.div_one] at low high
  exact ZMod.val_injective _ (by rw [← Nat.div_add_mod x.val p, low, high, Nat.div_add_mod])
theorem red_add {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) : red p j (x + y) = red p j x + red p j y := by
  rw [red_cast h, red_cast h, red_cast h, map_add]
theorem red_mul {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) : red p j (x * y) = red p j x * red p j y := by
  rw [red_cast h, red_cast h, red_cast h, map_mul]
theorem red_eq_cast {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    red p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := red_cast h x
theorem red_self {n : ℕ} (x : ZMod (p ^ n)) : red p n x = x := ZMod.natCast_zmod_val x
set_option linter.unusedVariables false in
theorem red_red {i j n : ℕ} (h : i ≤ j) (h' : j ≤ n) (x : ZMod (p ^ n)) : red p i (red p j x) = red p i x :=
  red_natCast h _
theorem red_eq_iff {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    red p j x = red p j y ↔ (p : ZMod (p ^ n)) ^ j ∣ x - y := by
  rw [red_cast h, red_cast h, ← sub_eq_zero, ← map_sub]
  refine ⟨fun zero => ?_, fun ⟨c, hc⟩ => ?_⟩
  · rw [← red_cast h, red, ZMod.natCast_eq_zero_iff] at zero
    simpa using Nat.cast_dvd_cast (α := ZMod (p ^ n)) zero
  · rw [hc, map_mul, ← Nat.cast_pow, map_natCast, ZMod.natCast_self, zero_mul]
theorem isUnit_red {j n : ℕ} (h : j ≤ n) {x : ZMod (p ^ n)} (hx : IsUnit x) : IsUnit (red p j x) := by
  rw [red_cast h]
  exact hx.map _
theorem isUnit_iff_digit_zero_ne_zero {n : ℕ} (x : ZMod (p ^ (n + 1))) : IsUnit x ↔ dig p 0 x ≠ 0 := by
  rw [dig, pow_zero, Nat.div_one, Ne, ZMod.natCast_eq_zero_iff, ← (Fact.out : p.Prime).coprime_iff_not_dvd,
    Nat.coprime_comm, ← Nat.coprime_pow_right_iff n.succ_pos, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
set_option linter.unusedVariables false in
theorem digit_red {i j n : ℕ} (h : i < j) (h' : j ≤ n) (x : ZMod (p ^ n)) : dig p i (red p j x) = dig p i x :=
  digit_natCast₂ h _
theorem digit_hiD (i j : ℕ) (x : ZMod (p ^ (j + 1))) : dig p i (hiD p j x) = dig p (i + 1) x := by
  rw [dig, val_hiD, Nat.div_div_eq_div_mul, ← pow_succ', dig]
theorem digit_zero_add {n : ℕ} (x y : ZMod (p ^ (n + 1))) : dig p 0 (x + y) = dig p 0 x + dig p 0 y := by
  simp only [digit_zero_eq_firstDigitHom, map_add]
theorem digit_zero_mul {n : ℕ} (x y : ZMod (p ^ (n + 1))) : dig p 0 (x * y) = dig p 0 x * dig p 0 y := by
  simp only [digit_zero_eq_firstDigitHom, map_mul]
theorem balanced_red {j n : ℕ} (h : j ≤ n) : Balanced (red p j : ZMod (p ^ n) → _) := by
  rw [funext (red_cast h)]
  exact balanced_hom (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))).toAddMonoidHom
    (ZMod.castHom_surjective (pow_dvd_pow p h))
private theorem injective_digits (n : ℕ) :
    Function.Injective fun (x : ZMod (p ^ n)) (i : Fin n) => dig p i x := by
  induction n with
  | zero => exact fun x y _ => Subsingleton.elim (α := ZMod 1) x y
  | succ n ih =>
    refine fun x y h => injective_digit_hiD n (Prod.ext (congrFun h 0) (ih (funext fun i => ?_)))
    simpa only [digit_hiD, Fin.val_succ] using congrFun h i.succ
private theorem bijective_digits' (n : ℕ) : Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => dig p i x :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨injective_digits n, by simp⟩
private theorem bijective_digit_zero_hiD (j : ℕ) :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (dig p 0 x, hiD p j x) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨injective_digit_hiD j, by simp [pow_succ']⟩
theorem balanced_digit {i n : ℕ} (h : i < n) : Balanced (dig p i : ZMod (p ^ n) → _) :=
  (balanced_of_bijective (bijective_digits' n)
    (balanced_hom (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod p) ⟨i, h⟩) (Function.surjective_eval _)) :)
theorem balanced_hiD (j : ℕ) : Balanced (hiD p j) :=
  (balanced_of_bijective (bijective_digit_zero_hiD j)
    (balanced_hom (AddMonoidHom.snd (ZMod p) (ZMod (p ^ j))) Prod.snd_surjective) :)
theorem bijective_digits (n : ℕ) : Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => dig p i x :=
  bijective_digits' n
theorem bijective_digit_hiD (j : ℕ) : Function.Bijective fun x : ZMod (p ^ (j + 1)) => (dig p 0 x, hiD p j x) :=
  bijective_digit_zero_hiD j
theorem hiD_add (j : ℕ) : ∃ κ : ZMod p → ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    hiD p j (x + y) = hiD p j x + hiD p j y + κ (dig p 0 x) (dig p 0 y) := by
  refine ⟨fun a b => ((a.val + b.val) / p : ℕ), fun x y => ?_⟩
  have split : x.val + y.val = p * (x.val / p + y.val / p) + (x.val % p + y.val % p) := by
    rw [mul_add, add_add_add_comm, Nat.div_add_mod, Nat.div_add_mod]
  have cast : x + y = (x.val + y.val : ℕ) := by simp
  rw [cast, hiD_natCast, split, Nat.mul_add_div pos]
  simp [hiD, val_digit]
theorem hiD_mul (j : ℕ) (β : ZMod (p ^ (j + 1))) : ∃ κ : ZMod p → ZMod (p ^ j), ∀ x,
    hiD p j (β * x) = red p j β * hiD p j x + κ (dig p 0 x) := by
  refine ⟨fun a => (β.val * a.val / p : ℕ), fun x => ?_⟩
  have split : β.val * x.val = p * (β.val * (x.val / p)) + β.val * (x.val % p) := by
    rw [mul_left_comm, ← mul_add, Nat.div_add_mod]
  have cast : β * x = (β.val * x.val : ℕ) := by simp
  rw [cast, hiD_natCast, split, Nat.mul_add_div pos, Nat.cast_add, Nat.cast_mul]
  simp only [red, hiD, val_digit, pow_zero, Nat.div_one]
theorem hiD_add_up (j : ℕ) (x : ZMod (p ^ (j + 1))) (y : ZMod (p ^ j)) :
    hiD p j (x + up p j y) = hiD p j x + y ∧ dig p 0 (x + up p j y) = dig p 0 x := by
  have cast : x + up p j y = (x.val + p * y.val : ℕ) := by rw [up, Nat.cast_add, ZMod.natCast_zmod_val]
  constructor
  · rw [cast, hiD_natCast, Nat.add_mul_div_left _ _ pos, Nat.cast_add, ZMod.natCast_zmod_val, hiD]
  · rw [cast, digit_natCast₂ j.succ_pos]
    simp [dig]
theorem up_red (j : ℕ) (x : ZMod (p ^ (j + 1))) : up p j (red p j x) = p * x := by
  rw [up, val_red, ← Nat.mul_mod_mul_left, ← pow_succ', ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
theorem digit_linearForm {σ : Type} [Fintype σ] {n i : ℕ} (hi : i < n + 1) (a : σ → ZMod (p ^ (n + 1))) :
    ∃ κ : (σ → ZMod (p ^ i)) → ZMod p, ∀ x : σ → ZMod (p ^ (n + 1)),
      dig p i (∑ α, a α * x α) = ∑ α, dig p 0 (a α) * dig p i (x α) + κ fun α => red p i (x α) := by
  refine ⟨fun r => ((∑ α, (a α).val * (r α).val) / p ^ i : ℕ), fun x => ?_⟩
  have split : ∑ α, (a α).val * (x α).val =
      p ^ i * ∑ α, (a α).val * ((x α).val / p ^ i) + ∑ α, (a α).val * ((x α).val % p ^ i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by rw [mul_left_comm, ← mul_add, Nat.div_add_mod]
  have cast : ∑ α, a α * x α = (∑ α, (a α).val * (x α).val : ℕ) := by simp
  rw [cast, digit_natCast₂ hi, split, Nat.mul_add_div (pow_pos pos i), Nat.cast_add, Nat.cast_sum]
  simp only [val_red, dig, Nat.cast_mul, pow_zero, Nat.div_one]
end Digits

section Forms
def FinitaryGLRing (R : Type) [CommRing R] : Subgroup ((ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) where
  carrier := {g | ∀ᶠ n in atTop, g (Finsupp.single n 1) = Finsupp.single n 1}
  mul_mem' {g h} hg hh := (hg.and hh).mono fun n hn => by
    rw [LinearEquiv.mul_apply, hn.2, hn.1]
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' {g} hg := hg.mono fun n hn => by
    conv_lhs => rw [← hn]
    exact g.symm_apply_apply _
def FinitaryGLRing.MemFiniteLevel {R : Type} [CommRing R] (g : FinitaryGLRing R) (n : ℕ) : Prop :=
  (∀ l, n ≤ l → g.1 (Finsupp.single l 1) = Finsupp.single l 1) ∧
    ∀ l < n, (g.1 (Finsupp.single l 1)).support ⊆ Finset.range n
theorem FinitaryGLRing.eventually_in {R : Type} [CommRing R] (g : FinitaryGLRing R) : ∀ᶠ n in atTop, FinitaryGLRing.MemFiniteLevel g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  let T := (Finset.range N).biUnion fun l => (g.1 (Finsupp.single l 1)).support
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (T.sup id)] with n far big
  refine ⟨fun l hl => hN l (far.trans hl), fun l hl k hk => Finset.mem_range.2 ?_⟩
  rcases lt_or_ge l N with near | fixed
  · exact (Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 near, hk⟩)).trans_lt big
  · rw [hN l fixed] at hk
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hk) ▸ hl
variable (q : ℕ) (ι : ℕ ↪ ℕ)
def form (a : ℕ →₀ ZMod q) : NameSampleSpace → ZMod q := fun ω => a.sum fun l c => c * coord q (ι l) ω
def nms (n : ℕ) : Finset Name := (Finset.range n).image fun l => nm q (ι l)
private theorem act_renaming (hq : 2 ≤ q) {g : FinitaryGLRing (ZMod q)} {n : ℕ} (h : FinitaryGLRing.MemFiniteLevel g n) :
    Renaming (LinearForms.act ι hq g.1) (nms q ι n) :=
  LinearForms.renaming_of_forms ι hq (LinearForms.ev_act_symm ι hq g.1) (fun ω _ => LinearForms.act_symm_off ι hq g.1 ω)
    (fun l hl => h.1 l (by simpa using hl)) fun l hl => h.2 l (Finset.mem_range.1 hl)
theorem exists_rho : ∃ ρ : FinitaryGLRing (ZMod q) →* Ren, 2 ≤ q → ∀ g, (∀ a, variableMap₂ (ρ g) (form q ι a) = form q ι (g.1 a)) ∧
    ∀ n, FinitaryGLRing.MemFiniteLevel g n → Renaming (ρ g).1 (nms q ι n) := by
  by_cases hq : 2 ≤ q
  · refine ⟨((LinearForms.act ι hq).comp (FinitaryGLRing (ZMod q)).subtype).codRestrict (GG Name) fun g => ?_,
      fun _ g => ⟨fun a => funext fun ω => LinearForms.ev_act_symm ι hq g.1 ω a, fun n => act_renaming q ι hq⟩⟩
    obtain ⟨n, hn⟩ := (FinitaryGLRing.eventually_in g).exists
    exact ⟨_, act_renaming q ι hq hn⟩
  · exact ⟨1, fun h => (hq h).elim⟩
def rho : FinitaryGLRing (ZMod q) →* Ren := (exists_rho q ι).choose
variable {q}
theorem rho_form (hq : 2 ≤ q) (g : FinitaryGLRing (ZMod q)) (a) : variableMap₂ (rho q ι g) (form q ι a) = form q ι (g.1 a) :=
  ((exists_rho q ι).choose_spec hq g).1 a
theorem rho_renaming (hq : 2 ≤ q) {g : FinitaryGLRing (ZMod q)} {n} (h : FinitaryGLRing.MemFiniteLevel g n) : Renaming (rho q ι g).1 (nms q ι n) :=
  ((exists_rho q ι).choose_spec hq g).2 n h
theorem form_single (l : ℕ) : form q ι (Finsupp.single l 1) = coord q (ι l) :=
  funext fun ω => LinearForms.ev_single ι ω l
theorem form_add (a b) : form q ι (a + b) = fun ω => form q ι a ω + form q ι b ω :=
  funext fun ω => (LinearForms.ev q ι ω).map_add a b
theorem form_smul (c : ZMod q) (a) : form q ι (c • a) = fun ω => c * form q ι a ω :=
  funext fun ω => (LinearForms.ev q ι ω).map_smul c a
theorem form_dependsOn {a : ℕ →₀ ZMod q} {n : ℕ} (h : a.support ⊆ Finset.range n) :
    DependsOn (form q ι a) (nms q ι n : Set Name) :=
  fun _ _ agree => LinearForms.ev_congr ι fun _ hl => agree _ (Finset.mem_image_of_mem _ (h hl))
theorem block_names_is_coord (hq : 2 ≤ q) (n : ℕ) : (Blk.names (nms q ι n)).GeneratesBlock fun ω (l : Fin n) => coord q (ι l) ω := by
  refine Setoid.ext fun ω ω' => ⟨fun h => funext fun ⟨m, hm⟩ => ?_, fun h => funext fun l => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
    exact (LinearForms.coord_eq_iff hq).1 (congrFun h ⟨l, Finset.mem_range.1 hl⟩)
  · exact (LinearForms.coord_eq_iff hq).2 (congrFun h ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2)⟩)
theorem rho_renaming' (hq : 2 ≤ q) {g : FinitaryGLRing (ZMod q)} {s : Finset ℕ}
    (h : ∀ l ∉ s, g.1 (Finsupp.single l 1) = Finsupp.single l 1) :
    Renaming (rho q ι g).1 (s.image (fun l => nm q (ι l)) ∪
      (s.biUnion fun l => (g.1 (Finsupp.single l 1)).support).image fun l => nm q (ι l)) := by
  obtain ⟨n, hn⟩ := (FinitaryGLRing.eventually_in g).exists
  rw [← Finset.image_union]
  refine LinearForms.renaming_of_forms ι hq (fun ω a => congrFun (rho_form ι hq g a) ω) (fun ω m hm => ?_)
    (fun l hl => h l fun hs => hl (Finset.mem_union_left _ hs)) fun l hl => ?_
  · refine congrFun ((rho_renaming ι hq hn).inv.1 ω) ⟨m, fun mem => ?_⟩
    obtain ⟨l, -, e⟩ := Finset.mem_image.1 mem
    exact hm l e
  · by_cases hs : l ∈ s
    · exact fun k hk => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, hs, hk⟩)
    · rw [h l hs]
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hl)
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
def reduceVecModP (a : ℕ →₀ ZMod (p ^ (n + 1))) : ℕ →₀ ZMod p := a.mapRange (dig p 0) (by simp [dig])
private theorem reduceVecModP_eq (a : ℕ →₀ ZMod (p ^ (n + 1))) : reduceVecModP a = LinearForms.bar (firstDigitHom p n) a :=
  Finsupp.ext fun l => digit_zero_eq_firstDigitHom (a l)
private theorem dvd_of_digit_zero_eq_zero {x : ZMod (p ^ (n + 1))} (h : dig p 0 x = 0) : (p : ZMod (p ^ (n + 1))) ∣ x := by
  rw [dig, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff] at h
  simpa using Nat.cast_dvd_cast (α := ZMod (p ^ (n + 1))) h
private def thick (p n : ℕ) [Fact p.Prime] : LinearForms.Thick (firstDigitHom p n) where
  sec c := c.val
  sec_zero := by simp
  sec_one := by rw [ZMod.val_one, Nat.cast_one]
  map_sec c := by rw [map_natCast, ZMod.natCast_zmod_val]
  π := p
  nil := ⟨n + 1, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  dvd x h := dvd_of_digit_zero_eq_zero ((digit_zero_eq_firstDigitHom x).trans h)
theorem exists_finitaryGL_reduction : ∃ b : FinitaryGLRing (ZMod (p ^ (n + 1))) →* FinitaryGLRing (ZMod p), Function.Surjective b ∧
    (∀ g a, (b g).1 (reduceVecModP a) = reduceVecModP (g.1 a)) ∧ ∀ h m, FinitaryGLRing.MemFiniteLevel h m → ∃ g, b g = h ∧ FinitaryGLRing.MemFiniteLevel g m := by
  let b : FinitaryGLRing (ZMod (p ^ (n + 1))) →* FinitaryGLRing (ZMod p) :=
    { toFun g := ⟨LinearForms.reduceLinearEquiv (firstDigitHom p n) g.1, g.2.mono fun l hl => by
        rw [LinearForms.reduceLinearEquiv_apply, LinearForms.reduceEnd_single, LinearEquiv.coe_coe, hl, LinearForms.bar_single, map_one]⟩
      map_one' := Subtype.ext (LinearEquiv.toLinearMap_injective (LinearForms.reduceEnd_one _))
      map_mul' g h := Subtype.ext (LinearEquiv.toLinearMap_injective (LinearForms.reduceEnd_mul _ g.1.toLinearMap h.1.toLinearMap)) }
  have lift : ∀ h, ∃ g, b g = h ∧ ∀ m, FinitaryGLRing.MemFiniteLevel h m → FinitaryGLRing.MemFiniteLevel g m := fun h => by
    obtain ⟨g, hg, col⟩ := (thick p n).exists_equiv h.1 _ fun l => (thick p n).bar_lift (h.1 (Finsupp.single l 1))
    have fixed : ∀ l, h.1 (Finsupp.single l 1) = Finsupp.single l 1 → g (Finsupp.single l 1) = Finsupp.single l 1 :=
      fun l hl => by rw [col, hl, LinearForms.Thick.lift_single]
    refine ⟨⟨g, h.2.mono fixed⟩, Subtype.ext hg, fun m hm => ⟨fun l hl => fixed l (hm.1 l hl), fun l hl => ?_⟩⟩
    exact (col l).symm ▸ ((thick p n).support_lift _).trans (hm.2 l hl)
  refine ⟨b, fun h => (lift h).imp fun _ => And.left, fun g a => ?_, fun h m hm => (lift h).imp fun _ hg =>
    ⟨hg.1, hg.2 m hm⟩⟩
  rw [reduceVecModP_eq, reduceVecModP_eq]
  exact LinearForms.reduceEnd_bar _ g.1.toLinearMap a
private theorem exists_frame' {σ : Type} [Finite σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduceVecModP (a i)) (i : σ ↪ ℕ) :
    ∃ g : FinitaryGLRing (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l := by
  obtain ⟨g₀, far, near⟩ := LinearForms.exists_frame_field _ h i
  let v : ℕ → ℕ →₀ ZMod (p ^ (n + 1)) := Function.extend i a fun l => (thick p n).lift (g₀ (Finsupp.single l 1))
  have off : ∀ l, (¬∃ k, i k = l) → v l = (thick p n).lift (g₀ (Finsupp.single l 1)) :=
    fun l hl => Function.extend_apply' _ _ l hl
  have hv : ∀ l, LinearForms.bar (firstDigitHom p n) (v l) = g₀ (Finsupp.single l 1) := fun l => by
    by_cases hl : ∃ k, i k = l
    · obtain ⟨k, rfl⟩ := hl
      rw [near, reduceVecModP_eq, show v (i k) = a k from i.injective.extend_apply _ _ k]
    · rw [off l hl, LinearForms.Thick.bar_lift]
  obtain ⟨g, -, col⟩ := (thick p n).exists_equiv g₀ v hv
  refine ⟨⟨g, ?_⟩, fun l => (col _).trans (i.injective.extend_apply _ _ l)⟩
  filter_upwards [far, (Set.finite_range i).eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge]
    with l fixed hl
  rw [col, off l hl, fixed, LinearForms.Thick.lift_single]
private theorem unif_frame [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] {i : σ ↪ ℕ}
    {g : FinitaryGLRing (ZMod q)} {a : σ → ℕ →₀ ZMod q} (h : ∀ l, g.1 (Finsupp.single (i l) 1) = a l) :
    Unif fun ω α => form q ι (a α) ω := by
  convert (unif_coord hq (i.trans ι)).variableMap₃ (rho q ι g) using 1
  funext ω α
  rw [← h, ← rho_form ι hq, form_single]
  rfl
theorem exists_frame {m : ℕ} (a : Fin m → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduceVecModP (a i)) (i : Fin m ↪ ℕ) :
    ∃ g : FinitaryGLRing (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l :=
  exists_frame' a h i
theorem unif_forms {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduceVecModP (a i)) : Unif fun ω α => form _ ι (a α) ω := by
  obtain ⟨g, hg⟩ := exists_frame' a h ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)
  exact unif_frame ι ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow n.succ_ne_zero p)) hg
theorem unif_forms_prime {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod p)
    (h : LinearIndependent (ZMod p) a) : Unif fun ω α => form p ι (a α) ω := by
  obtain ⟨g, far, hg⟩ := LinearForms.exists_frame_field a h ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)
  exact unif_frame ι (Fact.out : p.Prime).two_le (g := ⟨g, far⟩) hg
private theorem iterate_move {σ R : Type} [DecidableEq σ] [CommRing R] {P : Matrix σ σ R → Prop} {l l' : σ}
    (ne : l ≠ l') {c : R} (step : ∀ g, P g → P (g.updateRow l (g l + c • g l'))) (k : ℕ) (g : Matrix σ σ R)
    (h : P g) : P (g.updateRow l (g l + (c * k) • g l')) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := step _ ih
    rwa [Matrix.updateRow_self, Matrix.updateRow_ne ne.symm, Matrix.updateRow_idem, add_assoc, ← add_smul,
      ← mul_add_one, ← Nat.cast_add_one] at this
theorem stab_induction {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (P : Matrix σ σ (ZMod (p ^ (n + 1))) → Prop) (h1 : P 1)
    (hu : ∀ g (l : σ) (β : (ZMod (p ^ (n + 1)))ˣ), P g → P (g.updateRow l ((β : ZMod (p ^ (n + 1))) • g l)))
    (ha : ∀ g (l l' : σ), l ≠ l' → (l' ∈ s ∨ l ∉ s ∧ l' ∉ s) → P g → P (g.updateRow l (g l + g l')))
    (hp : ∀ g (l l' : σ), l ≠ l' → P g → P (g.updateRow l (g l + (p : ZMod (p ^ (n + 1))) • g l')))
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (hs : ∀ l ∈ s, ∀ l' ∉ s, dig p 0 (g l l') = 0) : P g := by
  have nonunit : ∀ x : ZMod (p ^ (n + 1)), ¬IsUnit x ↔ dig p 0 x = 0 := fun x => by rw [isUnit_iff_digit_zero_ne_zero, not_not]
  have : IsLocalHom (firstDigitHom p n) := ⟨fun x hx => (isUnit_iff_digit_zero_ne_zero x).2 ((digit_zero_eq_firstDigitHom x).trans_ne hx.ne_zero)⟩
  have := (firstDigitHom p n).domain_isLocalRing
  refine LinearForms.Moves.induction (s := s) ⟨hu, fun g l l' c hc h => ?_⟩ h1 hg
    fun l hl l' hl' => (nonunit _).2 (hs l hl l' hl')
  by_cases block : l ∈ s ∧ l' ∉ s
  · obtain ⟨k, rfl⟩ := dvd_of_digit_zero_eq_zero ((nonunit c).1 (hc.2 block.1 block.2))
    simpa only [ZMod.natCast_zmod_val] using iterate_move hc.1 (fun g => hp g l l' hc.1) k.val g h
  · have := iterate_move (c := 1) hc.1 (fun g hg => by simpa using ha g l l' hc.1 (by tauto) hg) c.val g h
    rwa [one_mul, ZMod.natCast_zmod_val] at this
end Forms

def planeLine {p : ℕ} {R Ω : Type} [CommRing R] (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₂
  | (s : ZMod p) => fun ω => E₁ ω + (s.val : R) * E₂ ω
def colineVar {p : ℕ} {R Ω : Type} (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₁
  | (_ : ZMod p) => E₂
theorem unif_line {p q : ℕ} [NeZero q] {E₁ E₂ : NameSampleSpace → ZMod q} (h : Unif (pair E₁ E₂)) (s : OnePoint (ZMod p)) :
    Unif (pair (planeLine E₁ E₂ s) (colineVar E₁ E₂ s)) ∧ FunOf (pair (planeLine E₁ E₂ s) (colineVar E₁ E₂ s)) (pair E₁ E₂) ∧
      FunOf (pair E₁ E₂) (pair (planeLine E₁ E₂ s) (colineVar E₁ E₂ s)) := by
  obtain ⟨e, he⟩ : ∃ e : ZMod q × ZMod q ≃ ZMod q × ZMod q,
      pair (planeLine E₁ E₂ s) (colineVar E₁ E₂ s) = e ∘ pair E₁ E₂ := by
    cases s with
    | infty => exact ⟨Equiv.prodComm _ _, rfl⟩
    | coe s => exact ⟨Equiv.prodCongrLeft fun y => Equiv.addRight (s.val * y), rfl⟩
  rw [he]
  exact ⟨h.comp (balanced_equiv e), fun _ _ => congrArg e, fun _ _ eq => e.injective eq⟩

end AbcFoundations.JetTheory
