import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.LeafStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

namespace IntegerRowsAgree
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem coeff_zero_eq {i : ℕ} (hi : i ≠ 0) {x y : Witt p} (h : (p : Witt p) ^ i ∣ x - y) : x.coeff 0 = y.coeff 0 := by
  obtain ⟨c, hc⟩ := h
  have e := congrArg WittVector.constantCoeff hc
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hi, zero_mul, sub_eq_zero] at e
  exact e

theorem isUnit_intCast {z : ℤ} (hz : ((z : Witt p)).coeff 0 ≠ 0) (N : ℕ) : IsUnit (z : ZMod (p ^ (N + 1))) := by
  have hz' : (z : Kb p) ≠ 0 := by
    have e : ((z : Witt p)).coeff 0 = (z : Kb p) := map_intCast (WittVector.constantCoeff (p := p) (R := Kb p)) z
    rwa [e] at hz
  rw [JetTheory.isUnit_iff_digit_zero_ne_zero, JetTheory.dig, pow_zero, Nat.div_one, ZMod.natCast_val,
    ZMod.cast_intCast (dvd_pow_self p N.succ_ne_zero)]
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact hz' ((CharP.intCast_eq_zero_iff (Kb p) p z).2 h0)

theorem unif_lin {A : Type} [Fintype A] [DecidableEq A] {Z : A → NameSampleSpace → ZMod (p ^ n)}
    (hZ : Unif fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n))) :
    Unif fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (↑ha.unit⁻¹ * y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same, ← mul_assoc,
      ha.mul_val_inv, one_mul]⟩
  exact hZ.comp (JetTheory.balanced_hom f hf)

theorem isFrame_one : IsFrame (1 : Matrix Unit Unit (Witt p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

theorem isFrame_pair {A : Type} [DecidableEq A] {a b : A} (hab : a ≠ b) (r : A → Witt p) (hr : (r a).coeff 0 ≠ 0) :
    IsFrame (Matrix.of ![r, Pi.single b 1]) := by
  have e : (fun α l => ((Matrix.of ![r, Pi.single b 1] : Matrix (Fin 2) A (Witt p)) α l).coeff 0) =
      ![fun l => (r l).coeff 0, fun l => ((Pi.single b 1 : A → Witt p) l).coeff 0] := by
    funext α l
    fin_cases α <;> rfl
  unfold IsFrame
  rw [e, LinearIndependent.pair_iff]
  intro s t h
  have ha := congrFun h a
  have hs : s = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_apply, hab, ite_false,
      WittVector.zero_coeff, mul_zero, add_zero] at ha
    exact (mul_eq_zero.1 ha).resolve_right hr
  subst hs
  have hb := congrFun h b
  simpa using hb

section Rule
variable [NeZero p] {W : ResData p} {ζ : Comb W n} {ξ : CombOver W n} {κ : ℝ}

theorem int_row (F : IsFrameRule ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → NameSampleSpace → ZMod (p ^ n)}
    (hZ : Unif fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n))) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : Witt p)) d = ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d hZ (unif_lin hZ L ha) isFrame_one
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (unif_lin hZ L ha)] at h
  rw [h]
  rfl

theorem sub_first (F : IsFrameRule ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → NameSampleSpace → ZMod (p ^ n)}
    (hZ : Unif fun ω α => Z α ω) (r s : A → Witt p) (hw : IsFrame (Matrix.of ![r, s])) (j : Fin n) :
    ξ Z (Matrix.of ![r, s]) (Pi.single (0, j) 1) = ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  let i : Unit ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  have hz : ∀ q : Fin 2 × Fin n, q.1 ∉ Set.range i → (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) q = 0 :=
    fun q hq => Pi.single_eq_of_ne (fun e => hq ⟨(), by rw [e]; rfl⟩) _
  rw [F.sub Z _ i _ hZ hw hz]
  congr 1
  funext q
  rcases q with ⟨⟨⟩, k⟩
  by_cases e : k = j
  · subst e
    simp only [i, Pi.single_eq_same]
    exact Pi.single_eq_same (M := fun _ : Fin 2 × Fin n => ℝ≥0) ((0 : Fin 2), k) 1
  · simp [e, i]

theorem shear_single (F : IsFrameRule ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → NameSampleSpace → ZMod (p ^ n)}
    (hZ : Unif fun ω α => Z α ω) {a b : A} (hab : a ≠ b) (r : A → Witt p) (hr : (r a).coeff 0 ≠ 0) (x : Witt p)
    {i : ℕ} (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => r + ((p : Witt p) ^ i * x) • Pi.single b 1) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  have hr' : ((r + ((p : Witt p) ^ i * x) • Pi.single b 1 : A → Witt p) a).coeff 0 ≠ 0 := by
    simpa [Pi.single_apply, hab] using hr
  have hlev : ∀ k, lev (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (0, j')) (k + i) ≤
      lev (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (1, j')) k := by
    intro k
    unfold lev
    rw [Finset.sum_eq_zero fun j' _ => ?_]
    · exact bot_le
    · by_cases e : j' = j
      · subst e
        exact ite_eq_right_iff.2 fun h => absurd h (by omega)
      · simp [e]
  have sh := F.shear Z (Matrix.of ![r, Pi.single b 1]) _ 0 1 i x (by decide) hZ (isFrame_pair hab r hr) hlev
  have row : (Matrix.of ![r, Pi.single b 1]).updateRow 0
      ((Matrix.of ![r, Pi.single b 1]) 0 + ((p : Witt p) ^ i * x) • (Matrix.of ![r, Pi.single b 1]) 1) =
      Matrix.of ![r + ((p : Witt p) ^ i * x) • Pi.single b 1, Pi.single b 1] := by
    ext α l
    fin_cases α <;> simp
  rw [row] at sh
  rw [← sub_first F hZ _ _ (isFrame_pair hab r hr), ← sh, sub_first F hZ _ _ (isFrame_pair hab _ hr')]

theorem row_to_int (F : IsFrameRule ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → NameSampleSpace → ZMod (p ^ n)}
    (hZ : Unif fun ω α => Z α ω) (w : A → Witt p) (r : A → ℤ) {k₀ : A} (hk₀ : (w k₀).coeff 0 ≠ 0) {i : ℕ}
    (hi : i ≠ 0) (hwr : ∀ k, (p : Witt p) ^ i ∣ w k - r k) (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ β => (r β : Witt p)) (Pi.single ((), j) 1) := by
  have hc : IsUnit (w k₀) := WittVector.isUnit_of_coeff_zero_ne_zero _ hk₀
  have hrc : ((r k₀ : Witt p)).coeff 0 = (w k₀).coeff 0 := (coeff_zero_eq hi (hwr k₀)).symm
  obtain ⟨v, hv⟩ : ∃ v : Witt p, w k₀ * v = 1 := ⟨_, hc.mul_val_inv⟩
  obtain ⟨u, hu_def⟩ : ∃ u : Witt p, u = (r k₀ : Witt p) * v := ⟨_, rfl⟩
  have huc : u * w k₀ = r k₀ := by rw [hu_def, mul_assoc, mul_comm v, hv, mul_one]
  have hu : IsUnit u := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero u fun h0 => hk₀ ?_
    have e := congrArg WittVector.constantCoeff huc
    rw [map_mul] at e
    change u.coeff 0 * (w k₀).coeff 0 = ((r k₀ : Witt p)).coeff 0 at e
    rw [h0, zero_mul, hrc] at e
    exact e.symm
  have hw : IsFrame (Matrix.of fun _ : Unit => w) :=
    linearIndependent_unique_iff.2 fun h => hk₀ (by simpa using congrFun h k₀)
  have scale : ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) :=
    F.unit Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) (fun _ => u) hZ hw fun _ => hu
  rw [← scale]
  have hd : ∀ k, (p : Witt p) ^ i ∣ (r k : Witt p) - u * w k := by
    intro k
    have e : (r k : Witt p) - u * w k = -(w k - r k) + (w k₀ - r k₀) * v * w k := by
      linear_combination (-(w k)) * hu_def + (-(w k)) * hv
    rw [e]
    exact (hwr k).neg_right.add (((hwr k₀).mul_right _).mul_right _)
  choose y hy using hd
  obtain ⟨x, hx⟩ : ∃ x : A → Witt p, x = fun k => if k = k₀ then 0 else y k := ⟨_, rfl⟩
  have hx₀ : x k₀ = 0 := by simp [hx]
  have hw₁₀ : (u * w k₀).coeff 0 ≠ 0 := by
    rw [huc, hrc]
    exact hk₀
  have step : ∀ T : Finset A, ξ Z (Matrix.of fun _ : Unit =>
      (fun k => u * w k) + ∑ b ∈ T, ((p : Witt p) ^ i * x b) • Pi.single b 1) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert b T hbT ih =>
      rw [Finset.sum_insert hbT, add_left_comm, add_comm (((p : Witt p) ^ i * x b) • Pi.single b 1)]
      by_cases hb : b = k₀
      · subst hb
        rw [hx₀, mul_zero, zero_smul, add_zero, ih]
      · have zero : (∑ b' ∈ T, ((p : Witt p) ^ i * x b') • (Pi.single b' 1 : A → Witt p)) k₀ = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun b' _ => ?_
          by_cases e : b' = k₀
          · subst e
            simp [hx₀]
          · simp [Ne.symm e]
        rw [shear_single F hZ (Ne.symm hb) _ (by rw [Pi.add_apply, zero, add_zero]; exact hw₁₀) _ j hj, ih]
  rw [← step Finset.univ]
  congr 2
  funext _ k
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hk : k = k₀
  · subst hk
    rw [hx₀, mul_zero, add_zero]
    exact huc
  · rw [show x k = y k by simp [hx, hk], ← hy k]
    ring

end Rule

theorem red_lin {A : Type} [Fintype A] {j N : ℕ} (h : j ≤ N) (L : A → ℤ) (Z : A → ZMod (p ^ N)) :
    JetTheory.red p j (∑ β, (L β : ZMod (p ^ N)) * Z β) = ∑ β, (L β : ZMod (p ^ j)) * JetTheory.red p j (Z β) := by
  simp only [JetTheory.red_eq_cast h, map_sum, map_mul, map_intCast]

section Dense
variable [NeZero p] {W : ResData p} {D : Digits W} (S : Sys D) (U : Set ℝ) [W.IsDense]

theorem comb_red (hγ : IsWindowProfile p (gam U)) {m o : ℕ} (ho : o < m + 1) {L : NameSampleSpace → ZMod (p ^ (m + 1))}
    (hL : Unif fun ω (_ : Unit) => L ω) :
    S.comb (gam U) (o + 1) (fun _ : Unit => fun ω => JetTheory.red p (o + 1) (L ω)) (Pi.single ((), Fin.last o) 1) =
      S.comb (gam U) (m + 1) (fun _ : Unit => L) (Pi.single ((), ⟨o, ho⟩) 1) := by
  have hL' : Unif fun ω (_ : Unit) => JetTheory.red p (o + 1) (L ω) :=
    unif_red_pi hL (k := fun _ => o + 1) fun _ => by omega
  rw [S.comb_single hγ hL', S.comb_single hγ hL, Fin.val_last]
  rw [← S.G_up (n := m + 1) (j := o + 1) (j' := o + 1) le_rfl (by omega)]
  rfl

end Dense
end IntegerRowsAgree

open IntegerRowsAgree in
theorem integerRowsAgree : IntegerRowsAgree := by
  intro p _ _ W _ D S U lam m _ _ ok o ho ξ ξ' hξ hξ' A _ _ Z w hZ hw hr
  choose r hr using hr
  obtain ⟨k₀, hk₀⟩ : ∃ k, (w () k).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact (linearIndependent_unique_iff.1 hw) (funext fun k => h k)
  have hrk : ((r k₀ : Witt p)).coeff 0 ≠ 0 := by
    rwa [← coeff_zero_eq (Nat.succ_ne_zero o) (hr k₀)]
  have hZ' : Unif fun ω α => JetTheory.red p (o + 1) (Z α ω) :=
    unif_red_pi hZ (k := fun _ => o + 1) fun _ => by omega
  have low := hξ'.1.1.congr (fun α ω => JetTheory.red p (o + 1) (Z α ω)) w (Matrix.of fun _ β => (r β : Witt p))
    (Pi.single ((), Fin.last o) 1) hZ' hw fun _ l => hr l
  have h1 := low.trans (int_row hξ'.2 hZ' r (isUnit_intCast hrk o) _)
  have h2 := (row_to_int hξ.2 hZ (w ()) r hk₀ (Nat.succ_ne_zero o) hr ⟨o, ho⟩ (by simp)).trans
    (int_row hξ.2 hZ r (isUnit_intCast hrk m) _)
  have e : (fun ω => ∑ β, (r β : ZMod (p ^ (o + 1))) * JetTheory.red p (o + 1) (Z β ω)) =
      fun ω => JetTheory.red p (o + 1) (∑ β, (r β : ZMod (p ^ (m + 1))) * Z β ω) :=
    funext fun ω => (red_lin (by omega) r fun β => Z β ω).symm
  rw [e] at h1
  exact h1.trans ((comb_red S U ok.pf ho (unif_lin hZ r (isUnit_intCast hrk m))).trans h2.symm)

end AbcNumberFields.DegreeFree.Continued
