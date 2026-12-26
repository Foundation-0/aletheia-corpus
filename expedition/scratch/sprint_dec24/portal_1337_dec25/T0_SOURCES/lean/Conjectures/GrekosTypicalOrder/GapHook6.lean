import Conjectures.GrekosTypicalOrder.GapHook5
import Conjectures.GrekosTypicalOrder

/-!
# The hook: main statement
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical Pointwise

variable (O : Finset ℕ) (b c q : ℕ)

theorem hook_main {C : Finset ℕ} {T : Set ℕ} {M : ℕ} (hI : GapInput O C T M b q c) {xv : Var → ℕ}
    {J K W Lc : ℕ} (hw : Win O b c q xv J K W) (hR : ResOK O b c q xv)
    (hgen : ∀ f ∈ HookF O b c q, evalV xv f = 0 → f = 0)
    (hLW : Lc + 1 + 4 * E0 O b q K + 2 * J + 20 ≤ W) :
    ∀ p ∈ O, ∀ f ∈ Fnat O b c q xv, ∀ f' ∈ Fnat O b c q xv, f ≠ b → f' ≠ b →
      f + f' ≤ xv Var.n → f + f' ≡ b + c [MOD q] →
      (p + xv Var.n - f - f' ∈ 3 • ((Fnat O b c q xv : Finset ℕ) : Set ℕ) ∨
       ∃ p' ∈ Fnat O b c q xv, p' ≡ p [MOD q] ∧ p' ≤ p + xv Var.n - f - f' ∧
        Lc ≤ p + xv Var.n - f - f' - p' ∧
        ∀ h ∈ Fnat O b c q xv, ∀ h' ∈ Fnat O b c q xv, h ≠ b → h' ≠ b →
          p + xv Var.n - f - f' - p' + h + h' = xv Var.n →
          p + xv Var.n - f - f' ∈ 3 • ((Fnat O b c q xv : Finset ℕ) : Set ℕ)) := by
  intro p hp f hf f' hf' hfb hfb' hle hmod
  have hnn : ∀ e ∈ Isel O b c q, 0 ≤ evalV xv (e.form b) := fun e he => (Isel_val O b c q hw he).1
  have hq0 := hI.hq0
  have hD := denF_pos O b c q
  have hN := Nbig' O b c q hw
  obtain ⟨h1, m1, h2, m2, n1, n2, w1, w2, k1, k2, csum⟩ :=
    Fnat_r O b c q hI hR hnn hf hf' hfb hfb' hmod
  have hbO : b ∈ O := hI.hCO hI.hbC
  have hpF : p ∈ Fnat O b c q xv := O_sub_Fnat O b c q xv hp
  have hbF : b ∈ Fnat O b c q xv := O_sub_Fnat O b c q xv hbO
  -- bounds
  have U1 := (Rset_val O b c q hw m1).2.2
  have U2 := (Rset_val O b c q hw m2).2.2
  have L1 := Rset_low O b c q hw m1
  have L2 := Rset_low O b c q hw m2
  rw [← w1] at U1 L1
  rw [← w2] at U2 L2
  have hleZ : (f : ℤ) + f' ≤ xv Var.n := by exact_mod_cast hle
  have hDz : (0 : ℤ) < denF O b c q := by positivity
  have hNz : (denF O b c q : ℤ) * (W + 4 * Sg O b c q xv) ≤ xv Var.n := by exact_mod_cast hN
  have hWz : (Lc : ℤ) + 1 + 4 * E0 O b q K + 2 * J + 20 ≤ W := by exact_mod_cast hLW
  have hSg : (0 : ℤ) ≤ Sg O b c q xv := by positivity
  have hE0 : (0 : ℤ) ≤ E0 O b q K := by positivity
  have hLcz : (0 : ℤ) ≤ Lc := by positivity
  have hJz : (0 : ℤ) ≤ J := by positivity
  have hNbig : (denF O b c q : ℤ) * (Lc + 1 + 4 * E0 O b q K + 2 * J + 20 + 4 * Sg O b c q xv) ≤ xv Var.n := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hDz.le) hNz
    linarith
  have hordle : ordO O b c q h1 + ordO O b c q h2 ≤ denF O b c q := by
    by_contra hcon
    push Not at hcon
    have hc' : ((denF O b c q : ℤ) + 1) ≤ (ordO O b c q h1 : ℤ) + ordO O b c q h2 := by exact_mod_cast hcon
    have hN0 : (0 : ℤ) ≤ xv Var.n := by positivity
    have := mul_le_mul_of_nonneg_right hc' hN0
    have h3 := mul_le_mul_of_nonneg_left hleZ hDz.le
    nlinarith
  have hvZ : ∀ {e : FItem}, e ∈ Isel O b c q → ((val b xv e : ℕ) : ℤ) = evalV xv (e.form b) :=
    fun he => val_cast O b c q hnn he
  have inF : ∀ {h : RL}, h ∈ Rset O b c q → ∃ x ∈ Fnat O b c q xv, (x : ℤ) = evalV xv (h.form b) :=
    fun hh' => ⟨_, val_mem O b c q xv (Rset_Isel O b c q hh'), by
      rw [val_cast O b c q hnn (Rset_Isel O b c q hh')]; simp [FItem.form, Item.form]⟩
  rcases ordO_cases O b c q m1 m2 hordle with hlt | ⟨a, ha, hm⟩
  · have hs : selP O b c q h1 h2 := ⟨m1, m2, n1, n2, csum, hlt⟩
    have hlmem : FItem.l h1 h2 (QfC (ell O b c q) h1 h2).1 (QfC (ell O b c q) h1 h2).2 ∈
        Isel O b c q := by
      unfold Isel
      refine Finset.mem_filter.2 ⟨?_, hs⟩
      unfold FIall
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨(h1, h2), Finset.mem_product.2 ⟨m1, m2⟩, rfl⟩)
    have hQ := Qf_lt m1 m2
    obtain ⟨ti, hti, eti⟩ := inF (Rset_t O b c q hQ.1)
    obtain ⟨tj, htj, etj⟩ := inF (Rset_t O b c q hQ.2)
    have hlv := hvZ hlmem
    have hlvF := val_mem O b c q xv hlmem
    have hkey : (val b xv (FItem.l h1 h2 (QfC (ell O b c q) h1 h2).1 (QfC (ell O b c q) h1 h2).2) : ℤ)
        + ti + tj = xv Var.n + b - f - f' := by
      rw [hlv, eti, etj, w1, w2]
      simp [FItem.form, lForm, Pr.sum, RL.form, evalV_sub, evalV_add, evalV_var, evalV_const]
      ring
    by_cases hpb : p = b
    · left
      subst hpb
      exact (mem_three).2 ⟨_, hlvF, ti, hti, tj, htj, by omega⟩
    · right
      have hpe : p ∈ O.erase b := Finset.mem_erase.2 ⟨hpb, hp⟩
      have hyp : RL.y (Sum.inr p) ∈ Rset O b c q :=
        Rset_y O b c q (Finset.mem_union_right _ (Finset.mem_image.2 ⟨p, hpe, rfl⟩))
      obtain ⟨p', hp'F, ep'⟩ := inF hyp
      have ep'' : (p' : ℤ) = xv (Var.s p) := by
        rw [ep']; simp [RL.form, Y.form, evalV_var]
      have hsm := sL_mem O b c q hpe
      have hp'le : p' ≤ Sg O b c q xv := by
        have := Sg_ge O b c q (xv := xv) hsm
        have h' : p' = xv (Var.s p) := by exact_mod_cast ep''
        omega
      have hp'mod : p' ≡ p [MOD q] := by
        have h' : p' = xv (Var.s p) := by exact_mod_cast ep''
        have := hR (Var.s p) (List.mem_append.2 (Or.inl hsm))
        rw [h']
        simpa [resF] using this
      -- the gap
      have hlt' : ((ordO O b c q h1 : ℤ) + ordO O b c q h2 + 1) ≤ denF O b c q := by exact_mod_cast hlt
      have hN0 : (0 : ℤ) ≤ xv Var.n := by positivity
      have hmul := mul_le_mul_of_nonneg_right hlt' hN0
      have hgapD : (denF O b c q : ℤ) * (Lc + 1 + 2 * E0 O b q K + 2 * Sg O b c q xv) ≤
          denF O b c q * (xv Var.n - f - f') := by nlinarith
      have hgapZ : (Lc : ℤ) + 1 + 2 * E0 O b q K + 2 * Sg O b c q xv ≤ xv Var.n - f - f' :=
        le_of_mul_le_mul_left hgapD hDz
      have hgapN : Lc + 1 + 2 * E0 O b q K + 2 * Sg O b c q xv ≤ xv Var.n - f - f' := by omega
      refine ⟨p', hp'F, hp'mod, by omega, by omega, ?_⟩
      intro h hh h' hh' hhb hhb' heq
      have e1 : h + h' + p = f + f' + p' := by omega
      have hmod2 : h + h' ≡ b + c [MOD q] := by
        have h5 : h + h' + p ≡ f + f' + p [MOD q] := by
          rw [e1]; exact Nat.ModEq.add_left (f + f') hp'mod
        exact (Nat.ModEq.add_right_cancel' p h5).trans hmod
      obtain ⟨h3, m3, h4, m4, n3, n4, w3, w4, k3, k4, csum2⟩ :=
        Fnat_r O b c q hI hR hnn hh hh' hhb hhb' hmod2
      have hmem : h3.form b + h4.form b - h1.form b - h2.form b + Form.const p -
          Form.var (Var.s p) ∈ HookF O b c q := by
        unfold HookF
        exact Finset.mem_image.2 ⟨(((h1, h2), (h3, h4)), p), by
          simp only [Finset.mem_product]; exact ⟨⟨⟨m1, m2⟩, m3, m4⟩, hpe⟩, rfl⟩
      have hev : evalV xv (h3.form b + h4.form b - h1.form b - h2.form b + Form.const p -
          Form.var (Var.s p)) = 0 := by
        simp only [evalV_add, evalV_sub, evalV_const, evalV_var]
        rw [← w1, ← w2, ← w3, ← w4, ← ep'']
        have : ((h + h' + p : ℕ) : ℤ) = ((f + f' + p' : ℕ) : ℤ) := by rw [e1]
        push_cast at this
        linarith
      have hid := hgen _ hmem hev
      have hnum : ∀ a : Y, (RL.u a ∈ Rset O b c q) → numF O b c q (Var.u a) ≤ denF O b c q := by
        intro a ha
        have := numF_le O b c q (Rset_u O b c q ha)
        omega
      have hm1 : ¬ (h1 = RL.u (Sum.inr p) ∧ h2 = RL.v (Sum.inr p)) := by
        rintro ⟨rfl, rfl⟩
        have := hnum _ m1
        simp only [ordO] at hlt
        omega
      have hm2 : ¬ (h1 = RL.v (Sum.inr p) ∧ h2 = RL.u (Sum.inr p)) := by
        rintro ⟨rfl, rfl⟩
        have := hnum _ m2
        simp only [ordO] at hlt
        omega
      have hcore := hook_core b p h1 h2 h3 h4 hid hm1 hm2
      have yv : evalV xv ((RL.y (Sum.inr p)).form b) = p' := by
        rw [ep'']; simp [RL.form, Y.form, evalV_var]
      rcases hcore with e3 | e4
      · subst e3
        obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := n_minus O b c q hI hnn m4 n4 k4
        refine (mem_three).2 ⟨x, hx, y, hy, z, hz, ?_⟩
        rw [yv] at w3
        omega
      · subst e4
        obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := n_minus O b c q hI hnn m3 n3 k3
        refine (mem_three).2 ⟨x, hx, y, hy, z, hz, ?_⟩
        rw [yv] at w4
        omega
  · -- mates
    left
    have haD : a ∈ Dy O b := (Finset.mem_filter.1 ha).1
    obtain ⟨ya, hya, eya⟩ := inF (Rset_y O b c q haD)
    have hsum : (f : ℤ) + f' + b + ya = xv Var.n := by
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [w1, w2, eya]; simp [RL.form, evalV_sub, evalV_var, evalV_const]; ring
      · rw [w1, w2, eya]; simp [RL.form, evalV_sub, evalV_var, evalV_const]; ring
    refine (mem_three).2 ⟨p, hpF, b, hbF, ya, hya, ?_⟩
    omega

end

end GapForms

end GrekosTypicalOrder
