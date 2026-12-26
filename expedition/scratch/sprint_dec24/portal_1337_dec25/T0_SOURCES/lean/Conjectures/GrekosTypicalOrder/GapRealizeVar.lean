import Conjectures.GrekosTypicalOrder.GapRealize
import Conjectures.GrekosTypicalOrder.GapOmL

/-!
# Realization for the formal variables `Var`
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical

/-- Value of a form at an assignment of the variables. -/
def evalV (xv : Var → ℕ) (f : Form) : ℤ := f.1.sum (fun v c => c * (xv v : ℤ)) + f.2

theorem evalV_add (xv : Var → ℕ) (f g : Form) : evalV xv (f + g) = evalV xv f + evalV xv g := by
  unfold evalV
  rw [Prod.fst_add, Prod.snd_add, Finsupp.sum_add_index']
  · ring
  · intro v; simp
  · intro v c d; ring

theorem evalV_sub (xv : Var → ℕ) (f g : Form) : evalV xv (f - g) = evalV xv f - evalV xv g := by
  have : f - g + g = f := by simp
  have h := evalV_add xv (f - g) g
  rw [this] at h
  linarith

theorem evalV_var (xv : Var → ℕ) (v : Var) : evalV xv (Form.var v) = xv v := by
  simp [evalV, Form.var]

theorem evalV_const (xv : Var → ℕ) (c : ℤ) : evalV xv (Form.const c) = c := by
  simp [evalV, Form.const]

theorem evalV_zero (xv : Var → ℕ) : evalV xv 0 = 0 := by
  simp [evalV]

set_option linter.deprecated false in
theorem realizeVar (smalls us : List Var) (hnd : (smalls ++ Var.n :: us).Nodup)
    (Fam : Finset Form)
    (hsupp : ∀ f ∈ Fam, ∀ v, f.coef v ≠ 0 → v ∈ smalls ∨ v = Var.n ∨ v ∈ us)
    (q : ℕ) (hq : 0 < q) (res : Var → ℕ) (J B den : ℕ) (num : Var → ℕ) :
    ∃ xv : Var → ℕ, (∀ v ∈ smalls ++ Var.n :: us, xv v ≡ res v [MOD q]) ∧
      (∀ v ∈ smalls, J < xv v ∧ xv v < J + 1 + q * (Fam.card + 1)) ∧
      B * (1 + (smalls.map xv).sum) ≤ xv Var.n ∧
      (∀ v ∈ us, num v * xv Var.n / den ≤ xv v ∧
        xv v < num v * xv Var.n / den + q * (Fam.card + 1)) ∧
      ∀ f ∈ Fam, evalV xv f = 0 → f = 0 := by
  set vl : List Var := smalls ++ Var.n :: us with hvl
  set N := vl.length with hN
  set m := smalls.length with hm
  set k := us.length with hk
  have hNmk : N = m + 1 + k := by simp [hN, hvl, hm, hk]; omega
  let coefF : Form → ℕ → ℤ := fun f i => if h : i < N then f.coef (vl[i]) else 0
  let res' : ℕ → ℕ := fun i => if h : i < N then res (vl[i]) else 0
  let num' : ℕ → ℕ := fun j => if h : j < k then num (us[j]) else 0
  let Fam' : Finset ((ℕ → ℤ) × ℤ) := Fam.image (fun f => (coefF f, f.2))
  have hsupp' : ∀ f ∈ Fam', ∀ j ≥ m + 1 + k, f.1 j = 0 := by
    intro f hf j hj
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.1 hf
    simp only [coefF]
    rw [dif_neg (by omega)]
  obtain ⟨x, hres, hsm, hn, hus, hgen⟩ := realize m k Fam' hsupp' q hq res' J B den num'
  have hcard : Fam'.card ≤ Fam.card := Finset.card_image_le
  let idx : Var → ℕ := fun v => vl.idxOf v
  have hmem : ∀ v ∈ vl, idx v < N := fun v hv => List.idxOf_lt_length_iff.2 hv
  have hget : ∀ v (hv : v ∈ vl), vl[idx v]'(hmem v hv) = v := fun v hv => List.getElem_idxOf (hmem v hv)
  have hsm_idx : ∀ v ∈ smalls, idx v < m := by
    intro v hv
    have : idx v = smalls.idxOf v := by
      simp only [idx, hvl]; exact List.idxOf_append_of_mem hv
    rw [this]; exact List.idxOf_lt_length_iff.2 hv
  have hn_idx : idx Var.n = m := by
    have hnot : Var.n ∉ smalls := by
      intro h
      have := List.nodup_append.1 hnd
      exact this.2.2 Var.n h Var.n (List.mem_cons_self) rfl
    simp only [idx, hvl]
    rw [List.idxOf_append_of_notMem hnot]
    simp
    rfl
  refine ⟨fun v => x (idx v), ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have h1 := hres (idx v) (by have := hmem v hv; omega)
    have h2 : res' (idx v) = res v := by
      simp only [res']; rw [dif_pos (hmem v hv), hget v hv]
    rw [h2] at h1; exact h1
  · intro v hv
    have := hsm (idx v) (hsm_idx v hv)
    refine ⟨this.1, ?_⟩
    have h3 : q * (Fam'.card + 1) ≤ q * (Fam.card + 1) := Nat.mul_le_mul_left _ (by omega)
    exact lt_of_lt_of_le this.2 (Nat.add_le_add_left h3 _)
  · have hsum : (smalls.map fun v => x (idx v)).sum = ∑ i ∈ Finset.range m, x i := by
      have : smalls.map (fun v => x (idx v)) = (List.range m).map x := by
        apply List.ext_getElem (by simp [hm])
        intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        have hi : i < smalls.length := by simpa using h1
        have e1 : vl[i]'(by simp only [hvl, List.length_append]; omega) = smalls[i] :=
          List.getElem_append_left hi
        have e2 : idx smalls[i] = i := by
          rw [← e1]; exact hnd.idxOf_getElem i _
        rw [e2]
      rw [this]; exact Nat.add_zero _
    show B * (1 + (smalls.map fun v => x (idx v)).sum) ≤ x (idx Var.n)
    rw [hn_idx, hsum]; exact hn
  · intro v hv
    have hnd2 := List.nodup_append.1 hnd
    have hvn : v ≠ Var.n := fun e => (List.nodup_cons.1 hnd2.2.1).1 (e ▸ hv)
    have hvs : v ∉ smalls := fun h => hnd2.2.2 v h v (List.mem_cons_of_mem _ hv) rfl
    have hj : us.idxOf v < k := List.idxOf_lt_length_iff.2 hv
    have hidx : idx v = m + 1 + us.idxOf v := by
      simp only [idx, hvl]
      rw [List.idxOf_append_of_notMem hvs, List.idxOf_cons_ne _ (Ne.symm hvn)]
      simp only [hm]; omega
    have hnum : num' (us.idxOf v) = num v := by
      simp only [num']; rw [dif_pos hj, List.getElem_idxOf]
    have := hus (us.idxOf v) hj
    rw [hnum] at this
    show num v * x (idx Var.n) / den ≤ x (idx v) ∧ x (idx v) < num v * x (idx Var.n) / den + q * (Fam.card + 1)
    rw [hidx, hn_idx]
    have h3 : q * (Fam'.card + 1) ≤ q * (Fam.card + 1) := Nat.mul_le_mul_left _ (by omega)
    exact ⟨this.1, lt_of_lt_of_le this.2 (Nat.add_le_add_left h3 _)⟩
  · intro f hf he
    have hf' : (coefF f, f.2) ∈ Fam' := Finset.mem_image.2 ⟨f, hf, rfl⟩
    have hsub : f.1.support ⊆ vl.toFinset := by
      intro v hv
      have := hsupp f hf v (Finsupp.mem_support_iff.1 hv)
      simp only [List.mem_toFinset, hvl, List.mem_append, List.mem_cons]
      tauto
    have hb : ∑ i ∈ Finset.range N, coefF f i * (x i : ℤ) =
        f.1.sum (fun v c => c * (x (idx v) : ℤ)) := by
      rw [Finsupp.sum_of_support_subset f.1 hsub _ (fun v _ => by simp)]
      refine Finset.sum_bij (fun i hi => vl[i]'(Finset.mem_range.1 hi)) ?_ ?_ ?_ ?_
      · intro i hi; simp
      · intro i hi j hj e
        exact (List.Nodup.getElem_inj_iff hnd).1 e
      · intro v hv
        have hv' : v ∈ vl := List.mem_toFinset.1 hv
        exact ⟨idx v, Finset.mem_range.2 (hmem v hv'), hget v hv'⟩
      · intro i hi
        have hiN := Finset.mem_range.1 hi
        have : idx (vl[i]'hiN) = i := hnd.idxOf_getElem i hiN
        simp only [coefF, dif_pos hiN, this]
        rfl
    have hz : evalForm (m + 1 + k) x (coefF f, f.2) = 0 := by
      unfold evalForm
      rw [← hNmk, hb]
      exact he
    obtain ⟨h1, h2⟩ := hgen _ hf' hz
    refine Form.ext' (fun v => ?_) (by simpa using h2)
    by_cases hv : v ∈ vl
    · have := h1 (idx v) (by have := hmem v hv; omega)
      simp only [coefF, dif_pos (hmem v hv), hget v hv] at this
      have e0 : Form.coef v (0 : Form) = 0 := by simp [Form.coef]
      rw [e0]; simpa using this
    · by_contra hne
      have := hsupp f hf v (by intro e; apply hne; simpa [Form.coef] using e)
      apply hv
      simp only [hvl, List.mem_append, List.mem_cons]
      tauto


end

end GapForms

end GrekosTypicalOrder
