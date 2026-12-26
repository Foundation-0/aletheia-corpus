import Conjectures.GrekosTypicalOrder.GapMag

/-!
# The family with the hook equations
-/

namespace GrekosTypicalOrder

namespace GapForms

noncomputable section

open Classical Pointwise

variable (O C : Finset ℕ) (b c q : ℕ)

/-- Hook forms: `h3 + h4 - h1 - h2 + p - s_p`. -/
def HookF : Finset Form :=
  (((Rset O b c q ×ˢ Rset O b c q) ×ˢ (Rset O b c q ×ˢ Rset O b c q)) ×ˢ (O.erase b)).image
    (fun P => P.1.2.1.form b + P.1.2.2.form b - P.1.1.1.form b - P.1.1.2.form b +
      Form.const P.2 - Form.var (Var.s P.2))

def FamOf2 (TJ : Finset ℕ) : Finset Form := FamOf O C b c q TJ ∪ HookF O b c q

theorem FamOf2_supp {TJ : Finset ℕ} {f : Form} (hf : f ∈ FamOf2 O C b c q TJ) :
    Supp (VSet O b c q) f := by
  unfold FamOf2 at hf
  rcases Finset.mem_union.1 hf with h | h
  · exact FamOf_supp h
  · unfold HookF at h
    simp only [Finset.mem_image, Finset.mem_product] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, p⟩, ⟨⟨⟨m1, m2⟩, m3, m4⟩, hp⟩, rfl⟩ := h
    have hs : Var.s p ∈ VSet O b c q := by
      simp only [VSet, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inl ⟨p, hp, rfl⟩))
    exact ((((((Rset_supp m3).add (Rset_supp m4)).sub (Rset_supp m1)).sub
      (Rset_supp m2)).add (Supp.const _ _)).sub (Supp.var hs))

theorem bundle_realize2 (hq : 0 < q) (TJ : Finset ℕ)
    (res : Var → ℕ) (J B den : ℕ) (num : Var → ℕ) :
    ∃ xv : Var → ℕ, (∀ v ∈ smallsL O b c q ++ Var.n :: usL O b c q, xv v ≡ res v [MOD q]) ∧
      (∀ v ∈ smallsL O b c q, J < xv v ∧ xv v < J + 1 + q * ((FamOf2 O C b c q TJ).card + 1)) ∧
      B * (1 + ((smallsL O b c q).map xv).sum) ≤ xv Var.n ∧
      (∀ v ∈ usL O b c q, num v * xv Var.n / den ≤ xv v ∧
        xv v < num v * xv Var.n / den + q * ((FamOf2 O C b c q TJ).card + 1)) ∧
      ∀ f ∈ FamOf2 O C b c q TJ, evalV xv f = 0 → f = 0 :=
  realizeVar (smallsL O b c q) (usL O b c q) (lists_nodup O b c q) (FamOf2 O C b c q TJ)
    (fun _ hf v hv => VSet_mem (FamOf2_supp O C b c q hf v hv)) q hq res J B den num

end

end GapForms

end GrekosTypicalOrder
