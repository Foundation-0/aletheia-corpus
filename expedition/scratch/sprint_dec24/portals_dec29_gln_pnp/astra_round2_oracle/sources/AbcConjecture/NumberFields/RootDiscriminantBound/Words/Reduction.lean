import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (HatAt)
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

private theorem le_sum_map_of_mem {α : Type} (f : α → ℕ) :
    ∀ {l : List α} {x : α}, x ∈ l → f x ≤ (l.map f).sum
  | [], _, h => absurd h (by simp)
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · rw [List.map_cons, List.sum_cons]
      exact (le_sum_map_of_mem f h).trans (Nat.le_add_left _ _)

private theorem most_forall_mem {A : Host} {n : ℕ} {S : Window A n} (hS : MostLaws S) {α : Type}
    (sz : α → ℕ) (c : ℝ) (r : α → A.FieldPair → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.Most (sz x * c) (r x)) →
      S.Most ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P
  | [], _ => hS.mono (hS.of_forall (q := fun _ => True) fun _ _ => trivial) (by simp)
      fun _ _ _ x hx => absurd hx (by simp)
  | x :: l, h => by
    refine hS.mono (hS.and (h x (List.mem_cons.2 (Or.inl rfl)))
      (most_forall_mem hS sz c r l fun y hy => h y (List.mem_cons.2 (Or.inr hy))))
      (le_of_eq (by simp only [List.map_cons, List.sum_cons, Nat.cast_add]; ring)) ?_
    intro P _ hP y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hP.1, hP.2 y hy]

theorem reductionOf : ReductionOf := by
  intro kits house rungs boxes trackWords trackVal A n ι _ _ K dep τ a hK hS V 𝒲 M hOk hsum hM hMlog
    M' hM' hM'J
  have hL := kits K.S
  have hμ : 0 ≤ K.μ := hK.mu_nonneg
  have hword : ∀ x ∈ 𝒲, K.S.Most (wordSize₂ x * (4 * K.μ)) fun P =>
      ∀ E, HatAt ((P.1 : ℕ) ^ n) a.F E (90 * K.π) →
        ValLat.d1 (A.red P (x.eval V.val)) (x.eval fun i => stp K i.y i.s i.t (i.β * K.sig) P E) ≤
          wordSize₂ x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : wordSize₂ x ≤ K.Q := (le_sum_map_of_mem wordSize₂ hx).trans hsum
    have h9 : 100 * K.Q ^ 1 ≤ K.Q ^ 9 := hK.nat_mul_pow_le (by norm_num)
    have hsz : wordSize₂ x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at h9; omega
    have hTW := (trackWords a hK hS).1 V.val (fun i => stp K i.y i.s i.t (i.β * K.sig))
      (5 / (K.Q : ℝ) ^ 4) 3 x
      (LatticeWord.All.mono (fun i hi => ((trackVal a hK hS V).2 i hi).2) (hOk x hx)) hsz
    exact hL.mono hTW.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have hall := most_forall_mem hL wordSize₂ (4 * K.μ) _ 𝒲 hword
  have hunit := hL.unit M (K.Q * K.J) hM hMlog
  have hunit' := hL.unit M' K.J hM' ((house M' M').2.1.trans hM'J)
  obtain ⟨P, hPW, ⟨⟨hPall, hPM⟩, hPM'⟩, hPq⟩ :=
    hL.exist (hL.and (hL.and (hL.and hall hunit) hunit') (hL.ne a.q)) (hK.lt_card (by
      have h1 : ((𝒲.map wordSize₂).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (by linarith)
      have hJ : (K.Q : ℝ) * K.J ≤ K.μ := by
        have := mul_le_mul_of_nonneg_right (hK.pow_le_pow (i := 1) (j := 20) (by norm_num))
          hK.J_pos.le
        rw [pow_one] at this
        exact this.trans hK.pow_mul_J_le_mu
      have hJ' : K.J ≤ (K.Q : ℝ) * K.J := le_mul_of_one_le_left hK.J_pos.le hK.one_le_Q
      have h3 : 1 ≤ K.μ := hK.one_le_mu
      have h4 : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.mul_pow_le (by norm_num)
      rw [pow_one] at h4
      have h5 : (4 * (K.Q : ℝ) + 5) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
        mul_le_mul_of_nonneg_right (by linarith [hK.Q_ge']) hμ
      linarith))
  have hcard := (rungs K dep τ hK hS).card.2.2
  obtain ⟨E, hE⟩ :=
    ((boxes K hK).2 a.F a.zF a.conf hcard).1 (fun α => (a.size α).2) 90 (by norm_num) P hPW
  have hE' : HatAt ((P.1 : ℕ) ^ n) a.F E (90 * K.π) := by exact_mod_cast hE
  refine ⟨P, hPW, hPq, hPM, hPM', E, hE'.1, fun x hx => ?_⟩
  have hd := hPall x hx E hE'
  have hv : ValLat.val (A.red P (x.eval V.val)) = ValLat.val (x.eval V.val) := A.reduction_length P _
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.pow_pos' 4) (hK.pow_le_pow (by norm_num))
  rw [← hv]
  refine (ValLat.abs_val_sub_le _ _).trans
    (hd.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  have : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  linarith

end AbcNumberFields.DegreeFree.Layer.Bounded
