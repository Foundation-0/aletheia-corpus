import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

private theorem le_sum_map_of_mem {α : Type} (f : α → ℕ) : ∀ {l : List α} {x : α}, x ∈ l → f x ≤ (l.map f).sum
  | [], _, h => absurd h (by simp)
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · rw [List.map_cons, List.sum_cons]
      exact (le_sum_map_of_mem f h).trans (Nat.le_add_left _ _)

private theorem most_forall_mem {A : Arith} {d : Degree A} {n : ℕ} (S : Lev d n) (hMono : MostMono) (hAnd : MostAnd)
    (hAll : MostOfForall) {α : Type} (sz : α → ℕ) (c : ℝ) (r : α → Nat.Primes → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.Most (sz x * c) (r x)) → S.Most ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P
  | [], _ => hMono S 0 _ (fun _ => True) _ (hAll S _ fun _ _ => trivial) (by simp)
      (fun _ _ _ x hx => absurd hx (by simp))
  | x :: l, h => by
    refine hMono S _ _ _ _ (hAnd S _ _ _ _ (h x (List.mem_cons.2 (Or.inl rfl)))
      (most_forall_mem S hMono hAnd hAll sz c r l fun y hy => h y (List.mem_cons.2 (Or.inr hy))))
      (le_of_eq (by simp only [List.map_cons, List.sum_cons, Nat.cast_add]; ring)) ?_
    intro P _ hP y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hP.1, hP.2 y hy]

theorem reductionOf : ReductionOf := by
  intro kits rungs fam trackWords trackVal A d n ι _ _ K dep τ a hK hS V 𝒲 M hOk hsum hM hMexp
  obtain ⟨-, -, -, -, -, -, -, hMono, hAnd, -, hEx, hAll, -, hDvd, -⟩ := kits.world
  have hμ : 0 ≤ K.μ := hK.mu_nonneg
  have hword : ∀ x ∈ 𝒲, K.S.Most (wordSize₂ x * (4 * K.μ)) fun P => P ≠ a.q ∧
      ∀ E, HatAt ((P : ℕ) ^ n) a.F E (90 * K.π) →
        ValLat.d1 (A.red P (x.eval V.val)) (x.eval fun i => a.stp i.y i.s i.t (i.β * K.sig) P E) ≤
          wordSize₂ x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : wordSize₂ x ≤ K.Q := (le_sum_map_of_mem wordSize₂ hx).trans hsum
    have h9 : 100 * K.Q ^ 1 ≤ K.Q ^ 9 := hK.nat_mul_pow_le (by norm_num)
    have hsz : wordSize₂ x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at h9; omega
    have hTW := (trackWords a hK hS).1 V.val (fun i => a.stp i.y i.s i.t (i.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3 x
      (LatticeWord.All.mono (fun i hi => ((trackVal a hK hS V).2 i hi).2) (hOk x hx)) hsz
    exact hMono K.S _ _ _ _ hTW.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have hall := most_forall_mem K.S hMono hAnd hAll wordSize₂ (4 * K.μ) _ 𝒲 hword
  have hdvd := hDvd K.S M (K.Q * K.J) hM hMexp
  have hne : K.S.Most 1 fun P => P ≠ a.q :=
    ⟨{a.q}, by simp, fun P _ hP => by simpa using hP⟩
  have hfam := (fam K hK a.F a.F a.zF 1 a.conf (fun α => (a.size α).2) (rungs K dep τ hK hS).card.2.2).1
  obtain ⟨P, hPW, ⟨⟨hPall, hPM⟩, hPq⟩, E, hE⟩ :=
    hEx K.S _ _ (hAnd K.S _ _ _ _ (hAnd K.S _ _ _ _ (hAnd K.S _ _ _ _ hall hdvd) hne) hfam) (hK.lt_card (by
      have h1 : ((𝒲.map wordSize₂).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (by linarith)
      have h2 : (K.Q : ℝ) * K.J ≤ K.μ := by
        have := mul_le_mul_of_nonneg_right (hK.pow_le_pow (i := 1) (j := 20) (by norm_num)) hK.J_pos.le
        rw [pow_one] at this
        exact this.trans hK.pow_mul_J_le_mu
      have h3 : 1 ≤ K.μ := hK.one_le_mu
      have h4 : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.mul_pow_le (by norm_num)
      rw [pow_one] at h4
      have h5 : (4 * (K.Q : ℝ) + 3) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
        mul_le_mul_of_nonneg_right (by linarith [hK.Q_ge']) hμ
      linarith))
  refine ⟨P, hPW, hPq, hPM.1, E, hE.1, fun x hx => ?_⟩
  have hd := (hPall x hx).2 E ⟨hE.1, hE.2.trans (by linarith [hK.prob.1])⟩
  have hv : ValLat.val (A.red P (x.eval V.val)) = ValLat.val (x.eval V.val) := A.reduction_length P _
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.pow_pos' 4) (hK.pow_le_pow (by norm_num))
  rw [← hv]
  refine (ValLat.abs_val_sub_le _ _).trans (hd.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  have : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  linarith

end AbcNumberFields.E.Scale
