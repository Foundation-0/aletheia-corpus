import AbcConjecture.NumberFields.RelativeDiscriminant.Model.Statements

noncomputable section
namespace AbcNumberFields.Relative.Model
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.TorusTowers
open Fintype (card)
open AbcNumberFields.Extra.Towers.Gate
variable {F : Type} [Field F]

namespace FitOfModelOf

private theorem evalAt_eq_aeval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : evalAt c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl

private def regroup {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)

private theorem inherits_symbol_values (hB : BoundedLaws) (hIQ : InheritQuotients) {κ γ' ι Ψ Φ S : Type} [Fintype Ψ]
    [CommRing S] (m e : ℕ) (cL : κ → F) (c' : γ' → F) (x : ι → F) (cS : κ ⊕ γ' → S) (q : Φ → F) (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (hqco : q ∘ co = x)
    (hsym : ∀ f, Bounded e (num f) ∧ Bounded e (den f) ∧ evalAt (Sum.elim cL c') x (den f) ≠ 0 ∧
      evalAt (Sum.elim cL c') x (den f) * q (sym f) = evalAt (Sum.elim cL c') x (num f))
    (hunit : ∀ f, IsUnit (evalAt cS (v ∘ co) (den f)) ∧
      v (sym f) * evalAt cS (v ∘ co) (den f) = evalAt cS (v ∘ co) (num f))
    (hinh : ∀ h, Bounded (2 * (m + 1) * (card Ψ * e + 1)) h → evalAt (Sum.elim cL c') x h = 0 →
      evalAt cS (v ∘ co) h = 0) :
    Inherits m (Sum.elim cL (q ∘ Sum.elim co sym)) (Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym)) := by
  have key := hIQ hB m e ((κ ⊕ γ') ⊕ ι) Ψ F S (Sum.elim (Sum.elim cL c') x) (Sum.elim cS (v ∘ co)) num den
    (q ∘ sym) (v ∘ sym) (fun f => ⟨(hsym f).1, (hsym f).2.1⟩)
    (fun f => by
      rw [← evalAt_eq_aeval, ← evalAt_eq_aeval]
      exact ⟨(hsym f).2.2.1, (hsym f).2.2.2⟩)
    (fun f => by
      rw [← evalAt_eq_aeval, ← evalAt_eq_aeval, mul_comm]
      exact hunit f)
    (fun h hb h0 => by
      rw [← evalAt_eq_aeval] at h0 ⊢
      exact hinh h hb h0)
  have hy : Sum.elim (Sum.elim (Sum.elim cL c') x) (q ∘ sym) ∘ regroup = Sum.elim cL (q ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f
    · rfl
    · exact (congrFun hqco l).symm
    · rfl
  have hw : Sum.elim (Sum.elim cS (v ∘ co)) (v ∘ sym) ∘ regroup =
      Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f <;> rfl
  intro h hb h0
  have hb' : Bounded m (rename (regroup (γ' := γ')) h) :=
    (hB (κ ⊕ (ι ⊕ Ψ)) (((κ ⊕ γ') ⊕ ι) ⊕ Ψ) m m h 0).2.2.2.2.2.2.2.2.2.1 hb _
  have := key _ hb' (by rw [aeval_rename, hy]; exact h0)
  rwa [aeval_rename, hw] at this

private theorem name_value (hB : BoundedLaws) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : Locus σ r} {c₀ : 𝓛.γ → F} {𝒩 : ColumnSymbolCharts σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → F}
    {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F} {ν : Matrix (Fin r') (σ ⊕ Fin r) F}
    {q : Φ → F} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (hfit : FitsAtPoint 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (hqco : q ∘ co = x)
    (hinh : Inherits (chartTransferSize (card σ + r) g W D l') (Sum.elim c₀ (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let m := chartTransferSize (card σ + r) g W D l'
  have hF : 2 ≤ m := by simp only [m, chartTransferSize]; omega
  have mono : ∀ (P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ) (a b : ℕ), a ≤ b → Bounded a P → Bounded b P :=
    fun P a b => (hB _ Empty a b P 0).1
  have hX : ∀ i : 𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ), Bounded 1 (X i : MvPolynomial _ ℤ) := (hB _ Empty 0 0 0 0).2.2.1
  have hx : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg Columns.x hfit.names) l
  have hql : q (co l) = x l := congrFun hqco l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hx
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym)) (X (.inr (.inl l)) : MvPolynomial (𝓛.γ ⊕ _) ℤ) = 0 := by
      rw [aeval_X]
      exact hql.trans hx.symm
    have := hinh _ (mono _ 1 m (by omega) (hX _)) h0
    rw [aeval_X] at this
    exact this.symm
  | some φ =>
    rw [hn] at hx
    obtain ⟨p, hp⟩ := hfit.named (.inl l) φ hn
    subst hp
    let P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p) - X (.inr (.inl l))
    have hb : Bounded m P := by
      let Y : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr (.inl l))
      let Z : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p)
      have hneg : Bounded 1 (-Y) := (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Y 0).2.2.2.2.1 (hX _)
      have hadd : Bounded 2 (Z + -Y) :=
        (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Z (-Y)).2.2.2.2.2.1 (hX _) hneg
      have hP : P = Z + -Y := sub_eq_add_neg _ _
      rw [hP]
      exact mono _ 2 m hF hadd
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym)) P = 0 := by
      simp only [P, map_sub, aeval_X]
      exact sub_eq_zero.mpr (hx.trans hql.symm)
    have := hinh P hb h0
    simp only [P, map_sub, aeval_X] at this
    exact sub_eq_zero.mp this

end FitOfModelOf

open FitOfModelOf in
theorem fitOfModelOf : FitOfModelOf := by
  intro hB hIQ hE hC hCh hN σ γ' γ Φ ψ Ψ _ _ _ s r r' δ g e W D l' 𝓛 F _ c₀
    𝒩 𝓜 I c' jm x V A ν q num den co sym hM
    hqco hfit hsym S _ c T Θ v hI hP hT hunit hinh
  have hinh' := inherits_symbol_values hB hIQ (chartTransferSize (card σ + r) g W D l') e c₀ c' x (c ∘ jm) q v co sym num den
    hqco hsym hunit hinh
  have hu : ∀ φ, IsUnit (v φ) := fun φ =>
    IsUnit.of_mul_eq_one _ ((hM S c T Θ v hI hP.1 hP.2.1 hP.2.2).2.1 φ)
  have hT' : ∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i := fun i =>
    (name_value hB hfit hqco hinh' (.inl (𝓛.e i))).trans (hT i)
  exact ⟨hE hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ jm ∘ Sum.inl) T v hfit hinh' hu hT',
    hC hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ jm ∘ Sum.inl) v hfit hinh' hu,
    hCh hB hN σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ jm ∘ Sum.inl) v hfit hinh' hu⟩

end AbcNumberFields.Relative.Model
