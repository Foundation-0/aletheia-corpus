import AbcConjecture.NumberFields.RelativeDiscriminant.Model.Statements
import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes

noncomputable section
namespace AbcNumberFields.Relative.Model
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.TorusTowers AbcNumberFields.V.EffectiveHeightInequalities.BoundedLaws
open Fintype (card)
open AbcNumberFields.Extra.Towers.Gate
variable {F : Type} [Field F]

namespace FitColumns

variable {σ Φ ψ Ξ : Type} {s r r' : ℕ} {𝓛 : Locus σ r} {c₀ : 𝓛.γ → F}
  {𝒩 : ColumnSymbolCharts σ s 𝓛.s r r' Φ ψ} {nm : Ξ → Φ}

abbrev Variables (𝓛 : Locus σ r) (s r' : ℕ) (Ξ : Type) : Type := 𝓛.γ ⊕ (Slot (σ ⊕ Fin r) s 𝓛.s r' ⊕ Ξ)

def values (𝓛 : Locus σ r) {S : Type} (d : 𝓛.γ → S) (w : Columns (σ ⊕ Fin r) s 𝓛.s r' S) (t : Ξ → S) :
    Variables 𝓛 s r' Ξ → S :=
  Sum.elim d (Sum.elim (slot w) t)

open Classical in
def slotPolynomial (𝒩 : ColumnSymbolCharts σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) (k : Slot (σ ⊕ Fin r) s 𝓛.s r') :
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  (slot 𝒩.name k).elim 0 fun φ => if h : φ ∈ Set.range nm then X (.inr h.choose) else 0

def substitution (𝒩 : ColumnSymbolCharts σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) : Variables 𝓛 s r' Ξ → MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  Sum.elim (X ∘ .inl) (Sum.elim (slotPolynomial 𝒩 nm) (X ∘ .inr))

theorem slot_map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : Columns ι s s' r' S) (k : Slot ι s s' r') :
    slot (z.map f) k = f (slot z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

theorem bounded_slotPolynomial (k : Slot (σ ⊕ Fin r) s 𝓛.s r') : Bounded 1 (slotPolynomial 𝒩 nm k) := by
  unfold slotPolynomial
  cases slot 𝒩.name k with
  | none => exact bounded_zero 1
  | some φ =>
    dsimp only [Option.elim]
    split_ifs
    exacts [bounded_X _, bounded_zero 1]

theorem aeval_slotPolynomial (hn : ∀ k φ, slot 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type} [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (k : Slot (σ ⊕ Fin r) s 𝓛.s r') :
    aeval (Sum.elim d (w ∘ nm)) (slotPolynomial 𝒩 nm k) = slot (𝒩.name.map fun o => o.elim 0 w) k := by
  rw [slot_map]
  unfold slotPolynomial
  cases hk : slot 𝒩.name k with
  | none => simp
  | some φ =>
    have hφ := hn k φ hk
    simp only [Option.elim, hφ, ↓reduceDIte, aeval_X, Sum.elim_inr, Function.comp_apply, hφ.choose_spec]

theorem aeval_substitution (hn : ∀ k φ, slot 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type} [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (H : MvPolynomial (Variables 𝓛 s r' Ξ) ℤ) :
    aeval (Sum.elim d (w ∘ nm)) (aeval (substitution 𝒩 nm) H) =
      aeval (values 𝓛 d (𝒩.name.map fun o => o.elim 0 w) (w ∘ nm)) H := by
  rw [aeval_eq_bind₁, aeval_bind₁]
  refine congrArg (fun f => aeval f H) (funext fun i => ?_)
  rcases i with k | k | p
  · simp [substitution, values]
  · simp [substitution, values, aeval_slotPolynomial hn]
  · simp [substitution, values]

theorem le_chartTransferSize (g W D l' : ℕ) {N n : ℕ} (hn : n ≤ N) :
    2 * (2 + 1) ≤ chartTransferSize N g W D l' ∧ 2 * (2 * g + (1 + 1) + n + 1) ≤ chartTransferSize N g W D l' ∧
      2 * (n * (1 + n) + 1 + 1) ≤ chartTransferSize N g W D l' := by
  unfold chartTransferSize tangentSize
  have h1 : n * (1 + n) ≤ N * N + N := by nlinarith
  have h2 : 2 * g + N + 2 ≤ (N + 1) * (2 * g + N + 2) := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> omega

variable [Fintype σ] [DecidableEq σ] {δ g W D l' : ℕ} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) F} {q : Φ → F} {S : Type} [CommRing S] {c : 𝓛.γ → S} {v : Φ → S}

theorem transfer (h : FitsAtPoint 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : Inherits (chartTransferSize (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {b : ℕ} {P Q : MvPolynomial (Variables 𝓛 s r' Ξ) ℤ} (hP : Bounded b P) (hQ : Bounded b Q)
    (hb : 2 * (b + 1) ≤ chartTransferSize (card σ + r) g W D l')
    (h0 : aeval (values 𝓛 c₀ (columnsAt 𝒩.ε x V A ν) (q ∘ nm)) P =
      aeval (values 𝓛 c₀ (columnsAt 𝒩.ε x V A ν) (q ∘ nm)) Q) :
    aeval (values 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) P =
      aeval (values 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) Q := by
  have hB : Bounded (b + 1) (P - Q) := sub_eq_add_neg P Q ▸ bounded_add hP (bounded_neg hQ)
  have hS := bounded_aeval hB (substitution 𝒩 nm) fun i => by
    rcases i with k | k | p
    exacts [bounded_X _, bounded_slotPolynomial k, bounded_X _]
  have := hI _ (bounded_mono (by rw [mul_one]; omega) hS) (by
    rw [aeval_substitution h.named, h.names, map_sub, h0, sub_self])
  rw [aeval_substitution h.named, map_sub] at this
  exact sub_eq_zero.mp this

def coordinates {κ : Type} (j : κ → σ ⊕ Fin r) : 𝓛.γ ⊕ κ → Variables 𝓛 s r' Ξ :=
  Sum.map id fun l => .inl (.inl (j l))

omit [Fintype σ] [DecidableEq σ] in
theorem aeval_rename_coordinates {κ T : Type} [CommRing T] (j : κ → σ ⊕ Fin r) (d : 𝓛.γ → T)
    (w : Columns (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T) (P : MvPolynomial (𝓛.γ ⊕ κ) ℤ) :
    aeval (values 𝓛 d w t) (rename (coordinates j) P) = evalAt d (w.x ∘ j) P := by
  rw [aeval_rename, aeval_def, algebraMap_int_eq]
  exact congrArg (fun f => eval₂ (Int.castRingHom T) f P) (funext fun i => by rcases i with k | l <;> rfl)

theorem dual (h : FitsAtPoint 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : Inherits (chartTransferSize (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm))) (a b : Fin s) :
    (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝒩.ε b)) * (𝒩.name.map fun o => o.elim 0 v).V (.inl (𝒩.ε b)) a =
      if a = b then 1 else 0 := by
  have hC : Bounded 2 (if a = b then 1 else 0 : MvPolynomial (Variables 𝓛 s r' Ξ) ℤ) := by
    split_ifs
    exacts [by simpa using bounded_C (σ := Variables 𝓛 s r' Ξ) (g := 2) (m := 1) (by norm_num), bounded_zero 2]
  have h1 := transfer h hI (P := X (.inr (.inl (.inl (.inl (𝒩.ε b))))) * X (.inr (.inl (.inr (.inl (.inl (𝒩.ε b), a))))))
    (bounded_mul (bounded_X _) (bounded_X _)) hC (le_chartTransferSize g W D l' (Nat.zero_le _)).1 (by
      have := h.point.ne_zero (.inl (𝒩.ε b))
      split_ifs with hab
      · simp [values, slot, columnsAt, h.point.dual, hab, this]
      · simp [values, slot, columnsAt, h.point.dual, hab])
  split_ifs at h1 ⊢ <;> simpa [values, slot] using h1

theorem tangent (h : FitsAtPoint 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : Inherits (chartTransferSize (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {κ : Type} [Fintype κ] (j : κ → σ ⊕ Fin r) (hκ : card κ ≤ card σ + r) (R : MvPolynomial (𝓛.γ ⊕ κ) ℤ)
    (hR : Bounded g R) (col : κ → Slot (σ ⊕ Fin r) s 𝓛.s r') (u : κ → F)
    (hu : ∑ l, evalAt c₀ (x ∘ j) (pderiv (.inr l) R) * u l = 0)
    (hcol : ∀ l, slot (columnsAt 𝒩.ε x V A ν) (col l) = u l / x (j l)) :
    ∑ l, evalAt c ((𝒩.name.map fun o => o.elim 0 v).x ∘ j) (pderiv (.inr l) R) *
      ((𝒩.name.map fun o => o.elim 0 v).x (j l) * slot (𝒩.name.map fun o => o.elim 0 v) (col l)) = 0 := by
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : Columns (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T),
      aeval (values 𝓛 d w t) (∑ l, rename (coordinates (s := s) (r' := r') (Ξ := Ξ) j) (pderiv (.inr l) R) *
        (X (.inr (.inl (.inl (j l)))) * X (.inr (.inl (col l))))) =
      ∑ l, evalAt d (w.x ∘ j) (pderiv (.inr l) R) * (w.x (j l) * slot w (col l)) := by
    intro T _ d w t
    simp only [map_sum, map_mul, aeval_X, aeval_rename_coordinates]
    rfl
  have hB := bounded_sum Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
    bounded_mul (bounded_rename (bounded_pderiv hR (.inr l)) (coordinates (s := s) (r' := r') (Ξ := Ξ) j))
      (bounded_mul (bounded_X (.inr (.inl (.inl (j l))) : Variables 𝓛 s r' Ξ)) (bounded_X (.inr (.inl (col l)) : Variables 𝓛 s r' Ξ)))
  rw [Finset.card_univ] at hB
  have h1 := transfer h hI hB (bounded_zero _) (le_chartTransferSize g W D l' hκ).2.1 (by
    rw [key, map_zero]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans hu
    have := h.point.ne_zero (j l)
    rw [hcol]
    change _ * (x (j l) * (u l / x (j l))) = _
    congr 1
    field_simp)
  rwa [key, map_zero] at h1

theorem span (h : FitsAtPoint 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : Inherits (chartTransferSize (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (hv : ∀ φ, IsUnit (v φ)) :
    IsUnit (Matrix.of fun i j => Sum.elim ((𝒩.name.map fun o => o.elim 0 v).A (.inl i))
      ((𝒩.name.map fun o => o.elim 0 v).ν (.inl i)) (𝒩.span j)).det := by
  obtain ⟨p, hp⟩ := h.span
  let M : Matrix σ σ (MvPolynomial (Variables 𝓛 s r' Ξ) ℤ) := Matrix.of fun i j =>
    X (.inr (.inl ((𝒩.span j).elim (fun a => .inr (.inr (.inl (.inl i, a)))) fun b => .inr (.inr (.inr (.inl i, b))))))
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : Columns (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T),
      aeval (values 𝓛 d w t) M.det = (Matrix.of fun i j => Sum.elim (w.A (.inl i)) (w.ν (.inl i)) (𝒩.span j)).det := by
    intro T _ d w t
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    cases 𝒩.span j <;> rfl
  have h1 := transfer h hI (P := X (.inr (.inr p))) (b := card σ * (1 + card σ) + 1)
    (bounded_mono (by omega) (bounded_X _)) (bounded_mono (by omega) (bounded_det M fun _ _ => bounded_X _))
    (le_chartTransferSize g W D l' (Nat.le_add_right _ r)).2.2 (by rw [key, aeval_X]; exact hp)
  rw [key, aeval_X] at h1
  rw [← h1]
  exact hv (nm p)

end FitColumns

theorem fitColumns : FitColumns := by
  intro _ σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c v h hI hv
  refine ⟨fun a b => FitColumns.dual h hI a b, fun a i => ?_, fun a i => ?_, fun a i => ?_, fun a i hi => ?_,
    FitColumns.span h hI hv⟩
  · exact FitColumns.tangent h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inl (l, a))) (V (𝒩.ε a))
      (h.point.tangent _ i) fun _ => rfl
  · exact FitColumns.tangent h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inr (.inl (l, a)))) (A a)
      ((h.point.tangent' a).1 i) fun _ => rfl
  · exact FitColumns.tangent h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inr (.inr (l, a)))) (ν a)
      (h.normal a i) fun _ => rfl
  · exact FitColumns.tangent h hI Sum.inl (Nat.le_add_right _ r) (𝓛.R i) (h.size.2.1 i)
      (fun l => .inr (.inr (.inl (.inl l, a)))) (fun l => A a (.inl l)) ((h.point.tangent' a).2 i hi) fun _ => rfl

end AbcNumberFields.Relative.Model
