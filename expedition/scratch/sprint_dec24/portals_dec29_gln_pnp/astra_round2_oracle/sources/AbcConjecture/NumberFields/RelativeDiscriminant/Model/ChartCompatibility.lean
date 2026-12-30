import AbcConjecture.NumberFields.RelativeDiscriminant.Model.Statements
import AbcConjecture.NumberFields.HeightInequalities.Towers.ChartModel.ChartSizes

noncomputable section
namespace AbcNumberFields.Relative.Model
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.TorusTowers
open Fintype (card)
open AbcNumberFields.Extra.Towers.Gate
variable {F : Type} [Field F]

namespace FitCharts

private theorem bounded_mono (hB : BoundedLaws) {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  (hB τ τ g g' P P).1 h hP

private theorem bounded_X (hB : BoundedLaws) {τ : Type} (i : τ) : Bounded 1 (X i : MvPolynomial τ ℤ) :=
  (hB τ τ 0 0 0 0).2.2.1 i

private theorem bounded_one (hB : BoundedLaws) {τ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial τ ℤ) := by
  have h := (hB τ τ g g 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  rwa [C_1] at h

private theorem bounded_zero (hB : BoundedLaws) {τ : Type} (g : ℕ) : Bounded g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

private theorem slot_map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : Columns ι s s' r' S)
    (k : Slot ι s s' r') : slot (z.map f) k = f (slot z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem generic_map {ι S : Type} [CommRing S] {s s' r' : ℕ} (z : Columns ι s s' r' S) :
    (genericColumns ι s s' r').map (aeval (R := ℤ) (slot z)).toRingHom = z := by
  cases z
  simp [Columns.map, genericColumns, slot]

private theorem chart_eval (hN : ChartNatural) {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ}
    (κ : Chart σ s s' r) {R : Type} [CommRing R] (z : Columns (σ ⊕ Fin r) s s' r' R) (D W l' : ℕ) :
    (∀ i, κ.pivot z i = aeval (slot z) (κ.pivot (genericColumns (σ ⊕ Fin r) s s' r') i)) ∧
      κ.base z = aeval (slot z) (κ.base (genericColumns (σ ⊕ Fin r) s s' r')) ∧
      (∀ i, κ.entry z i = Prod.map (aeval (slot z)) (Prod.map (aeval (slot z)) id)
        (κ.entry (genericColumns (σ ⊕ Fin r) s s' r') i)) ∧
      κ.gain z D W l' = Prod.map (aeval (slot z)) (Prod.map (aeval (slot z)) id)
        (κ.gain (genericColumns (σ ⊕ Fin r) s s' r') D W l') := by
  have h := hN σ s s' r r' D W l' κ _ R (aeval (R := ℤ) (slot z)).toRingHom (genericColumns (σ ⊕ Fin r) s s' r')
  rw [generic_map] at h
  exact h

open scoped Classical in
def slotSymbol {ι Φ Ξ γ : Type} {s s' r' : ℕ} (name : Columns ι s s' r' (Option Φ)) (nm : Ξ → Φ)
    (k : Slot ι s s' r') : MvPolynomial (γ ⊕ Ξ) ℤ :=
  if h : ∃ p, slot name k = some (nm p) then X (.inr h.choose) else 0

private theorem bounded_slotSymbol (hB : BoundedLaws) {ι Φ Ξ γ : Type} {s s' r' : ℕ}
    (name : Columns ι s s' r' (Option Φ)) (nm : Ξ → Φ) (k : Slot ι s s' r') :
    Bounded 1 (slotSymbol (γ := γ) name nm k) := by
  unfold slotSymbol
  split_ifs
  exacts [bounded_X hB _, bounded_zero hB 1]

private theorem aeval_slotSymbol {ι Φ Ξ γ R : Type} [CommRing R] {s s' r' : ℕ} (name : Columns ι s s' r' (Option Φ))
    (nm : Ξ → Φ) (hyp453 : ∀ k φ, slot name k = some φ → φ ∈ Set.range nm) (d : γ → R) (u : Φ → R)
    (k : Slot ι s s' r') :
    aeval (Sum.elim d (u ∘ nm)) (slotSymbol name nm k) = slot (name.map fun o => o.elim 0 u) k := by
  rw [slot_map]
  unfold slotSymbol
  split_ifs with h
  · rw [aeval_X]
    exact (congrArg (fun o => Option.elim o 0 u) h.choose_spec).symm
  · cases hk : slot name k with
    | none => simp
    | some φ =>
      obtain ⟨p, rfl⟩ := hyp453 k φ hk
      exact absurd ⟨p, hk⟩ h

variable {Sl γ Ξ S : Type} [CommRing S]

private theorem aeval_subst {R : Type} [CommRing R] (θ : Sl → MvPolynomial (γ ⊕ Ξ) ℤ) (y : γ ⊕ Ξ → R)
    (e : Sl → R) (h : ∀ k, aeval y (θ k) = e k) (P : MvPolynomial Sl ℤ) : aeval y (aeval θ P) = aeval e P := by
  rw [show aeval θ P = bind₁ θ P from rfl, aeval_bind₁]
  exact congrArg (aeval · P) (funext h)

private theorem transfer (hB : BoundedLaws) {b G : ℕ} (hG : 2 * b + 2 ≤ G) {θ : Sl → MvPolynomial (γ ⊕ Ξ) ℤ}
    (hθ : ∀ k, Bounded 1 (θ k)) {y : γ ⊕ Ξ → F} {w : γ ⊕ Ξ → S} (hinh : Inherits G y w) {ey : Sl → F}
    {ew : Sl → S} (hy : ∀ k, aeval y (θ k) = ey k) (hw : ∀ k, aeval w (θ k) = ew k) {P Q : MvPolynomial Sl ℤ}
    (hP : Bounded b P) (hQ : Bounded b Q) (o : Option Ξ) (h : aeval ey Q * o.elim 1 (y ∘ .inr) = aeval ey P) :
    aeval ew Q * o.elim 1 (w ∘ .inr) = aeval ew P := by
  have hP' := (hB Sl (γ ⊕ Ξ) b 1 P P).2.2.2.2.2.2.2.2.2.2.2.1 hP θ hθ
  have hQ' := (hB Sl (γ ⊕ Ξ) b 1 Q Q).2.2.2.2.2.2.2.2.2.2.2.1 hQ θ hθ
  have ho : Bounded 1 (o.elim 1 (X ∘ .inr) : MvPolynomial (γ ⊕ Ξ) ℤ) := by
    cases o
    exacts [bounded_one hB 1, bounded_X hB _]
  have hE : Bounded G (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) := by
    have hm := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ Q) (o.elim 1 (X ∘ .inr))).2.2.2.2.2.2.1 hQ' ho
    have hn := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1) 1 (aeval θ P) 0).2.2.2.2.1 hP'
    have hs := (hB (γ ⊕ Ξ) (γ ⊕ Ξ) (b + b * 1 + 1) 1 _ _).2.2.2.2.2.1 hm
      (bounded_mono hB (Nat.le_succ _) hn)
    exact bounded_mono hB (by omega) hs
  have hev : ∀ {R : Type} [CommRing R] (u : γ ⊕ Ξ → R) (e : Sl → R), (∀ k, aeval u (θ k) = e k) →
      aeval u (aeval θ Q * o.elim 1 (X ∘ .inr) + -aeval θ P) = aeval e Q * o.elim 1 (u ∘ .inr) - aeval e P := by
    intro R _ u e he
    rw [map_add, map_neg, map_mul, aeval_subst θ u e he, aeval_subst θ u e he, ← sub_eq_add_neg]
    cases o <;> simp
  have h0 := hinh _ hE (by rw [hev y ey hy, h, sub_self])
  rwa [hev w ew hw, sub_eq_zero] at h0

private theorem represents_transfer (hB : BoundedLaws) {b G : ℕ} (hG : 2 * b + 2 ≤ G)
    {θ : Sl → MvPolynomial (γ ⊕ Ξ) ℤ} (hθ : ∀ k, Bounded 1 (θ k)) {y : γ ⊕ Ξ → F} {w : γ ⊕ Ξ → S}
    (hinh : Inherits G y w) {ey : Sl → F} {ew : Sl → S} (hy : ∀ k, aeval y (θ k) = ey k)
    (hw : ∀ k, aeval w (θ k) = ew k) {Φ : Type} {q : Φ → F} {v : Φ → S} {nm : Ξ → Φ}
    (hq : ∀ p, y (.inr p) = q (nm p)) (hv : ∀ p, w (.inr p) = v (nm p)) (bo : Bool)
    (μ : Option (Φ × (Bool × Bool → ℤ))) (hμ : ∀ m, μ = some m → m.1 ∈ Set.range nm)
    (Y : MvPolynomial Sl ℤ × MvPolynomial Sl ℤ × ℤ × ℤ) (h₁ : Bounded b Y.1) (h₂ : Bounded b Y.2.1)
    (h : Represents q bo μ (Prod.map (aeval ey) (Prod.map (aeval ey) id) Y)) :
    Represents v bo μ (Prod.map (aeval ew) (Prod.map (aeval ew) id) Y) := by
  cases μ with
  | none =>
    have h' : aeval ey Y.1 = 0 := h
    have := transfer hB hG hθ hinh hy hw h₁ (bounded_zero hB b) none (by rw [map_zero, zero_mul, h'])
    show aeval ew Y.1 = 0
    rw [← this, map_zero, zero_mul]
  | some m =>
    obtain ⟨p, hp⟩ := hμ m rfl
    obtain ⟨hd, he⟩ := h
    refine ⟨?_, he⟩
    have := transfer hB hG hθ hinh hy hw h₁ h₂ (some p)
      (by show aeval ey Y.2.1 * y (.inr p) = _; rw [hq, hp]; exact hd)
    change aeval ew Y.2.1 * w (.inr p) = aeval ew Y.1 at this
    rwa [hv, hp] at this

end FitCharts

open FitCharts in
theorem fitCharts : FitCharts := by
  intro hB hN σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c v hfit hinh hunit z f
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hl := hfit.legal f
  obtain ⟨hpiv, hbase, hent, hgain⟩ := chartSizes hB σ s 𝓛.s r r' D W l' (𝒩.chart f) hs hl
  have hG : 2 * chartSize (card σ + r) W D l' + 2 ≤ chartTransferSize (card σ + r) g W D l' := by
    unfold chartTransferSize
    omega
  have hθ := bounded_slotSymbol (γ := 𝓛.γ) hB 𝒩.name nm
  have hy := aeval_slotSymbol 𝒩.name nm hfit.named c₀ q
  rw [hfit.names] at hy
  have hw := aeval_slotSymbol 𝒩.name nm hfit.named c v
  obtain ⟨ppiv, pbase, pent, pgain⟩ := chart_eval hN (𝒩.chart f) (columnsAt 𝒩.ε x V A ν) D W l'
  obtain ⟨zpiv, zbase, zent, zgain⟩ := chart_eval hN (𝒩.chart f) z D W l'
  have unit : ∀ P, Bounded (chartSize (card σ + r) W D l') P → ∀ p,
      q (nm p) = aeval (slot (columnsAt 𝒩.ε x V A ν)) P → IsUnit (aeval (slot z) P) := by
    intro P hP p hp
    have := transfer hB hG hθ hinh hy hw hP (bounded_one hB _) (some p) (by rw [map_one, one_mul]; exact hp)
    rw [map_one, one_mul] at this
    rw [← this]
    exact hunit _
  refine ⟨⟨hl, ?_, fun i => ?_⟩, ?_, fun i => ?_⟩
  · obtain ⟨p, hp⟩ := (hfit.minors f).1
    rw [zbase]
    exact unit _ hbase p (hp.trans pbase)
  · obtain ⟨p, hp⟩ := (hfit.minors f).2 i
    rw [zpiv]
    exact unit _ (hpiv i) p (hp.trans (ppiv i))
  · have h := (hfit.represents f).1
    rw [pgain] at h
    rw [zgain]
    exact represents_transfer hB hG hθ hinh hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl) (fun _ => rfl) _ _
      (fun m hm => by cases hm; exact (hfit.classes f).1) _ hgain.1 hgain.2 h
  · have h := (hfit.represents f).2 i
    rw [pent] at h
    rw [zent]
    exact represents_transfer hB hG hθ hinh hy hw (q := q) (v := v) (nm := nm) (fun _ => rfl) (fun _ => rfl) _ _
      ((hfit.classes f).2 i) _ (hent i).1 (hent i).2 h

end AbcNumberFields.Relative.Model
