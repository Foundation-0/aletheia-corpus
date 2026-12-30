import AbcConjecture.NumberFields.RelativeDiscriminant.Model.Statements

noncomputable section
namespace AbcNumberFields.Relative.Model
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.TorusTowers
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcNumberFields.SharpDiscriminant.Core (Model)
open AbcNumberFields.V.FrameModel (relations)
open Fintype (card)
open AbcNumberFields.Extra.Towers.Gate
variable {F : Type} [Field F]

namespace ChartModelFromStages

private theorem bounded_mono {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem evalAt_eq_aeval {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    evalAt c x P = aeval (Sum.elim c x) P := by
  simp [evalAt, aeval_def, algebraMap_int_eq]

private theorem aeval_subst {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c P) = evalAt c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* F) = evalAt c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalAt]
    · rintro (k | l) <;> simp [evalAt]
  exact RingHom.congr_fun h P

private theorem pderiv_subst {γ ι : Type} (c : γ → F) (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (subst c P) = subst c (pderiv (Sum.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq =>
    simp only [subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : pderiv l (subst c (X i)) = subst c (pderiv (Sum.inr l) (X i : MvPolynomial (γ ⊕ ι) ℤ)) := by
      rcases i with k | m
      · simp [subst, pderiv_X]
      · by_cases h : m = l
        · subst h
          simp [subst, pderiv_X]
        · simp [subst, pderiv_X, h]
    simp only [subst] at hp hX ⊢
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, hX]

private theorem etale_det_ne {σ γ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} (c : γ → F) (e : Fin s ↪ σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (y : σ → F) (h : EtaleAt (Finset.univ.map e) (fun i => subst c (R i)) y) :
    (Matrix.of fun i j => if i ∈ Finset.univ.map e then (if i = j then (1 : F) else 0)
      else evalAt c y (pderiv (.inr j) (R i))).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hv
  apply h.2 v
  · intro l hl
    have hl' : ∃ a, e a = l := by simpa using hl
    have := congrFun hMv l
    simpa [Matrix.mulVec, dotProduct, hl'] using this
  · intro i hi
    have := congrFun hMv i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ite_false, Pi.zero_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) this
    rw [pderiv_subst, aeval_subst, mul_comm]

private theorem span_det_ne {σ ι : Type} [Fintype σ] [DecidableEq σ] {s s' r' : ℕ} (ε : Fin s → σ)
    (x : σ ⊕ ι → F) (hx : ∀ l, x l ≠ 0) (V : Matrix σ (σ ⊕ ι) F) (A : Matrix (Fin s') (σ ⊕ ι) F)
    (ν : Matrix (Fin r') (σ ⊕ ι) F) (span : σ → Fin s' ⊕ Fin r')
    (h : (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j)).det ≠ 0) :
    (Matrix.of fun i j => Sum.elim ((columnsAt ε x V A ν).A (.inl i)) ((columnsAt ε x V A ν).ν (.inl i))
      (span j)).det ≠ 0 := by
  have hM : (Matrix.of fun i j => Sum.elim ((columnsAt ε x V A ν).A (.inl i)) ((columnsAt ε x V A ν).ν (.inl i))
      (span j)) = Matrix.of fun i j => (x (.inl i))⁻¹ *
        Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j) := by
    ext i j
    simp only [Matrix.of_apply]
    rcases span j with a | b <;> simp [columnsAt, div_eq_inv_mul]
  have hd := Matrix.det_mul_column (fun i => (x (.inl i))⁻¹)
    (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j))
  simp only [Matrix.of_apply] at hd
  rw [hM, hd]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)) h

private theorem slot_map {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : Columns ι s s' r' S)
    (k : Slot ι s s' r') : slot (z.map f) k = f (slot z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

private theorem map_eq_self {ι S : Type} {s s' r' : ℕ} (f : S → S) (z : Columns ι s s' r' S)
    (hf : ∀ k, f (slot z k) = slot z k) : z.map f = z := by
  cases z
  simp only [Columns.map, Columns.mk.injEq]
  exact ⟨funext fun l => hf (.inl l), funext fun l => funext fun a => hf (.inr (.inl (l, a))),
    funext fun l => funext fun a => hf (.inr (.inr (.inl (l, a)))),
    funext fun l => funext fun a => hf (.inr (.inr (.inr (l, a))))⟩

section Chart
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : Chart σ s s' r)

omit [Fintype σ] [DecidableEq σ] in
private theorem radial_cases (i : ℕ) : κ.radial i = 0 ∨ κ.radial i = 1 := by
  unfold Chart.radial
  split_ifs <;> simp

omit [Fintype σ] in
private theorem entry_den_ne [CharZero F] {W : ℕ} (z : Columns (σ ⊕ Fin r) s s' r' F) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.Regular z W) (i : Entry (σ ⊕ Fin r) r' r) : (κ.entry z i).2.1 ≠ 0 := by
  obtain ⟨-, hb, hp⟩ := hκ
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;>
    simp [Chart.entry, hx, hb.ne_zero, (hp _).ne_zero]
  split_ifs <;> simp [(hp _).ne_zero]

private theorem gain_ne {D W l' : ℕ} (z : Columns (σ ⊕ Fin r) s s' r' F) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.Regular z W) : (κ.gain z D W l').1 ≠ 0 ∧ (κ.gain z D W l').2.1 ≠ 0 := by
  obtain ⟨-, -, hp⟩ := hκ
  simp [Chart.gain, Finset.prod_ne_zero_iff, hx, (hp _).ne_zero]

omit [Fintype σ] in
private theorem entry_exp_le {W : ℕ} {S : Type} [CommRing S] (z : Columns (σ ⊕ Fin r) s s' r' S)
    (hL : κ.Legal W) (i : Entry (σ ⊕ Fin r) r' r) :
    (κ.entry z i).2.2.1.natAbs + (κ.entry z i).2.2.2.natAbs ≤ W + 2 := by
  have he := hL.1
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;> simp only [Chart.entry, Chart.radial] <;>
    (try have := he l) <;> (try split_ifs) <;> (try simp) <;> omega

private theorem gain_exp_le {D W l' : ℕ} {S : Type} [CommRing S] (z : Columns (σ ⊕ Fin r) s s' r' S)
    (hL : κ.Legal W) (hD : D ≤ W) :
    (κ.gain z D W l').2.2.1.natAbs + (κ.gain z D W l').2.2.2.natAbs ≤ 4 * (W + 1) * (D + l' + (card σ + r) + 2) := by
  have hS : ∑ l, (κ.e l).natAbs ≤ (card σ + r) * W := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun l => (κ.e l).natAbs) W fun l _ => hL.1 l
    simpa [Fintype.card_sum] using this
  have hpole : κ.pole D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
    unfold Chart.pole
    generalize κ.kind = k
    fin_cases k <;> simp; omega
  have hDW : (card σ + r) * D ≤ (card σ + r) * W := Nat.mul_le_mul_left _ hD
  have h1 : (κ.gain z D W l').2.2.1.natAbs ≤ l' + κ.pole D W := by
    simp only [Chart.gain]
    rcases radial_cases κ (s + r) with h | h <;> rcases radial_cases κ s with h' | h' <;> simp [h, h'] <;> omega
  have h2 : (κ.gain z D W l').2.2.2.natAbs = (card σ + r) * (D + 1) := by
    simp only [Chart.gain, Int.natAbs_neg, Int.natAbs_natCast, Fintype.card_sum, Fintype.card_fin]
  rw [h2]
  nlinarith
end Chart

private theorem card_entry {σ : Type} [Fintype σ] {r r' : ℕ} (hr' : r' ≤ card σ) :
    card (Entry (σ ⊕ Fin r) r' r) ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [Entry, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith

private theorem scale_le {K K' g : ℕ} {h S Λ Y : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hY : 0 ≤ Y) (hS : S ≤ g * Λ)
    (hK : K * (g + 1) ≤ K') : (K : ℝ) * (h + S + Y) ≤ K' * (h + Λ + Y) := by
  have hK' : (K : ℝ) * (g + 1) ≤ K' := by exact_mod_cast hK
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : h + S + Y ≤ (g + 1) * (h + Λ + Y) := by nlinarith
  calc (K : ℝ) * (h + S + Y) ≤ K * ((g + 1) * (h + Λ + Y)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K)
    _ = K * (g + 1) * (h + Λ + Y) := by ring
    _ ≤ K' * (h + Λ + Y) := mul_le_mul_of_nonneg_right hK' (by linarith)

private theorem growth (hF : PolyDominatingIterateLaws) {a : ℕ} {G G' : ℕ → ℕ} (hS : Four.Step a G G') {g g₀ : ℕ}
    (h₀ : g₀ ≤ fair a g) : g₀ ≤ G' g ∧ G g₀ ≤ G' g ∧ G g₀ * (g + 1) ≤ G' g := by
  obtain ⟨hfair, h9⟩ := hS
  obtain ⟨-, -, hlaw⟩ := hF a
  obtain ⟨hmono, -, hsum, -⟩ := hlaw G hfair
  have h1 : g₀ ≤ G^[1] g := h₀.trans (hfair.2 g)
  have h2 : G g₀ ≤ G^[2] g := (hsum 1 g g₀ g₀ h1 h1).2
  have hg : g ≤ G^[2] g := hmono 0 2 g g (by norm_num) le_rfl
  have h3 := (hsum 2 g (G g₀) g h2 hg).1
  have hto : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi => (hmono i 9 g g hi le_rfl).trans (h9 g)
  refine ⟨h1.trans (hto 1 (by norm_num)), h2.trans (hto 2 (by norm_num)), ?_⟩
  refine le_trans ?_ (h3.trans (hto 3 (by norm_num)))
  nlinarith

private theorem valid_mono {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : Model γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : Valid g 𝓜 I) (hg : g ≤ g') : Valid g' 𝓜 I := by
  obtain ⟨h1, h2, hc, hdl, hW, hel, hP⟩ := h
  exact ⟨h1, h2, hc.trans hg, bounded_mono hdl hg, ⟨hW.1.trans hg, fun k => bounded_mono (hW.2 k) hg⟩,
    fun f => ⟨(hel f).1.trans hg, fun k => bounded_mono ((hel f).2 k) hg⟩, fun β => bounded_mono (hP β) hg⟩

private theorem hasRelation_mono {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (h : HasRelation e r t) (he : e ≤ e') (hr : r ≤ r') : HasRelation e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

private theorem single_add_le (p q : Bool × Bool) (a c : ℤ) (j : Bool × Bool) :
    ((Pi.single p a + Pi.single q c : Bool × Bool → ℤ) j).natAbs ≤ a.natAbs + c.natAbs := by
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> (try simp); omega

private theorem le_four_mul (W D l' N : ℕ) : W + 2 ≤ 4 * (W + 1) * (D + l' + N + 2) := by
  nlinarith

end ChartModelFromStages

open ChartModelFromStages in
theorem chartModelFromStages : ChartModelFromStages := by
  intro hC hPV hSB hLC hFM hGB hB hF a G G' hStep hM F _ _ σ γ' _ _ _ s r r' δ g D W l' 𝓛 c₀ ε c' x V A ν Λ h0 hsr hr'
    hl' hD hW hsize hγ' hc' hdeg hAt hN hν
  classical
  have hσ : card σ = s := by simpa using (Fintype.card_congr ε).symm
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := hGB a g (card σ + r) 𝓛.s W D l' (by omega) (by omega) hW hD hl'
  set g₀ := chartModelBound a g
  obtain ⟨hg₀, hGg₀, hGg₀g⟩ := growth hF hStep hb6
  have hΛ : 0 ≤ Λ := by
    obtain ⟨m, -, h, -⟩ := hN.2.2
    exact (UniformInequality.logHouse_nonneg₆ m).trans h
  have hht : ∀ y : F, 0 ≤ AbcVojtaHyperbolicity.ht y := fun y =>
    div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)
  have hheight : 0 ≤ height c₀ := by
    unfold height
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hht (c₀ k)
    linarith
  have hsum : 1 + ∑ k, AbcVojtaHyperbolicity.ht (Sum.elim c₀ c' k) = height c₀ + ∑ k, AbcVojtaHyperbolicity.ht (c' k) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, height]
    ring
  have hc'sum : ∑ k, AbcVojtaHyperbolicity.ht (c' k) ≤ g * Λ :=
    calc ∑ k, AbcVojtaHyperbolicity.ht (c' k) ≤ (Finset.univ : Finset γ').card • Λ :=
          Finset.sum_le_card_nsmul _ _ _ fun k _ => hc' k
      _ = card γ' * Λ := by rw [Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * Λ := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ') hΛ
  obtain ⟨span, hspan⟩ := hSB σ 𝓛.s r' (fun a i => A a (.inl i)) (fun b i => ν b (.inl i)) fun w => by
    obtain ⟨y, y', h⟩ := hN.2.1 w
    exact ⟨y, y', funext h⟩
  obtain ⟨hPfin, hPcard, hPquot⟩ :=
    hPV hB σ γ' s r r' g D W l' 𝓛 ε c' x V A ν span hsize hAt (by omega) hν
  set P := pointValues 𝓛 c₀ ε W D l' x V A ν span
  let iP : Fintype P := hPfin.fintype
  have hcardP : card P ≤ valueCount (card σ + r) 𝓛.s W := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact hPcard
  have hq : ∀ f : P, ∃ n d : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ,
      Bounded (valueSize (card σ + r) g W D l') n ∧ Bounded (valueSize (card σ + r) g W D l') d ∧
        evalAt (Sum.elim c₀ c') x d ≠ 0 ∧
          evalAt (Sum.elim c₀ c') x d * f = evalAt (Sum.elim c₀ c') x n := by
    intro f
    obtain ⟨n, d, hn, hd, hd0, hnd⟩ := hPquot f.1 f.2
    exact ⟨n, d, hn, hd, by rwa [evalAt_eq_aeval], by rw [evalAt_eq_aeval, evalAt_eq_aeval]; exact hnd⟩
  choose num den hnum hden hden0 hnd using hq
  have hnum0 : ∀ f : P, evalAt (Sum.elim c₀ c') x (num f) ≠ 0 := fun f => by
    rw [← hnd f]
    exact mul_ne_zero (hden0 f) f.2.1
  have hcomb := hC σ γ' r g 𝓛 c' x V A hsize hAt
  have hMP := hM g₀ 𝓛.s F (𝓛.γ ⊕ γ') (σ ⊕ Fin r) P (Sum.elim c₀ c') (𝓛.e.trans Function.Embedding.inl)
    (combined 𝓛 γ') num den x h0 (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (by have := hsize.1; simp only [Fintype.card_sum]; omega) (fun i => bounded_mono (hcomb.1 i) (by omega))
    hcomb.2 hAt.ne_zero (fun f => ⟨bounded_mono (hnum f) hb2, bounded_mono (hden f) hb2, hnum0 f, hden0 f⟩)
  rcases hMP with hrel | ⟨γM, Φ, iγ, iΦ, 𝓜, cM, jM, ϑ, v, co, sym, hEn, hVal, hPt, hco, hvht, hall⟩
  · left
    refine hasRelation_mono hrel hGg₀ ?_
    rw [hsum]
    simpa only [add_zero] using scale_le (K := G g₀) (K' := G' g) (Y := 0) hheight hΛ le_rfl hc'sum hGg₀g
  right
  have hsat : Satisfies (relations cM) cM := fun p hp => RingHom.mem_ker.1 hp
  obtain ⟨-, hquot, -⟩ := hall F cM _ ϑ v hsat hPt
  have hv : ∀ f : P, v (sym f) = f := by
    intro f
    have h := (hquot f).2
    rw [hEn.1, hco] at h
    apply mul_left_cancel₀ (hden0 f)
    rw [mul_comm, h, hnd f]
  let z := columnsAt ε x V A ν
  have hx : ∀ l, z.x l ≠ 0 := hAt.ne_zero
  let nameOf : F → Option Φ := fun y => if h : y ∈ P then some (sym ⟨y, h⟩) else none
  have hname : ∀ k, (nameOf (slot z k)).elim 0 v = slot z k := by
    intro k
    by_cases hk : slot z k ∈ P
    · simp only [nameOf, dite_eq_left hk, Option.elim_some]
      exact hv ⟨_, hk⟩
    · simp only [nameOf, dite_eq_right hk, Option.elim_none]
      by_contra hne
      exact hk ⟨Ne.symm hne, Or.inl ⟨k, rfl⟩⟩
  have hmem : ∀ κ : Chart σ s 𝓛.s r, κ.Regular z W → ∀ y : F, y ≠ 0 →
      (y = κ.base z ∨ (∃ i, y = κ.pivot z i) ∨ y = (κ.gain z D W l').1 / (κ.gain z D W l').2.1 ∨
        ∃ i, y = (κ.entry z i).1 / (κ.entry z i).2.1) → y ∈ P :=
    fun κ hκ y hy h => ⟨hy, Or.inr (Or.inr (Or.inr (Or.inr ⟨κ, hκ, h⟩)))⟩
  have hψfin : {κ : Chart σ s 𝓛.s r | κ.Regular z W}.Finite :=
    (hLC σ s 𝓛.s r W).1.subset fun κ hκ => hκ.1
  let ψ := ↥{κ : Chart σ s 𝓛.s r | κ.Regular z W}
  let iψ : Fintype ψ := hψfin.fintype
  have hgmem : ∀ κ : ψ, (κ.1.gain z D W l').1 / (κ.1.gain z D W l').2.1 ∈ P := fun κ =>
    hmem κ.1 κ.2 _ (div_ne_zero (gain_ne (D := D) (l' := l') κ.1 z hx κ.2).1
      (gain_ne (D := D) (l' := l') κ.1 z hx κ.2).2) (Or.inr (Or.inr (Or.inl rfl)))
  have hemem : ∀ (κ : ψ) i, (κ.1.entry z i).1 ≠ 0 → (κ.1.entry z i).1 / (κ.1.entry z i).2.1 ∈ P :=
    fun κ i h => hmem κ.1 κ.2 _ (div_ne_zero h (entry_den_ne κ.1 z hx κ.2 i)) (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
  let 𝒞 : Classes Φ (Bool × Bool) ψ (Entry (σ ⊕ Fin r) r' r) :=
    ⟨fun κ => (sym ⟨_, hgmem κ⟩, Pi.single (false, κ.1.real) (κ.1.gain z D W l').2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.gain z D W l').2.2.2),
      fun κ i => if h : (κ.1.entry z i).1 = 0 then none else
        some (sym ⟨_, hemem κ i h⟩, Pi.single (false, κ.1.real) (κ.1.entry z i).2.2.1 +
          Pi.single (true, κ.1.real) (κ.1.entry z i).2.2.2)⟩
  let 𝒩 : ColumnSymbolCharts σ s 𝓛.s r r' Φ ψ := ⟨ε, z.map nameOf, span, fun κ => κ.1, 𝒞⟩
  have hz : ∀ (κ : ψ) i, (κ.1.entry z i).1 = 0 → 𝒩.classes.z κ i = none := fun κ i h => dite_eq_left h
  have hz' : ∀ (κ : ψ) i (h : (κ.1.entry z i).1 ≠ 0), 𝒩.classes.z κ i =
      some (sym ⟨_, hemem κ i h⟩, Pi.single (false, κ.1.real) (κ.1.entry z i).2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.entry z i).2.2.2) := fun κ i h => dite_eq_right h
  have hcolumnsEq : 𝒩.name.map (fun o => o.elim 0 v) = columnsAt ε x V A ν :=
    map_eq_self (fun y => (nameOf y).elim 0 v) z hname
  have hfits : FitsAtPoint 𝓛 c₀ 𝒩 δ g W D l' x V A ν v (Sum.elim co sym) :=
    { size := hsize
      degree := hdeg
      point := hAt
      normal := hN.1
      names := hcolumnsEq
      named := by
        intro k φ hk
        have hk' : nameOf (slot z k) = some φ := (slot_map nameOf z k).symm.trans hk
        by_cases h : slot z k ∈ P
        · rw [show nameOf (slot z k) = some (sym ⟨_, h⟩) from dite_eq_left h] at hk'
          obtain rfl := Option.some.inj hk'
          exact ⟨.inr _, rfl⟩
        · rw [show nameOf (slot z k) = none from dite_eq_right h] at hk'
          cases hk'
      jacobian := ⟨.inr ⟨_, hAt.jacobian_ne, Or.inr (Or.inl rfl)⟩, hv _⟩
      etale := ⟨.inr ⟨_, etale_det_ne c₀ 𝓛.e 𝓛.R _ hAt.etale, Or.inr (Or.inr (Or.inl rfl))⟩, hv _⟩
      span := ⟨.inr ⟨_, span_det_ne ε x hAt.ne_zero V A ν span hspan,
        Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, hv _⟩
      legal := fun κ => κ.2.1
      minors := fun κ => ⟨⟨.inr ⟨_, hmem κ.1 κ.2 _ κ.2.2.1.ne_zero (Or.inl rfl)⟩, hv _⟩,
        fun i => ⟨.inr ⟨_, hmem κ.1 κ.2 _ (κ.2.2.2 i).ne_zero (Or.inr (Or.inl ⟨i, rfl⟩))⟩, hv _⟩⟩
      classes := by
        intro κ
        refine ⟨⟨.inr _, rfl⟩, fun i μ hμ => ?_⟩
        by_cases h : (κ.1.entry z i).1 = 0
        · rw [hz κ i h] at hμ
          cases hμ
        · rw [hz' κ i h] at hμ
          obtain rfl := Option.some.inj hμ
          exact ⟨.inr _, rfl⟩
      represents := by
        intro κ
        have hg := gain_ne (D := D) (l' := l') κ.1 z hx κ.2
        refine ⟨⟨?_, rfl⟩, fun i => ?_⟩
        · change (κ.1.gain z D W l').2.1 * v (sym ⟨_, hgmem κ⟩) = (κ.1.gain z D W l').1
          rw [hv]
          exact mul_div_cancel₀ _ hg.2
        · by_cases h : (κ.1.entry z i).1 = 0
          · rw [hz κ i h]
            exact h
          · rw [hz' κ i h]
            refine ⟨?_, rfl⟩
            change (κ.1.entry z i).2.1 * v (sym ⟨_, hemem κ i h⟩) = (κ.1.entry z i).1
            rw [hv]
            exact mul_div_cancel₀ _ (entry_den_ne κ.1 z hx κ.2 i) }
  refine ⟨γM, Φ, ψ, iγ, iΦ, iψ, 𝓜, relations cM, cM, jM ∘ Sum.inl, 𝒩, ϑ, v, valid_mono hVal hGg₀, ?_, hsat,
    ?_, ?_, hPt, ?_, hcolumnsEq, fun κ hκ => ⟨⟨κ, hκ⟩, rfl⟩⟩
  ·
    refine ⟨?_, fun κ j => ⟨?_, fun i μ hμ => ?_⟩⟩
    · have hψ : card ψ ≤ chartCount (card σ + r) 𝓛.s W := by
        rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
        exact (Set.ncard_le_ncard (fun κ hκ => hκ.1) (hLC σ s 𝓛.s r W).1).trans (hLC σ s 𝓛.s r W).2
      have hE := card_entry (σ := σ) (r := r) (r' := r') (by omega)
      simp only [Fintype.card_prod, Fintype.card_bool]
      linarith only [hψ, hE, hb4, hg₀]
    · exact (single_add_le _ _ _ _ j).trans ((gain_exp_le κ.1 z κ.2.1 hD).trans (hb5.trans hg₀))
    · by_cases h : (κ.1.entry z i).1 = 0
      · rw [hz κ i h] at hμ
        cases hμ
      · rw [hz' κ i h] at hμ
        obtain rfl := Option.some.inj hμ
        exact (single_add_le _ _ _ _ j).trans ((entry_exp_le κ.1 z κ.2.1 i).trans
          ((le_four_mul W D l' (card σ + r)).trans (hb5.trans hg₀)))
  ·
    intro k
    refine (hEn.2.2 k).trans ?_
    rw [hsum]
    simpa only [add_zero] using scale_le (K := G g₀) (K' := G' g) (Y := 0) hheight hΛ le_rfl hc'sum hGg₀g
  ·
    intro S _ c'' T Θ v' hsat' hpt'
    obtain ⟨hT, hq', hinh⟩ := hall S c'' T Θ v' hsat' hpt'
    have hbound : 2 * (chartTransferSize (card σ + r) g W D l' + 1) * (card P * valueSize (card σ + r) g W D l' + 1) ≤ g₀ :=
      le_trans (by gcongr) hb3
    exact hFM σ γ' γM Φ ψ P s r r' δ g (valueSize (card σ + r) g W D l') W D l' 𝓛 𝒩 𝓜 (relations cM) c' jM x V A ν
      v num den co sym hVal.1 hco hfits (fun f => ⟨hnum f, hden f, hden0 f, by rw [hv]; exact hnd f⟩)
      S c'' T Θ v' hsat' hpt' (fun i => congrFun hT i) hq' (fun h hh h0 => hinh h (bounded_mono hh hbound) h0)
  ·
    intro f
    refine (hvht f).trans ?_
    rw [hsum]
    exact scale_le hheight hΛ (Finset.sum_nonneg fun l _ => hht (x l)) hc'sum hGg₀g
end AbcNumberFields.Relative.Model
