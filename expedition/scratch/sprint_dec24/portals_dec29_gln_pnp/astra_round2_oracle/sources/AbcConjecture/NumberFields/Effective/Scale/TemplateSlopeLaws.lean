import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

theorem lp_eq_log_natAbs (x : ℤ) : AbcNumberFields.lp x = Real.log (x.natAbs : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [AbcNumberFields.lp]
  · have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hx
    rw [AbcNumberFields.lp, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

theorem sum_fin_getElem_eq {α : Type} (F : α → ℝ) : ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    show ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← sum_fin_getElem_eq F l]
    simp

theorem div_le_of_three_mul_le {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : a ≤ b) (hε : 3 * b ≤ ε * c) :
    a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem neg_le_div_of_three_mul_le {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : -b ≤ a) (hε : 3 * b ≤ ε * c) :
    -ε ≤ a / c :=
  (le_div_iff₀ hc).2 (by linarith)

theorem div_le_of_le_three_mul {a b J c ε : ℝ} (hc : 0 < c) (h : a ≤ 3 * b * J) (hε : 3 * (b * J) ≤ ε * c) :
    a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem div_le_div_add_div {a b b' c : ℝ} (hc : 0 < c) (h : a ≤ b + b') : a / c ≤ b / c + b' / c := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem div_le_div_add_div_add_div {a b b' i c : ℝ} (hc : 0 < c) (h : a ≤ b + b' + i) :
    a / c ≤ b / c + b' / c + i / c := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem div_super {p₁ p₂ i p₃ p₄ c ε : ℝ} (hc : 0 < c) (h : p₁ + p₂ + i ≤ p₃ + p₄ + 4) (hε : 4 ≤ ε * c) :
    p₁ / c + p₂ / c + i / c ≤ p₃ / c + p₄ / c + ε := by
  have h4 : 4 / c ≤ ε := (div_le_iff₀ hc).2 hε
  have h2 := div_le_div_of_nonneg_right h hc.le
  rw [add_div, add_div, add_div, add_div] at h2
  linarith

theorem div_le_lp {l lm lp g r σ J : ℝ} (hσ : 0 < σ) (hJ : 0 < J) (h : l ≤ lm * (g * σ) * r) (e : lp = lm) :
    l / (σ * J) ≤ lp / J * g * r := by
  rw [div_le_iff₀ (mul_pos hσ hJ), e]
  refine h.trans (le_of_eq ?_)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hJ.ne']
  ring

theorem liouville_index_bound_div {κ : Type} [Fintype κ] (lm ln g : κ → ℝ) {σ J γ R I Ψ₁ Ψ₀ E ε : ℝ} (hσ : 0 < σ) (hJ : 0 < J)
    (h6 : ∑ i, (lm i * (g i * σ) * R - ln i) ≤ I) (hL : I ≤ γ * σ * J * R - Ψ₁ - Ψ₀ + E) (hE : E ≤ ε * (σ * J)) :
    ((∑ i, lm i / J * g i) - γ) * R ≤ ∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - Ψ₀ / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ hJ
  have eA : ∑ i, lm i * (g i * σ) * R = (σ * J) * ((∑ i, lm i / J * g i) * R) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', eq_div_iff hJ.ne']
    ring
  have eB : ∑ i, ln i = (σ * J) * ∑ i, ln i / (σ * J) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_div_cancel₀ (ln i) hc.ne').symm
  have h := h6.trans hL
  rw [Finset.sum_sub_distrib, eA, eB] at h
  refine le_of_mul_le_mul_left ?_ hc
  have e₁ : σ * J * (Ψ₁ / (σ * J)) = Ψ₁ := mul_div_cancel₀ _ hc.ne'
  have e₀ : σ * J * (Ψ₀ / (σ * J)) = Ψ₀ := mul_div_cancel₀ _ hc.ne'
  have eR : σ * J * (∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - Ψ₀ / (σ * J) + ε) =
      σ * J * ∑ i, ln i / (σ * J) - σ * J * (Ψ₁ / (σ * J)) - σ * J * (Ψ₀ / (σ * J)) + σ * J * ε := by ring
  have eL : σ * J * (((∑ i, lm i / J * g i) - γ) * R) = σ * J * ((∑ i, lm i / J * g i) * R) - γ * σ * J * R := by
    ring
  rw [eR, e₁, e₀, eL]
  linarith

theorem liouville_index_bound_div_list {α : Type} (l : List α) (lm ln g : α → ℝ) {σ J γ R I Ψ₁ Ψ₀ E ε : ℝ} (hσ : 0 < σ)
    (hJ : 0 < J) (h6 : ∑ i : Fin l.length, (lm l[i] * (g l[i] * σ) * R - ln l[i]) ≤ I)
    (hL : I ≤ γ * σ * J * R - Ψ₁ - Ψ₀ + E) (hE : E ≤ ε * (σ * J)) :
    ((l.map fun f => lm f / J * g f).sum - γ) * R ≤
      (l.map fun f => ln f / (σ * J)).sum - Ψ₁ / (σ * J) - Ψ₀ / (σ * J) + ε := by
  rw [← sum_fin_getElem_eq, ← sum_fin_getElem_eq]
  exact liouville_index_bound_div (fun i => lm l[i]) (fun i => ln l[i]) (fun i => g l[i]) hσ hJ h6 hL hE

section Numbers
variable {A : Arith} {d : Degree A} {n : ℕ} {K : Ctx d n}

theorem er_two_div_sigma_le (h : K.Nums) : K.er 2 / K.sig ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.sig_bounds.1
  have hl := h.lam_pos
  have hQ := h.pow_pos' 2
  have e : K.er 2 * (K.Q : ℝ) ^ 2 = K.lam := by
    rw [Ctx.Nums.er_eq_lam_div_pow]
    exact div_mul_cancel₀ _ hQ.ne'
  rw [div_le_div_iff₀ h.sig_pos hQ, e]
  linarith

theorem four_div_sig_mul_J_le (h : K.Nums) : 4 / (K.sig * K.J) ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.sig_bounds.1
  have hl := h.one_le_lam
  have hQ := h.pow_pos' 2
  have hJ : 100 * (K.Q : ℝ) ^ 2 ≤ K.J := (h.mul_pow_le (by norm_num : 2 < 60)).trans h.J_ge
  have hσ : (1 / 2 : ℝ) ≤ K.sig := by linarith
  have hσJ : 1 / 2 * K.J ≤ K.sig * K.J := mul_le_mul_of_nonneg_right hσ h.J_pos.le
  rw [div_le_div_iff₀ (mul_pos h.sig_pos h.J_pos) hQ]
  linarith

theorem three_mul_two_div_le {m : ℕ} (h : K.Nums) (hQ : K.Q = 100 * m ^ 3) :
    3 * (2 / (K.Q : ℝ) ^ 2) ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.Q_ge
      rw [hQ, h0] at this
      norm_num at this
    · exact h0
  have hQr : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
  have h6 : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
  have e : (100 * (m : ℝ) ^ 3) ^ 2 = 10000 * (m : ℝ) ^ 6 := by ring
  rw [hQr, e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem slope_err {m : ℕ} (h : K.Nums) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.er 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
  have a1 := er_two_div_sigma_le h
  have a2 := four_div_sig_mul_J_le h
  have a3 := three_mul_two_div_le h hQ
  have hσ := h.sig_pos
  have hJ := h.J_pos
  have hc : 0 < K.sig * K.J := mul_pos hσ hJ
  have h2 : (0 : ℝ) ≤ 2 / (K.Q : ℝ) ^ 2 := by positivity
  constructor
  · have b1 : K.er 2 ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig := (div_le_iff₀ hσ).1 a1
    have b2 : K.er 2 * K.J ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig * K.J := mul_le_mul_of_nonneg_right b1 hJ.le
    have b3 : 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right a3 hc.le
    have e : 3 * (2 / (K.Q : ℝ) ^ 2 * K.sig * K.J) = 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) := by ring
    linarith
  · have b1 : 4 ≤ 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) := (div_le_iff₀ hc).1 a2
    have b2 : 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith

end Numbers

section Words
variable {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ}
  {τ : ι → ℝ≥0} {a : Anchor K dep τ}

theorem Anchor.Vals.word_val (V : a.Vals) (x : G.Atom dep (ι → ℤ)) : A.Word (V.val x) :=
  Arith.word_act _ ((V.fin _ _).2 _)

theorem word_eval {α : Type} {f : α → A.M.Sub Unit} (hf : ∀ i, A.Word (f i)) (x : LatticeWord α) : A.Word (x.eval f) := by
  induction x with
  | atom i => exact hf i
  | sup x y ih ih' => exact Arith.word_sup ih ih'
  | inf x y ih ih' => exact Arith.word_inf ih ih'

end Words

section Template
variable {A : Arith} {d : Degree A} (T : Template) {K : Ctx d T.n} (a : Anchor K T.dep T.τ)
  (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)

def numeratorAtom (x : MachineQ.At T) : G.Atom T.dep (T.ι → ℤ) :=
  G.Atom.map (fun v : MachineQ.PointWithRole T => numer a.q a.Mx y e v.1) x

def rolePt (o : Option T.V) : T.ι → ℤ := o.elim 0 (numer a.q a.Mx y e)

variable {T a y e}

theorem word_eval_numer (V : a.Vals) (x : LatticeWord (MachineQ.At T)) :
    A.Word (x.eval fun b => V.val (numeratorAtom T a y e b)) :=
  word_eval (fun _ => V.word_val _) x

theorem numeratorAtom_zero (hz : numer a.q a.Mx y e T.o = 0) (s t : Blk T.dep → ℝ≥0) (β : ℝ) :
    numeratorAtom T a y e ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ :=
  congrArg (fun z => (⟨z, s, t, β⟩ : G.Atom T.dep (T.ι → ℤ))) hz

theorem near_zero_eq (hz : numer a.q a.Mx y e T.o = 0) (s : WittJets.Scale) (ϖ : T.ι) (g θ : ℝ) :
    numeratorAtom T a y e (G.Scale.near T.dep s (0 : MachineQ.PointWithRole T) {ϖ} (g + θ)) =
      ⟨0, fun β => if G.Blk.l β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0, G.nb T.dep {ϖ} * s.A - θ * s.N - g * s.N⟩ := by
  show (⟨numer a.q a.Mx y e T.o, fun β => if G.Blk.l β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
      G.nb T.dep {ϖ} * s.A - (g + θ) * s.N⟩ : G.Atom T.dep (T.ι → ℤ)) = _
  rw [hz]
  congr 1
  ring

theorem adm_rolePt (hadm : ∀ v, a.Adm (numer a.q a.Mx y e v)) : ∀ o, a.Adm (rolePt T a y e o)
  | none => fun l => by
    show |(((0 : T.ι → ℤ) l : ℤ) : ℝ)| ≤ _
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  | some v => hadm v

theorem admissible_numeratorAtom {m : ℕ} (hadm : ∀ v, a.Adm (numer a.q a.Mx y e v)) {b : MachineQ.At T}
    (hb : MachineQ.At.IsOccurringAtom T m b) : a.IsAdmissibleAtomAuxPrime (numeratorAtom T a y e b) :=
  And.intro (hadm _) (And.intro hb.1 hb.2.1)

theorem all_admissible_map_numeratorAtom {m : ℕ} (hadm : ∀ v, a.Adm (numer a.q a.Mx y e v)) {x : LatticeWord (MachineQ.At T)}
    (hx : x.All (MachineQ.At.IsOccurringAtom T m)) : (x.map (numeratorAtom T a y e)).All a.IsAdmissibleAtomAuxPrime :=
  LatticeWord.All.bind (q' := a.IsAdmissibleAtomAuxPrime) (g := fun b => LatticeWord.atom (numeratorAtom T a y e b)) (fun _ hb => admissible_numeratorAtom hadm hb) hx

theorem tight_case {m : ℕ} (hz : numer a.q a.Mx y e T.o = 0)
    (hsmall : ∀ v ∈ T.small, SmallN K a.q a.Mx (numer a.q a.Mx y e v)) :
    ∀ (o : Option T.V) (b : MachineQ.At T), MachineQ.At.IsOccurringAtom T m b → MachineQ.At.For T o b →
      (numeratorAtom T a y e b).y = rolePt T a y e o ∨
        ((numeratorAtom T a y e b).y = 0 ∧ (numeratorAtom T a y e b).s ≤ (numeratorAtom T a y e b).t) ∨
        (rolePt T a y e o = 0 ∧ SmallN K a.q a.Mx (numeratorAtom T a y e b).y)
  | none, _, hb, hf => Or.inr (Or.inr ⟨rfl, hsmall _ (hb.2.2.2 hf)⟩)
  | some v, b, _, hf => by
    rcases (hf : b.y = (v, true) ∨ MachineQ.At.Fixed T b) with h | ⟨h0, hst⟩
    · left
      show numer a.q a.Mx y e b.y.1 = numer a.q a.Mx y e v
      rw [h]
    · right
      left
      refine ⟨?_, hst⟩
      show numer a.q a.Mx y e b.y.1 = 0
      rw [h0]
      exact hz

theorem wordSize_map_numeratorAtom_le {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x : LatticeWord (MachineQ.At T)} (hw : wordSize₂ x ≤ 35 * m ^ 3) :
    wordSize₂ (x.map (numeratorAtom T a y e)) ≤ K.Q := by
  rw [WittJets.AutomorphicFormDictionary.wordSize_map, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem wordSize_map_numeratorAtom_add_le {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x x' : LatticeWord (MachineQ.At T)}
    (hw : wordSize₂ x + wordSize₂ x' ≤ 35 * m ^ 3) : wordSize₂ (x.map (numeratorAtom T a y e)) + wordSize₂ (x'.map (numeratorAtom T a y e)) ≤ K.Q := by
  rw [WittJets.AutomorphicFormDictionary.wordSize_map, WittJets.AutomorphicFormDictionary.wordSize_map, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem numer_pos_of {v : T.V} {l : T.ι} (h : 0 < y v l) : 0 < numer a.q a.Mx y e v l :=
  mul_pos h (pow_pos (by exact_mod_cast a.q.2.pos) _)

theorem natAbs_dvd_numer (v : T.V) (l : T.ι) : ((y v l).natAbs : ℤ) ∣ numer a.q a.Mx y e v l :=
  dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _

end Template

section Places
variable {A : Arith} {d : Degree A} {T : Template} {K : Ctx d T.n} {a : Anchor K T.dep T.τ}
  {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ} {Q' : ℕ}

theorem place_exponent_nonneg {s : WittJets.Scale} {m : ℕ} (hT : MachineQ.Hyp T s m) (hK : K.Nums)
    {r : AbcNumberFields.Rule T.ι T.V} (hr : r ∈ T.rules) {f : AbcNumberFields.RulePlace T.ι T.V} (hf : f ∈ r.pl) : 0 ≤ f.g * s.N * K.sig :=
  mul_nonneg (mul_nonneg ((hT.wf.rule r hr).2.2 f hf).2 s.N_pos.le) hK.sig_pos.le

theorem not_dvd_place_coord (hv : ValQ T Q' K.J a.q y e) {r : AbcNumberFields.Rule T.ι T.V} (hr : r ∈ T.rules)
    {f : AbcNumberFields.RulePlace T.ι T.V} (hf : f ∈ r.pl) : ¬ (a.q : ℕ) ∣ (y r.z f.ϖ).natAbs :=
  fun h => ((hv.plc r hr).1 f hf).2.1 (Int.natCast_dvd.2 h)

theorem coprime_place_coord (hv : ValQ T Q' K.J a.q y e) {r : AbcNumberFields.Rule T.ι T.V} (hr : r ∈ T.rules) :
    Pairwise fun i j : Fin r.pl.length => Nat.Coprime (y r.z r.pl[i].ϖ).natAbs (y r.z r.pl[j].ϖ).natAbs := by
  intro i j hij
  have hpw := (hv.plc r hr).2
  rcases lt_or_gt_of_ne hij with h | h
  · exact Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 hpw i j i.2 j.2 h)
  · exact Nat.Coprime.symm (Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 hpw j i j.2 i.2 h))

theorem zero_off_cut (hv : ValQ T Q' K.J a.q y e) {r : AbcNumberFields.Rule T.ι T.V} (hr : r ∈ T.rules) :
    ∀ l, r.ω l ≠ T.τ l → numer a.q a.Mx y e r.z l = 0 := by
  intro l hl
  rcases hv.wt r hr l with h | ⟨-, h0⟩
  · exact absurd h hl
  · simp only [numer, h0, zero_mul]

end Places

section Laws
variable {A : Arith} {d : Degree A} {T : Template} {K : Ctx d T.n} {a : Anchor K T.dep T.τ}
  {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ} {Q' : ℕ}

theorem liouville_index_bound_numeratorAtom (V : a.Vals) (s : WittJets.Scale) (m : ℕ) (hQ : K.Q = 100 * m ^ 3) (hv : ValQ T Q' K.J a.q y e)
    (hS : ∀ r ∈ T.rules, a.HasNearlyFixedCutPoint r.ω) (hliou : EffectiveLiouvilleIndexBound V) (hadm : ∀ v, a.Adm (numer a.q a.Mx y e v))
    (hz : numer a.q a.Mx y e T.o = 0) {r : AbcNumberFields.Rule T.ι T.V} (hr : r ∈ T.rules) (hω : ∀ l, r.ω l ≤ 1)
    (x x' : LatticeWord (MachineQ.At T)) (hx : x.All (MachineQ.At.IsOccurringAtom T m)) (hx' : x'.All (MachineQ.At.IsOccurringAtom T m))
    (hw : wordSize₂ x + wordSize₂ x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (numeratorAtom T a y e b)) ≤
      V.val (numeratorAtom T a y e ⟨0, 0, Pi.single β 1, 0⟩))
    (hcut : ((x.eval fun b => V.val (numeratorAtom T a y e b)) ⊔ (x'.eval fun b => V.val (numeratorAtom T a y e b))) ⊓
      V.val (numeratorAtom T a y e (G.Scale.cut T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (numeratorAtom T a y e b))) :
    iotaOff A a.q (x.eval fun b => V.val (numeratorAtom T a y e b)) (x'.eval fun b => V.val (numeratorAtom T a y e b)) ≤
      r.γ * s.N * K.sig * K.J * ValLat.rel (x.eval fun b => V.val (numeratorAtom T a y e b)) (x'.eval fun b => V.val (numeratorAtom T a y e b)) -
        a.Ψ (numer a.q a.Mx y e r.z) (x.eval fun b => V.val (numeratorAtom T a y e b)) - a.Ψ 0 (x'.eval fun b => V.val (numeratorAtom T a y e b)) + K.er 2 * K.J := by
  have hβ' : ∀ β, (x.map (numeratorAtom T a y e)).eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩ := by
    intro β
    rw [LatticeWord.eval_map, ← numeratorAtom_zero hz]
    exact hβ β
  have hcut' : ((x.map (numeratorAtom T a y e)).eval V.val ⊔ (x'.map (numeratorAtom T a y e)).eval V.val) ⊓
      V.val ⟨0, 0, fun β => r.ω (G.Blk.l β), r.γ * s.N⟩ ≤ (x'.map (numeratorAtom T a y e)).eval V.val := by
    rw [LatticeWord.eval_map, LatticeWord.eval_map, ← numeratorAtom_zero hz]
    exact hcut
  have hL := hliou (numer a.q a.Mx y e r.z) r.ω (r.γ * s.N) (x.map (numeratorAtom T a y e))
    (x'.map (numeratorAtom T a y e)) (hadm r.z) (hS r hr) hω (zero_off_cut hv hr) (all_admissible_map_numeratorAtom hadm hx)
    (all_admissible_map_numeratorAtom hadm hx') (wordSize_map_numeratorAtom_add_le hQ hw) hβ' hcut'
  rw [LatticeWord.eval_map, LatticeWord.eval_map] at hL
  exact hL

theorem places_numer (V : a.Vals) (s : WittJets.Scale) (m : ℕ) (kits : ScalePrerequisites) (hK : K.Nums) (hT : MachineQ.Hyp T s m)
    (hv : ValQ T Q' K.J a.q y e) {r : AbcNumberFields.Rule T.ι T.V} (hr : r ∈ T.rules) (x x' : LatticeWord (MachineQ.At T)) :
    ∑ i : Fin r.pl.length, (AbcNumberFields.lp (y r.z r.pl[i].ϖ) * (r.pl[i].g * s.N * K.sig) *
        ValLat.rel (x.eval fun b => V.val (numeratorAtom T a y e b)) (x'.eval fun b => V.val (numeratorAtom T a y e b)) -
      Steps.lenAt A (y r.z r.pl[i].ϖ).natAbs (r.pl[i].g * s.N * K.sig) (x.eval fun b => V.val (numeratorAtom T a y e b))
        (x'.eval fun b => V.val (numeratorAtom T a y e b))) ≤
      iotaOff A a.q (x.eval fun b => V.val (numeratorAtom T a y e b)) (x'.eval fun b => V.val (numeratorAtom T a y e b)) := by
  have h := (kits.exact.t6 A d a.q _ _ (word_eval_numer (y := y) (e := e) V x)
    (word_eval_numer (y := y) (e := e) V x')).2.2 (Fin r.pl.length)
    (fun i => (y r.z r.pl[i].ϖ).natAbs) (fun i => r.pl[i].g * s.N * K.sig)
    (fun i => place_exponent_nonneg hT hK hr (List.getElem_mem i.2)) (fun i => not_dvd_place_coord hv hr (List.getElem_mem i.2))
    (coprime_place_coord hv hr)
  simp only [← lp_eq_log_natAbs] at h
  exact h

theorem slope_liouville_index_bound₂ (V : a.Vals) (s : WittJets.Scale) (m : ℕ) (kits : ScalePrerequisites) (hK : K.Nums) (hT : MachineQ.Hyp T s m)
    (hQ : K.Q = 100 * m ^ 3) (hv : ValQ T Q' K.J a.q y e) (hS : ∀ r ∈ T.rules, a.HasNearlyFixedCutPoint r.ω) (hliou : EffectiveLiouvilleIndexBound V)
    (hadm : ∀ v, a.Adm (numer a.q a.Mx y e v)) (hz : numer a.q a.Mx y e T.o = 0)
    {r : AbcNumberFields.Rule T.ι T.V} (hr : r ∈ T.rules) (hω : ∀ l, r.ω l ≤ 1) (x x' : LatticeWord (MachineQ.At T))
    (hx : x.All (MachineQ.At.IsOccurringAtom T m)) (hx' : x'.All (MachineQ.At.IsOccurringAtom T m)) (hw : wordSize₂ x + wordSize₂ x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (numeratorAtom T a y e b)) ≤
      V.val (numeratorAtom T a y e ⟨0, 0, Pi.single β 1, 0⟩))
    (hcut : ((x.eval fun b => V.val (numeratorAtom T a y e b)) ⊔ (x'.eval fun b => V.val (numeratorAtom T a y e b))) ⊓
      V.val (numeratorAtom T a y e (G.Scale.cut T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (numeratorAtom T a y e b))) :
    ((r.pl.map fun f => AbcNumberFields.lp (y r.z f.ϖ) / K.J * (f.g * s.N)).sum - r.γ * s.N) *
        ValLat.rel (x.eval fun b => V.val (numeratorAtom T a y e b)) (x'.eval fun b => V.val (numeratorAtom T a y e b)) ≤
      (r.pl.map fun f => Steps.lenAt A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) (x.eval fun b => V.val (numeratorAtom T a y e b))
        (x'.eval fun b => V.val (numeratorAtom T a y e b)) / (K.sig * K.J)).sum -
        a.Ψ (numer a.q a.Mx y e r.z) (x.eval fun b => V.val (numeratorAtom T a y e b)) / (K.sig * K.J) -
        a.Ψ 0 (x'.eval fun b => V.val (numeratorAtom T a y e b)) / (K.sig * K.J) + 1 / (1200 * (m : ℝ) ^ 6) := by
  have hL := liouville_index_bound_numeratorAtom V s m hQ hv hS hliou hadm hz hr hω x x' hx hx' hw hβ hcut
  have h6 := places_numer V s m kits hK hT hv hr x x'
  have herr : K.er 2 * K.J ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
    have h3 := (slope_err hK hQ).1
    have h0 : 0 ≤ K.er 2 * K.J := mul_nonneg (hK.errorUnit_pos₂ 2).le hK.J_pos.le
    linarith
  exact liouville_index_bound_div_list r.pl (fun f => AbcNumberFields.lp (y r.z f.ϖ))
    (fun f => Steps.lenAt A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) (x.eval fun b => V.val (numeratorAtom T a y e b))
      (x'.eval fun b => V.val (numeratorAtom T a y e b)))
    (fun f => f.g * s.N) hK.sig_pos hK.J_pos h6 hL herr

def slopeLaws (V : a.Vals) (s : WittJets.Scale) (m : ℕ) (kits : ScalePrerequisites) (hK : K.Nums) (hT : MachineQ.Hyp T s m)
    (hQ : K.Q = 100 * m ^ 3) (hv : ValQ T Q' K.J a.q y e) (hS : ∀ r ∈ T.rules, a.HasNearlyFixedCutPoint r.ω) (htop : TopAt V)
    (htight : TightAt V) (hcon : ConAt V) (hliou : EffectiveLiouvilleIndexBound V) (hadm : ∀ v, a.Adm (numer a.q a.Mx y e v))
    (hz : numer a.q a.Mx y e T.o = 0) (hsmall : ∀ v ∈ T.small, SmallN K a.q a.Mx (numer a.q a.Mx y e v))
    (hshape : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) :
    MachineQ.WordSlopeLaws T s m (fun v l => AbcNumberFields.lp (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)) where
  𝔏 := A.M.Sub Unit
  val b := V.val (numeratorAtom T a y e b)
  Ψ o S := a.Ψ (rolePt T a y e o) S / (K.sig * K.J)
  io S S' := iotaOff A a.q S S' / (K.sig * K.J)
  ix r f S S' := Steps.lenAt A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) S S' / (K.sig * K.J)
  iota_nonneg₂ x x' := div_nonneg (kits.exact.t4 A d a.q a.Λ _ _ (word_eval_numer (y := y) (e := e) V x)
      (word_eval_numer (y := y) (e := e) V x')).1 (mul_pos hK.sig_pos hK.J_pos).le
  slopeIndexLe r hr f hf S S' := div_le_lp hK.sig_pos hK.J_pos
      (kits.steps.1 A (y r.z f.ϖ).natAbs _ S S' (place_exponent_nonneg hT hK hr hf)).2 (lp_eq_log_natAbs _)
  slopeIndexTriangle r hr f hf S S' S'' := div_le_div_add_div (mul_pos hK.sig_pos hK.J_pos)
      (kits.steps.2.1 A (y r.z f.ϖ).natAbs _ S S' S'' (place_exponent_nonneg hT hK hr hf))
  slopeIndexSup r hr f hf x x' S := div_le_div_add_div_add_div (mul_pos hK.sig_pos hK.J_pos)
      ((kits.exact.t6 A d a.q _ _ (word_eval_numer (y := y) (e := e) V x) (word_eval_numer (y := y) (e := e) V x')).2.1
        _ _ S (place_exponent_nonneg hT hK hr hf) (not_dvd_place_coord hv hr hf)).1
  slopeIndexInf r hr f hf x x' S := div_le_div_add_div_add_div (mul_pos hK.sig_pos hK.J_pos)
      ((kits.exact.t6 A d a.q _ _ (word_eval_numer (y := y) (e := e) V x) (word_eval_numer (y := y) (e := e) V x')).2.1
        _ _ S (place_exponent_nonneg hT hK hr hf) (not_dvd_place_coord hv hr hf)).2
  top o x hx hw := by
    have h := htop (rolePt T a y e o) (x.map (numeratorAtom T a y e)) (adm_rolePt hadm o) (all_admissible_map_numeratorAtom hadm hx)
      (wordSize_map_numeratorAtom_le hQ hw)
    rw [LatticeWord.eval_map] at h
    exact div_le_of_three_mul_le (mul_pos hK.sig_pos hK.J_pos) (mul_nonneg (hK.errorUnit_pos₂ 2).le hK.J_pos.le) h
      (slope_err hK hQ).1
  super o x x' := div_super (mul_pos hK.sig_pos hK.J_pos)
      (kits.exact.t4 A d a.q (a.mv (rolePt T a y e o) • a.Λ) _ _ (word_eval_numer (y := y) (e := e) V x)
        (word_eval_numer (y := y) (e := e) V x')).2 (slope_err hK hQ).2
  tight o b hb hf := neg_le_div_of_three_mul_le (mul_pos hK.sig_pos hK.J_pos)
      (mul_nonneg (hK.errorUnit_pos₂ 2).le hK.J_pos.le)
      (htight (rolePt T a y e o) (numeratorAtom T a y e b) (adm_rolePt hadm o) (admissible_numeratorAtom hadm hb)
        (tight_case hz hsmall o b hb hf)) (slope_err hK hQ).1
  con r hr f hf := by
    obtain ⟨-, hpl⟩ := hshape r hr
    obtain ⟨hdep, hg0, hgQ⟩ := hpl f hf
    have h := hcon (numer a.q a.Mx y e r.z) f.ϖ (y r.z f.ϖ).natAbs (f.g * s.N)
      (G.nb T.dep {f.ϖ} * s.A - r.θ * s.N) (fun β => if G.Blk.l β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
      (hadm r.z) hdep (numer_pos_of ((hv.plc r hr).1 f hf).1) (natAbs_dvd_numer r.z f.ϖ) hg0 hgQ
      (fun β => by simp only [Finset.mem_singleton])
    rw [← near_zero_eq hz s f.ϖ f.g r.θ] at h
    exact div_le_of_le_three_mul (mul_pos hK.sig_pos hK.J_pos) h (slope_err hK hQ).1
  liouville₂ r hr x x' hx hx' _ _ hw hβ hcut :=
    slope_liouville_index_bound₂ V s m kits hK hT hQ hv hS hliou hadm hz hr (hshape r hr).1 x x' hx hx' hw hβ hcut

end Laws

theorem templateSlopeLawsOf_holds₂ : TemplateSlopeLawsOf := by
  intro kits hshape hnum A d T K a V s m Q' y e hK hT hQ hQ' hv hS htop htight hcon hliou
  obtain ⟨-, hadm, hz, hsmall⟩ := hnum T a Q' y e hK hQ' hv
  obtain ⟨-, -, hrules⟩ := hshape T K s m hT hQ
  exact ⟨slopeLaws V s m kits hK hT hQ hv hS htop htight hcon hliou hadm hz hsmall hrules,
    fun x => congrArg ValLat.val (LatticeWord.eval_map V.val (numeratorAtom T a y e) x).symm⟩

end AbcNumberFields.E.Scale
