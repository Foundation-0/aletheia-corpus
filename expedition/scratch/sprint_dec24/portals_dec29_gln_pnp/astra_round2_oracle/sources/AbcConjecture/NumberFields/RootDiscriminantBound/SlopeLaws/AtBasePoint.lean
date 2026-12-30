import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.G (Blk BlockVariableName)
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

namespace NormalisedTemplateSlopeLaws

theorem div_le_of_three_mul_le {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : a ≤ b)
    (hε : 3 * b ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem neg_le_div_of_three_mul_le {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : -b ≤ a)
    (hε : 3 * b ≤ ε * c) : -ε ≤ a / c :=
  (le_div_iff₀ hc).2 (by linarith)

theorem div_le_of_le_three_mul {a b J c ε : ℝ} (hc : 0 < c) (h : a ≤ 3 * b * J)
    (hε : 3 * (b * J) ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem div_le_div_add_div {a b b' c : ℝ} (hc : 0 < c) (h : a ≤ b + b') :
    a / c ≤ b / c + b' / c := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem div_le_div_add_div_add_div {a b b' i c : ℝ} (hc : 0 < c) (h : a ≤ b + b' + i) :
    a / c ≤ b / c + b' / c + i / c := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem div_super {p₁ p₂ i p₃ p₄ c ε : ℝ} (hc : 0 < c) (h : p₁ + p₂ + i ≤ p₃ + p₄ + 4)
    (hε : 4 ≤ ε * c) : p₁ / c + p₂ / c + i / c ≤ p₃ / c + p₄ / c + ε := by
  have h4 : 4 / c ≤ ε := (div_le_iff₀ hc).2 hε
  have h2 := div_le_div_of_nonneg_right h hc.le
  rw [add_div, add_div, add_div, add_div] at h2
  linarith

theorem div_le_mul {l lm g r σ J : ℝ} (hσ : 0 < σ) (hJ : 0 < J) (h : l ≤ lm * (g * σ) * r) :
    l / (σ * J) ≤ lm / J * g * r := by
  rw [div_le_iff₀ (mul_pos hσ hJ)]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem liouville_index_bound_div_of_no_place {Γ X io Ψ₁ Ψ₀ e σ J ε : ℝ} (hσ : 0 < σ) (hJ : 0 < J) (hio : 0 ≤ io)
    (hL : io ≤ Γ * σ * J * X - Ψ₁ - Ψ₀ + e) (he : e ≤ ε * (σ * J)) :
    (0 - Γ) * X ≤ 0 - Ψ₁ / (σ * J) - Ψ₀ / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ hJ
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((0 - Γ) * X) = -(Γ * σ * J * X) := by ring
  have eR : σ * J * (0 - Ψ₁ / (σ * J) - Ψ₀ / (σ * J) + ε) = -Ψ₁ - Ψ₀ + ε * (σ * J) := by
    field_simp
    ring
  rw [eL, eR]
  linarith

theorem index_bound_div_of_one_place {Lu g σ J Gr lP dO len io X Γ Ψ₁ Ψ₀ e e' ε : ℝ} (hσ : 0 < σ) (hJ : 0 < J)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hLu : 0 ≤ Lu) (hG : 0 ≤ Gr) (hlP : 0 ≤ lP) (hx : g * σ ≤ Gr + 1)
    (hsh : Gr * (Lu - lP) ≤ dO) (hix : dO * X - len ≤ io) (hL : io ≤ Γ * σ * J * X - Ψ₁ - Ψ₀ + e)
    (hloss : Gr * lP + Lu ≤ e') (herr : e + e' ≤ ε * (σ * J)) :
    (Lu / J * g - Γ) * X ≤ len / (σ * J) - Ψ₁ / (σ * J) - Ψ₀ / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ hJ
  have h1 : Lu * (g * σ) * X ≤ Lu * (Gr + 1) * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hLu) hX0
  have h2 : Gr * (Lu - lP) * X ≤ dO * X := mul_le_mul_of_nonneg_right hsh hX0
  have h3 : (Gr * lP + Lu) * X ≤ Gr * lP + Lu :=
    mul_le_of_le_one_right (add_nonneg (mul_nonneg hG hlP) hLu) hX1
  have e1 : Lu * (Gr + 1) * X = Gr * (Lu - lP) * X + (Gr * lP + Lu) * X := by ring
  have key : Lu * (g * σ) * X - Γ * σ * J * X ≤ len - Ψ₁ - Ψ₀ + ε * (σ * J) := by linarith
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((Lu / J * g - Γ) * X) = Lu * (g * σ) * X - Γ * σ * J * X := by field_simp
  have eR : σ * J * (len / (σ * J) - Ψ₁ / (σ * J) - Ψ₀ / (σ * J) + ε) =
      len - Ψ₁ - Ψ₀ + ε * (σ * J) := by field_simp
  rw [eL, eR]
  exact key

section Numbers
variable {A : Host} {n : ℕ} {K : Ctx A n}

theorem error_two_div_sigma_le (h : K.Nums) : K.er 2 / K.sig ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.sig_bounds.1
  have hl := h.lam_pos
  have hQ := h.pow_pos' 2
  have e : K.er 2 * (K.Q : ℝ) ^ 2 = K.lam := by
    rw [Ctx.Nums.geomScale_eq_div_pow]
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
  have a1 := error_two_div_sigma_le h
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
    have e : 3 * (2 / (K.Q : ℝ) ^ 2 * K.sig * K.J) = 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) := by
      ring
    linarith
  · have b1 : 4 ≤ 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) := (div_le_iff₀ hc).1 a2
    have b2 : 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith

theorem place_loss (h : K.Nums) : K.Q * K.sig * K.S.lP + K.J / 2 ≤ 2 * (K.er 2 * K.J) := by
  have hσ : K.sig ≤ K.lam := by linarith [h.sig_bounds.2, h.lam_pos]
  have hlP := h.zs.2.1
  have hlPJ : K.S.lP ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [h.zs.1, h.zs.2.2.1]
  have hQ := h.Q_pos
  have a1 : K.Q * K.sig * K.S.lP ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hσ hQ.le) hlPJ hlP (mul_nonneg hQ.le h.lam_pos.le)
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.Q * K.er 60 * K.J := by
    rw [Ctx.Nums.geomScale_eq_div_pow]
    ring
  have a2 : K.Q * K.er 60 = K.er 59 := h.Q_mul_geomScale_succ 59
  have a3 : K.er 59 ≤ K.er 2 := h.geomScale_antitone (by norm_num)
  have a4 : 1 ≤ K.er 2 := h.one_le_geomScale (by norm_num)
  have hJ := h.J_pos
  have a5 : K.er 59 * K.J ≤ K.er 2 * K.J := mul_le_mul_of_nonneg_right a3 hJ.le
  have a6 : K.J ≤ K.er 2 * K.J := le_mul_of_one_le_left hJ.le a4
  rw [e, a2] at a1
  linarith

end Numbers

section Words
variable {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx A n} {dep : ι → ℕ}
  {τ : ι → ℝ≥0} {a : Anchor K dep τ}

theorem word_val (V : a.Vals) (x : G.Atom dep (ι → K.C → ℤ)) : A.Word (V.val x) :=
  Host.word_act _ ((V.fin _ _).2 _)

theorem word_eval {α : Type} {f : α → A.M.Sub Unit} (hf : ∀ i, A.Word (f i)) (x : LatticeWord α) :
    A.Word (x.eval f) := by
  induction x with
  | atom i => exact hf i
  | sup x y ih ih' => exact Host.word_sup ih ih'
  | inf x y ih ih' => exact Host.word_inf ih ih'

theorem rel_mem (S S' : A.M.Sub Unit) : 0 ≤ ValLat.rel S S' ∧ ValLat.rel S S' ≤ 1 := by
  have h1 : ValLat.val (S ⊓ S') ≤ ValLat.val S := ValLat.strict.monotone inf_le_left
  have h2 : ValLat.val S ≤ ValLat.val (⊤ : A.M.Sub Unit) := ValLat.strict.monotone le_top
  have h3 : ValLat.val (⊥ : A.M.Sub Unit) ≤ ValLat.val (S ⊓ S') := ValLat.strict.monotone bot_le
  have h4 : ValLat.val (⊥ : A.M.Sub Unit) = 0 := RkLat.val_bot
  have h5 : ValLat.val (⊤ : A.M.Sub Unit) = 1 := A.mass
  unfold ValLat.rel
  constructor <;> linarith

end Words

section Template
variable {A : Host} {T : Template} {K : Ctx A T.n} {a : Anchor K T.dep T.τ}
  (c : T.V → T.ι → K.C → ℤ)

def coefAtom (x : E.MachineQ.At T) : G.Atom T.dep (T.ι → K.C → ℤ) :=
  G.Atom.map (fun v : E.MachineQ.PointWithRole T => c v.1) x

def rolePt (o : Option T.V) : T.ι → K.C → ℤ := o.elim 0 c

variable {c}

theorem word_eval_coef (V : a.Vals) (x : LatticeWord (E.MachineQ.At T)) :
    A.Word (x.eval fun b => V.val (coefAtom c b)) :=
  word_eval (fun _ => word_val V _) x

theorem coefAtom_zero (hz : c T.o = 0) (s t : Blk T.dep → ℝ≥0) (β : ℝ) :
    coefAtom c ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ :=
  congrArg (fun z => (⟨z, s, t, β⟩ : G.Atom T.dep (T.ι → K.C → ℤ))) hz

theorem near_zero_eq (hz : c T.o = 0) (s : WittJets.Scale) (ϖ : T.ι) (g θ : ℝ) :
    coefAtom c (G.Scale.near T.dep s (0 : E.MachineQ.PointWithRole T) {ϖ} (g + θ)) =
      ⟨0, fun β => if G.Blk.l β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
        G.nb T.dep {ϖ} * s.A - θ * s.N - g * s.N⟩ := by
  change (⟨c T.o, fun β => if G.Blk.l β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
      G.nb T.dep {ϖ} * s.A - (g + θ) * s.N⟩ : G.Atom T.dep (T.ι → K.C → ℤ)) = _
  rw [hz]
  congr 1
  ring

theorem adm_rolePt (hadm : ∀ v, a.Adm (c v)) : ∀ o, a.Adm (rolePt c o)
  | none => fun l I => by
    change |(((0 : T.ι → K.C → ℤ) l I : ℤ) : ℝ)| ≤ _
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  | some v => hadm v

theorem admissible_coefAtom {m : ℕ} (hadm : ∀ v, a.Adm (c v)) {b : E.MachineQ.At T}
    (hb : E.MachineQ.At.IsOccurringAtom T m b) : a.IsAdmissibleAtom (coefAtom c b) :=
  And.intro (hadm _) (And.intro hb.1 hb.2.1)

theorem all_admissible_map_coefAtom {m : ℕ} (hadm : ∀ v, a.Adm (c v)) {x : LatticeWord (E.MachineQ.At T)}
    (hx : x.All (E.MachineQ.At.IsOccurringAtom T m)) : (x.map (coefAtom c)).All a.IsAdmissibleAtom :=
  LatticeWord.All.bind (q' := a.IsAdmissibleAtom) (g := fun b => LatticeWord.atom (coefAtom c b))
    (fun _ hb => admissible_coefAtom hadm hb) hx

theorem tight_case {m : ℕ} (hz : c T.o = 0) (hsmall : ∀ v ∈ T.small, SmallN K a.q a.Mx (c v)) :
    ∀ (o : Option T.V) (b : E.MachineQ.At T), E.MachineQ.At.IsOccurringAtom T m b → E.MachineQ.At.For T o b →
      (coefAtom c b).y = rolePt c o ∨ ((coefAtom c b).y = 0 ∧ (coefAtom c b).s ≤ (coefAtom c b).t) ∨
        (rolePt c o = 0 ∧ SmallN K a.q a.Mx (coefAtom c b).y)
  | none, _, hb, hf => Or.inr (Or.inr ⟨rfl, hsmall _ (hb.2.2.2 hf)⟩)
  | some v, b, _, hf => by
    rcases (hf : b.y = (v, true) ∨ E.MachineQ.At.Fixed T b) with h | ⟨h0, hst⟩
    · left
      change c b.y.1 = c v
      rw [h]
    · right
      left
      refine ⟨?_, hst⟩
      change c b.y.1 = 0
      rw [h0]
      exact hz

theorem wordSize_map_coefAtom_le {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x : LatticeWord (E.MachineQ.At T)}
    (hw : wordSize₂ x ≤ 35 * m ^ 3) :
    wordSize₂ (x.map (coefAtom c)) ≤ K.Q := by
  rw [WittJets.AutomorphicFormDictionary.wordSize_map, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem wordSize_map_coefAtom_add_le {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x x' : LatticeWord (E.MachineQ.At T)}
    (hw : wordSize₂ x + wordSize₂ x' ≤ 35 * m ^ 3) :
    wordSize₂ (x.map (coefAtom c)) + wordSize₂ (x'.map (coefAtom c)) ≤ K.Q := by
  rw [WittJets.AutomorphicFormDictionary.wordSize_map, WittJets.AutomorphicFormDictionary.wordSize_map, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

end Template


section Places
variable {A : Host} {T : Template} {K : Ctx A T.n} {a : Anchor K T.dep T.τ} {Q' : ℕ} {M : A.O}
  {y : T.V → T.ι → A.O} {e : T.V → T.ι → ℕ}

def placeExp (s : WittJets.Scale) (K : Ctx A T.n) (f : AbcNumberFields.RulePlace T.ι T.V) : ℕ := ⌊f.g * s.N * K.sig⌋₊

def placeElement (y : T.V → T.ι → A.O) (s : WittJets.Scale) (K : Ctx A T.n) (r : AbcNumberFields.Rule T.ι T.V)
    (f : AbcNumberFields.RulePlace T.ι T.V) : A.O :=
  y r.z f.ϖ ^ placeExp s K f

theorem place_coord_dvd (hv : ValuesAdic T Q' K.J a.q M y e) {r : AbcNumberFields.Rule T.ι T.V} (hr : r ∈ T.rules)
    {f : AbcNumberFields.RulePlace T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ∣ M :=
  ((hv.placeDvdAndLogNormLe r hr) f hf).1

theorem place_coord_ne_zero (hM : M ≠ 0) (hv : ValuesAdic T Q' K.J a.q M y e) {r : AbcNumberFields.Rule T.ι T.V}
    (hr : r ∈ T.rules) {f : AbcNumberFields.RulePlace T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ≠ 0 := fun h =>
  hM (zero_dvd_iff.1 (h ▸ place_coord_dvd hv hr hf))

theorem placeElement_ne_zero {s : WittJets.Scale} (hM : M ≠ 0) (hv : ValuesAdic T Q' K.J a.q M y e)
    {r : AbcNumberFields.Rule T.ι T.V} (hr : r ∈ T.rules) {f : AbcNumberFields.RulePlace T.ι T.V} (hf : f ∈ r.pl) :
    placeElement y s K r f ≠ 0 :=
  pow_ne_zero _ (place_coord_ne_zero hM hv hr hf)

theorem logNorm_place_coord_le_half {s : WittJets.Scale} {m : ℕ} (hK : K.Nums) (hT : E.MachineQ.Hyp T s m)
    (hv : ValuesAdic T Q' K.J a.q M y e) {r : AbcNumberFields.Rule T.ι T.V} (hr : r ∈ T.rules)
    {f : AbcNumberFields.RulePlace T.ι T.V} (hf : f ∈ r.pl) : logNorm (y r.z f.ϖ) ≤ K.J / 2 := by
  have h := ((hv.placeDvdAndLogNormLe r hr) f hf).2
  have hτ : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hT.tau f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have hJ := hK.J_pos
  have h1 : ((T.τ f.ϖ : ℝ) - 1 / T.k) * K.J ≤ K.J :=
    mul_le_of_le_one_left hJ.le (by linarith)
  linarith

theorem placeExp_bounds (s : WittJets.Scale) (K : Ctx A T.n) (f : AbcNumberFields.RulePlace T.ι T.V)
    (h : 0 ≤ f.g * s.N * K.sig) :
    (placeExp s K f : ℝ) ≤ f.g * s.N * K.sig ∧ f.g * s.N * K.sig ≤ placeExp s K f + 1 :=
  ⟨Nat.floor_le h, (Nat.lt_floor_add_one _).le⟩

variable {m₀ : A.O} {occ : List T.V} {c : T.V → T.ι → K.C → ℤ}

theorem coef_zero (hv : ValuesAdic T Q' K.J a.q M y e) (hc : Coefs a occ y e m₀ c) : c T.o = 0 :=
  funext fun l => hc.zero T.o l (congrFun hv.zero l)

theorem zero_off_cut (hv : ValuesAdic T Q' K.J a.q M y e) (hc : Coefs a occ y e m₀ c)
    {r : AbcNumberFields.Rule T.ι T.V} (hr : r ∈ T.rules) : ∀ l, r.ω l ≠ T.τ l → c r.z l = 0 := by
  intro l hl
  rcases hv.wt r hr l with h | ⟨-, h0⟩
  · exact absurd h hl
  · exact hc.zero r.z l h0

theorem val_coeff_ne_zero_and_place_coord_dvd (hM : M ≠ 0) (hv : ValuesAdic T Q' K.J a.q M y e) (hc : Coefs a occ y e m₀ c)
    {r : AbcNumberFields.Rule T.ι T.V} (hr : r ∈ T.rules) (hz : r.z ∈ occ) {f : AbcNumberFields.RulePlace T.ι T.V}
    (hf : f ∈ r.pl) : K.val (c r.z f.ϖ) ≠ 0 ∧ y r.z f.ϖ ∣ K.val (c r.z f.ϖ) := by
  rw [hc.val r.z hz f.ϖ]
  refine ⟨mul_ne_zero (mul_ne_zero hc.ne.1 (pow_ne_zero _ ?_)) (place_coord_ne_zero hM hv hr hf),
    Dvd.intro_left _ rfl⟩
  exact Nat.cast_ne_zero.2 a.q.2.ne_zero

end Places

section Laws
variable {A : Host} {T : Template} {K : Ctx A T.n} {a : Anchor K T.dep T.τ} {Q' : ℕ} {M m₀ : A.O}
  {occ : List T.V} {y : T.V → T.ι → A.O} {e : T.V → T.ι → ℕ} {c : T.V → T.ι → K.C → ℤ}

theorem slope_liouville_index_bound (V : a.Vals) (s : WittJets.Scale) (m : ℕ) (hK : K.Nums)
    (hT : E.MachineQ.Hyp T s m) (hone : OnePlace T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (hsh : Shallow K a.q M)
    (hv : ValuesAdic T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ occ ∧ a.HasNearlyFixedRayPoint r.ω)
    (hc : Coefs a occ y e m₀ c) (hliou : LiouvilleIndexBound V) (hlog : ∀ x : A.O, 0 ≤ logNorm x)
    (hrules : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q)
    {r : AbcNumberFields.Rule T.ι T.V} (hr : r ∈ T.rules) (x x' : LatticeWord (E.MachineQ.At T))
    (hx : x.All (E.MachineQ.At.IsOccurringAtom T m)) (hx' : x'.All (E.MachineQ.At.IsOccurringAtom T m))
    (hw : wordSize₂ x + wordSize₂ x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (coefAtom c b)) ≤
      V.val (coefAtom c ⟨0, 0, Pi.single β 1, 0⟩))
    (hcut : ((x.eval fun b => V.val (coefAtom c b)) ⊔ (x'.eval fun b => V.val (coefAtom c b))) ⊓
      V.val (coefAtom c (G.Scale.cut T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (coefAtom c b))) :
    ((r.pl.map fun f => logNorm (y r.z f.ϖ) / K.J * (f.g * s.N)).sum - r.γ * s.N) *
        ValLat.rel (x.eval fun b => V.val (coefAtom c b)) (x'.eval fun b => V.val (coefAtom c b)) ≤
      (r.pl.map fun f => A.B.lenOff a.q (placeElement y s K r f) (x.eval fun b => V.val (coefAtom c b))
          (x'.eval fun b => V.val (coefAtom c b)) / (K.sig * K.J)).sum -
        a.Ψ (c r.z) (x.eval fun b => V.val (coefAtom c b)) / (K.sig * K.J) -
        a.Ψ 0 (x'.eval fun b => V.val (coefAtom c b)) / (K.sig * K.J) +
          1 / (1200 * (m : ℝ) ^ 6) := by
  have hz := coef_zero hv hc
  have hβ' : ∀ β, (x.map (coefAtom c)).eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩ := by
    intro β
    rw [LatticeWord.eval_map, ← coefAtom_zero hz]
    exact hβ β
  have hcut' : ((x.map (coefAtom c)).eval V.val ⊔ (x'.map (coefAtom c)).eval V.val) ⊓
      V.val ⟨0, 0, fun β => r.ω (G.Blk.l β), r.γ * s.N⟩ ≤ (x'.map (coefAtom c)).eval V.val := by
    rw [LatticeWord.eval_map, LatticeWord.eval_map, ← coefAtom_zero hz]
    exact hcut
  have hL := hliou (c r.z) r.ω (r.γ * s.N) (x.map (coefAtom c)) (x'.map (coefAtom c)) (hc.adm r.z)
    (hS r hr).2 (hrules r hr).1 (zero_off_cut hv hc hr) (all_admissible_map_coefAtom hc.adm hx)
    (all_admissible_map_coefAtom hc.adm hx') (wordSize_map_coefAtom_add_le hQ hw) hβ' hcut'
  rw [LatticeWord.eval_map, LatticeWord.eval_map] at hL
  have hW := word_eval_coef (c := c) V x
  have hW' := word_eval_coef (c := c) V x'
  have hio := (K.S.laws.twist.super a.q a.Λ _ _ hW hW').1
  have herr := (slope_err hK hQ).1
  have her := mul_nonneg (hK.geomScale_pos 2).le hK.J_pos.le
  have hlen := hone r hr
  rcases hpl : r.pl with _ | ⟨f, _ | ⟨f', l⟩⟩
  · simp only [List.map_nil, List.sum_nil]
    exact liouville_index_bound_div_of_no_place hK.sig_pos hK.J_pos hio hL (by linarith)
  · have hf : f ∈ r.pl := by
      rw [hpl]
      exact List.mem_singleton_self f
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    obtain ⟨-, hg0, hgQ⟩ := (hrules r hr).2 f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.sig_pos.le
    obtain ⟨hG1, hG2⟩ := placeExp_bounds s K f hx0
    have hG0 : (0 : ℝ) ≤ placeExp s K f := Nat.cast_nonneg _
    have hlP := hK.zs.2.1
    have hsh' := (hsh _ (placeExp s K f) (place_coord_dvd hv hr hf)).2
    have hix := (K.S.laws.len.index a.q (placeElement y s K r f) _ _ ⊥
      (placeElement_ne_zero hM hv hr hf) hW hW').2.2
    have hLu := logNorm_place_coord_le_half hK hT hv hr hf
    have hGQ : (placeExp s K f : ℝ) * K.S.lP ≤ K.Q * K.sig * K.S.lP :=
      mul_le_mul_of_nonneg_right (hG1.trans (mul_le_mul_of_nonneg_right hgQ hK.sig_pos.le)) hlP
    have hloss := place_loss hK
    obtain ⟨hX0, hX1⟩ := rel_mem (x.eval fun b => V.val (coefAtom c b))
      (x'.eval fun b => V.val (coefAtom c b))
    exact index_bound_div_of_one_place hK.sig_pos hK.J_pos hX0 hX1 (hlog _) hG0 hlP hG2 hsh' hix hL
      (e' := 2 * (K.er 2 * K.J)) (by linarith) (by linarith)
  · rw [hpl] at hlen
    simp at hlen

def slopeLaws (V : a.Vals) (s : WittJets.Scale) (m : ℕ) (hK : K.Nums)
    (hT : E.MachineQ.Hyp T s m) (hone : OnePlace T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (hsh : Shallow K a.q M)
    (hv : ValuesAdic T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ occ ∧ a.HasNearlyFixedRayPoint r.ω)
    (hc : Coefs a occ y e m₀ c) (htop : TopAt V) (htight : TightAt V) (hcon : ConAt V)
    (hliou : LiouvilleIndexBound V) (hlog : ∀ x : A.O, 0 ≤ logNorm x)
    (hrules : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) :
    E.MachineQ.WordSlopeLaws T s m (fun v l => logNorm (y v l) / K.J) (35 * m ^ 3)
      (1 / (1200 * (m : ℝ) ^ 6)) where
  𝔏 := A.M.Sub Unit
  val b := V.val (coefAtom c b)
  Ψ o S := a.Ψ (rolePt c o) S / (K.sig * K.J)
  io S S' := A.B.iotaOff a.q S S' / (K.sig * K.J)
  ix r f S S' := A.B.lenOff a.q (placeElement y s K r f) S S' / (K.sig * K.J)
  iota_nonneg₂ x x' := div_nonneg (K.S.laws.twist.super a.q a.Λ _ _ (word_eval_coef V x)
      (word_eval_coef V x')).1 (mul_pos hK.sig_pos hK.J_pos).le
  slopeIndexLe r hr f hf S S' := by
    have hle := (K.S.laws.len.le a.q (placeElement y s K r f) S S' (placeElement_ne_zero hM hv hr hf)).2
    rw [placeElement, (hsh _ _ (place_coord_dvd hv hr hf)).1] at hle
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg ((hrules r hr).2 f hf).2.1 hK.sig_pos.le
    refine div_le_mul hK.sig_pos hK.J_pos
      (hle.trans (mul_le_mul_of_nonneg_right ?_ (rel_mem S S').1))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (placeExp_bounds s K f hx0).1 (hlog _)
  slopeIndexTriangle r hr f hf S S' S'' := div_le_div_add_div (mul_pos hK.sig_pos hK.J_pos)
      (K.S.laws.len.tri a.q _ S S' S'' (placeElement_ne_zero hM hv hr hf))
  slopeIndexSup r hr f hf x x' S := div_le_div_add_div_add_div (mul_pos hK.sig_pos hK.J_pos)
      (K.S.laws.len.index a.q _ _ _ S (placeElement_ne_zero hM hv hr hf) (word_eval_coef V x)
        (word_eval_coef V x')).1
  slopeIndexInf r hr f hf x x' S := div_le_div_add_div_add_div (mul_pos hK.sig_pos hK.J_pos)
      (K.S.laws.len.index a.q _ _ _ S (placeElement_ne_zero hM hv hr hf) (word_eval_coef V x)
        (word_eval_coef V x')).2.1
  top o x hx hw := by
    have h := htop (rolePt c o) (x.map (coefAtom c)) (adm_rolePt hc.adm o)
      (all_admissible_map_coefAtom hc.adm hx) (wordSize_map_coefAtom_le hQ hw)
    rw [LatticeWord.eval_map] at h
    exact div_le_of_three_mul_le (mul_pos hK.sig_pos hK.J_pos)
      (mul_nonneg (hK.geomScale_pos 2).le hK.J_pos.le) h (slope_err hK hQ).1
  super o x x' := div_super (mul_pos hK.sig_pos hK.J_pos)
      (K.S.laws.twist.super a.q (a.mv (rolePt c o) • a.Λ) _ _ (word_eval_coef V x)
        (word_eval_coef V x')).2 (slope_err hK hQ).2
  tight o b hb hf := neg_le_div_of_three_mul_le (mul_pos hK.sig_pos hK.J_pos)
      (mul_nonneg (hK.geomScale_pos 2).le hK.J_pos.le)
      (htight (rolePt c o) (coefAtom c b) (adm_rolePt hc.adm o) (admissible_coefAtom hc.adm hb)
        (tight_case (coef_zero hv hc) hc.small o b hb hf)) (slope_err hK hQ).1
  con r hr f hf := by
    obtain ⟨-, hpl⟩ := hrules r hr
    obtain ⟨hdep, hg0, hgQ⟩ := hpl f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.sig_pos.le
    obtain ⟨hne, hdvd⟩ := val_coeff_ne_zero_and_place_coord_dvd hM hv hc hr (hS r hr).1 hf
    have h := hcon (c r.z) f.ϖ (y r.z f.ϖ) (placeExp s K f) (f.g * s.N)
      (G.nb T.dep {f.ϖ} * s.A - r.θ * s.N)
      (fun β => if G.Blk.l β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
      (hc.adm r.z) hdep hne hdvd (hsh _ _ (place_coord_dvd hv hr hf)).1 hgQ (placeExp_bounds s K f hx0).1
      (placeExp_bounds s K f hx0).2 (fun β => by simp only [Finset.mem_singleton])
    rw [← near_zero_eq (coef_zero hv hc) s f.ϖ f.g r.θ] at h
    exact div_le_of_le_three_mul (mul_pos hK.sig_pos hK.J_pos) h (slope_err hK hQ).1
  liouville₂ r hr x x' hx hx' _ _ hw hβ hcut :=
    slope_liouville_index_bound V s m hK hT hone hQ hM hsh hv hS hc hliou hlog hrules hr x x' hx hx' hw hβ hcut

end Laws

end NormalisedTemplateSlopeLaws

open NormalisedTemplateSlopeLaws in
theorem templateSlopeLawsOf_holds : TemplateSlopeLawsOf := by
  intro hhouse hshape A T K a V s m Q' M m₀ occ y e c hK hT hone hQ hM hsh hv hS hc htop htight hcon
    hliou
  obtain ⟨-, -, -, hrules, -⟩ := hshape T K s m hT hQ
  exact ⟨slopeLaws V s m hK hT hone hQ hM hsh hv hS hc htop htight hcon hliou
      (fun x => (hhouse x x).1) hrules,
    fun x => congrArg ValLat.val (LatticeWord.eval_map V.val (coefAtom c) x).symm⟩

end AbcNumberFields.DegreeFree.Layer.Bounded
