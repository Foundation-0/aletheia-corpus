module

public import AbcConjecture.Foundations.WittJets.ExactJets.Lifts
public import AbcConjecture.Foundations.JetTheory.Lifts.InductionStages
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Statement
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Chain.Part01
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Chain.Part02
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Chain.Part03
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Doubling

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.LiftsT
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.WittJets HCone

section Levels
variable [K : LiftLevelAtScale] {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ}

theorem lift_mono {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in adm,
    (AbcNumberFields.LiftsT.er s) a ≤ (AbcNumberFields.LiftsT.er s) a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [eventually_er_ti_pos_antitone_atScale, ev_pos] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

theorem SmallLifts.mono {j a a' c c' : ℕ} (h : SmallLifts d n C₀ j a c) (ha : a' ≤ a) (hc : c ≤ c') :
    SmallLifts d n C₀ j a' c' := by
  filter_upwards [h, lift_mono ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem SizedLifts.mono {C₁ : ℝ} {j a c c' : ℕ} (h : SizedLifts d n C₀ C₁ j a c) (hc : c ≤ c') :
    SizedLifts d n C₀ C₁ j a c' := by
  filter_upwards [h, lift_mono (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

def cS : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * cS j + 1729
omit K in
theorem cS_add (j : ℕ) : cS j + 1729 = 1729 * 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [cS, pow_succ]; omega

variable [Bd (n : ℝ)] [Bd (C₀ : ℝ)] [Bd C]

theorem smallLifts_all (hA : d.HeightLaws C) (h₀ : 10 ≤ C₀) :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 3) ≤ K.al → cS j ≤ K.be → SmallLifts d n C₀ j a (cS j) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => smallLifts_base hA a
  | succ j ih =>
    intro hj a₅ hal hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a₅ + 3) = 1755 ^ j * (1755 * a₅ + 5265) := by ring
    have low : 1755 * a₅ + 5265 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ hal)
    rw [cS] at hbe ⊢
    obtain ⟨a₄, e₄, h₅⟩ := five hA h₀ hj a₅ (by omega)
    obtain ⟨a₃, e₃, h₄⟩ := four hA h₀ hj a₄ (by omega)
    obtain ⟨a₂, e₂, h₃⟩ := three hA h₀ hj a₃ (by omega)
    obtain ⟨a₁, e₁, h₂⟩ := two hA h₀ hj a₂ (by omega)
    have hc := ih (Nat.le_of_lt hj) a₁ ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ hal)) (by omega)
    obtain ⟨c₂, f₂, k₂⟩ := h₂ (cS j) (by omega)
    obtain ⟨c₃, f₃, k₃⟩ := h₃ c₂ (by omega)
    obtain ⟨c₄, f₄, k₄⟩ := h₄ c₃ (by omega)
    obtain ⟨c₅, f₅, k₅⟩ := h₅ c₄ (by omega)
    exact (k₅ (k₄ (k₃ (k₂ hc)) (hc.mono (by omega) (by omega)))).mono le_rfl (by omega)

theorem sizedLifts_all (hA : d.HeightLaws C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [Bd C₁] :
    ∀ j ≤ n, ∀ a, 1755 ^ j * (a + 12) ≤ K.al → cS j + 225 ≤ K.be → SizedLifts d n C₀ C₁ j a (cS j + 224) := by
  intro j
  induction j with
  | zero => exact fun _ a _ _ => (sizedLifts_zero hA h₀ C₁ a).mono (Nat.zero_le _)
  | succ j ih =>
    intro hj a' hal hbe
    have pos : 1 ≤ 1755 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have e : 1755 ^ (j + 1) * (a' + 12) = 1755 ^ j * (1755 * a' + 21060) := by ring
    have low : 1755 * a' + 21060 ≤ K.al := (Nat.le_mul_of_pos_left _ pos).trans (e ▸ hal)
    have hS : cS (j + 1) = 2 * cS j + 1729 := rfl
    obtain ⟨a, ea, h⟩ := g_T hA h₀ C₁ hj a' (by omega)
    have h₁ := smallLifts_all hA h₀ (j + 1) hj a ((Nat.mul_le_mul_left _ (by omega)).trans hal) (by omega)
    have h₂ := ih (Nat.le_of_lt hj) a ((Nat.mul_le_mul_left _ (by omega)).trans (e ▸ hal)) (by omega)
    obtain ⟨c, ec, hc⟩ := h (cS (j + 1)) (by omega)
    exact ec ▸ hc h₁ (h₂.mono (by omega))

theorem sizedLifts_unif (hA : d.HeightLaws C) (h₀ : 10 ≤ C₀) (C₁ : ℝ) [Bd C₁] (hal : 17 * 1755 ^ n ≤ K.al)
    {c : ℕ} (hc : 1729 * 2 ^ n ≤ c) (hbe : c ≤ K.be) : ∀ᶠ s : Sc in adm, ∀ j : Fin n,
    ∀ (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) (z : ℝ), 10 * s.Del n C₀ ≤ z → z ≤ C₁ * s.J →
      AbcNumberFields.LiftsT.AtSize d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z ((AbcNumberFields.LiftsT.er s) 5) ((AbcNumberFields.LiftsT.slope s) * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  refine eventually_all.2 fun j => ?_
  have h₁ : 1755 ^ ((j : ℕ) + 1) ≤ 1755 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₂ : 2 ^ ((j : ℕ) + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) j.2
  have h₃ := cS_add ((j : ℕ) + 1)
  exact (sizedLifts_all hA h₀ C₁ (j + 1) j.2 5 (by omega) (by omega)).mono (by omega)
end Levels

open Classical in
def LiftsAt {A : Arith} (d : Degree A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), Jets (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J t : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, t ^ b / 2 ≤ l ∧ l ≤ t ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi (t⁻¹ ^ 2) l ≤ lo (t⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        Jets (p := p) (A.res p) n (t⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').CurveNorms ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : NameSampleSpace → ℤ), C * t ≤ z → z ≤ C₁ * J → HasSize J z L →
        ∃ (y : A.M.F) (bad : Finset ℕ), A.Fin' y ∧ y.mean = 0 ∧
          y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √t) * (j + 1) * lo (t⁻¹ ^ 2) l * wd (t⁻¹ ^ 2) * z +
            t ^ C ∧
          (bad.card : ℝ) ≤ t⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ bad → ∀ (E : NameSampleSpace → ZMod ((p : ℕ) ^ n)) (I : Finset Name), Unif E →
            Var.IsVariableOn (Setoid.ker E) I → Var.IsVariableOn (Setoid.ker L) I →
            nameCountingProb I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.reduceFiltration p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * t⁻¹ ^ 5

theorem liftsAt {A : Arith} (d : Degree A) {C : ℝ} (h : d.HeightLaws C) {n C₀ m b c : ℕ} {C₁ J t : ℝ} (h₀ : 10 ≤ C₀)
    (mn : n ≤ m) (mC₀ : C₀ ≤ m) (mC₁ : C₁ ≤ m) (mC : C ≤ m) (hb : 17 * 1755 ^ n + m + 5 ≤ b)
    (hc : 1729 * 2 ^ n ≤ c)
    (hT : 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ t) (hsmall : t ^ (b * c) ≤ J) (hlog : Real.log J ≤ t) :
    LiftsAt d (fun p _ _ _ 𝒥 => HasExact (p := p) 𝒥) n C₀ C₁ b
      (max (b * c) (10 * ((n + 4) * C₀ + 21))) J t := by
  have two : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  let K : LiftLevelAtScale := ⟨m, b - 1, c, t, by omega, by omega⟩
  have : Bd (n : ℝ) := ⟨Nat.cast_le.2 mn⟩
  have : Bd (C₀ : ℝ) := ⟨Nat.cast_le.2 mC₀⟩
  have : Bd C₁ := ⟨mC₁⟩
  have : Bd C := ⟨mC⟩
  have all := eventually_adm.1 ((sizedLifts_unif (n := n) h h₀ C₁ (show _ ≤ b - 1 by omega) hc le_rfl).and
    ((ev_Del n (C₀ := C₀) (by omega)).and (ev_pos.and (ev_J 2 1 (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega))))))
  have seven : (7 : ℝ) ≤ t := (T_num (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have hJ : (7 : ℝ) ≤ J :=
    seven.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans hsmall)
  have ok : ∀ l : ℝ, t ^ b / 2 ≤ l → l ≤ t ^ b → LiftLevelAtScale.IsScaleAtFixedLevel ⟨J, l⟩ := fun l hl hl' => by
    have hpow : t ^ (b - 1) ≤ l :=
      calc t ^ (b - 1) = t ^ (b - 1) * 2 / 2 := by ring
        _ ≤ t ^ (b - 1) * t / 2 := by gcongr; linarith
        _ = t ^ b / 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ l := hl
    refine ⟨hT, hpow, ?_, hlog⟩
    calc l ^ c ≤ (t ^ b) ^ c := pow_le_pow_left₀ (le_trans (by positivity) hpow) hl' c
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  clear all ok hT hsmall seven
  have e_t : ∀ s : Sc, tt s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have hη' : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    exists_jets_hasExact (p := p) (A.res p) n _ Λ hη hη' (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hJ.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.Del ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, bad, hbad, hgood⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, bad, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, hbad, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 : (l : ℝ) ^ c ≤ t ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [AbcNumberFields.LiftsT.slope, AbcNumberFields.LiftsT.eta, e_t]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hdep : DependsOn (fun ω => E ω ≠ rs _ L ω) (I : Set Name) := fun ω ω' hω => by
      simp only [rs, dependsOn_iff_on.2 hI hω, dependsOn_iff_on.2 hI' hω]
    have := hgood ⟨p, h₁, h₂⟩ hp E ⟨hE, (prob_eq_probOn hdep).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [AbcNumberFields.LiftsT.er, e_t]; linarith)

end AbcNumberFields.LiftsT
