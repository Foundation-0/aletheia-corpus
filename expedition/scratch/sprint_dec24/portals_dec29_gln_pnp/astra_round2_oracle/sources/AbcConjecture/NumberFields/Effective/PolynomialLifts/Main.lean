import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementRational
import AbcConjecture.NumberFields.Effective.PolynomialLifts.Sites
import AbcConjecture.NumberFields.Effective.PolynomialLifts.AllSizes
import AbcConjecture.NumberFields.Effective.PolynomialLifts.Statement

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.WittJets
open AbcNumberFields.LiftsT (LiftLevelAtScale tt eta er slope eventually_adm lift_mono T_num)

variable (num : PrimeNumbers) (zero : RoundZero) (succ : RoundSucc) (small : SmallOfRound)
include num zero succ small

section Levels
variable [K : LiftLevelAtScale] {A : Arith} {d : Degree A} {C : ℝ} {n : ℕ} [LiftsT.Bd (n : ℝ)] [LiftsT.Bd ((10 : ℕ) : ℝ)] [LiftsT.Bd C]
theorem smallOn (hA : d.HeightLaws C) (hn : 1 ≤ n) (hal : (108 * n + 72) * (n + 1) + 9 ≤ K.al) {j a c : ℕ} (hj : j ≤ n)
    (ha : a ≤ 9 * n + 5) (hc : 256 ≤ c) : SmallOn d (n := n) (C₀ := 10) (fun _ 𝒮 => ∀ p, FromLevels (𝒮 p)) j a c := by
  have hal' : (12 * (9 * n + 5) + 12) * (n + 1) + 9 ≤ K.al := by rwa [show 12 * (9 * n + 5) + 12 = 108 * n + 72 by ring]
  filter_upwards [eventually_adm.2 fun _ h => h, lift_mono ha hc, AbcNumberFields.LiftsT.ev_pos] with s hs m pos 𝒮 h𝒮 V hV sz
  have e : ((s.lN : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have adm : Admissible n (9 * n + 5) s := ⟨hn, by omega, hal', hs⟩
  have low : ∀ p, ∃ (D : Digits (𝒮 p).W) (L : Levels D (eta s) s.lN), ∀ j, (𝒮 p).T.G j = (L.G j).up n := fun p => by
    rw [e]; exact h𝒮 p
  choose D L link using low
  let T : TwoTowers (9 * n + 5) 𝒮 := ⟨D, L, fun p => (exists_levels (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → Round d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  obtain ⟨y, hy, hl⟩ := small T hA adm j hj (all j j le_rfl hj) V hV sz
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem sized_unif (hA : d.HeightLaws C) (hn : 1 ≤ n) (C₁ : ℝ) [LiftsT.Bd C₁] (hal : (108 * n + 72) * (n + 1) + 9 ≤ K.al)
    {c : ℕ} (hc : 530 + 224 * n ≤ c) (hbe : c ≤ K.be) : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ j : Fin n,
    ∀ 𝒮 : AbcNumberFields.LiftsT.Fam A n 10 s, (∀ p, FromLevels (𝒮 p)) → ∀ z : ℝ, 10 * s.Del n 10 ≤ z → z ≤ C₁ * s.J →
      AbcNumberFields.LiftsT.AtSize d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (er s 5) (slope s * ((j : ℕ) + 1 : ℕ) * z + s.lam ^ c) := by
  have big : 108 * n + 72 ≤ K.al := by nlinarith
  have all : ∀ j ≤ n, ∀ a, a + 9 * j ≤ 9 * n + 5 →
      SizedOn d (n := n) (C₀ := 10) (fun _ 𝒮 => ∀ p, FromLevels (𝒮 p)) C₁ j a (256 + 224 * j) := fun j => by
    induction j with
    | zero =>
      exact fun _ a _ => Filter.Eventually.mono
        ((AbcNumberFields.LiftsT.sizedLifts_zero hA le_rfl C₁ a).mono (Nat.zero_le _)) fun s h 𝒮 _ => h 𝒮
    | succ j ih =>
      intro hj a' ha
      obtain ⟨a, ea, h⟩ := sized_succ (𝒢 := fun _ 𝒮 => ∀ p, FromLevels (𝒮 p)) hA le_rfl C₁ hj a' (by omega)
      obtain ⟨c, ec, hc⟩ := h (256 + 224 * j) (by omega)
      rw [show 256 + 224 * (j + 1) = c by omega]
      exact hc (smallOn num zero succ small hA hn hal hj (by omega) (by omega)) (ih (by omega) a (by omega))
  refine eventually_all.2 fun j => ?_
  filter_upwards [all (j + 1) j.2 5 (by omega), lift_mono (le_refl 5) (show 256 + 224 * ((j : ℕ) + 1) ≤ c by omega)]
    with s H m 𝒮 h𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 h𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩
end Levels

theorem liftsAt {A : Arith} (d : Degree A) {C : ℝ} (h : d.HeightLaws C) {n m b c : ℕ} {C₁ J t : ℝ} (hn : 1 ≤ n)
    (mn : n ≤ m) (m10 : 10 ≤ m) (mC₁ : C₁ ≤ m) (mC : C ≤ m) (hb : (108 * n + 72) * (n + 1) + m + 10 ≤ b) (hc : 530 + 224 * n ≤ c)
    (hT : 10 ^ 6 * ((m : ℝ) + 1) ^ 3 ≤ t) (hsmall : t ^ (b * c) ≤ J) (hlog : Real.log J ≤ t) :
    AbcNumberFields.LiftsT.LiftsAt d (fun p _ _ _ 𝒥 => WittJets.HasExact (p := p) 𝒥) n 10 C₁ b
      (max (b * c) (10 * ((n + 4) * 10 + 21))) J t := by
  let K : LiftLevelAtScale := ⟨m, b - 1, c, t, by omega, by omega⟩
  have : LiftsT.Bd (n : ℝ) := ⟨Nat.cast_le.2 mn⟩
  have : LiftsT.Bd ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 m10⟩
  have : LiftsT.Bd C₁ := ⟨mC₁⟩
  have : LiftsT.Bd C := ⟨mC⟩
  have all := eventually_adm.1 ((sized_unif num zero succ small h hn C₁ (show _ ≤ b - 1 by omega) hc le_rfl).and
    ((AbcNumberFields.LiftsT.ev_Del n (C₀ := 10) (by omega)).and (AbcNumberFields.LiftsT.ev_pos.and (AbcNumberFields.LiftsT.ev_J 2 1 (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega))))))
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
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    exists_jets_fromLevels (p := p) (A.res p) n _ Λ hη hη' (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hJ.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hsz => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.Del ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * 10 + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  obtain ⟨y, hy, bad, hbad, hgood⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) (fun p => hL p.1 p.2.1 p.2.2 l) z hz₀ hz' L hsz
  refine ⟨y, bad, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, hbad, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 : (l : ℝ) ^ c ≤ t ^ max (b * c) (10 * ((n + 4) * 10 + 21)) :=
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

theorem polyLifts_of : PolyLifts := by
  intro A d h n J t hn hT hJ hlog
  have m₁ : n ≤ mW 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ mW 2000 n := le_max_right _ _
  have H := liftsAt num zero succ small d h (C₁ := 2) (b := liftOrder n) (c := heightOrder n) hn m₁ (by omega)
    (by exact_mod_cast (show 2 ≤ mW 2000 n by omega)) (by exact_mod_cast m₂) le_rfl le_rfl hT hJ hlog
  have e : 10 * ((n + 4) * 10 + 21) ≤ liftOrder n * heightOrder n :=
    le_trans (by unfold heightOrder; omega) (Nat.mul_le_mul_right _ (show 2 ≤ liftOrder n by unfold liftOrder; omega))
  rwa [max_eq_left e] at H

end AbcNumberFields.E.LiftsP
