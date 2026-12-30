module
public import AbcConjecture.NumberFields.TorusDescent.ChartAlgebra

@[expose] public section

noncomputable section
namespace AbcNumberFields.TorusTowers
open MvPolynomial NumberField AbcFoundations.WittJets.WittPolynomials AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities

theorem hasRelation_mono {σ : Type} {e e' : ℕ} {h h' : ℝ} {t : σ → ℚ} (H : HasRelation e h t) (he : e ≤ e') (hh : h ≤ h') :
    HasRelation e' h' t :=
  let ⟨P, h₁, h₂, h₃, h₄⟩ := H
  ⟨P, h₁, h₂.trans he, fun a => (h₃ a).trans hh, h₄⟩

theorem Represents.eq_quot {Φ : Type} {v : Φ → ℚ} {b : Bool} {μ : Option (Φ × (Bool × Bool → ℤ))} {y : ℚ × ℚ × ℤ × ℤ}
    (h : Represents v b μ y) (u : Bool × Bool → ℚˣ) (h₀ : y.2.1 ≠ 0) : μ.elim 0 (monoVal v u) = quot u b y := by
  refine mul_left_cancel₀ h₀ ((h.spec u).trans ?_)
  rw [quot, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h₀, mul_assoc]
  simp

theorem Chart.den_ne_zero {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' W : ℕ} {κ : Chart σ s s' r}
    {z : Columns (σ ⊕ Fin r) s s' r' ℚ} (h : κ.Regular z W) (hx : ∀ l, z.x l ≠ 0) : ∀ i, (κ.entry z i).2.1 ≠ 0 := by
  rintro ((((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j))
  exacts [one_ne_zero, one_ne_zero, hx l, one_ne_zero, (h.2.2 _).ne_zero, h.2.1.ne_zero, (h.2.2 _).ne_zero, one_ne_zero,
    mul_ne_zero (by split_ifs <;> positivity) (h.2.2 _).ne_zero]

theorem exists_gainOrder {r K k l y : ℕ} (hr : 0 < r) (hK : r ≤ K) (hk : 0 < k) (hl : 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l) :
    ∃ l', l' + (r - 1) * (l + 10 * K + 10 + 1) = r * (l - y - 4) ∧ l' ≤ l + 10 * K + 10 ∧
      2 * k * (K * (l + 10 * K + 10 - l') + 4 * (K + 1) ^ 2) ≤ l' ∧ 10 * K + 10 ≤ l := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨T, hT⟩ : ∃ T, T = (K + 1) * (y + K + 1) := ⟨_, rfl⟩
  have h₁ : r * (y + 10 * K + 15) + (y + 10 * K + 15) ≤ 15 * T :=
    (Nat.succ_mul _ _).ge.trans ((Nat.mul_le_mul (by omega : _ ≤ K + 1) (by omega : _ ≤ 15 * (y + K + 1))).trans_eq
      (by rw [hT]; ring))
  have h₂ : 100 * (k * ((K + 1) * T)) ≤ l := le_of_eq_of_le (by rw [hT]; ring) hl
  have h₃ : T ≤ k * ((K + 1) * T) := (Nat.le_mul_of_pos_left _ K.succ_pos).trans (Nat.le_mul_of_pos_left _ hk)
  have h₄ : (K + 1) ^ 2 ≤ (K + 1) * T := by
    rw [sq, hT]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (by omega : r * (y + 10 * K + 15) + (y + 4) ≤ l)
  refine ⟨t, ?_, by omega, ?_, by omega⟩
  · rw [show r * (y + 10 * K + 15) + (y + 4) + t - y - 4 = r * (y + 10 * K + 15) + t by omega, Nat.succ_sub_one,
      Nat.succ_eq_add_one]
    ring
  · have h₅ : K * (r * (y + 10 * K + 15) + (y + 4) + t + 10 * K + 10 - t) ≤ (K + 1) * (15 * T) :=
      Nat.mul_le_mul K.le_succ (by omega)
    refine (Nat.mul_le_mul_left _ (by linarith : _ ≤ 19 * ((K + 1) * T))).trans ?_
    linarith

theorem torusInequalityOf_holds : TorusInequalityOf := by
  classical
  rintro laws hCh hSec a G G' ⟨fair, up⟩ hM hF σ _ _ r 𝓛 K k δ l y g Q x V A J Λ hr hs hk hK hδ hy hl ha hg hAt
    ⟨γ', _, c', r', ν, cγ, hc', hr', hq, hN⟩ hJ hH hgain
  obtain ⟨mono, pw, add, -⟩ := (laws a).2.2 G fair
  obtain ⟨l', e₁, e₂, e₃, e₄⟩ := exists_gainOrder hr (by omega : r ≤ K) hk hl
  have lt : l < 2 ^ l := Nat.lt_two_pow_self
  rw [pow_succ] at ha
  have sec := fun γ Φ ψ 𝓜 𝒩 j I => hSec σ γ Φ ψ (Fintype.card σ) r r' K δ l y l' 𝓛 𝓜 𝒩 j I hr hK hy e₁
  have DW : l + 10 * K + 10 ≤ K * 2 ^ l * (l + 10 * K + 10) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have Wa : K * 2 ^ l * (l + 10 * K + 10) ≤ a ^ 3 := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  generalize K * 2 ^ l * (l + 10 * K + 10) = W at sec DW Wa
  generalize l + 10 * K + 10 = D at sec DW e₂ e₃
  have pa : ∀ e ≤ 100, a ^ e ≤ G^[1] g := fun e he => pw 0 g a e (by omega) (he.trans (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))
  have K1 : K ≤ G^[1] g := le_trans (by rw [pow_one]; omega) (pa 1 (by norm_num))
  have W1 : W ≤ G^[1] g := Wa.trans (pa 3 (by norm_num))
  have n₁ : _ ≤ G^[2] g := (add 1 g K W K1 W1).1
  have n₂ : _ ≤ G^[2] g := (add 1 g (G g) K le_rfl K1).1
  have n₃ : _ ≤ G^[2] g := (add 1 g W W W1 W1).1
  have n₄ : _ ≤ G^[3] g := (add 2 g ((W + 1) ^ 2) (K + 1) (by nlinarith) (by omega)).1
  have n₅ : G (G^[2] g) = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have n₆ : _ ≤ G^[4] g := (add 3 g _ _ le_rfl le_rfl).1
  have n₇ : G^[4] g ≤ G' g := (mono 4 9 g g (by norm_num) le_rfl).trans (up g)
  have n₈ : G^[2] g ≤ G^[3] g := mono 2 3 g g (by norm_num) le_rfl
  clear mono pw add pa up
  generalize G^[2] g = g₂ at *
  generalize G^[3] g = g₃ at *
  have Λ0 : 0 ≤ Λ := by
    obtain ⟨-, -, m₀, m₁, -, -, h, -⟩ := hN
    exact le_trans (by exact_mod_cast Real.log_natCast_nonneg (m₀ * m₁)) h
  have H1 : 1 + Λ ≤ 𝓛.height + Λ := add_le_add (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))) le_rfl
  have big : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (𝓛.height + Λ) ≤ J := fun t h => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hJ
    exact_mod_cast h.trans ((Nat.mul_le_mul_left _ (Nat.lt_pow_self (by omega : 1 < Q + 2)).le).trans
      ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))))
  have Q1 : Q + 2 ≤ (Q + 2) ^ g₃ := Nat.le_self_pow (by omega) _
  have HJ : 𝓛.height + Λ ≤ J := by simpa using big 1 (Nat.mul_pos (by omega) (by omega))
  have J0 : 0 ≤ J := by linarith
  obtain ⟨u, κ₀, κ₁, u₁, u₂, u₃, u₄, u₅⟩ := hCh σ r r' _ K k D W l' 𝓛 (Fintype.equivFin σ).symm x V A ν J Λ hr hK hk e₂ DW e₃
    hAt hN ((mul_le_mul_of_nonneg_left H1 (Nat.cast_nonneg _)).trans
      (big _ (le_trans (by rw [mul_assoc, mul_comm (K + 1)]; omega) (Nat.le_mul_of_pos_left _ (by omega))))) hH hgain
  rcases hM σ γ' _ r r' δ g D W l' 𝓛 (Fintype.equivFin σ).symm c' x V A ν Λ hs (by omega) hr' e₂ DW Wa hg cγ hc' hδ hAt hN hq
    with h | ⟨γ, Φ, ψ, _, _, _, 𝓜, I, c, j, 𝒩, ϑ, v, val, size, sat, hc, fit, pt, hv, hz, all⟩
  · refine hasRelation_mono h (by omega) ((le_div_iff₀' (by positivity)).2 ?_)
    have := big ((Q + 1) * G g) (Nat.mul_le_mul (by omega) (by omega))
    push_cast at this
    linarith
  choose f₀ hf₀ using fun w => all _ (u₂ _ (.inl ⟨w, rfl⟩))
  choose f₁ hf₁ using fun w => all _ (u₂ _ (.inr ⟨w, rfl⟩))
  obtain ⟨-, -, rep⟩ := fit ℚ c _ ϑ v sat pt
  rw [hz] at rep
  have ent := fun f i => ((rep f).2.2 i).eq_quot u (Chart.den_ne_zero (rep f).1 hAt.ne_zero i)
  have gain := fun f => (rep f).2.1.eq_quot u (pow_ne_zero _ ((rep f).1.2.2 _).ne_zero)
  have le : G g ≤ g₂ := by omega
  have bd : ∀ {ι : Type} {P : MvPolynomial ι ℤ}, Bounded (G g) P → Bounded g₂ P := fun h =>
    ⟨h.1.trans le, h.2.trans (Nat.pow_le_pow_right two_pos le)⟩
  have deg : ∀ {p : ℕ} [Fact p.Prime] {ι : Type} {P : O (AbcFoundations.JetTheory.Kb p) fun _ : ι => 2 ^ l + 1},
      P ∈ weightedDegreeLE p _ _ 1 (20 * K * W : ℕ) → P ∈ weightedDegreeLE p _ _ 1 g₂ := fun h =>
    mem_dLe.2 fun b hb => (mem_dLe.1 h b hb).trans (Nat.cast_le.2 (by linarith))
  obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆, v₇⟩ := val
  have cs : 𝓛.s ≤ Fintype.card σ := (Fintype.card_fin _).ge.trans (Fintype.card_le_of_embedding 𝓛.e)
  refine hasRelation_mono (hF γ Φ _ ψ _ _ 𝓜 I 𝒩.classes (2 ^ l + 1) g₂ Q ⟨v₁, v₂, v₃.trans le, bd v₄,
    ⟨v₅.1.trans le, fun i => bd (v₅.2 i)⟩, fun f => ⟨(v₆ f).1.trans le, fun i => bd ((v₆ f).2 i)⟩, fun b => bd (v₇ b)⟩
    ⟨size.1.trans le, fun f i => ⟨(size.2 f i).1.trans le, fun b μ h => ((size.2 f i).2 b μ h).trans le⟩⟩ hs (Nat.succ_pos _)
    (fun p _ hp c hc Ω _ _ T Θ v h₁ h₂ => ?_) ℚ (by rw [Module.finrank_self]; omega) J c _ ϑ v u f₀ f₁ ?_ (fun i => ?_) sat pt
    (fun f => (hv f).trans ?_) (fun b => (u₁ b).trans (mul_le_mul_of_nonneg_right ?_ J0)) (fun w i => ?_) (fun w i => ?_) ?_)
    (by omega) le_rfl
  · obtain ⟨P, P₁, P₂, P₃⟩ := sec γ Φ ψ 𝓜 𝒩 j I fit p (by omega) c hc Ω T Θ v h₁ h₂
    exact ⟨P, deg P₁, P₂, fun f => let ⟨R, R₁, R₂⟩ := P₃ f; ⟨R, deg R₁, R₂⟩⟩
  · have := big ((Q + 2) ^ g₃) (Nat.le_mul_of_pos_right _ (by omega))
    rw [n₅, discr_rat, Int.cast_one, abs_one, Real.log_one]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans this
  · have := big ((Q + 2) ^ g₃ * G g) (Nat.mul_le_mul_left _ (by omega))
    rw [n₅]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (hc i) (by positivity)).trans (by rwa [← mul_assoc])
  · have h₁ : ∑ l, AbcVojtaHyperbolicity.ht (x l) ≤ K * J := by simpa [AbcVojtaHyperbolicity.ht] using hH
    have h₂ : (G g * (K + 1) : ℝ) ≤ g₂ := by exact_mod_cast (by linarith : G g * (K + 1) ≤ g₂)
    linarith [mul_le_mul_of_nonneg_left (add_le_add HJ h₁) (Nat.cast_nonneg (α := ℝ) (G g)), mul_le_mul_of_nonneg_right h₂ J0]
  · exact_mod_cast (by omega : 4 * K + 1 ≤ g₂)
  · exact (congrArg w (ent _ i)).trans_le (hf₀ w ▸ u₃ w i)
  · exact (congrArg w (ent _ i)).trans_le (hf₁ w ▸ u₄ w i)
  · have e : ∀ f, 𝒩.classes.gain v u f = _ := gain
    have h : J ≤ orderSum (𝒩.classes.gain v u) f₀ f₁ := by simpa only [orderSum, e, hf₀, hf₁] using u₅
    exact h.trans (le_mul_of_one_le_left (J0.trans h) (Nat.one_le_cast.2 (by omega)))

end AbcNumberFields.TorusTowers
