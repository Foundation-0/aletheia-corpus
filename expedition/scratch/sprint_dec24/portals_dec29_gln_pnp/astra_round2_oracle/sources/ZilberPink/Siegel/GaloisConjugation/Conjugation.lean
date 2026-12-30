import ZilberPink.Siegel.GaloisConjugation.Basic

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace P1

theorem lie_eq {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) (r : Module.finrank ℚ 𝔪 ≤ Module.finrank ℚ 𝔩) : 𝔩 = 𝔪 :=
  LieSubalgebra.toSubmodule_injective
    (Submodule.eq_of_le_of_finrank_le (S₁ := 𝔩.toSubmodule) (S₂ := 𝔪.toSubmodule) h r)
theorem lie_rank {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : Module.finrank ℚ 𝔩 ≤ Module.finrank ℚ 𝔪 :=
  Submodule.finrank_mono (s := 𝔩.toSubmodule) (t := 𝔪.toSubmodule) h
theorem weaklySpecial_mono {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) (τ : Pt g) : ws 𝔩 τ ⊆ ws 𝔪 τ :=
  fun _ a => ⟨a.1, Submodule.span_mono (Set.image_mono h) a.2⟩
theorem mark_inv (c0 : C0) {ρ : ℂ ≃+* ℂ} {a b : Pt g} {u : ℕ → Mat g ℤ} (m : Mark ρ a b u) :
    ∀ N, 0 < N → ∃ v, Cong N (u N * v) 1 :=
  let ⟨u', _, h⟩ := (c0 g ρ a b u m).1
  fun N hN => ⟨u' N, (h N hN).2.1⟩
theorem carry_rank (c0 : C0) (c3 : C3) {ρ : ℂ ≃+* ℂ} {a b : Pt g} {u : ℕ → Mat g ℤ} (m : Mark ρ a b u)
    {𝔩 𝔩' : Lie g} (c : Carry u 𝔩' 𝔩) : Module.finrank ℚ 𝔩' ≤ Module.finrank ℚ 𝔩 :=
  (c3 g u m.coh (mark_inv c0 m) 𝔩'.toSubmodule 𝔩.toSubmodule c).1
theorem cong_of_dvd_of_marks {ρ : ℂ ≃+* ℂ} {a b x y : Pt g} {u v : ℕ → Mat g ℤ} (m : Mark ρ a b u) (mv : Mark ρ x y v)
    {N N' : ℕ} (h0 : 0 < N') (d : N ∣ N') (c : Cong N' (v N') (u N')) : Cong N (v N) (u N) :=
  cong_trans (mv.coh N N' h0 d) (cong_trans (cong_dvd d c) (cong_symm (m.coh N N' h0 d)))

theorem same (h2 : L2) (h9 : L9) (h10 : TightHullExists) (h12 : LieTransportOfStructure) (fk : TranslatesLocallyFinite) {𝔩 𝔪 : Lie g} {τ x : Pt g}
    {Γ : Subgroup (Sp g)} (ht : Tight 𝔩 τ) (hm : Nor 𝔪 x) (s : ws 𝔩 τ ⊆ orb Γ (ws 𝔪 x))
    (r : Module.finrank ℚ 𝔪 ≤ Module.finrank ℚ 𝔩) : ∃ γ ∈ Γ, IsConjugateLieAlgebra (toQ γ.1) 𝔪 𝔩 ∧
      act γ.1 '' ws 𝔪 x = ws 𝔩 τ ∧ Module.finrank ℚ 𝔩 = Module.finrank ℚ 𝔪 := by
  obtain ⟨γ, hγ, h⟩ := ((fk g 𝔪 x hm).2 Γ).2 𝔩 τ ht.1 s
  obtain ⟨𝔪', c, r', h'⟩ := move h2 h12 γ 𝔪
  obtain ⟨n, -, e, -⟩ := h' x hm.1
  rw [e] at h
  have : 𝔩 = 𝔪' := lie_eq (((h10 g 𝔩 τ).2 ht).2.2 𝔪' _ (n hm) h) (r'.le.trans r)
  subst this
  exact ⟨γ, hγ, c, e.trans ((h9 g 𝔩 _ (n hm)).2.1 τ (h (h9 g 𝔩 τ ht.1).1)).2.1.symm, r'⟩

theorem c7 (h2 : L2) (h9 : L9) (h10 : TightHullExists) (h12 : LieTransportOfStructure) (fk : TranslatesLocallyFinite) (alg : WeaklySpecialAlgebraicity) (c0 : C0) (c1 : C1) (c3 : C3)
    (c4 : C4) (c6 : C6) (tr : F.ZeroSetTransport) : C7 := by
  intro g M σ τ τ' u 𝔩 tw fp mk ht
  obtain ⟨𝒯, l⟩ := tw.2 M tw.1 dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by have := tw.1; positivity
  obtain ⟨u', mk', hu'⟩ := (c0 g σ τ τ' u mk).1
  have fl : flip (MarkedCongruent σ.symm u' (2 * M ^ 2)) = MarkedCongruent σ u (2 * M ^ 2) := by
    funext a b; exact propext ((hu' _ p0).2.2 a b).symm
  obtain ⟨𝔩₁, x₁, y₁, u₁, t₁, -, m₁, k₁, s₁⟩ := c6 g M σ.symm τ' τ u' 𝔩 τ tw fp mk' ht
  obtain ⟨𝔩₂, x₂, y₂, u₂, t₂, -, m₂, k₂, s₂⟩ := c6 g M σ τ τ' u 𝔩₁ x₁ tw fp mk t₁
  rw [fl] at s₁
  have co := tr _ _ _ _ (c1 g σ τ τ' u M _ mk p0 dvd_rfl)
  have hZ := (alg g M 𝒯 l).1 𝔩 τ ht.1
  have hZ₁ := (alg g M 𝒯 l).1 𝔩₁ x₁ t₁.1
  have s₀ : orb (stab g M) (ws 𝔩 τ) ⊆ F.img (flip (MarkedCongruent σ u (2 * M ^ 2))) (orb (stab g M) (ws 𝔩₁ x₁)) := by
    intro p hp
    rw [← (co.2 _ hZ.1.1).2.2.1] at hp
    obtain ⟨q, hq, r⟩ := hp
    exact ⟨q, s₁ hq, r⟩
  have r₁ := carry_rank c0 c3 m₁ k₁
  have r₂ := carry_rank c0 c3 m₂ k₂
  obtain ⟨γ, hγ, -, e, r⟩ := same h2 h9 h10 h12 fk ht t₂.1 (((sub_orb h2 _ _).trans s₀).trans s₂) (r₂.trans r₁)
  rw [← orb_img h2 hγ (weaklySpecial_subset_siegel 𝔩₂ x₂), e] at s₂
  have ch := ((tr _ _ _ _ co.1).2 _ hZ₁.1.1).2.2.2.2
  rw [← Set.Subset.antisymm s₀ s₂] at ch
  have em : md 𝔩₁ x₁ = md 𝔩 τ := by
    rw [← hZ.2, ← hZ₁.2]; exact congrArg sSup ch.symm
  obtain ⟨δ, -, hδ, into⟩ := c4 g M σ τ τ' u 𝔩₁ x₁ (ws 𝔩 τ) tw mk t₁.1 (h9 g 𝔩 τ ht.1).1
    (fun M' a b => let ⟨𝒯', l'⟩ := tw.2 M' a b; (alg g M' 𝒯' l').2 𝔩 τ ht.1)
    fun p hp => s₀ (sub_orb h2 _ _ hp)
  obtain ⟨𝔩', -, r', h'⟩ := move h2 h12 δ 𝔩₁
  obtain ⟨-, t, e', d⟩ := h' x₁ t₁.1.1
  rw [e'] at hδ into
  obtain ⟨-, e₂, d₂⟩ := (h9 g 𝔩' _ (t t₁).1).2.1 τ' hδ
  exact ⟨𝔩', ((h10 g 𝔩' _).2 (t t₁)).1 τ' hδ, by omega, by omega, e₂ ▸ into⟩

theorem c8 (h2 : L2) (h9 : L9) (h10 : TightHullExists) (h12 : LieTransportOfStructure) (fk : TranslatesLocallyFinite) (c0 : C0) (c2 : C2) (c3 : C3) (c6 : C6) :
    C8 := by
  intro g M σ τ τ' u 𝔩 𝔩' tw fp mk ht ht' rk into
  have p0 : 0 < 2 * M ^ 2 := by have := tw.1; positivity
  have hX' := weaklySpecial_subset_siegel 𝔩' τ'
  constructor
  · obtain ⟨𝔪, x'', x, u₂, t₂, gen, m₂, k₂, s₂⟩ := c6 g M σ τ τ' u 𝔩' τ' tw fp mk ht'
    obtain ⟨γ, -, cj, e, -⟩ := same h2 h9 h10 h12 fk ht t₂.1 (Γ := stab g M)
      (fun p hp => let ⟨q, hq, r⟩ := into _ p0 p hp; s₂ ⟨q, sub_orb h2 _ _ hq, r⟩)
      ((carry_rank c0 c3 m₂ k₂).trans rk.le)
    intro N hN A hA
    obtain ⟨q, hq, u₁, m₁, c₁⟩ := into N hN (act γ.1 x'') (e ▸ ⟨x'', (h9 g 𝔪 x'' t₂.1).1, rfl⟩)
    obtain ⟨β, rfl, cβ⟩ := (c0 g σ x'' x u₂ m₂).2 γ q u₁ m₁
    have cb := (c2 g 𝔩' τ' β ht' (gen.2 β hq)).1
    have eA : γ.1 * ((γ⁻¹).1 * A * γ.1) * (γ⁻¹).1 = A := by
      rw [← mul_assoc, ← mul_assoc, symplectic_val_mul_inv₂, one_mul, mul_assoc, symplectic_val_mul_inv₂, mul_one]
    obtain ⟨B, hB, cB⟩ := k₂ N hN ((γ⁻¹).1 * A * γ.1) ((cj _).2 (by
      rw [toQ_inv, ← toQ_mul, ← toQ_mul, eA]; exact hA))
    refine ⟨β.1 * B * (β⁻¹).1, ?_, ?_⟩
    · have := (cb _).1 hB
      rwa [toQ_inv, ← toQ_mul, ← toQ_mul] at this
    · have e1 := cong_iff.1 c₁
      have e2 := cong_iff.1 (cβ N hN)
      have e3 := cong_iff.1 cB
      have e4 := congrArg (rd N) (symplectic_val_mul_inv₂ γ)
      have e5 := congrArg (rd N) (symplectic_inv_mul_val β)
      have e6 := congrArg (rd N) eA
      rw [cong_iff]
      simp only [map_mul, map_one] at *
      rw [e1] at e2
      generalize rd N (γ⁻¹).1 * rd N A * rd N γ.1 = A' at *
      calc rd N (u N) * rd N A = rd N (u N) * rd N γ.1 * A' * rd N (γ⁻¹).1 := by
            rw [← e6]; simp only [mul_assoc]
        _ = rd N β.1 * (rd N (u₂ N) * A') * rd N (γ⁻¹).1 := by rw [e2]; simp only [mul_assoc]
        _ = rd N β.1 * rd N B * (rd N (β⁻¹).1 * rd N β.1) * rd N (u₂ N) * rd N (γ⁻¹).1 := by
            rw [e3, e5]; simp only [mul_assoc, one_mul, mul_one]
        _ = rd N β.1 * rd N B * rd N (β⁻¹).1 * (rd N β.1 * rd N (u₂ N)) * rd N (γ⁻¹).1 := by
            simp only [mul_assoc]
        _ = _ := by rw [← e2]; simp only [mul_assoc, e4, mul_one]
  · intro τ₁ h₁
    obtain ⟨q₀, -, u₀, m₀, -⟩ := into 1 one_pos τ₁ h₁
    obtain ⟨Y, -, h⟩ := pigeon ((fk g 𝔩' τ' ht'.1).1 {q₀} (Set.singleton_subset_iff.2 m₀.tgt) isCompact_singleton)
      (fun Y n => ∃ β : Sp g, act (β⁻¹).1 '' ws 𝔩' τ' = Y ∧ ∃ q ∈ ws 𝔩' τ', ∃ v, Mark σ τ₁ q v ∧
        (∀ K, 0 < K → Cong K (v K) (β.1 * u₀ K)) ∧ Cong n (v n) (u n))
      (fun Y n n' a b ⟨β, e, q, hq, v, mv, c, d⟩ => ⟨β, e, q, hq, v, mv, c, cong_of_dvd_of_marks mk mv a b d⟩)
      (fun n hn => by
        obtain ⟨q, hq, v, mv, c⟩ := into n hn τ₁ h₁
        obtain ⟨β, e, cβ⟩ := (c0 g σ τ₁ q₀ u₀ m₀).2 1 q v (by rwa [act_one h2])
        refine ⟨_, ⟨⟨β⁻¹, rfl⟩, q₀, ⟨q, hq, by rw [e, inv_act h2 _ m₀.tgt]⟩, rfl⟩, β, rfl, q, hq, v, mv,
          fun K hK => ?_, c⟩
        have := cβ K hK
        rwa [show v K * (1 : Sp g).1 = v K from mul_one _] at this)
    obtain ⟨β, e, q, hq, v, mv, c, d⟩ := h 4 (by norm_num)
    refine ⟨q, hq, v, mv, fun N hN => ?_⟩
    have p4 : 0 < 4 * N := by omega
    obtain ⟨β', e', q', -, v', mv', c', d'⟩ := h (4 * N) p4
    have key : ∀ K, 0 < K → K ∣ 4 * N → Cong K (v K) ((β * β'⁻¹).1 * u K) := fun K hK hd => by
      refine cong_trans (c K hK) ?_
      have := cong_mul (cong_refl K (β * β'⁻¹).1) (cong_trans (cong_symm (c' K hK)) (cong_of_dvd_of_marks mk mv' p4 hd d'))
      rwa [← mul_assoc, show (β * β'⁻¹).1 * β'.1 = β.1 from congrArg Subtype.val (inv_mul_cancel_right β β')] at this
    refine ⟨β * β'⁻¹, ?_, ?_, key N hN (Dvd.intro_left 4 rfl)⟩
    · obtain ⟨w, hw⟩ := mark_inv c0 mk 4 (by norm_num)
      have a := cong_mul (cong_trans (cong_symm d) (key 4 (by norm_num) (Dvd.intro N rfl))) (cong_refl 4 w)
      have b := cong_mul (cong_refl 4 (β * β'⁻¹).1) hw
      rw [mul_one, ← mul_assoc] at b
      exact cong_trans (cong_symm b) (cong_trans (cong_symm a) hw)
    · have := img_inv h2 hX' e
      rw [inv_inv] at this
      rw [img_mul h2 _ _ hX', e', this]

theorem conj : ConjugateOfParts := by
  intro lv fp h4 h9 h10 h11 h15 h16 c0 c3 c7 c8 c9 g
  obtain ⟨M₀, p₀, l₀⟩ := lv g
  obtain ⟨M₁, p₁, l₁⟩ := fp g
  have tw : MultiplesGoodLevels g (M₀ * M₁) := ⟨Nat.mul_pos p₀ p₁, fun M' a b => l₀ M' a ((Dvd.intro M₁ rfl).trans b)⟩
  have fp' : FixedPartAt g (M₀ * M₁) := l₁ _ tw.1 (Dvd.intro_left M₀ rfl)
  have adm : ∀ τ ∈ siegel g, Adm (mt τ) τ := fun τ h => ((h4 g).2.2.2.2 τ h).1
  have half : ∀ σ (τ τ' : Pt g) u, Mark σ τ τ' u → ∃ 𝔩₀ 𝔩₀' 𝔥 : Lie g, Nor 𝔩₀ τ ∧ ws 𝔩₀ τ = ws (mt τ) τ ∧
      Tight 𝔩₀' τ' ∧ Carry u 𝔩₀ 𝔩₀' ∧ Adm 𝔥 τ' ∧ ws 𝔩₀' τ' ⊆ ws 𝔥 τ' ∧ md 𝔥 τ' ≤ sd τ := by
    intro σ τ τ' u mk
    obtain ⟨n, dm, -⟩ := (h11 g τ).2.1 _ (adm τ mk.src)
    obtain ⟨𝔩₀, -, t, e, -⟩ := (h10 g _ τ).1 n
    obtain ⟨𝔩₀', t', r, d, into⟩ := c7 g _ σ τ τ' u 𝔩₀ tw fp' mk t
    obtain ⟨x, hx, cm⟩ := Set.Nonempty.of_closure ⟨τ, h15 g _ τ (adm τ mk.src)⟩
    obtain ⟨x', hx', v, mv, -⟩ := into 1 one_pos x (by rw [e, ← dm]; exact hx)
    obtain ⟨n', e', d'⟩ := (h9 g 𝔩₀' τ' t'.1).2.1 x' hx'
    obtain ⟨𝔥, a, s, -, d''⟩ := (h11 g x').2.2.1 𝔩₀' n'
    obtain ⟨nh, dh, -, ah, -⟩ := (h11 g x').2.1 𝔥 a
    rw [e'] at s
    have mem := s (h9 g 𝔩₀' τ' t'.1).1
    obtain ⟨-, e₂, d₂⟩ := (h9 g 𝔥 x' nh).2.1 τ' (dh ▸ mem)
    have z := (h16 g).2 x' (c9 g σ x x' v mv cm)
    have le : md 𝔩₀ τ ≤ sd τ := (((h9 g 𝔩₀ τ t.1).2.2.2.1 _ n).2 e.subset).1
    exact ⟨𝔩₀, 𝔩₀', 𝔥, t.1, e, t', (c8 g _ σ τ τ' u 𝔩₀ 𝔩₀' tw fp' mk t t' r into).1, (ah τ').1 mem,
      by rw [e₂, ← dh]; exact s, by omega⟩
  have le : ∀ σ (τ τ' : Pt g) u, Mark σ τ τ' u → sd τ' ≤ sd τ := fun σ τ τ' u mk =>
    let ⟨_, _, 𝔥, _, _, _, _, a, _, d⟩ := half σ τ τ' u mk
    ((h11 g τ').2.1 𝔥 a).2.2.2.2.1.trans d
  intro σ τ τ' u mk
  obtain ⟨u', mk', -⟩ := (c0 g σ τ τ' u mk).1
  have es : sd τ' = sd τ := le_antisymm (le _ _ _ _ mk) (le _ _ _ _ mk')
  refine ⟨es, fun 𝔩 t => ?_⟩
  obtain ⟨𝔩', t', r, d, into⟩ := c7 g _ σ τ τ' u 𝔩 tw fp' mk t
  obtain ⟨k, last⟩ := c8 g _ σ τ τ' u 𝔩 𝔩' tw fp' mk t t' r into
  refine ⟨𝔩', t', k, r, d, fun hl => ?_, last⟩
  obtain ⟨𝔩₀, 𝔩₀', 𝔥, n₀, e₀, t₀, k₀, a, s, dh⟩ := half σ τ τ' u mk
  have n' := ((h11 g τ').2.1 _ (adm τ' mk.tgt)).1
  have e₁ : ws (mt τ') τ' = ws 𝔥 τ' :=
    (((h9 g _ τ' n').2.2.2.1 𝔥 ((h11 g τ').2.1 𝔥 a).1).2
      (weaklySpecial_mono (((h4 g).2.2.2.2 τ' mk.tgt).2 𝔥 a.2.2) τ')).2 (dh.trans es.ge)
  have l1 : 𝔩₀' ≤ mt τ' := ((h10 g 𝔩₀' τ').2 t₀).2.2 _ τ' n' (e₁ ▸ s)
  have l2 : 𝔩 ≤ 𝔩₀ := ((h10 g 𝔩 τ).2 t).2.2 _ τ n₀ (e₀ ▸ weaklySpecial_mono hl τ)
  have k₁ : Carry u 𝔩 (𝔩' ⊓ 𝔩₀' : Lie g) :=
    (c3 g u mk.coh (mark_inv c0 mk) 𝔩.toSubmodule 𝔩'.toSubmodule k).2.1 𝔩₀'.toSubmodule
      fun N hN A hA => k₀ N hN A (l2 hA)
  have := lie_eq (inf_le_left : 𝔩' ⊓ 𝔩₀' ≤ 𝔩') (r.le.trans (carry_rank c0 c3 mk k₁))
  exact this ▸ inf_le_right.trans l1

end P1
end SiegelZilberPink
