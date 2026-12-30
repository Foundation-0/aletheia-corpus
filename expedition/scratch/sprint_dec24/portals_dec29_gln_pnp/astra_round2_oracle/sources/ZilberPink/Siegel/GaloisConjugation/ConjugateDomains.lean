import ZilberPink.Siegel.GaloisConjugation.Basic

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace P1

theorem c4 (h2 : L2) (h12 : LieTransportOfStructure) (fk : TranslatesLocallyFinite) (a2 : A2) (h4 : GaloisMarkingComposition) (t0 : ThetaCharacteristicShift) (alg : WeaklySpecialAlgebraicity) (c1 : C1)
    (tr : F.ZeroSetTransport) : C4 := by
  intro g M ρ x' x u 𝔩 τ₀ B ⟨hM, tw⟩ mk hn hx' irr hB
  have hX := weaklySpecial_subset_siegel 𝔩 τ₀
  have hBs : B ⊆ siegel g := fun τ' h => let ⟨_, _, _, m, _⟩ := hB τ' h; m.src
  obtain ⟨𝒯, l⟩ := tw M hM dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by positivity
  have R0 := tr _ _ _ _ (tr _ _ _ _ (c1 g ρ x' x u M _ mk p0 dvd_rfl)).1
  have Z0 := (R0.2 _ ((alg g M 𝒯 l).1 𝔩 τ₀ hn).1.1).2.1
  have stepA : ∀ n, 0 < n → ∃ Y ∈ {Y | ∃ γ ∈ stab g M, Y = act γ.1 '' ws 𝔩 τ₀ ∧ x ∈ Y},
      ∀ τ' ∈ B, ∃ τ ∈ Y, MarkedCongruent ρ u n τ' τ := by
    intro n hn0
    have hM' : 0 < M * n := Nat.mul_pos hM hn0
    obtain ⟨𝒯', l'⟩ := tw (M * n) hM' (Dvd.intro n rfl)
    have p1 : 0 < 2 * (M * n) ^ 2 := by positivity
    have co := c1 g ρ x' x u (M * n) _ mk p1 dvd_rfl
    have R1 := tr _ _ _ _ (tr _ _ _ _ co).1
    have cl : ∀ γ : Sp g, Closed (thForms (M * n)) (orb (stab g (M * n)) (act γ.1 '' ws 𝔩 τ₀)) := fun γ => by
      obtain ⟨𝔩', -, -, h⟩ := move h2 h12 γ 𝔩
      rw [(h τ₀ hn.1).2.2.1]
      exact ((alg g _ 𝒯' l').1 𝔩' _ ((h τ₀ hn.1).1 hn)).1.1
    have fin : {Z | ∃ γ ∈ stab g M, Z = orb (stab g (M * n)) (act γ.1 '' ws 𝔩 τ₀)}.Finite :=
      (fin_orb h2 _ (a2 g _ 𝒯' l').2.2.1 hX).subset fun Z ⟨γ, _, e⟩ => ⟨γ, e⟩
    obtain ⟨_, ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, hsub⟩ := irr_cover hBs ⟨x', hx'⟩ (irr _ hM' (Dvd.intro n rfl))
      (fin.image (F.img (flip (MarkedCongruent ρ u (2 * (M * n) ^ 2)))))
      (by rintro _ ⟨_, ⟨γ, -, rfl⟩, rfl⟩; exact (R1.2 _ (cl γ)).1)
      (by
        intro τ' hτ'
        obtain ⟨τ, hτ, r⟩ := hB τ' hτ'
        obtain ⟨τ₂, r₂⟩ := co.left τ' (hBs hτ')
        have r₃ : MarkedCongruent ρ u (2 * M ^ 2) τ' τ₂ := markedCongruent_of_dvd mk p1 ⟨n ^ 2, by ring⟩ r₂
        obtain ⟨γ, hγ, y, hy, e⟩ := (Z0 τ₂ τ' r₃).2 ((Z0 τ τ' r).1 hτ)
        exact ⟨_, ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, τ₂, sub_orb h2 _ _ ⟨y, hy, e.symm⟩, r₂⟩)
    obtain ⟨δ, hδ, y, hy, e⟩ := ((R1.2 _ (cl γ)).2.1 x x' (markedCongruent_of_mark mk _)).2 (hsub hx')
    have le := ((t0 g).2 M (M * n) hM' (Dvd.intro n rfl)).2
    refine ⟨_, ⟨δ * γ, Subgroup.mul_mem _ (le hδ) hγ, rfl, ?_⟩, fun τ' hτ' => ?_⟩
    · rw [img_mul h2 _ _ hX]; exact ⟨y, hy, e.symm⟩
    · obtain ⟨τ₂, h₂, u₂, m₂, c₂⟩ := hsub hτ'
      rw [← orb_img h2 hδ (img_sub h2 γ hX), ← img_mul h2 _ _ hX] at h₂
      obtain ⟨δ₂, hδ₂, τ, hτ, rfl⟩ := h₂
      obtain ⟨ε, e1, e2⟩ := pos_rep h2 δ₂⁻¹ (lvl_cong l' (Subgroup.inv_mem _ hδ₂))
      have m₃ := mark_post h4 m₂ ε (Or.inl (cong_dvd (l'.2.1.mul_left 2) e1))
      rw [e2 _ m₂.tgt, inv_act h2 _ (img_sub h2 _ hX hτ)] at m₃
      obtain ⟨_, -, c₃⟩ : ∃ v, v = u₂ ∧ Cong n (u₂ n) (u n) :=
        ⟨_, rfl, cong_trans (m₂.coh n _ p1 ⟨2 * M ^ 2 * n, by ring⟩)
          (cong_trans (cong_dvd ⟨2 * M ^ 2 * n, by ring⟩ c₂) (cong_symm (mk.coh n _ p1 ⟨2 * M ^ 2 * n, by ring⟩)))⟩
      refine ⟨τ, hτ, _, m₃, ?_⟩
      have := cong_mul (cong_dvd (N := n) ⟨2 * M, by ring⟩ e1) c₃
      rwa [one_mul] at this
  have fin : {Y | ∃ γ ∈ stab g M, Y = act γ.1 '' ws 𝔩 τ₀ ∧ x ∈ Y}.Finite :=
    ((fk g 𝔩 τ₀ hn).1 {x} (Set.singleton_subset_iff.2 mk.tgt) isCompact_singleton).subset
      fun Y ⟨γ, _, e, h⟩ => ⟨⟨γ, e⟩, x, h, rfl⟩
  obtain ⟨_, ⟨γ, hγ, rfl, hx⟩, h⟩ := pigeon fin (fun Y n => ∀ τ' ∈ B, ∃ τ ∈ Y, MarkedCongruent ρ u n τ' τ)
    (fun Y n n' a b c τ' hτ' => let ⟨τ, d, e⟩ := c τ' hτ'; ⟨τ, d, markedCongruent_of_dvd mk a b e⟩) stepA
  exact ⟨γ, hγ, hx, h⟩

theorem c6 (h2 : L2) (h9 : L9) (h10 : TightHullExists) (fo : SingleTranslateOpenDense) (a2 : A2) (h4 : GaloisMarkingComposition) (alg : WeaklySpecialAlgebraicity) (c1 : C1)
    (c4 : C4) (c5 : C5) (tr : F.ZeroSetTransport) : C6 := by
  intro g M ρ y' y u₀ 𝔩 τ₀ tw fp mk ht
  have hX := weaklySpecial_subset_siegel 𝔩 τ₀
  obtain ⟨𝒯, l⟩ := tw.2 M tw.1 dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by have := tw.1; positivity
  have co := c1 g ρ y' y u₀ M _ mk p0 dvd_rfl
  have hZ := ((alg g M 𝒯 l).1 𝔩 τ₀ ht.1).1
  obtain ⟨Wc, Wm, -, Ws, -⟩ := (tr _ _ _ _ (tr _ _ _ _ co).1).2 _ hZ.1
  obtain ⟨B, h, 𝔩', hBW, hh, ⟨w, hw, hw0⟩, cov, irr, tight, mono⟩ := fp _ (Ws hZ)
  obtain ⟨f, hf, e⟩ := co.fwd h hh
  have st := (a2 g M 𝒯 l).2.2.2.2.2.1
  obtain ⟨_, ⟨γ, hγ, z, hz, rfl⟩, r⟩ := hw
  have fz : f z ≠ 0 := fun h0 => hw0 ((e _ _ r).2 (by
    have : act γ.1 z ∈ orb (stab g M) {τ ∈ siegel g | f τ = 0} := ⟨γ, hγ, z, ⟨hX hz, h0⟩, rfl⟩
    rw [st _ (closed_zero hf)] at this
    exact this.2))
  have fc : ContinuousOn f (siegel g) := by
    obtain ⟨k, P, hP, -, rfl⟩ := hf
    exact ((a2 g M 𝒯 l).2.2.2.2.2.2.2 k P hP).hol.continuousOn
  obtain ⟨O, hO, eO⟩ := continuousOn_iff'.1 fc {0}ᶜ isOpen_compl_singleton
  have mO : ∀ τ ∈ siegel g, (f τ ≠ 0 ↔ τ ∈ O) := fun τ hτ =>
    ⟨fun a => (eO.subset ⟨a, hτ⟩).1, fun a => (eO.symm.subset ⟨a, hτ⟩).1⟩
  obtain ⟨O', hO', -, ⟨x, hx⟩, gen⟩ := fo g 𝔩 τ₀ O ht.1 hO ⟨z, (mO z (hX hz)).1 fz, hz⟩
  have hg : Gen (ws 𝔩 τ₀) x := ⟨hx.2, gen x hx⟩
  obtain ⟨x'', r''⟩ := co.right x (hX hx.2)
  obtain ⟨ε, hε, x', hx', rfl⟩ := cov x'' ((Wm x x'' r'').1 (sub_orb h2 _ _ hx.2))
    fun h0 => (mO x (hX hx.2)).2 (hO' hx.1) ((e _ _ r'').1 h0)
  obtain ⟨u₁, m₁, c₁⟩ := r''
  have hBs : B ⊆ siegel g := hBW.trans (closed_sub Wc)
  have m := mark_pre h4 (hBs hx') ε (lvl_four l hε) m₁
  obtain ⟨δ, -, hδ, into⟩ := c4 g M ρ x' x _ 𝔩 τ₀ B tw m ht.1 hx' (fun M' _ _ => irr M') fun τ' hτ' => by
    have : act ε.1 τ' ∈ orb (stab g M) _ := ⟨ε, hε, τ', hBW hτ', rfl⟩
    rw [st _ Wc] at this
    obtain ⟨τ, hτ, u₂, m₂, c₂⟩ := this
    exact ⟨τ, hτ, _, mark_pre h4 (hBs hτ') ε (lvl_four l hε) m₂,
      cong_mul (cong_trans c₂ (cong_symm c₁)) (cong_refl _ _)⟩
  have eδ : act δ.1 '' ws 𝔩 τ₀ = ws 𝔩 τ₀ := by
    obtain ⟨t, ht', et⟩ := hδ
    have := img_inv h2 hX (hg.2 δ⁻¹ (by rw [← et, inv_act h2 _ (hX ht')]; exact ht'))
    rwa [inv_inv] at this
  have ex : ws 𝔩 x = ws 𝔩 τ₀ := ((h9 g 𝔩 τ₀ ht.1).2.1 x hx.2).2.1
  refine ⟨𝔩', x', x, _, (tight x' hx').1, hg, m, ?_, ?_⟩
  · exact c5 g M 𝒯 ρ x' x _ 𝔩 𝔩' B l m (((h10 g 𝔩 τ₀).2 ht).1 x hx.2) (ex ▸ hg) hx' (by rw [ex, ← eδ]; exact into)
      (tight x' hx').1 mono
  · refine ((Ws hZ).2.2 _ _ ((alg g M 𝒯 l).1 𝔩' x' (tight x' hx').1.1).1.1 (closed_zero hh) fun τ hτ => ?_).resolve_right
      fun hs => hw0 (hs ⟨_, ⟨γ, hγ, z, hz, rfl⟩, r⟩).2
    by_cases h0 : h τ = 0
    · exact Or.inr ⟨closed_sub Wc hτ, h0⟩
    · exact Or.inl (orb_mono _ (tight x' hx').2 (cov τ hτ h0))

end P1
end SiegelZilberPink
