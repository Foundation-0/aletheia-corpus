import ZilberPink.Siegel.HeightBound.Classes.GeneratorValues
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace sym Tot Fib IsCov UpperHalfPlaneSet₃ actF actV)
open SiegelZilberPink.ScaleAuxiliaryFunction (AZ IntegralClosureRat K0 val intPolyEval Model Sep Sat HasPolyHouseBound PS)

section
variable {g M m n : ℕ} {L : Type} [Field L] [CharZero L] (G : Gen g L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
def PlaceOfEmbedding₇ (O : ValuationSubring L) (ι : G.K T ξ →ₐ[K0 T] L) : ValuationSubring (G.K T ξ) := O.comap (ι : G.K T ξ →+* L)

theorem place_L₂ (hP : PlaceConditionsTransport) (I : Idx g M m) (O : ValuationSubring L) (σ : L ≃ₐ[K0 T] L) (l : ℕ) (v v' : MatrixTensorSquare₂ g ℤ)
    (t : ThetaNullType g M) : ((PlaceOfEmbedding₇ G T ξ O (res _ σ)).valuation (G.x T ξ I.z) < 1 ↔ O.valuation (σ (ξ I.z)) < 1) ∧
    (ExistsLevelRelation (G.x T ξ I.ζ) (G.a T ξ) (G.b T ξ) (PlaceOfEmbedding₇ G T ξ O (res _ σ)) ↔ ExistsLevelRelation (ξ I.ζ) G.U G.U' (pl O σ)) ∧
    (PP l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (PlaceOfEmbedding₇ G T ξ O (res _ σ)) t ↔
      PP l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (pl O σ) t) :=
  ⟨(hP g M _ _ (res (G.K T ξ) σ : G.K T ξ →+* L) O l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) t).1,
    (hP g M _ _ (algebraMap (G.K T ξ) L) (pl O σ) l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) t).2⟩

theorem place_C (hP : PlaceConditionsTransport) (I : Idx g M m) (O : ValuationSubring ℂ) {σ : L ≃ₐ[K0 T] L} {l : ℕ} {c₀ : LevelCharacteristic g M}
    {p : TT g n m} (h : ModelPointLiesUnder G c₀ l T ξ (fun a => G.j (σ a)) p) (v v' : MatrixTensorSquare₂ g ℤ) (t : ThetaNullType g M) :
    ((PlaceOfEmbedding₇ G T ξ (O.comap G.j) (res _ σ)).valuation (G.x T ξ I.z) < 1 ↔ O.valuation (p.2.2 I.z) < 1) ∧
    (ExistsLevelRelation (G.x T ξ I.ζ) (G.a T ξ) (G.b T ξ) (PlaceOfEmbedding₇ G T ξ (O.comap G.j) (res _ σ)) ↔
      ExistsLevelRelation (p.2.2 I.ζ) (un l c₀ (t1 p.2)) (un l c₀ (t2 p.2)) O) ∧
    (PP l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (PlaceOfEmbedding₇ G T ξ (O.comap G.j) (res _ σ)) t ↔
      PP l v v' (p.2.2 I.ζ) (p.2.2 I.z) (un l c₀ (t1 p.2)) (un l c₀ (t2 p.2)) O t) := by
  have e1 : un l c₀ (t1 p.2) = fun a => G.j (σ (G.U a)) := funext fun a => (h.2.2.2 a).1.symm
  have e2 : un l c₀ (t2 p.2) = fun a => G.j (σ (G.U' a)) := funext fun a => (h.2.2.2 a).2.symm
  rw [e1, e2, h.2.1 I.z, h.2.1 I.ζ]
  exact hP g M _ _ (G.j.comp (res (G.K T ξ) σ : G.K T ξ →+* L)) O l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ)
    (G.b T ξ) t
end

theorem exists_fin {α : Type} [Finite α] (P : α → Prop) : ∃ B : Finset α, ∀ a, a ∈ B ↔ P a :=
  ⟨(Set.toFinite {a | P a}).toFinset, fun _ => Set.Finite.mem_toFinset _⟩

set_option maxHeartbeats 800000 in
theorem levelFieldPlacesOfParts_holds : LevelFieldPlacesOfParts := by
  intro hGEO hCOV hARI hHSU hSPC hSTB hDecompositionGroupFraction hPU1 hPU2 hDEG hSEP hBRA hLIM hSH hUN hACT hPLC hBRP hJ2 hJg secondComplexityImplication g M m n lv
  classical
  have M0 : 0 < M := lv.2.1.choose_spec.1.1
  obtain ⟨c1, hCOV⟩ := hCOV g M m n lv
  obtain ⟨c2, hARI⟩ := hARI g M m n lv
  obtain ⟨c3, hGEO⟩ := hGEO g c2 (Fin n)
  obtain ⟨_, hHSU⟩ := hHSU g M m n lv.1 M0
  obtain ⟨_, hDEG⟩ := hDEG g M m n lv
  refine ⟨(c1 + 1) * c3 + 1 + (c1 + 1) + M + c3, ?_⟩
  intro L _ _ _ I c₀ t τ τ' S X Z T ξ ev N 𝔥 N₀ v K hD hZ had hv hN
  have X2 := hD.two
  have pw : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨Jp, 𝒮, Γ, ρ, hC, s, hs, s1, s2, s3, s4⟩ := hCOV L I c₀ t τ τ' S X Z T ξ ev N hD ((pw (by omega)).trans hZ)
  replace hC := hC.mono (pw (Nat.le_add_right c1 1))
  have XY : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, per, R, hP, hG⟩ := hGEO (Fin m) (X ^ (c1 + 1) : ℕ) (hO Jp) 𝒮 Γ ρ (by exact_mod_cast X2.trans XY)
    hC.size ⟨MvPolynomial.rename (finSuccEquiv n) Jp, by simp [hO]⟩ hC.cov hC.hs hC.conn hC.blk hC.four hC.fibreOrbitsLe₂
    (hARI L I c₀ S X Z T ξ ev N _ Jp 𝒮 Γ ρ hD.mod X2 XY hC)
  have hL := hLIM g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ Jp 𝒮 Γ ρ r y k β per R hD hC hP
  have hκ : ∀ i, ∃ κ : Sp g, (∃ s, 0 < s ∧ AsymptoticExpAtImInfty (fun u => (β i u).2 I.z) s) → t.isLeft → κ ∈ stab g M ∧ Cong 32 κ.1 1 ∧
      ∃ b, thetaNull₂ M (sym b) c₀ ≠ 0 ∧ Lim (fun u => prV false (β i u).1) b ∧
        Lim (fun u => prV true (β i u).1) (actV κ b) := fun i => by
    by_cases h : (∃ s, 0 < s ∧ AsymptoticExpAtImInfty (fun u => (β i u).2 I.z) s) ∧ t.isLeft
    · obtain ⟨κ, h1, h2⟩ := (hL i h.1).1 h.2
      exact ⟨κ, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  have hb := hD.mod.basis
  have xq : ∀ i, ξ i ∈ IntegralClosureRat T := fun i => mem_ratIntegralClosure_of_natCast_mul_mem hD.mod.pos (hD.mod.hs i).1
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := optionCoord_finSuccEquiv (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, ScaleAuxiliaryFunction.val_mul ev (xq _) (ScaleAuxiliaryFunction.aeval_mem _ xq Q), hD.mod.ev_eq, e, zero_mul]
    exact (hC.cov.mem s hs).1 (by simp [intPolynomialToComplex, hO, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.ev_eq, e, ScaleAuxiliaryFunction.val_zero])
  have hN' : (N₀ : ℝ) ≤ Real.exp (X ^ (c1 + 1) : ℕ) := by
    have a : (N₀ : ℝ) ≤ 2 ^ (X ^ (c1 + 1)) := by exact_mod_cast hN.trans (Nat.pow_le_pow_right (by norm_num) XY)
    rw [← mul_one ((X ^ (c1 + 1) : ℕ) : ℝ), Real.exp_nat_mul]
    exact a.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  have s2' : sym (prV false s.2.1) = τ := s2
  rcases hG s hs 𝔥 N₀ v K κ (s2' ▸ had) hv hN' with hsm | ⟨Nb, Nb0, NbL, hl⟩
  · left
    rw [s2'] at hsm
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := hsm
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨Jp, Nb, hC.nd, hC.deg.trans (pw (by omega)), Nb0, (le_two_pow_pow_of_le_exp_pow X2 NbL).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun l lp lN lX => ?_⟩
  have Ml : M < l := lt_trans (lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < X)) (pw (by omega))) lX
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 lv.1; omega)
  have hF : ∀ i v', (∃ s, 0 < s ∧ AsymptoticExpAtImInfty (fun u => (β i u).2 I.z) s) →
      Frac K c3 fun γ : Γ => lam ρ l v v' (κ i) (R i) γ t := by
    intro i v' h
    rcases t with ⟨T0, c₁⟩ | t
    · obtain ⟨k1, k2, b, -, k3⟩ := hκ i h rfl
      refine (hl l lp lN i).1 ⟨b, k3⟩ (fun e => S0 ?_) v'
      have vH : prV false s.2.1 ∈ AxSchanuelOnArc.HS g := (hC.pts s hs).1.1
      have e2 : τ' = act (κ i).1 τ := by
        rw [← s3, ← s2', t2, e]
        exact ((hJg g _).2 _ ((hJ2 g).2.2.2 _ _ vH).1).2.1
      obtain ⟨-, _, hk⟩ := hACT g M lv c₀ (κ i) k1 fun a b => dvd_trans (by norm_num) (k2 a b)
      rw [← hD.mod.ev_eq, hD.ty.2.2.2.1, ScaleAuxiliaryFunction.val_sub ev (xq _) (xq _), hD.mod.ev_eq, hD.mod.ev_eq,
        (hD.loc.2.2.2.2.2 c₁).1, (hD.loc.2.2.2.2.2 c₁).2, e2, (hk τ hD.loc.1 hD.loc.2.2.1).2.1, sub_self]
    · exact (hl l lp lN i).2 ((hL i h).2 rfl)
  obtain ⟨u₀, ui, OC, hO, hOrd⟩ := hPU2 n r y hP.pos hP.ind
  have uH := hOrd.1
  obtain ⟨q₀, hq₀⟩ := secondComplexityImplication _ _ _ _ 𝒮 Γ hC.cov hC.conn.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, und, hφ, hσ⟩ := hSPC g M m n lv L I c₀ T ξ _ Jp 𝒮 Γ ρ l hb xq hC lo _ hq₀ ui
  obtain ⟨ev', e1, -⟩ := hφ s hs
  have eT : (fun j => val ev' (T j)) = fun j => val ev (T j) := funext fun j =>
    (optionCoord_finSuccEquiv (fun j => val ev' (T j)) j).symm.trans (by rw [← e1.1, s1, optionCoord_finSuccEquiv])
  haveI := (hDEG L I c₀ S X Z T ξ ev N l G hD.mod X2 lp.pos ok).1
  have Uq : ∀ a, G.U a ∈ IntegralClosureRat T ∧ G.U' a ∈ IntegralClosureRat T := fun a => by
    have := (hHSU L I c₀ S X Z T ξ ev N l G hD.mod X2 lo ok).2.1 a
    have p0 : 0 < 2 ^ g * N := mul_pos (by positivity) hD.mod.pos
    exact ⟨mem_ratIntegralClosure_of_natCast_mul_mem p0 (by push_cast; exact this.1), mem_ratIntegralClosure_of_natCast_mul_mem p0 (by push_cast; exact this.2)⟩
  have ov : ScaleAuxiliaryFunction.Over (intPolyEval T) (MvPolynomial.X 0) (OC.comap G.j) := fun x => by
    have e : G.j (intPolyEval T x) = intPolyEval (fun i => ray r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (intPolyEval T) = intPolyEval fun i => ray r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun und.1 (finSuccEquiv n i)
        rw [optionCoord_finSuccEquiv] at this
        simpa [intPolyEval] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(hPLC g M L ℂ G.j OC l v v 0 (intPolyEval T x) G.U G.U' t).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (ray r y u₀, actF γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.cov.stable _ γ.2 _ ((hP.br i).2 u₀ uH)
  choose σ σa σu using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), actF (x * a).1 (β i u₀) = actF x.1 (actF a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((hJ2 _).2.2.2 a.1 _ (hC.hs _ ((hP.br i).2 u₀ uH))).2.2.2 x.1) rfl
  have eqv : ∀ i i' (a b x : Γ), res (G.K T ξ) (σ i a) = res (G.K T ξ) (σ i' b) →
      res (G.K T ξ) (σ i (x * a)) = res (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [res_eq_iff G T ξ (σu _ _) (σu _ _)] at e ⊢
    have pa := (hC.pts _ (mem i a)).1
    have pb := (hC.pts _ (mem i' b)).1
    simp only [key, Prod.mk.injEq] at e ⊢
    rw [mul, mul, (hC.equi x _ (mem i a)).1, (hC.equi x _ (mem i a)).2, (hC.equi x _ (mem i' b)).1,
      (hC.equi x _ (mem i' b)).2]
    exact ⟨e.1, normalisedNulls_act_eq_of_eq hACT lv (hC.st _ _) lp.pos pa.1 pa.2.2.1 pb.1 pb.2.2.1 e.2.1,
      normalisedNulls_act_eq_of_eq hACT lv (hC.st _ _) lp.pos pa.2.1 pa.2.2.2.1 pb.2.1 pb.2.2.2.1 e.2.2⟩
  obtain ⟨H, H1, H2, H3⟩ := exists_ker ρ (32 * l ^ 2 * M ^ 2) (by have := lp.pos; positivity)
  have fixH : ∀ i (a : Γ), ∀ h ∈ H, res (G.K T ξ) (σ i (h * a)) = res (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [res_eq_iff G T ξ (σu _ _) (σu _ _)]
    have pa := (hC.pts _ (mem i a)).1
    simp only [key, Prod.mk.injEq]
    rw [mul, (hC.equi h _ (mem i a)).1, (hC.equi h _ (mem i a)).2]
    obtain ⟨-, _, a1⟩ := hACT g M lv c₀ _ (hC.st false h).1 (hC.st false h).2
    obtain ⟨-, _, a2⟩ := hACT g M lv c₀ _ (hC.st true h).1 (hC.st true h).2
    exact ⟨rfl, ((a1 _ pa.1 pa.2.2.1).2.2 l lp.pos).2 (H3 h hh _), ((a2 _ pa.2.1 pa.2.2.2.1).2.2 l lp.pos).2 (H3 h hh _)⟩
  obtain ⟨I₀, hI⟩ := exists_fin fun ι : G.K T ξ →ₐ[K0 T] L =>
    ∃ σ : L ≃ₐ[K0 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = res _ σ
  have hI' : (⋃ i, Set.range fun γ => res (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := hSTB g M m n lv L I c₀ T ξ _ Jp 𝒮 Γ ρ l G hb xq Uq hC lp.pos ok hφ s' h1
      obtain rfl : ray r y u₀ = w := und.1.trans (by simpa only [ScaleAuxiliaryFunction.aut_T] using up.1.symm)
      obtain ⟨β', b1, rfl⟩ := hP.thr u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' b1
      exact ⟨i, ⟨γ, hγ⟩, (res_eq_iff G T ξ (σu _ _) up).2 (by rw [e u₀ uH])⟩
  obtain ⟨F1, F2⟩ := hDecompositionGroupFraction n L T hb (G.K T ξ) _ I₀ ov hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (σu i 1).2.1 I.z
    rw [this]; simpa using x0
  have asy : ∀ i, OC.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ AsymptoticExpAtImInfty (fun u => (β i u).2 I.z) s := fun i h => by
    have ai := (hBRA g M m n lv L I c₀ T ξ _ Jp 𝒮 Γ ρ r y (β i) hb xq hC (hP.br i)).1 I.z
    obtain ⟨s, -, h2⟩ := hPU1 _ r y _ ai ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (hOrd.2.2 _ _ _ _ (integralOnRay_one_and_asymptoticExp_one r y).1 ai (integralOnRay_one_and_asymptoticExp_one r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have brp := fun i (γ : Γ) v' (h : OC.valuation ((β i u₀).2 I.z) < 1) =>
    hBRP g M m n lv L I c₀ t X T ξ _ Jp 𝒮 Γ ρ r y (β i) (per i) l (R i) γ (κ i) u₀ OC v v' hb xq hD.ty x0 hC (hP.br i)
      hOrd (z0 i) lp Ml (hP.per i).1 (hP.per i).2.2 (hP.uni i false).1 (hP.uni i false).2 (hκ i (asy i h))
  refine ⟨G, ev', OC.comap G.j, { hD with mod := { hD.mod with
      ev_eq := fun i => by rw [← e1.2.1 i, s4]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, by rw [← s2, ← s3]; exact e1.2.2,
    hSEP g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ Jp 𝒮 Γ ρ l G hD hC lp lo ok, ov, fun tl s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := F1 (res _ s')
    have e : PlaceOfEmbedding₇ G T ξ (OC.comap G.j) (res _ s') = PlaceOfEmbedding₇ G T ξ (OC.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := place_L₂ G T ξ hPLC I (OC.comap G.j) s' l v v t
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := place_C G T ξ hPLC I OC (σu i γ) v v t
    rw [e] at a
    exact a.2.1.1 (b.2.1.2 ((brp i γ v (b.1.1 (a.1.2 h))).1 tl))
  · obtain ⟨B, hB⟩ := exists_fin fun ι : G.K T ξ →ₐ[K0 T] L =>
      (PlaceOfEmbedding₇ G T ξ (OC.comap G.j) ι).valuation (G.x T ξ I.z) < 1 ∧
        PP l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (PlaceOfEmbedding₇ G T ξ (OC.comap G.j) ι) t
    have sat : Sat (OC.comap G.j) B := fun ι h ι' h2 => by
      have e : PlaceOfEmbedding₇ G T ξ (OC.comap G.j) ι = PlaceOfEmbedding₇ G T ξ (OC.comap G.j) ι' := ValuationSubring.ext _ _ h2
      rw [hB] at h ⊢
      rwa [← e]
    refine ⟨B, ?_, sat, fun s' h1 h2 => ?_⟩
    · have u := hUN _ k K c3 (fun i => Set.range fun γ => res (G.K T ξ) (σ i γ)) B (fun i i' => ?_) fun i => ?_
      · rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
        have f := F2 B sat
        have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
        refine le_trans (Nat.le_of_mul_le_mul_right ?_ pos) (Nat.mul_le_mul_right _ (by omega : c3 ≤ _))
        calc B.card * K * I₀.card = B.card * I₀.card * K := by ring
          _ = (B ∩ I₀).card * K * Module.finrank (K0 T) (G.K T ξ) := by rw [f]; ring
          _ ≤ c3 * I₀.card * Module.finrank (K0 T) (G.K T ξ) := Nat.mul_le_mul_right _ u
          _ = _ := by ring
      · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
        rintro ⟨_, ⟨a, rfl⟩, b, e⟩
        ext ι
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
      · by_cases h : OC.valuation ((β i u₀).2 I.z) < 1
        · exact hSH Γ _ (fun γ => res (G.K T ξ) (σ i γ)) (fun γ => lam ρ l v v' (κ i) (R i) γ t) B K c3 H (eqv i i) (fixH i) (fun a ha => (brp i a v' h).2
            ((place_C G T ξ hPLC I OC (σu i a) v v' t).2.2.1 ((hB _).1 ha).2)) (hF i v' (asy i h))
        · have : ((B : Set _) ∩ Set.range fun γ => res (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((place_C G T ξ hPLC I OC (σu i a) v v' t).1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := place_L₂ G T ξ hPLC I (OC.comap G.j) s' l v v' t
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩
end SiegelZilberPink.SiegelHeightBound
