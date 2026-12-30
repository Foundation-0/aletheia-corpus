import ZilberPink.Siegel.ThetaNullArithmetic.NumberField.Part03
import ZilberPink.Siegel.ThetaNullArithmetic.Local.Part01

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.ThetaNullArithmetic
open Matrix SiegelZilberPink.SiegelHeightBound
open SiegelZilberPink.ScaleAuxiliaryFunction (AZ IntegralClosureRat K0 val intPolyEval Model HasPolyHouseBound PS)

section
variable {m n : ℕ} {L : Type} [Field L] [CharZero L] {S : Fin m → ℂ} {X Z N : ℕ} {T : Fin (n + 1) → L}
  {ξ : Fin m → L}

def IntegralFunctionsAtPoint (E : IntermediateField (K0 T) L) (ev : IntegralClosureRat T →+* ℂ) (w : ValuationSubring ℂ) : Subring L where
  carrier := {f | ∃ α ∈ AZ T, α ∈ E ∧ w.valuation (val ev α) = 1 ∧ α * f ∈ AZ T}
  mul_mem' := by
    rintro a b ⟨α, h1, h2, h3, h4⟩ ⟨β, k1, k2, k3, k4⟩
    refine ⟨α * β, mul_mem h1 k1, mul_mem h2 k2, ?_, ?_⟩
    · rw [ScaleAuxiliaryFunction.val_mul _ (ScaleAuxiliaryFunction.mem_AQ_of_mem_AZ h1) (ScaleAuxiliaryFunction.mem_AQ_of_mem_AZ k1), map_mul, h3, k3, one_mul]
    · rw [mul_mul_mul_comm]; exact mul_mem h4 k4
  add_mem' := by
    rintro a b ⟨α, h1, h2, h3, h4⟩ ⟨β, k1, k2, k3, k4⟩
    refine ⟨α * β, mul_mem h1 k1, mul_mem h2 k2, ?_, ?_⟩
    · rw [ScaleAuxiliaryFunction.val_mul _ (ScaleAuxiliaryFunction.mem_AQ_of_mem_AZ h1) (ScaleAuxiliaryFunction.mem_AQ_of_mem_AZ k1), map_mul, h3, k3, one_mul]
    · have : α * β * (a + b) = β * (α * a) + α * (β * b) := by ring
      rw [this]; exact add_mem (mul_mem k1 h4) (mul_mem h1 k4)
  one_mem' := ⟨1, one_mem _, one_mem _, by simp, by simpa using one_mem (AZ T)⟩
  zero_mem' := ⟨1, one_mem _, one_mem _, by simp, by simpa using zero_mem (AZ T)⟩
  neg_mem' := by
    rintro a ⟨α, h1, h2, h3, h4⟩
    exact ⟨α, h1, h2, h3, by rw [mul_neg]; exact neg_mem h4⟩
variable {E : IntermediateField (K0 T) L} {ev : IntegralClosureRat T →+* ℂ} {w : ValuationSubring ℂ}

lemma mem_integralFunctionsAtPoint_of_natCast_mul {k : ℕ} (hk : w.valuation (k : ℂ) = 1) {f : L} (h : k * f ∈ AZ T) : f ∈ IntegralFunctionsAtPoint E ev w :=
  ⟨k, natCast_mem _ k, natCast_mem _ k, by rwa [ScaleAuxiliaryFunction.val_natCast], h⟩
lemma mem_Rg_of_mem_AZ {f : L} (h : f ∈ AZ T) : f ∈ IntegralFunctionsAtPoint E ev w := mem_integralFunctionsAtPoint_of_natCast_mul (k := 1) (by simp) (by simpa using h)
lemma integralFunctionsAtPoint_le {O : ValuationSubring L} (hT : ∀ i, T i ∈ O) (h : Thru T E ev w O) : IntegralFunctionsAtPoint E ev w ≤ O.toSubring := by
  rintro f ⟨α, h1, h2, h3, h4⟩
  have a1 : O.valuation α = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (ScaleAuxiliaryFunction.mem_integralClosureInt.1 h1 O hT))
    (not_lt.1 fun c => (h α h1 h2 c).ne h3)
  have := (O.valuation_le_one_iff _).2 (ScaleAuxiliaryFunction.mem_integralClosureInt.1 h4 O hT)
  rw [map_mul, a1, one_mul] at this
  exact (O.valuation_le_one_iff _).1 this
lemma valuation_val_le_of_mem_integralFunctionsAtPoint (h : Model S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) {f a b : L} (hf : f ∈ IntegralFunctionsAtPoint E ev w) (ha : a ∈ IntegralClosureRat T)
    (hb : b ∈ IntegralClosureRat T) (e : f * b = a) : w.valuation (val ev a) ≤ w.valuation (val ev b) := by
  obtain ⟨α, h1, -, h3, h4⟩ := hf
  have : val ev (α * a) = val ev (α * f * b) := by rw [mul_assoc, e]
  rw [ScaleAuxiliaryFunction.val_mul _ (ScaleAuxiliaryFunction.mem_AQ_of_mem_AZ h1) ha, ScaleAuxiliaryFunction.val_mul _ (ScaleAuxiliaryFunction.mem_AQ_of_mem_AZ h4) hb] at this
  have t := congrArg w.valuation this
  rw [map_mul, map_mul, h3, one_mul] at t
  rw [t]; exact mul_le_of_le_one_left' (ev_mem h w hw h4)
lemma valuation_val_lt_one_of_mem_integralFunctionsAtPoint {O : ValuationSubring L} (hT : ∀ i, T i ∈ O) (h : Thru T E ev w O) {f : L} (hf : f ∈ IntegralFunctionsAtPoint E ev w)
    (hE : f ∈ E) (hq : f ∈ IntegralClosureRat T) (h0 : O.valuation f < 1) : w.valuation (val ev f) < 1 := by
  obtain ⟨α, h1, h2, h3, h4⟩ := hf
  have := h _ h4 (mul_mem h2 hE) (by
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (ScaleAuxiliaryFunction.mem_integralClosureInt.1 h1 O hT))).trans_lt h0)
  rwa [ScaleAuxiliaryFunction.val_mul _ (ScaleAuxiliaryFunction.mem_AQ_of_mem_AZ h1) hq, map_mul, h3, one_mul] at this
lemma isLocalRing_integralFunctionsAtPoint_inf (h : Model S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) : IsLocalRing ↥(IntegralFunctionsAtPoint E ev w ⊓ E.toSubring) := by
  have k : ∀ (f : ↥(IntegralFunctionsAtPoint E ev w ⊓ E.toSubring)) α, α ∈ AZ T → α ∈ E → α * f ∈ AZ T →
      w.valuation (val ev (α * f)) = 1 → IsUnit f := fun f α h1 h2 h4 e => by
    have f0 : (f : L) ≠ 0 := fun c => by simp [c] at e
    exact IsUnit.of_mul_eq_one ⟨(f : L)⁻¹, ⟨α * f, h4, mul_mem h2 f.2.2, e, by rwa [mul_inv_cancel_right₀ f0]⟩,
      E.inv_mem f.2.2⟩ (Subtype.ext (mul_inv_cancel₀ f0))
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f => ?_
  obtain ⟨α, h1, h2, h3, h4⟩ := f.2.1
  rcases (ev_mem h w hw h4).eq_or_lt with e | e
  · exact .inl (k f α h1 h2 h4 e)
  · have : α * ((1 - f : ↥(IntegralFunctionsAtPoint E ev w ⊓ E.toSubring)) : L) = α - α * f := by push_cast; ring
    refine .inr (k _ α h1 h2 (this ▸ sub_mem h1 h4) ?_)
    rw [this, ScaleAuxiliaryFunction.val_sub _ (ScaleAuxiliaryFunction.mem_AQ_of_mem_AZ h1) (ScaleAuxiliaryFunction.mem_AQ_of_mem_AZ h4), Valuation.map_sub_eq_of_lt_left _ (h3 ▸ e), h3]
lemma fix_T (σ : L ≃ₐ[K0 T] L) (i : Fin (n + 1)) : σ (T i) = T i :=
  σ.commutes ⟨T i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
lemma T_mem {O : ValuationSubring L} (hO : ScaleAuxiliaryFunction.Over (intPolyEval T) (MvPolynomial.X 0) O) (i : Fin (n + 1)) : T i ∈ O := by
  simpa using (hO (MvPolynomial.X i)).1
lemma mem_pl_of_over {O : ValuationSubring L} (hO : ScaleAuxiliaryFunction.Over (intPolyEval T) (MvPolynomial.X 0) O) (σ : L ≃ₐ[K0 T] L)
    (i : Fin (n + 1)) : T i ∈ pl O σ := by
  change σ (T i) ∈ O
  rw [fix_T]; exact T_mem hO i

variable [IsAlgClosed L] [FiniteDimensional (K0 T) E] {O : ValuationSubring L}
lemma mem_integralFunctionsAtPoint_of_pow_mul_mem (H : ScaleAuxiliaryFunction.IntegralOfMemPlaces) (h : Model S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) (hO : ScaleAuxiliaryFunction.Over (intPolyEval T) (MvPolynomial.X 0) O)
    {f : L} (hE : f ∈ E) {k : ℕ} (hf : T 0 ^ k * f ∈ IntegralFunctionsAtPoint E ev w)
    (ht : ∀ σ : L ≃ₐ[K0 T] L, Thru T E ev w (pl O σ) → σ f ∈ O) : f ∈ IntegralFunctionsAtPoint E ev w := by
  obtain ⟨α, h1, h2, h3, h4⟩ := hf
  let φ : AZ T →+* w := (ev.comp (Subring.inclusion fun _ => ScaleAuxiliaryFunction.mem_AQ_of_mem_AZ)).codRestrict w fun x => by
    have := ev_mem h w hw x.2
    rw [ScaleAuxiliaryFunction.val_of _ (ScaleAuxiliaryFunction.mem_AQ_of_mem_AZ x.2)] at this
    exact (w.valuation_le_one_iff _).1 this
  have hm : ∀ (a : L) (ha : a ∈ AZ T), (⟨a, ha⟩ : AZ T) ∈ (IsLocalRing.maximalIdeal w).comap φ ↔
      w.valuation (val ev a) < 1 := fun a ha => by
    rw [ScaleAuxiliaryFunction.val_of _ (ScaleAuxiliaryFunction.mem_AQ_of_mem_AZ ha)]; exact w.valuation_lt_one_iff (φ ⟨a, ha⟩)
  have alg : Algebra.IsAlgebraic (K0 T) L := h.basis.isAlgebraic_field
  have : IsAlgClosure (K0 T) L := ⟨inferInstance, alg⟩
  obtain ⟨β, k1, k2, k3⟩ := H n L T h.basis O E ((IsLocalRing.maximalIdeal w).comap φ) ⟨α * f, mul_mem h2 hE⟩ k
    inferInstance hO (by rw [mul_left_comm]; exact h4) fun ι hι => by
      let σ : L ≃ₐ[K0 T] L := AlgEquiv.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _)
      have e : ∀ b : E, σ b = ι b := fun b => ι.liftNormal_commutes L b
      have th : Thru T E ev w (pl O σ) := fun a ha aE c =>
        (hm a ha).1 (hι ⟨a, aE⟩ ha (e ⟨a, aE⟩ ▸ (comap_lt O _ a).1 c))
      rw [← e]
      change σ (α * f) ∈ O
      rw [map_mul]
      exact mul_mem (ScaleAuxiliaryFunction.mem_integralClosureInt.1 h1 _ (mem_pl_of_over hO σ) : α ∈ pl O σ) (ht σ th)
  refine ⟨β * α, mul_mem k1 h1, mul_mem β.2 h2, ?_, by rw [mul_assoc]; exact k3⟩
  rw [ScaleAuxiliaryFunction.val_mul _ (ScaleAuxiliaryFunction.mem_AQ_of_mem_AZ k1) (ScaleAuxiliaryFunction.mem_AQ_of_mem_AZ h1), map_mul, h3, mul_one]
  exact le_antisymm (ev_mem h w hw k1) (not_lt.1 fun c => k2 ((hm _ k1).2 c))
lemma mem_integralFunctionsAtPoint_of_conj_mem (H : ScaleAuxiliaryFunction.IntegralOfMemPlaces) (h : Model S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) (hO : ScaleAuxiliaryFunction.Over (intPolyEval T) (MvPolynomial.X 0) O)
    {z q : L} (hz : z ∈ IntegralFunctionsAtPoint E ev w) (hq : q ∈ IntegralFunctionsAtPoint E ev w) (e : T 0 = z * q) {f : L} (hE : f ∈ E) {k : ℕ}
    (hf : z ^ k * f ∈ IntegralFunctionsAtPoint E ev w)
    (ht : ∀ σ : L ≃ₐ[K0 T] L, O.valuation (σ z) < 1 → Thru T E ev w (pl O σ) → σ f ∈ O) : f ∈ IntegralFunctionsAtPoint E ev w := by
  refine mem_integralFunctionsAtPoint_of_pow_mul_mem H h hw hO hE (k := k) ?_ fun σ th => ?_
  · rw [e, mul_pow, mul_right_comm]; exact mul_mem hf (pow_mem hq k)
  · have le := integralFunctionsAtPoint_le (mem_pl_of_over hO σ) th
    rcases ((O.valuation_le_one_iff (σ z)).2 (le hz)).eq_or_lt with c | c
    · have := (O.valuation_le_one_iff (σ (z ^ k * f))).2 (le hf)
      rwa [map_mul, map_pow, map_mul, map_pow, c, one_pow, one_mul, O.valuation_le_one_iff] at this
    · exact ht σ c th
end

theorem div_of (H : ScaleAuxiliaryFunction.IntegralOfMemPlaces) : LocalDivisionAtPlace := by
  intro m n L _ _ _ S X Z T ξ ev N i₀ Q E _ O w ψ M h e zE ψE ψZ hO hN hw ht
  have x : ∀ i, ξ i ∈ IntegralFunctionsAtPoint E ev w := fun i => mem_integralFunctionsAtPoint_of_natCast_mul hN (h.hs i).1
  have q := ScaleAuxiliaryFunction.aeval_mem _ x Q
  have z0 : ξ i₀ ≠ 0 := left_ne_zero_of_mul (e ▸ h.basis.1.ne_zero 0)
  have zk := pow_ne_zero M z0
  have := mem_integralFunctionsAtPoint_of_conj_mem H h hw hO (x i₀) q e (div_mem ψE (pow_mem zE M)) (k := M)
    (by rw [mul_div_cancel₀ _ zk]; exact mem_Rg_of_mem_AZ ψZ) fun σ c th => by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, map_div₀, map_pow,
        div_le_one₀ (pow_pos (by simpa [zero_lt_iff] using z0) M)]
      refine (ht σ c th).trans (pow_le_pow_left₀ zero_le' ?_ M)
      rw [← fix_T σ 0, e, map_mul, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (integralFunctionsAtPoint_le (mem_pl_of_over hO σ) th q))
  have r := valuation_val_le_of_mem_integralFunctionsAtPoint h hw this (ScaleAuxiliaryFunction.mem_AQ_of_mem_AZ ψZ) (pow_mem (model_xi_mem_aq h i₀) M) (div_mul_cancel₀ _ zk)
  rwa [ScaleAuxiliaryFunction.val_pow _ (model_xi_mem_aq h i₀), h.ev_eq, map_pow] at r

theorem localIntegrality_of_houseBound (hsu : ThetaSystemHouseBound) (deg : EmbeddingCountDegreeBound) (H : ScaleAuxiliaryFunction.IntegralOfMemPlaces) (sys : SiegelNullsSystem) : MarkedPlaceCondition := by
  intro g M m n hM L _ _ _ I c₀ t τ τ' S X Z T ξ ev N l G v v' w O D hl ho ok gt z0 hN hw mm hO hz th ex
  have M0 : 0 < M := hM.2.1.choose_spec.1.1
  have h := D.mod
  obtain ⟨_, hs⟩ := hsu g M m n hM.1 M0
  obtain ⟨hζ, hU, -⟩ := hs L I c₀ S X Z T ξ ev N l G h D.two ho ok
  obtain ⟨_, hd⟩ := deg g M m n hM
  have fd := (hd L I c₀ S X Z T ξ ev N l G h D.two hl.pos ok).1
  obtain ⟨v2, vN⟩ := v_split w.valuation (by simpa using v_nat w.valuation 2) (v_nat w.valuation N) hN
  have vg : w.valuation ((2 ^ g * N : ℕ) : ℂ) = 1 := by push_cast; rw [map_mul, map_pow, v2, vN]; simp
  have g0 : 2 ^ g * N ≠ 0 := by have := h.pos; positivity
  have x : ∀ i, ξ i ∈ IntegralFunctionsAtPoint (G.K T ξ) ev w := fun i => mem_integralFunctionsAtPoint_of_natCast_mul vN (h.hs i).1
  have u1 : ∀ a, G.U a ∈ IntegralFunctionsAtPoint (G.K T ξ) ev w := fun a => mem_integralFunctionsAtPoint_of_natCast_mul vg (by push_cast; exact (hU a).1)
  have u2 : ∀ a, G.U' a ∈ IntegralFunctionsAtPoint (G.K T ξ) ev w := fun a => mem_integralFunctionsAtPoint_of_natCast_mul vg (by push_cast; exact (hU a).2)
  have q1 : ∀ a, G.U a ∈ IntegralClosureRat T := fun a => mem_aq_of_natCast_mul_mem_az g0 (by push_cast; exact (hU a).1)
  have q2 : ∀ a, G.U' a ∈ IntegralClosureRat T := fun a => mem_aq_of_natCast_mul_mem_az g0 (by push_cast; exact (hU a).2)
  have xE : ∀ i, ξ i ∈ G.K T ξ := fun i => IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
  have e1 : ∀ a, G.U a ∈ G.K T ξ := fun a => IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, rfl⟩))
  have e2 : ∀ a, G.U' a ∈ G.K T ξ := fun a => IntermediateField.subset_adjoin _ _ (.inr ⟨a, rfl⟩)
  have xq := model_xi_mem_aq h
  rcases t with ⟨T', c₁⟩ | ⟨Z', a', c₁⟩
  · obtain ⟨γ, pm, k, hk⟩ := ex rfl
    refine ⟨γ, pm, ⟨k, hk⟩, mm γ pm ⟨k, fun y => ?_⟩⟩
    have := valuation_val_lt_one_of_mem_integralFunctionsAtPoint (T_mem hO) th (sub_mem (u1 y) (mul_mem (pow_mem (x _) k) (u2 _)))
      (sub_mem (e1 y) (mul_mem (pow_mem (xE _) k) (e2 _))) (sub_mem (q1 y) (mul_mem (pow_mem (xq _) k) (q2 _))) (hk y)
    rwa [ScaleAuxiliaryFunction.val_sub _ (q1 y) (mul_mem (pow_mem (xq _) k) (q2 _)), ScaleAuxiliaryFunction.val_mul _ (pow_mem (xq _) k) (q2 _),
      ScaleAuxiliaryFunction.val_pow _ (xq _), h.ev_eq, (gt.2 _).1, (gt.2 _).2] at this
  · obtain ⟨N', s, hs, nl, hq⟩ := mm
    refine ⟨N', s, hs, nl, fun a => ?_⟩
    obtain ⟨-, a0, -, -, -, hZ, hρ, -⟩ := D.ty
    obtain ⟨Q, -, eQ⟩ := D.div
    obtain ⟨hτ, -, n0, -, -, rat⟩ := ok.loc
    obtain ⟨S0, N0⟩ := sys_and_nz_un sys hl.ne_zero hτ n0
    have S1 : Sys (2 * l) G.ζ G.U := sys_comap G.j G.j.injective (by
      simpa only [ok.root, fun a => (ok.sys a).1] using S0)
    have N1 : NullNonzeroInEachClass (2 * l) G.U := fun a => (N0 a).imp fun m hm c => hm (by rw [← (ok.sys _).1, c, map_zero])
    have zL : ξ I.z ≠ 0 := fun c => z0 (by rw [← h.ev_eq, c, ScaleAuxiliaryFunction.val_zero])
    have := isLocalRing_integralFunctionsAtPoint_inf (E := G.K T ξ) h hw
    let ι := {φ : G.K T ξ →ₐ[K0 T] L // ∃ σ : L ≃ₐ[K0 T] L, res (G.K T ξ) σ = φ ∧ O.valuation (σ (ξ I.z)) < 1 ∧
      Thru T (G.K T ξ) ev w (pl O σ)}
    choose σ s1 s2 s3 using fun i : ι => i.2
    have : Nonempty ι := ⟨⟨_, 1, rfl, hz, th⟩⟩
    obtain ⟨η, D', k, D0, f, f1, f2, f0, ef⟩ := loc2 S1 N1 (by exact_mod_cast ho)
      (IntegralFunctionsAtPoint (G.K T ξ) ev w ⊓ (G.K T ξ).toSubring) two_ne_zero
      ⟨mem_integralFunctionsAtPoint_of_natCast_mul (k := 2) (by simpa using v2) (by simpa using one_mem (AZ T)), (G.K T ξ).inv_mem (ofNat_mem _ 2)⟩
      zL a0 (fun a => ⟨u1 a, e1 a⟩) (fun V hV c hc => by
        obtain ⟨c', e, he⟩ := un4 sys (dvd_trans (by norm_num) hM.1) M0 hl.ne_zero c
        have eq : G.U ((l : ℤ) • c) = G.ζ e * ξ (I.u c') := G.j.injective (by
          rw [map_mul, ok.root, (ok.sys _).1, he _ hτ _ n0, ← (rat c').1])
        have nz : c' ∉ Z' := fun m => hc (by rw [eq, hZ c' m, mul_zero])
        refine ⟨a' c', ?_⟩
        rw [eq, map_mul, v_zeta _ S1 (by have := hl.pos; omega), one_mul, ← map_pow, (hρ c' nz).1, map_mul, map_pow,
          v_unit V (hV ⟨x _, xE _⟩) (hV ⟨x _, xE _⟩) (hρ c' nz).2, mul_one, zpow_natCast])
      (fun i : ι => pl O (σ i)) (fun i => le_trans inf_le_left (integralFunctionsAtPoint_le (mem_pl_of_over hO _) (s3 i)))
      (fun i => (comap_lt O _ _).2 (s2 i)) (fun f k hf hi => by
        have fE : f ∈ G.K T ξ := by
          have := (G.K T ξ).div_mem hf.2 (pow_mem (xE I.z) k)
          rwa [mul_div_cancel_left₀ _ (pow_ne_zero k zL)] at this
        refine ⟨mem_integralFunctionsAtPoint_of_conj_mem H h hw hO (x _) (ScaleAuxiliaryFunction.aeval_mem _ x Q) eQ fE hf.1 fun ρ c t => ?_, fE⟩
        have e : σ ⟨_, ρ, rfl, c, t⟩ f = ρ f := DFunLike.congr_fun (s1 ⟨_, ρ, rfl, c, t⟩) ⟨f, fE⟩
        rw [← e]; exact hi _) ((4 : ℤ) • a)
    have le := integralFunctionsAtPoint_le (T_mem hO) th
    refine ⟨η, D', k, ⟨D0, ?_⟩, hq a η D' k ⟨D0, ?_⟩⟩
    · rw [← map_pow, ← ef, map_mul, map_pow, v_unit O (le f1.1) (le f2.1) (mul_inv_cancel₀ f0), one_mul]
    · have b1 := valuation_val_le_of_mem_integralFunctionsAtPoint h hw f1.1 (pow_mem (q1 _) D') (pow_mem (xq _) k) ef
      have b2 := valuation_val_le_of_mem_integralFunctionsAtPoint h hw f2.1 (pow_mem (xq I.z) k) (pow_mem (q1 ((4 : ℤ) • a + (2 * l : ℤ) • η)) D')
        (by rw [← ef, inv_mul_cancel_left₀ f0])
      have := le_antisymm b1 b2
      rwa [ScaleAuxiliaryFunction.val_pow _ (q1 _), ScaleAuxiliaryFunction.val_pow _ (xq _), h.ev_eq, (gt.2 _).1, map_pow, map_pow] at this

end SiegelZilberPink.ThetaNullArithmetic
