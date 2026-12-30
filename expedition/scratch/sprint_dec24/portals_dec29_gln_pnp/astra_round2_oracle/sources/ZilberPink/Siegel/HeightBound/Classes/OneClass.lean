import ZilberPink.Siegel.HeightBound.Classes.PowerBounded
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.OneClassEstimate
open Matrix Complex
open SiegelZilberPink.ScaleAuxiliaryFunction (AZ IntegralClosureRat K0 val intPolyEval Model Sep Sat HasPolyHouseBound PS)
open SiegelZilberPink.MumfordTateComplexityBound (Fld ThetaPointInField House)

def fR (n X : ℕ) : ℕ := (n + 3) * X * X
def fK (n c X : ℕ) : ℕ := c * (fR n X * (n + 4 + (X ^ c + 1) * fR n X) ^ n) + 1
def fY (n c X : ℕ) : ℕ := (X + fK n c X) ^ c + X ^ c + X
def fE (n c X W N : ℕ) : ℕ := (W + N + N * W + N * W * fR n X + 2) ^ c
def fF (n c c' X l W N : ℕ) : ℕ := N * ((n + 3) * (N * W)) + N * (fE n c' X W N + 1) +
  (X * (fE n c' X W N + X * ((n + 3) * (N * W))) + X + l) + X ^ c

theorem exists_fF_le_pow (n c2 c3 c4 c5 c6 : ℕ) : ∃ c : ℕ, ∀ X, 2 ≤ X → ∀ l N, l ≤ fY n c2 X ^ c6 → N ≤ (X + l) ^ c4 →
    fF n c2 c5 X l ((X + l) ^ c3) N ≤ X ^ c := by
  have hR : PowerBounded₂ (fR n) := ((PowerBounded₂.const _).mul PowerBounded₂.id).mul PowerBounded₂.id
  have hK : PowerBounded₂ (fK n c2) := ((PowerBounded₂.const _).mul (hR.mul (((PowerBounded₂.const (n + 4)).add
    (((PowerBounded₂.id.pow c2).add (PowerBounded₂.const 1)).mul hR)).pow n))).add (PowerBounded₂.const 1)
  have hY : PowerBounded₂ (fY n c2) := (((PowerBounded₂.id.add hK).pow c2).add (PowerBounded₂.id.pow c2)).add PowerBounded₂.id
  have hl : PowerBounded₂ fun X => fY n c2 X ^ c6 := hY.pow c6
  have hW := (PowerBounded₂.id.add hl).pow c3
  have hN := (PowerBounded₂.id.add hl).pow c4
  have hE := ((((hW.add hN).add (hN.mul hW)).add ((hN.mul hW).mul hR)).add (PowerBounded₂.const 2)).pow c5
  have hD := (PowerBounded₂.const (n + 3)).mul (hN.mul hW)
  obtain ⟨c, hc⟩ := (((hN.mul hD).add (hN.mul (hE.add (PowerBounded₂.const 1)))).add
    (((PowerBounded₂.id.mul (hE.add (PowerBounded₂.id.mul hD))).add PowerBounded₂.id).add hl)).add (PowerBounded₂.id.pow c2)
  refine ⟨c, fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h3 : N ≤ (X + fY n c2 X ^ c6) ^ c4 := h2.trans (by gcongr)
  have h4 : (X + l) ^ c3 ≤ (X + fY n c2 X ^ c6) ^ c3 := by gcongr
  generalize (X + l) ^ c3 = W at h4
  unfold fF fE
  beta_reduce
  gcongr

theorem ax_num {n c C R N W b : ℕ} (hN : 0 < N) (hW : 0 < W)
    (h : b * (c * (R * (n + 4 + (C + 1) * R) ^ n) + 1) ≤ c * N) :
    N * W * R * b * ((n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + 1) ^ n < N * (N * W) ^ (n + 1) := by
  have D0 : 0 < N * W := Nat.mul_pos hN hW
  have h1 : (n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + 1 ≤ N * W * (n + 4 + (C + 1) * R) := by
    have : N * W * (n + 4 + (C + 1) * R) = (n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + N * W := by ring
    omega
  have h2 : R * (n + 4 + (C + 1) * R) ^ n * b < N := by
    generalize R * (n + 4 + (C + 1) * R) ^ n = a at h ⊢
    by_contra hh
    have h3 := Nat.mul_le_mul_left c (not_lt.1 hh)
    have h4 : b * (c * a + 1) = c * (a * b) + b := by ring
    have : b = 0 := by omega
    subst this
    simp at hh
    omega
  calc _ ≤ N * W * R * b * (N * W * (n + 4 + (C + 1) * R)) ^ n := by gcongr
    _ = R * (n + 4 + (C + 1) * R) ^ n * b * (N * W) ^ (n + 1) := by rw [mul_pow (N * W), pow_succ (N * W)]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right h2 (pow_pos D0 _)

theorem end_num {a X s b h : ℝ} (ha : 1 ≤ a) (hX : 1 ≤ X) (hb : 0 ≤ b) (e : a * X * s ≤ b + a * h) :
    s ≤ h / X + b := by
  have X0 : 0 < X := by linarith
  have h1 : 1 ≤ a * X := one_le_mul_of_one_le_of_one_le ha hX
  have h2 : a * X * (h / X + b) = a * h + a * X * b := by field_simp
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < a * X)
  rw [h2]
  nlinarith

theorem deg_le {K L : Type} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L) [FiniteDimensional K E]
    (x : E) : (minpoly K (x : L)).natDegree ≤ Module.finrank K E := by
  rw [← IntermediateField.minpoly_eq]
  exact minpoly.natDegree_le x

theorem core (hAX : ScaleAuxiliaryFunction.AuxiliaryFunctionExists) (hST : ScaleAuxiliaryFunction.MinpolyConstantTermBound) (hLV : LevelFieldPlaceProportion) (hH : ThetaSystemHouseBound) (hD : EmbeddingCountDegreeBound) (hLOC : MarkedPlaceCondition) (hDIV : LocalDivisionAtPlace) (hVAL : FunctionValuesHouseBound)
    (hPRF : NormProductFormula) (hP : SmallPrimeNotDividing) (g M m n : ℕ) (lv : IsGoodLevelWithMarking g M) : ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : Idx g M m) (c₀ : LevelCharacteristic g M) (t : ThetaNullType g M) (τ τ' : Pt g) (k : Fld) [NumberField k] (y : Fin m → k) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : IntegralClosureRat T →+* ℂ) (N : ℕ) (𝔥 : Lie g) (N₀ : ℕ) (v : MatrixTensorSquare₂ g ℤ)
    (v' : ℕ → MatrixTensorSquare₂ g ℤ) (𝒬 : Finset ℕ), Dat I c₀ t τ τ' (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    Adm' 𝔥 τ → IsProj 𝔥 N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → X < l →
        l ≠ p → MM l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (un l c₀ τ) (un l c₀ τ') O t) →
    Small τ (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, hLV⟩ := hLV g M m n lv
  obtain ⟨c3, hH⟩ := hH g M m n lv.1 (level_pos₂ lv)
  obtain ⟨c4, hD⟩ := hD g M m n lv
  obtain ⟨c5, hAX⟩ := hAX n
  obtain ⟨c6, hP⟩ := hP
  obtain ⟨c, hc⟩ := exists_fF_le_pow n c2 c3 c4 c5 c6
  refine ⟨c, fun L _ _ _ I c₀ t τ τ' k _ y X Z T ξ ev N 𝔥 N₀ v v' 𝒬 hd hZ hz had hpr hk hN₀ hQ => ?_⟩
  have X2 := hd.two
  have hc2 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X X2 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases hLV L I c₀ t τ τ' _ X Z T ξ ev N 𝔥 N₀ v (fK n c2 X) hd (hc2.trans hZ) had hpr hN₀ with
    h | ⟨J, Nb, hJ, hJd, Nb0, hNb, hl⟩
  · exact .inl (small_mono h (by exact_mod_cast hc2))
  right
  obtain ⟨l, lp, Yl, lY, lN⟩ := hP (fY n c2 X) Nb (X2.trans (Nat.le_add_left _ _)) Nb0
    (hNb.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have Xl : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) Yl
  obtain ⟨G, ev', O, hd', ok, hto, sep, ov, hex, hB⟩ := hl l lp lN
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) Yl)
  obtain ⟨B, hBc, sat, hB⟩ := hB (v' l)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ _ X Z T ξ ev' N l G hd'.mod X2 odd ok
  obtain ⟨fd, hN⟩ := hD L I c₀ _ X Z T ξ ev' N l G hd'.mod X2 lp.pos ok
  have hF := hc X X2 l _ lY hN
  have N0 : 0 < Module.finrank (K0 T) (G.K T ξ) := Module.finrank_pos
  have W0 : 0 < (X + l) ^ c3 := pow_pos (by omega) _
  have XW : X ^ c3 ≤ (X + l) ^ c3 := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, ψ0, hψ, hψB⟩ := hAX L T hd'.mod.basis κ x ((X + l) ^ c3) (X ^ c2) _ _ _ J O (G.K T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono XW (pow_le_pow_right₀ one_le_two XW)) hJ hJd sep ov sat
    (ax_num N0 W0 hBc)
  have hdeg : ScaleAuxiliaryFunction.deg T (ψ : L) ≤ Module.finrank (K0 T) (G.K T ξ) := deg_le _ ψ
  generalize Module.finrank (K0 T) (G.K T ξ) = N₁ at hF N0 hψ hψB hdeg
  generalize (X + l) ^ c3 = W at hF W0 hψ hψB
  have eD : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have eM : N₁ * W * fR n X = X * ((n + 3) * (N₁ * W)) * X := by unfold fR; ring
  rw [eD] at hψ
  change HasPolyHouseBound T (ψ : L) _ (2 ^ fE n c5 X W N₁) at hψ
  rw [eM] at hψB
  unfold fF at hF
  have D0 : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ hψB D0
  generalize fE n c5 X W N₁ = E at hF hψ
  have x0 : val ev' (ψ : L) ≠ 0 := fun e => ψ0 (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ ev' ψ D E N₁ Z hd'.mod.indep hψ hdeg (by omega) (by omega) e))
  have B1 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := hVAL m _ L _ X Z T ξ ev' N ψ D _ hd'.mod B1 hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have hz' : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  have main := hPRF k (Fin m) y (y I.z) (val ev' ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * l) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le B1 (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, pN⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, p2, w, wp, wy, wz, hM⟩ := hQ p hp
      refine ⟨pp, w, wp, wz, fun O' e => ?_⟩
      subst e
      have vp : O'.valuation (p : ℂ) < 1 := by simpa using (comap_lt _ O' _).1 wp
      have pN' : ¬ p ∣ N := fun h => pN (h.mul_right _)
      have vN := val_cop O' vp pp pN'
      have v2N : O'.valuation (2 * N : ℂ) = 1 := by
        have := val_cop O' vp pp (n := 2 * N) fun h => ((Nat.Prime.dvd_mul pp).1 h).elim
          (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 h)) pN'
        simpa using this
      have hM' := hM O' rfl l lp Xl (by rintro rfl; exact pN (Dvd.intro_left _ rfl))
      refine hDIV m n L _ X Z T ξ ev' N I.z Q (G.K T ξ) O O' ψ _ hd'.mod hT
        (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) ψ.2 hψ.1 ov vN wy fun σ h1 h2 => ?_
      exact hψB _ (hB σ h1 (hLOC g M m n lv L I c₀ t τ τ' _ X Z T ξ ev' N l G v (v' l) O' (pl O σ) hd' lp odd ok hto
        hz' v2N wy hM' (valuationOver_conjugatePlace_of_over ov σ) ((comap_lt _ O _).2 h1) h2 fun ht => hex ht σ h1)))
  have l2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hlog : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) l2
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := end_num (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) D0)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := sum_log_le (𝒬.filter fun p => p ∣ N * l) (Nat.mul_pos hd'.mod.pos lp.pos) fun p hp =>
    ⟨(hQ p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have s3 := log_le_of_pow (a := X + l) (Nat.mul_pos hd'.mod.pos lp.pos)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le Nat.lt_two_pow_self.le)
  have s4 : ((X * (E + X * D) : ℕ) : ℝ) + (X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * l]
  linarith

theorem cls_of : ClassesOfParts := by
  intro h2 hAX hST hREL hLV hH hD hLOC hDIV hVAL hPRF hP g M m lv
  choose cn hcn using fun n => core hAX hST hLV hH hD hLOC hDIV hVAL hPRF hP g M m n lv
  obtain ⟨c1, hR⟩ := hREL g M m
  obtain ⟨C, hC1, hC⟩ : ∃ C, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨c1 + ∑ n ∈ Finset.range m, cn n, Nat.le_add_right _ _,
    fun n hn => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨C', h2⟩ := h2 m C
  refine ⟨C' * (C + 1), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 hat his hz had hpr P2 hk hN hQ => ?_⟩
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) P2 with ⟨G, Q, G0, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, PX, XP, mod, hdiv⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have G1 : 0 < G.natAbs := Int.natAbs_pos.2 G0
    have s1 := sum_log_le 𝒬 G1 fun p hp => by
      obtain ⟨pp, -, w, wp, wy, wz, -⟩ := hQ p hp
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := val_cop w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (ScaleAuxiliaryFunction.aeval_mem w wy Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
    have s2 := log_le_of_pow (a := P ^ C') G1 (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have s3 : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have X2 : 2 ≤ X := P2.trans PX
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left XP _)
    exact_mod_cast this
  rcases hcn n L I c₀ t τ τ' k y X (X ^ C) T ξ ev N' 𝔥 N v v' 𝒬
    ⟨X2, mod, hdiv, hat, hR _ L _ X _ T ξ ev N' I t mod X2 (up _ hC1) (is_map (algebraMap k ℂ) his PX)⟩
    (up _ (hC n nm)) hz had hpr (hk.trans PX) (hN.trans (Nat.pow_le_pow_right two_pos PX)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, wy, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, wy, wz, fun O e l lp hl => hM O e l lp (lt_of_le_of_lt PX hl)⟩) with h | h
  · exact .inl (small_mono h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 PX)) top))
end SiegelZilberPink.SiegelHeightBound.OneClassEstimate
