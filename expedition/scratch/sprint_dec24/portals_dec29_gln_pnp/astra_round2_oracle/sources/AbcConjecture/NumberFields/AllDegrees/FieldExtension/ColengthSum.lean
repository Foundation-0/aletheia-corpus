import AbcConjecture.NumberFields.AllDegrees.ScalarExtension

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module

universe u

section Characters
variable {K G T : Type} [Field K] [CommRing G]

private theorem span_characters (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) :
    Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a) = ⊤ := by
  classical
  by_contra hne
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  have lin : LinearIndependent K (fun τ : s => ((χ τ : G →* K) : G → K)) :=
    (linearIndependent_monoidHom G K).comp (fun τ : s => (χ τ : G →* K)) fun τ τ' h =>
      Subtype.ext (hχ τ.2 τ'.2 (RingHom.ext fun a => DFunLike.congr_fun h a))
  have coef : ∀ τ : s, f (fun σ => if τ = σ then 1 else 0) = 0 := by
    refine Fintype.linearIndependent_iff.1 lin (fun τ => f (fun σ => if τ = σ then 1 else 0)) (funext fun a => ?_)
    have h0 : f (fun τ : s => χ τ a) = 0 := hle (Submodule.subset_span ⟨a, rfl⟩)
    rw [LinearMap.pi_apply_eq_sum_univ] at h0
    simpa [Finset.sum_apply, mul_comm] using h0
  exact hf (LinearMap.ext fun v => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [coef])

private def stackRows {κ μ : Type} (s : Finset T) (R : T → Matrix κ μ K) : Matrix (κ × s) μ K :=
  Matrix.of fun p i => R p.2 p.1 i

variable {μ κ : Type} [Fintype μ] [Fintype κ] {M : FiniteLengthSystem.{u} K}

private theorem map_stackRows (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z : M.Sub μ} (hZ : ∀ a, Z.map (ρ a) ≤ Z) :
    Z.map (stackRows s R) = PP.Sub.pi fun τ : s => Z.map (R τ) := by
  classical
  have row : ∀ (τ : s) (x : μ → M.W), act M.W (R τ) x = fun k => act M.W (stackRows s R) x (k, τ) :=
    fun _ _ => rfl
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact PP.Sub.mem_pi.2 fun τ => ⟨x, hx, row τ x⟩
  · intro x hx
    choose z hz hzx using fun τ : s => PP.Sub.mem_map.1 (PP.Sub.mem_pi.1 hx τ)
    have idem : ∀ σ : s, ∃ w ∈ Z.1, ∀ τ : s,
        act M.W (R τ) w = (if τ = σ then (1 : K) else 0) • act M.W (R τ) (z σ) := by
      intro σ
      have span : ∀ v ∈ Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a),
          ∃ w ∈ Z.1, ∀ τ : s, act M.W (R τ) w = v τ • act M.W (R τ) (z σ) := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨a, rfl⟩ := hv
          exact ⟨act M.W (ρ a) (z σ), hZ a ⟨z σ, hz σ, rfl⟩, fun τ => by rw [← act_mul, hR, act_smul]⟩
        | zero => exact ⟨0, Z.1.zero_mem, fun τ => by simp⟩
        | add v v' _ _ hv hv' =>
          obtain ⟨w, hw, e⟩ := hv
          obtain ⟨w', hw', e'⟩ := hv'
          exact ⟨w + w', Z.1.add_mem hw hw', fun τ => by rw [map_add, e, e', Pi.add_apply, add_smul]⟩
        | smul c v _ hv =>
          obtain ⟨w, hw, e⟩ := hv
          exact ⟨c • w, Z.1.smul_mem c hw, fun τ => by rw [map_smul, e, Pi.smul_apply, smul_eq_mul, mul_smul]⟩
      exact span _ (by rw [span_characters s χ hχ]; trivial)
    choose w hw hwz using idem
    refine ⟨∑ σ, w σ, Z.1.sum_mem fun σ _ => hw σ, funext fun p => ?_⟩
    obtain ⟨k, τ⟩ := p
    have h := congrFun (row τ (∑ σ, w σ)) k
    rw [← h, map_sum, Finset.sum_apply]
    simp only [hwz, Pi.smul_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact congrFun (hzx τ) k

private theorem sum_rel_map_le (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z Z' : M.Sub μ} (hZ : ∀ a, Z.map (ρ a) ≤ Z)
    (hZ' : ∀ a, Z'.map (ρ a) ≤ Z') :
    ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) ≤ M.rel Z' Z :=
  calc ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) = ∑ τ : s, M.rel (Z'.map (R τ)) (Z.map (R τ)) :=
        (Finset.sum_coe_sort s _).symm
    _ = M.rel (PP.Sub.pi fun τ : s => Z'.map (R τ)) (PP.Sub.pi fun τ : s => Z.map (R τ)) :=
        (PreLen.rel_pi _ _ _).symm
    _ = M.rel (Z'.map (stackRows s R)) (Z.map (stackRows s R)) := by
        rw [map_stackRows s χ hχ R ρ hR hZ', map_stackRows s χ hχ R ρ hR hZ]
    _ ≤ M.rel Z' Z := PreLen.rel_map_le _ _ _ _

end Characters


section Extension
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}

private theorem regular_smul_one_apply {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n]
    [DecidableEq n] [DecidableEq ι] (b : Basis n R S) (a : S) (k i : ι) (j j' : n) :
    regular b (a • (1 : Matrix ι ι S)) (k, j) (i, j') = if k = i then Algebra.leftMulMatrix b a j j' else 0 := by
  by_cases h : k = i
  · subst h
    simp [regular]
  · simp [regular, h]

private theorem castMatrix_mul_eq_mul (L : Type) [CommRing L] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : intCastMatrix₂ L (s * t) = intCastMatrix₂ L s * intCastMatrix₂ L t :=
  Matrix.map_mul (f := Int.castRingHom L)

private theorem regular_castMatrix₂ {n ι κ : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℤ) :
    regular b (intCastMatrix₂ 𝔽 t) = intCastMatrix₂ ℚ (amplify n t) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [regular, amplify, intCastMatrix₂, Matrix.of_apply, Matrix.map_apply]
  rw [map_intCast (Algebra.leftMulMatrix b), ← Matrix.diagonal_intCast]
  by_cases h : j = j'
  · subst h
    simp
  · simp [h]

private theorem repr_coe {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽)
    (j : Fin (finrank ℚ 𝔽)) : b.repr (y : 𝔽) j = (ω.repr y j : ℚ) := by
  have e : (y : 𝔽) = ∑ i, ((ω.repr y i : ℤ) : ℚ) • b i := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem regular_smul_one_cast {ι : Type} [DecidableEq ι] {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽}
    (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    regular b ((a : 𝔽) • (1 : Matrix ι ι 𝔽)) = intCastMatrix₂ ℚ (regular ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [regular_smul_one_apply, intCastMatrix₂, Matrix.map_apply]
  split_ifs
  · rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb, ← repr_coe hb]
    push_cast
    rfl
  · simp

private theorem regular_mul_amplify {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (a : 𝓞 𝔽)
    (t : Matrix κ ι ℤ) :
    regular ω (a • (1 : Matrix κ κ (𝓞 𝔽))) * amplify (Fin (finrank ℚ 𝔽)) t =
      amplify (Fin (finrank ℚ 𝔽)) t * regular ω (a • (1 : Matrix ι ι (𝓞 𝔽))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, regular_smul_one_apply, amplify, mul_comm]

private theorem pairRow_mul_regular (π : Pair 𝔽) {κ : Type} [Fintype κ] [DecidableEq κ] (a : 𝓞 𝔽) :
    pairRow ω π κ * intCastMatrix₂ (Kbar π.1) (regular ω (a • (1 : Matrix κ κ (𝓞 𝔽)))) = π.res a • pairRow ω π κ := by
  ext k ⟨i, j⟩
  have key : ∑ j', π.res (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : Kbar π.1) = π.res a * π.res (ω j) := by
    have h1 : ∀ j', π.res (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : Kbar π.1) =
        π.res ((Algebra.leftMulMatrix ω a j' j) • ω j') := fun j' => by rw [map_zsmul, zsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun j' _ => h1 j', ← map_sum, ← map_mul]
    congr 1
    simp only [Algebra.leftMulMatrix_eq_repr_mul]
    exact ω.sum_repr (a * ω j)
  by_cases h : k = i
  · subst h
    simp [Matrix.mul_apply, Fintype.sum_prod_type, pairRow, regular_smul_one_apply, intCastMatrix₂, key]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, pairRow, regular_smul_one_apply, intCastMatrix₂, h]

private theorem castMatrix_mul_pairRow (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) :
    intCastMatrix₂ (Kbar π.1) t * pairRow ω π ι = pairRow ω π κ * intCastMatrix₂ (Kbar π.1) (amplify (Fin (finrank ℚ 𝔽)) t) := by
  classical
  ext k ⟨i, j⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, pairRow, amplify, intCastMatrix₂, mul_comm]

end Extension

section Stable
variable {A : Arith} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : PartitionModelExtensionParty A.toLeveledPartitionPartyModel 𝔽 ω)

private theorem stable_e {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ) (a : 𝓞 𝔽) :
    (E.st.e μ U).map (intCastMatrix₂ ℚ (regular ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤ E.st.e μ U := by
  rw [← regular_smul_one_cast E.b_eq, ← E.st.map]
  refine OrderHomClass.mono (E.st.e μ) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [act_smul, act_one]
  exact U.1.smul_mem _ hx

private theorem stable_red (P : Nat.Primes) {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ) (a : 𝓞 𝔽) :
    (A.red P (E.st.e μ U)).map (intCastMatrix₂ (Kbar P) (regular ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤
      A.red P (E.st.e μ U) :=
  (A.red_map P _ _).1.trans ((A.red P).monotone (stable_e E U a))

end Stable

theorem redSumOf : RedSumOf := by
  intro prime A 𝔽 _ _ ω E P s ι κ _ _ t S
  classical
  have hY : E.st.e κ (S.map (intCastMatrix₂ 𝔽 t)) = (E.st.e ι S).map (intCastMatrix₂ ℚ (amplify (Fin (finrank ℚ 𝔽)) t)) := by
    rw [E.st.map, regular_castMatrix₂]
  refine le_trans ?_ (A.red_map P (amplify (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)).2
  have e1 : ∀ τ : 𝓞 𝔽 →+* Witt P, E.red ⟨P, τ⟩ (S.map (intCastMatrix₂ 𝔽 t)) =
      (A.red P ((E.st.e ι S).map (intCastMatrix₂ ℚ (amplify (Fin (finrank ℚ 𝔽)) t)))).map (pairRow ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [PartitionModelExtensionParty.red, hY]
  have e2 : ∀ τ : 𝓞 𝔽 →+* Witt P, (E.red ⟨P, τ⟩ S).map (intCastMatrix₂ _ t) =
      ((A.red P (E.st.e ι S)).map (intCastMatrix₂ (Kbar P) (amplify (Fin (finrank ℚ 𝔽)) t))).map (pairRow ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [PartitionModelExtensionParty.red, PP.Sub.map_map, PP.Sub.map_map, castMatrix_mul_pairRow]
  simp only [e1, e2]
  have hZ' : ∀ a : 𝓞 𝔽, (A.red P ((E.st.e ι S).map (intCastMatrix₂ ℚ (amplify (Fin (finrank ℚ 𝔽)) t)))).map
      (intCastMatrix₂ (Kbar P) (regular ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        A.red P ((E.st.e ι S).map (intCastMatrix₂ ℚ (amplify (Fin (finrank ℚ 𝔽)) t))) := fun a => by
    rw [← hY]
    exact stable_red E P _ a
  have hZ : ∀ a : 𝓞 𝔽, ((A.red P (E.st.e ι S)).map (intCastMatrix₂ (Kbar P) (amplify (Fin (finrank ℚ 𝔽)) t))).map
      (intCastMatrix₂ (Kbar P) (regular ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        (A.red P (E.st.e ι S)).map (intCastMatrix₂ (Kbar P) (amplify (Fin (finrank ℚ 𝔽)) t)) := fun a => by
    rw [PP.Sub.map_map, ← castMatrix_mul_eq_mul, regular_mul_amplify, castMatrix_mul_eq_mul, ← PP.Sub.map_map]
    exact PP.Sub.map_mono _ (stable_red E P S a)
  refine sum_rel_map_le s (fun τ => Pair.res ⟨P, τ⟩) ?_ (fun τ => pairRow ω ⟨P, τ⟩ κ)
    (fun a => intCastMatrix₂ (Kbar P) (regular ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) (fun τ a => pairRow_mul_regular ⟨P, τ⟩ a)
    hZ hZ'
  intro τ _ τ' _ h
  exact (prime 𝔽 P).2 τ τ' fun a => DFunLike.congr_fun h a

end AbcNumberFields.DegreeFree
