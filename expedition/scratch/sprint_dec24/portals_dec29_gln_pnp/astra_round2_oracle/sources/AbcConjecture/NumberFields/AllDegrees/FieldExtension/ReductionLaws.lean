import AbcConjecture.NumberFields.AllDegrees.ScalarExtension

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module

namespace RedLawsProof

private theorem castMatrix_mul₂ (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : intCastMatrix₂ R (s * t) = intCastMatrix₂ R s * intCastMatrix₂ R t :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem castMatrix_one₂ (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    intCastMatrix₂ R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem castMatrix_selection₂ (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : intCastMatrix₂ R (sel ℤ f) = sel R f :=
  selectionMatrix_map₄ (Int.castRingHom R) f

private theorem cast_transpose_selection (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    intCastMatrix₂ R (Matrix.transpose (sel ℤ f)) = Matrix.transpose (sel R f) := by
  show (Matrix.transpose (sel ℤ f)).map _ = _
  rw [Matrix.transpose_map]
  exact congrArg Matrix.transpose (castMatrix_selection₂ R f)

private theorem selection_symm_mul_selection₃ (R : Type) [CommRing R] {α β : Type} [Fintype α] [DecidableEq β] (e : α ≃ β) :
    sel R e.symm * sel R e = 1 := by
  rw [sel_mul_sel_eq_sel_comp, e.self_comp_symm, sel_id_eq_one]

private theorem selection_mul_selection_symm₂ (R : Type) [CommRing R] {α β : Type} [Fintype β] [DecidableEq α] (e : α ≃ β) :
    sel R e * sel R e.symm = 1 := by
  rw [sel_mul_sel_eq_sel_comp, e.symm_comp_self, sel_id_eq_one]

private theorem red_map_of_inv (A : Arith) (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (hst : s * t = 1) (hts : t * s = 1) (X : A.M.Sub ι) :
    A.red P (X.map (intCastMatrix₂ ℚ t)) = (A.red P X).map (intCastMatrix₂ _ t) := by
  refine le_antisymm ?_ (A.red_map P t X).1
  have h := (A.red_map P s (X.map (intCastMatrix₂ ℚ t))).1
  rw [PP.Sub.map_map, ← castMatrix_mul₂, hst, castMatrix_one₂, PP.Sub.map_one] at h
  calc A.red P (X.map (intCastMatrix₂ ℚ t))
      = ((A.red P (X.map (intCastMatrix₂ ℚ t))).map (intCastMatrix₂ _ s)).map (intCastMatrix₂ _ t) := by
        rw [PP.Sub.map_map, ← castMatrix_mul₂, hts, castMatrix_one₂, PP.Sub.map_one]
    _ ≤ (A.red P X).map (intCastMatrix₂ _ t) := PP.Sub.map_mono _ h

private theorem reduction_comap_selection (A : Arith) (P : Nat.Primes) {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (Z : A.M.Sub α) : A.red P (Z.comap (sel ℚ e)) = (A.red P Z).comap (sel _ e) := by
  classical
  rw [← PP.Sub.map_eq_comap (selection_symm_mul_selection₃ ℚ e) (selection_mul_selection_symm₂ ℚ e),
    ← PP.Sub.map_eq_comap (selection_symm_mul_selection₃ _ e) (selection_mul_selection_symm₂ _ e), ← castMatrix_selection₂,
    red_map_of_inv A P (selection_mul_selection_symm₂ ℤ e) (selection_symm_mul_selection₃ ℤ e), castMatrix_selection₂]

private theorem regular_selection₃ {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n]
    (b : Basis n R S) (f : κ → ι) : regular b (sel S f) = sel R (fun k : κ × n => (f k.1, k.2)) := by
  classical
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : c = a
    · subst h'; simp [regular, sel]
    · simp [regular, sel, h', Ne.symm h']
  · simp [regular, sel, h]

private theorem act_pairRow {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {W : Type*} [AddCommGroup W] [Module (Kbar π.1) W] {ι : Type} [Fintype ι]
    (x : ι × Fin (finrank ℚ 𝔽) → W) (i : ι) : act W (pairRow ω π ι) x i = ∑ j, π.res (ω j) • x (i, j) := by
  classical
  rw [act_apply, Fintype.sum_prod_type]
  simp [pairRow, ite_smul]

private theorem sum_repr_res {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) (y : 𝓞 𝔽) : ∑ a, ((ω.repr y a : ℤ) : Kbar π.1) * π.res (ω a) = π.res y := by
  conv_rhs => rw [← ω.sum_repr y]
  simp [map_sum, zsmul_eq_mul]

private theorem pairRow_mul_regular {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) :
    pairRow ω π κ * intCastMatrix₂ (Kbar π.1) (regular ω t) = t.map π.res * pairRow ω π ι := by
  classical
  ext k ⟨i, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [pairRow, regular, intCastMatrix₂, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  rw [← map_mul, ← sum_repr_res ω π]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private theorem regular_toField {A : Arith} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : PartitionModelExtensionParty A.toLeveledPartitionPartyModel 𝔽 ω) {ι κ : Type} [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : regular E.b (toField t) = intCastMatrix₂ ℚ (regular ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [regular, toField, intCastMatrix₂, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, E.b_eq]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • E.b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, E.b_eq, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]

private theorem act_slot {R : Type} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W] {ι J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (j : J) (u : ι → W) (i : ι) (j' : J) :
    act W (Matrix.transpose (sel R fun i : ι => (i, j))) u (i, j') = if j' = j then u i else 0 := by
  classical
  rw [act_apply]
  by_cases h : j' = j
  · subst h; simp [sel, Matrix.transpose_apply]
  · simp [sel, Matrix.transpose_apply, h]

private theorem red_pi (A : Arith) (P : Nat.Primes) {ι J : Type} [Fintype ι] [Fintype J] (U : A.M.Sub ι) :
    A.red P (PP.Sub.pi fun _ : J => U) = PP.Sub.pi fun _ : J => A.red P U := by
  classical
  apply le_antisymm
  · intro x hx
    refine PP.Sub.mem_pi.2 fun j => ?_
    have hU : (PP.Sub.pi fun _ : J => U).map (sel ℚ fun i : ι => (i, j)) ≤ U := by
      rintro _ ⟨y, hy, rfl⟩
      rw [act_sel_apply_eq_comp]
      exact PP.Sub.mem_pi.1 hy j
    have hle : (A.red P (PP.Sub.pi fun _ : J => U)).map (sel _ fun i : ι => (i, j)) ≤ A.red P U := by
      rw [← castMatrix_selection₂]
      refine le_trans (A.red_map P _ _).1 ((A.red P).monotone ?_)
      rwa [castMatrix_selection₂]
    have := hle ⟨x, hx, rfl⟩
    rwa [act_sel_apply_eq_comp] at this
  · intro x hx
    have hx' : x = ∑ j, act (A.res P).M.W (Matrix.transpose (sel (Kbar P) fun i : ι => (i, j))) (fun i => x (i, j)) := by
      funext ⟨i, j'⟩
      simp [Finset.sum_apply, act_slot]
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => ?_
    have hU : U.map (Matrix.transpose (sel ℚ fun i : ι => (i, j))) ≤ PP.Sub.pi fun _ : J => U := by
      rintro _ ⟨u, hu, rfl⟩
      refine PP.Sub.mem_pi.2 fun j' => ?_
      by_cases h : j' = j
      · subst h; simpa [act_slot] using hu
      · convert U.1.zero_mem using 1
        funext i
        simp [act_slot, h]
    have hle : (A.red P U).map (Matrix.transpose (sel _ fun i : ι => (i, j))) ≤ A.red P (PP.Sub.pi fun _ : J => U) := by
      rw [← cast_transpose_selection]
      refine le_trans (A.red_map P _ _).1 ((A.red P).monotone ?_)
      rwa [cast_transpose_selection]
    exact hle ⟨_, PP.Sub.mem_pi.1 hx j, rfl⟩

private theorem pi_map_pairRow {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {M : PP.{0} (Kbar π.1)} (V : M.Sub Unit) :
    (PP.Sub.pi fun _ : Fin (finrank ℚ 𝔽) => V).map (pairRow ω π Unit) = V := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have h : act M.W (pairRow ω π Unit) x = ∑ j, π.res (ω j) • fun i : Unit => x (i, j) := by
      funext i
      rw [act_pairRow]
      simp [Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (PP.Sub.mem_pi.1 hx j)
  · intro v hv
    refine ⟨fun p => ((ω.repr 1 p.2 : ℤ) : Kbar π.1) • v p.1, PP.Sub.mem_pi.2 fun j => ?_, ?_⟩
    · exact Submodule.smul_mem V.1 ((ω.repr 1 j : ℤ) : Kbar π.1) hv
    · funext i
      rw [act_pairRow]
      calc ∑ j, π.res (ω j) • ((ω.repr 1 j : ℤ) : Kbar π.1) • v i
          = (∑ j, ((ω.repr 1 j : ℤ) : Kbar π.1) * π.res (ω j)) • v i := by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
        _ = v i := by rw [sum_repr_res, map_one, one_smul]

private theorem red_oplus {A : Arith} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : PartitionModelExtensionParty A.toLeveledPartitionPartyModel 𝔽 ω) (π : Pair 𝔽) {ι κ : Type}
    [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.red π (S.oplus S' : E.B.M.Sub (ι ⊕ κ)) = (E.red π S).oplus (E.red π S') := by
  classical
  set e := (Equiv.sumProdDistrib ι κ (Fin (finrank ℚ 𝔽))).symm
  have hY : E.st.e (ι ⊕ κ) (S.oplus S') = ((E.st.e ι S).oplus (E.st.e κ S')).comap (sel ℚ e) := by
    rw [PP.Sub.oplus_eq, map_inf, E.st.comap, E.st.comap, regular_selection₃, regular_selection₃]
    ext x
    simp only [PP.Sub.coe_inf, Submodule.mem_inf, PP.Sub.mem_comap_selection_iff, PP.Sub.mem_oplus]
    rfl
  simp only [PartitionModelExtensionParty.red]
  rw [hY, reduction_comap_selection, A.red_oplus]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := PP.Sub.mem_oplus.1 (PP.Sub.mem_comap_selection_iff.1 hx)
    refine PP.Sub.mem_oplus.2 ⟨⟨_, h1, ?_⟩, ⟨_, h2, ?_⟩⟩ <;> funext i <;> simp [act_pairRow, e]
  · rintro ⟨⟨u, hu, hu'⟩, ⟨u', hv, hv'⟩⟩
    refine ⟨fun p => Sum.elim (fun i => u (i, p.2)) (fun k => u' (k, p.2)) p.1, ?_, ?_⟩
    · exact PP.Sub.mem_comap_selection_iff.2 (PP.Sub.mem_oplus.2 ⟨hu, hv⟩)
    · funext s
      rcases s with i | k
      · calc _ = act _ (pairRow ω π ι) u i := by rw [act_pairRow, act_pairRow]; rfl
          _ = y (Sum.inl i) := congrFun hu' i
      · calc _ = act _ (pairRow ω π κ) u' k := by rw [act_pairRow, act_pairRow]; rfl
          _ = y (Sum.inr k) := congrFun hv' k

end RedLawsProof

open RedLawsProof in
theorem redLawsHold : RedLawsHold := by
  intro A 𝔽 _ _ ω E π
  refine ⟨fun g ι _ S => ?_, fun ι κ _ _ S S' => red_oplus E π S S', fun ι κ _ _ t S => ?_, fun U => ?_⟩
  · simp only [PartitionModelExtensionParty.red]
    rw [E.act, A.red_act, ← ((A.res π.1).act.hom g).app_map]
  · simp only [PartitionModelExtensionParty.red]
    rw [E.st.map, regular_toField]
    calc ((A.red π.1 (E.st.e ι S)).map (pairRow ω π ι)).map (t.map π.res)
        = ((A.red π.1 (E.st.e ι S)).map (intCastMatrix₂ _ (regular ω t))).map (pairRow ω π κ) := by
          rw [PP.Sub.map_map, PP.Sub.map_map, pairRow_mul_regular]
      _ ≤ (A.red π.1 ((E.st.e ι S).map (intCastMatrix₂ ℚ (regular ω t)))).map (pairRow ω π κ) :=
          PP.Sub.map_mono _ (A.red_map π.1 _ _).1
  · simp only [PartitionModelExtensionParty.red]
    rw [E.e_ext, red_pi, pi_map_pairRow]

end AbcNumberFields.DegreeFree
