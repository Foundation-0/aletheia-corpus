import ZilberPink.Siegel.HeightBound.Branches.Basic
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.R
open Matrix Complex Filter Topology
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace sym upperTriangleCoords HS Tot Fib IsCov UpperHalfPlaneSet₃ actF actV SiegelComplexStructureOfCoords)
open SiegelZilberPink.ScaleAuxiliaryFunction (IC AZ IntegralClosureRat K0 val intPolyEval Model HasPolyHouseBound PS)
variable {g M m n : ℕ}

theorem analyticAt_doubledProjection (j : Bool) (v : SymmetricCoordinateSpace (g + g)) : AnalyticAt ℂ (prV j) v := by
  refine analyticAt_pi_iff.2 fun p => ?_
  simp only [prV, upperTriangleCoords, sym, submatrix_apply, of_apply]
  split_ifs <;> exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) _).analyticAt v
theorem Ai_un_along_branch (H : SiegelNullsSystem) (tha : ThetaRationalCharAnalytic) (hM : 0 < M) (h4 : 4 ∣ M) {r : ℝ} {y : Fin n → ℂ} {β : ℂ → SymmetricCoordinateSpace g} {c₀ : LevelCharacteristic g M}
    (hβ : AnalyticOnNhd ℂ β UpperHalfPlaneSet₃) (h : ∀ u ∈ UpperHalfPlaneSet₃, sym (β u) ∈ siegel g ∧ thetaNull₂ M (sym (β u)) c₀ ≠ 0 ∧
      ∀ c, ratio M c₀ (sym (β u)) c ∈ IntegralClosureRat (ray r y u)) {l : ℕ} (hl : 0 < l) (a : SymplecticIntVec g) :
    IsAnalyticIntegralOnRay r y fun u => un l c₀ (sym (β u)) a := by
  refine predicate_iff_characterization.2 ⟨fun u hu => ((tha g _ _ (h u hu).1).comp (hβ u hu)).div ((tha g _ _ (h u hu).1).comp (hβ u hu))
    (h u hu).2.1, fun u hu => ?_⟩
  have h1 := (int_sys hM h4 (by omega) (system_normalisedNulls H hl c₀ (h u hu).1) _ fun b c hc => by
    rw [normalisedNulls_smul_eq_ratio hM hl hc]; exact (h u hu).2.2 c).2 a
  have h2 := mul_mem (ScaleAuxiliaryFunction.ratCast_mem_integralClosureRat (ray r y u) ((2 : ℚ) ^ g)⁻¹) h1
  push_cast at h2
  rwa [inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)] at h2
theorem bra (H : SiegelNullsSystem) (tha : ThetaRationalCharAnalytic) : BranchCoordinates := by
  rintro g M m n ⟨-, ⟨𝒯, ⟨hM, h4, -⟩, -⟩, -⟩ L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ r y β - hξ C B
  have h1 : ∀ u ∈ UpperHalfPlaneSet₃, ∀ i, (β u).2 i ∈ IntegralClosureRat (ray r y u) := fun u hu i => by
    obtain ⟨-, φ, a, b⟩ := C.pts _ (B.2 u hu)
    have a' : ray r y u = _ := a
    rw [a', show (β u).2 i = _ from b i]
    exact ScaleAuxiliaryFunction.mem_integralClosureRat.2 fun O h h' => ScaleAuxiliaryFunction.mem_integralClosureRat.1 (val_mem_ratIntegralClosure φ (hξ i)) O (fun k => by simpa only [optionCoord_finSuccEquiv] using h (finSuccEquiv n k)) h'
  have h2 : ∀ j, AnalyticOnNhd ℂ (fun u => prV j (β u).1) UpperHalfPlaneSet₃ := fun j u hu =>
    (analyticAt_doubledProjection j _).comp (analyticAt_fst.comp (B.1 u hu))
  refine ⟨fun i => predicate_iff_characterization.2 ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => h1 u hu i⟩,
    fun l hl a => ⟨Ai_un_along_branch H tha hM h4 (h2 false) (fun u hu => ?_) hl a, Ai_un_along_branch H tha hM h4 (h2 true) (fun u hu => ?_) hl a⟩⟩
  · obtain ⟨a1, -, a2, -, -, a3⟩ := (C.pts _ (B.2 u hu)).1
    exact ⟨a1, a2, fun c => (a3 c).1 ▸ h1 u hu _⟩
  · obtain ⟨-, a1, -, a2, -, a3⟩ := (C.pts _ (B.2 u hu)).1
    exact ⟨a1, a2, fun c => (a3 c).2 ▸ h1 u hu _⟩

section
variable {σ L : Type} [Field L] [CharZero L] {T : σ → L} {l : ℕ} {ζ : ℤ → L} {U : SymplecticIntVec g → L}
theorem sys_gen (H : SiegelNullsSystem) (hM : 0 < M) (hl : 0 < l) (j : L →+* ℂ) {c₀ : LevelCharacteristic g M} {τ : Pt g} (hτ : τ ∈ siegel g)
    (h1 : ∀ k, j (ζ k) = zC (2 * l) k) (h2 : ∀ a, j (U a) = un l c₀ τ a) {x : LevelCharacteristic g M → L}
    (h3 : ∀ c, j (x c) = ratio M c₀ τ c) : Sys (2 * (l : ℤ)) ζ U ∧
      ∀ (b : SymplecticIntVec g) (c : LevelCharacteristic g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → U ((l : ℤ) • b) = x c :=
  ⟨ThetaNullArithmetic.sys_comap j j.injective (by simp only [h1, h2]; exact system_normalisedNulls H hl c₀ hτ),
    fun b c hc => j.injective (by rw [h2, h3, normalisedNulls_smul_eq_ratio hM hl hc])⟩
theorem hs_sys (hM : 0 < M) (h4 : 4 ∣ M) (hl : 0 < l) (S : Sys (2 * (l : ℤ)) ζ U) {D : ℕ} {B : ℝ}
    (h : ∀ (b : SymplecticIntVec g) (c : LevelCharacteristic g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → HasPolyHouseBound T (U ((l : ℤ) • b)) D B) :
    (∀ k, HasPolyHouseBound T (ζ k) 0 1) ∧ ∀ a, HasPolyHouseBound T (2 ^ g * U a) D (2 ^ g * 2 ^ g * B) := by
  obtain ⟨a1, a2⟩ := int_sys hM h4 (by omega) S _ fun b c hc => (h b c hc).1
  have a3 : ∀ a, U a ∈ IntegralClosureRat T := fun a => mem_ratIntegralClosure_of_natCast_mul_mem (N := 2 ^ g) (by positivity) (by exact_mod_cast a2 a)
  have h0 : 2 * (l : ℤ) ≠ 0 := by omega
  have S' : ∀ φ : IntegralClosureRat T →+* ℂ, Sys (2 * (l : ℤ)) (fun k => val φ (ζ k)) fun a => val φ (U a) := fun φ => by
    simp only [ScaleAuxiliaryFunction.val_of φ (a3 _), ScaleAuxiliaryFunction.val_of φ (ScaleAuxiliaryFunction.mem_AQ_of_mem_AZ (a1 _))]
    exact ThetaNullArithmetic.sys_map (ThetaNullArithmetic.sys_comap (IntegralClosureRat T).subtype Subtype.val_injective S) φ
  have z : ∀ (φ : IntegralClosureRat T →+* ℂ) k, ‖val φ (ζ k)‖ = 1 := fun φ k =>
    norm_eq_one_of_pow_eq_one (ThetaNullArithmetic.zpow_one (S' φ) k) (by have := Int.natAbs_pos.2 h0; positivity)
  refine ⟨fun k => ⟨a1 k, fun φ ρ _ _ => by simp [z]⟩, fun a => ⟨a2 a, fun φ ρ h1 h2 => ?_⟩⟩
  have b := ThetaNullArithmetic.arch (S' φ) h0 (B := B * ρ ^ D) (fun x => by
    obtain ⟨c, b, k, e, hc⟩ := exists_levelCharacteristic_add_four_smul hM h4 ((2 : ℤ) • x)
    obtain ⟨j, hj⟩ := system_add_four_smul_eq_mul (S' φ) b k
    rw [mul_comm 2, mul_smul, e]
    refine (congrArg norm hj).trans_le ?_
    rw [norm_mul, z, one_mul]; exact (h b c hc).2 φ ρ h1 h2) a
  have e : (2 : L) ^ g = ((2 ^ g : ℕ) : L) := by push_cast; rfl
  rw [e, ScaleAuxiliaryFunction.val_mul φ (natCast_mem _ _) (a3 a), ScaleAuxiliaryFunction.val_natCast, norm_mul, mul_assoc, mul_assoc]
  simpa using b
theorem sys_mem {K : Type} [Field K] [Algebra K L] (hl : 0 < l) (S : Sys (2 * (l : ℤ)) ζ U) (E : IntermediateField K L)
    (h1 : ζ 1 ∈ E) (h2 : ∀ a : SymplecticIndex g → Fin (4 * l), U (fun i => (a i : ℕ)) ∈ E) : (∀ k, ζ k ∈ E) ∧ ∀ a, U a ∈ E := by
  have a1 : ∀ k : ℕ, ζ k ∈ E := fun k => by rw [← mul_one (k : ℤ), ThetaNullArithmetic.zeta_nat_mul S]; exact pow_mem h1 k
  have a2 : ∀ k, ζ k ∈ E := fun k => by
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact a1 k
    · rw [eq_inv_of_mul_eq_one_right (ThetaNullArithmetic.zneg S k)]; exact inv_mem (a1 k)
  refine ⟨a2, fun a => ?_⟩
  have h0 : (0 : ℤ) < 4 * l := by omega
  have : ∀ i, ∃ (b : Fin (4 * l)) (k : ℤ), a i = (b : ℕ) + 2 * (2 * l) * k := fun i => by
    have p := Int.emod_nonneg (a i) h0.ne'
    have q := Int.emod_lt_of_pos (a i) h0
    refine ⟨⟨(a i % (4 * l)).toNat, by omega⟩, a i / (4 * l), ?_⟩
    rw [Int.toNat_of_nonneg p]; linear_combination -Int.emod_add_mul_ediv (a i) (4 * l)
  choose b k e using this
  rw [show a = (fun i => ((b i : ℕ) : ℤ)) + (2 * (2 * (l : ℤ))) • k from funext e, S.per]
  exact mul_mem (a2 _) (h2 b)
end
theorem exists_exponent_level_pow_le (g m : ℕ) : ∃ c : ℕ, ∀ X l : ℕ, 2 ≤ X → m + 1 + ((4 * l) ^ (g + g) + (4 * l) ^ (g + g)) ≤ (X + l) ^ c ∧
    g + g + X ≤ X ^ c := by
  refine ⟨(m + 1 + ((4 + 1) * (g + g) + (4 + 1) * (g + g) + 1) + 1) + (g + g + 1 + 1), fun X l hX => ⟨?_, ?_⟩⟩
  · have hW : (2 : ℝ) ≤ X + l := by exact_mod_cast hX.trans (Nat.le_add_right X l)
    have a := ThetaGaloisAction.pow_le_pow_mul_of_le_pow (by positivity) (ThetaGaloisAction.mul_le_pow_add_of_le_pow hW (Nat.cast_nonneg l) (ThetaGaloisAction.natCast_le_pow_of_two_le₄ hW 4) (n := 1) (by simp)) (g + g)
    exact_mod_cast ThetaGaloisAction.le_pow_of_le_pow_of_le hW (ThetaGaloisAction.add_le_pow_add_succ_of_le_pow hW (ThetaGaloisAction.natCast_le_pow_of_two_le₄ hW (m + 1)) (ThetaGaloisAction.add_le_pow_add_succ_of_le_pow hW a a)) (Nat.le_add_right _ _)
  · have hW : (2 : ℝ) ≤ X := by exact_mod_cast hX
    exact_mod_cast ThetaGaloisAction.le_pow_of_le_pow_of_le hW (ThetaGaloisAction.add_le_pow_add_succ_of_le_pow hW (ThetaGaloisAction.natCast_le_pow_of_two_le₄ hW (g + g)) (pow_one _).ge) (Nat.le_add_left _ _)
theorem hsu (H : SiegelNullsSystem) : ThetaSystemHouseBound := by
  intro g M m n h16 hM
  obtain ⟨c, hc⟩ := exists_exponent_level_pow_le g m
  refine ⟨c, fun L _ _ _ I c₀ S X Z T ξ ev N l G Mo hX ho ok => ?_⟩
  have hl := ho.pos
  have h4 : 4 ∣ M := Dvd.dvd.trans ⟨4, rfl⟩ h16
  obtain ⟨a1, a2, -, -, -, a3⟩ := ok.loc
  obtain ⟨s1, s2⟩ := sys_gen H hM hl G.j a1 ok.root (fun a => (ok.sys a).1) fun c => (a3 c).1
  obtain ⟨t1, t2⟩ := sys_gen H hM hl G.j a2 ok.root (fun a => (ok.sys a).2) fun c => (a3 c).2
  obtain ⟨z, p⟩ := hs_sys hM h4 hl (ThetaNullArithmetic.sys_smul s1 N) fun b c hc => by rw [s2 b c hc]; exact Mo.hs _
  obtain ⟨-, p'⟩ := hs_sys hM h4 hl (ThetaNullArithmetic.sys_smul t1 N) fun b c hc => by rw [t2 b c hc]; exact Mo.hs _
  obtain ⟨n1, n2⟩ := hc X l hX
  have n3 : (2 : ℝ) ^ g * 2 ^ g * 2 ^ X ≤ 2 ^ X ^ c := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ one_le_two n2
  let x : (Fin m ⊕ Unit) ⊕ ((SymplecticIndex g → Fin (4 * l)) ⊕ (SymplecticIndex g → Fin (4 * l))) → L :=
    Sum.elim (Sum.elim (fun i => N * ξ i) fun _ => G.ζ 1)
      (Sum.elim (fun a => 2 ^ g * (N * G.U fun i => (a i : ℕ))) fun a => 2 ^ g * (N * G.U' fun i => (a i : ℕ)))
  refine ⟨fun k => (z k).1, fun a => ⟨mul_assoc (2 ^ g : L) N _ ▸ (p a).1, mul_assoc (2 ^ g : L) N _ ▸ (p' a).1⟩,
    _, inferInstance, x, by simpa using n1, le_antisymm ?_ ?_, ?_⟩
  · have hx : ∀ i, x i ∈ IntermediateField.adjoin (K0 T) (Set.range x) := fun i =>
      IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    generalize IntermediateField.adjoin (K0 T) (Set.range x) = E at hx ⊢
    have d : ∀ (k : ℕ) (a : L), 0 < k → k * a ∈ E → a ∈ E := fun k a hk h => by
      have := mul_mem (inv_mem (natCast_mem E k)) h
      rwa [inv_mul_cancel_left₀ (by exact_mod_cast hk.ne')] at this
    have d2 : ∀ a : L, 2 ^ g * (N * a) ∈ E → a ∈ E := fun a h =>
      d N a Mo.pos (d (2 ^ g) _ (by positivity) (by exact_mod_cast h))
    obtain ⟨b1, b2⟩ := sys_mem hl s1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inl a)))
    obtain ⟨-, b3⟩ := sys_mem hl t1 E (hx (.inl (.inr ()))) fun a => d2 _ (hx (.inr (.inr a)))
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (((⟨i, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    exacts [d N _ Mo.pos (hx (.inl (.inl i))), b1 k, b2 a, b3 a]
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨(i | i) | (a | a), rfl⟩
    · exact mul_mem (natCast_mem _ N) (G.x T ξ i).2
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl (Or.inr ⟨1, rfl⟩)))
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.a T ξ _).2)
    · exact mul_mem (pow_mem (ofNat_mem _ 2) g) (mul_mem (natCast_mem _ N) (G.b T ξ _).2)
  · rintro ((i | i) | (a | a))
    · exact (Mo.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
    · exact (z 1).mono (Nat.zero_le _) (one_le_pow₀ one_le_two)
    · exact (p _).mono (by omega) n3
    · exact (p' _).mono (by omega) n3

end SiegelZilberPink.SiegelHeightBound.R
