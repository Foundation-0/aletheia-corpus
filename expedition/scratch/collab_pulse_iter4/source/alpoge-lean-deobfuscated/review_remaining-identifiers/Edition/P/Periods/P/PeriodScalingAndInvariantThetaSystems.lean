/- Reading edition
Constructs an arithmetic theta system compatible with a period representation and
transfers invariant spanning families of lattice sections to the rescaled representation.
-/

import P.Periods.S.SemilinearGaloisActionOnThetaSections
import P.Periods.G.GaloisTransportOfLatticeThetaValues
import P.AdditionalResults.E.ExtendedProjectImportCollection

namespace PeriodLatticeRealization.ThetaCoverData

open Transcendence.K Torsion5 Jacobian2 ThetaArithmetic.T

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : ThetaCoverData g k C Γ)

private theorem isLatticeSection_of_theta {F : V (Fin g) → ℂ} (h : X.IsThetaForm2 F) :
    IsLatticeSection X.Ω (X.map.comp (rationalToRealAddHom g)).ker (16 ^ 2) fun a => F (16 • a) := by
  obtain ⟨⟨f, hf, e⟩, hSecond⟩ := h
  refine ⟨⟨fun z => f ((16 : ℂ) • z), by fun_prop, fun a => ?_⟩, fun l hl =>
    funext fun a => ?_⟩
  · simp only [e, ← Nat.cast_smul_eq_nsmul ℝ, Prod.smul_fst, complexify_smul, periodMap_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [← congrFun (hSecond _ hl) (16 • a), translateWitt, translateWitt, smul_add, sym_nsmul_left, sym_nsmul_right]
  congr 2
  push_cast
  rw [← mul_assoc, ← mul_assoc]
  norm_num
  rfl

structure IsLaw2 (Y : ArithmeticThetaSystem g k Γ) : Prop where
  period : Y.Ω = X.Ω
  mem_iff : ∀ a, a ∈ Y.lattice ↔ X.map (withTensor a) = 0
  actionIff : ∀ σ (a a' : RatCharSpace (Fin g)), Y.action σ a = a' ↔ X.action σ (X.map (withTensor a)) = X.map (withTensor a')

theorem exists_rational_eq {n : ℕ} (n₀ : n ≠ 0) {x} (h : X.map (n • x) = 0) : ∃ a, withTensor a = x :=
  exists_rational_of_nsmul_mem_lattice n₀ (mem_lattice_iff_eq_integral_shift.2 (X.integral _ h))

theorem exists_compatible_system : ∃ Y, X.IsLaw2 Y := by
  let π := X.map.comp (rationalToRealAddHom g)
  have up (l) (hl : l ∈ intLattice (Fin g)) : π (k • l) = 0 := by
    obtain ⟨m, hm⟩ := RationalLattice.mem_lattice_iff_eq_shift_point.1 hl
    rw [map_nsmul, ← X.exponent m, map_nsmul, ← hm]
    rfl
  have order (a b) : ∃ n : ℕ, n ≠ 0 ∧ X.map (n • withTensor a) = 0 ∧ X.map (n • withTensor b) = 0 := by
    obtain ⟨m, m₀, hm⟩ := RationalLattice.exists_int_matrix_multiple a
    obtain ⟨n, n₀, hn⟩ := RationalLattice.exists_int_matrix_multiple b
    have e {c} {m : ℕ} (h : m • c ∈ intLattice (Fin g)) : X.map ((k * m) • withTensor c) = 0 := by
      rw [← up _ h, ← mul_smul, map_nsmul, map_nsmul]
      rfl
    exact ⟨k * m * n, by simp [X.ne_zero, m₀, n₀], map_nsmul_eq_zero_of_dvd (e hm) (dvd_mul_right _ _),
      map_nsmul_eq_zero_of_dvd (e hn) ⟨m, by ring⟩⟩
  have rat {n : ℕ} (n₀ : n ≠ 0) {y} (h : n • y = 0) : ∃ a, y = π a := by
    obtain ⟨x, rfl⟩ := X.surjective y
    obtain ⟨a, rfl⟩ := X.exists_rational_eq n₀ ((map_nsmul _ _ _).trans h)
    exact ⟨a, rfl⟩
  have image (σ a) : ∃ a', X.action σ (π a) = π a' := (order a a).elim fun n h =>
    rat h.1 (by rw [← map_nsmul, ← map_zero (X.action σ), ← h.2.1, map_nsmul X.map]; rfl)
  obtain ⟨Φ, hΦ⟩ := diagonalEqualizer.stepFiber.exists_quotient_action_of_family ((Module.toAddMonoidEnd _ C).toMonoidHom.comp X.action) (fun _ : Unit => π) π.ker
    (fun a h => h ()) (fun σ a => (image σ a).imp fun _ h _ => h)
    fun σ a h => ⟨0, zero_mem _, fun _ => by rw [show π a = 0 from h, map_zero, map_zero]⟩
  have action (σ) (a a' : RatCharSpace (Fin g)) : Φ σ a = a' ↔ X.action σ (π a) = π a' := by
    refine ⟨fun h => ?_, fun h => hΦ σ _ _ fun _ => h⟩
    obtain ⟨b, hb⟩ := image σ a
    have := QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ _ _ fun _ => hb).symm.trans h)
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at this
    exact hb.trans this
  have hActionMap {σ n a a'} (h : HasLabelSymmetry (Φ σ) n a a') :
      X.action σ (X.map ((n : ℝ)⁻¹ • withTensor a)) = X.map ((n : ℝ)⁻¹ • withTensor a') := by
    simpa [π, rationalToRealAddHom, withTensor_smul] using (action _ _ _).1 h
  refine ⟨⟨X.Ω, π.ker, Φ, X.siegelProof, X.ne_zero, fun a h => RationalLattice.mem_lattice_iff_eq_shift_point.2 (X.integral _ h), up, fun σ a b => ?_,
    fun σ => ?_⟩, rfl, fun _ => Iff.rfl, action⟩
  · obtain ⟨N, N₀, ha, hb⟩ := order a b
    have n₀ : 8 * N ≠ 0 := by omega
    refine ⟨8 * N, n₀, fun a' b' h h' => ?_⟩
    obtain ⟨F, -, -, law⟩ := X.conjugate σ
    obtain ⟨U, d, hU⟩ := law (N * (8 * N)) (by positivity)
    replace h := hActionMap h
    replace h' := hActionMap h'
    rw [← nsmul_inv_cast_smul n₀ (withTensor a), ← mul_smul] at ha
    rw [← nsmul_inv_cast_smul n₀ (withTensor b), ← mul_smul] at hb
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← sym_withTensor, ← sym_withTensor, ← nsmul_inv_cast_smul n₀ (withTensor a),
      ← nsmul_inv_cast_smul n₀ (withTensor b), ← nsmul_inv_cast_smul n₀ (withTensor a'), ← nsmul_inv_cast_smul n₀ (withTensor b')]
    generalize (_ : ℝ) • withTensor a = x, (_ : ℝ) • withTensor b = y, (_ : ℝ) • withTensor a' = x', (_ : ℝ) • withTensor b' = y' at ha hb h h'
    have mul {z} (hz : X.map ((N * (8 * N)) • z) = 0) : X.map ((N * (8 * N)) • (2 * N) • z) = 0 := by
      rw [smul_comm, map_nsmul, hz, smul_zero]
    have e := (hU _ (mul ha)).2.2 _ (mul hb)
    obtain ⟨u, hu⟩ := sym_integral_of_map_eq_zero (show X.map (U x - x') = 0 by rw [map_sub, ← (hU x ha).1, h, sub_self])
      ((map_nsmul_eq_zero_iff_of_action (hU y hb).1 _).2 hb)
    obtain ⟨v, hV⟩ := sym_integral_of_map_eq_zero ((map_nsmul_eq_zero_iff_of_action h _).2 ha)
      (show X.map (U y - y') = 0 by rw [map_sub, ← (hU y hb).1, h', sub_self])
    rw [map_nsmul, map_nsmul, ← add_sub_cancel x' (U x), smul_add, PiIExponential.sym_add_left] at e
    nth_rewrite 1 [← add_sub_cancel y' (U y)] at e
    simp only [smul_add, PiIExponential.sym_add_right, sym_nsmul_left, sym_nsmul_right] at e hu hV ⊢
    refine ((congrArg (fun t => σ.1 (ex t)) (by push_cast; ring)).trans e).trans (PiIExponential.ex_eq_of_sub_even (4 * (u + v)) ?_)
    rw [Int.cast_mul, Int.cast_add, ← Complex.ofReal_intCast u, ← Complex.ofReal_intCast v, ← hu, ← hV]
    push_cast
    ring
  · have : NeZero (16 * k) := ⟨mul_ne_zero (by norm_num) X.ne_zero⟩
    obtain ⟨F, hF, c⟩ := X.exists_galois_theta_translate σ 0
    refine ⟨16, by norm_num, _, fun z => ?_, _, X.isLatticeSection_of_theta (is_lattice_theta_translate_value 0), X.isLatticeSection_of_theta hF, fun a => ?_⟩
    · obtain ⟨b, hb⟩ := Function.ne_iff.1 (X.siegelProof.thetaTorsion_ne_zero (m := 2) (by decide) (by decide) 0)
      have e : point2 (0 : LayeredIndex (Fin g) (16 * k)) = 0 := by ext <;> simp [point2]
      have := congrFun z (((16 : ℕ) : ℝ)⁻¹ • point2 b)
      rw [nsmul_inv_cast_smul (by norm_num), val_translate, e, if_pos (show IsDualLatticeVector _ _ from fun l _ => ⟨0, by simp [sym]⟩),
        PiIExponential.translate_zero2] at this
      exact hb (by simp [Transcendence.K.scaledTranslatedThetaChar, translateWitt, this])
    obtain ⟨N, N₀, ha, -⟩ := order a a
    refine ⟨N, N₀, fun a' h => ?_⟩
    simpa only [mul_smul, nsmul_inv_cast_smul N₀] using c N _ _ N₀ (by rwa [sq, mul_smul, nsmul_inv_cast_smul N₀]) (hActionMap h)

noncomputable def scale_transfer_props {t : ℕ} (t₀ : t ≠ 0) : ThetaCoverData g (t * k) C Γ where
  Ω := X.Ω
  map := X.map.comp (DistribSMul.toAddMonoidHom _ (t : ℝ)⁻¹)
  action := X.action
  siegelProof := X.siegelProof
  ne_zero := mul_ne_zero t₀ X.ne_zero
  surjective := X.surjective.comp fun a => ⟨t • a, (smul_comm _ _ _).trans (nsmul_inv_cast_smul t₀ a)⟩
  integral a h := X.integral a (by rw [← nsmul_inv_cast_smul t₀ a, map_nsmul]; exact (congrArg _ h).trans (smul_zero _))
  exponent l := (congrArg X.map (by
    rw [mul_smul]
    exact (smul_comm _ _ _).trans (nsmul_inv_cast_smul t₀ _))).trans (X.exponent l)
  conjugate σ := by
    have up {a} (h : X.map ((t : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
      rw [← nsmul_inv_cast_smul t₀ a, map_nsmul, h, smul_zero]
    obtain ⟨F, h₁, h₂, h₃⟩ := X.conjugate σ
    exact ⟨F, h₁, fun l h => h₂ l (up h), fun n n₀ => (h₃ n n₀).imp fun U => Exists.imp fun d h a ha =>
      ⟨(h _ ((congrArg _ (smul_comm _ _ _)).trans ha)).1.trans (congrArg _ (map_smul U _ a)), (h a (up ha)).2.1,
        fun b hb => (h a (up ha)).2.2 b (up hb)⟩⟩

variable {X} {Y : ArithmeticThetaSystem g k Γ} {t : ℕ} (t₀ : t ≠ 0) (h : X.IsLaw2 Y)
include h

theorem IsLaw2.section_iff_scaled_lattice_theta {F : V (Fin g) → ℂ} : IsLatticeSection Y.Ω Y.lattice ((16 * t) ^ 2)
    (fun a => F (((16 * t : ℕ) : ℝ) • a)) ↔ (X.scale_transfer_props t₀).IsThetaForm2 F := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  have key (l a) : translateWitt ((16 * t) ^ 2 : ℕ) l (fun a => F (((16 * t : ℕ) : ℝ) • a)) a =
      translateWitt 1 (16 • t • l) F (((16 * t : ℕ) : ℝ) • a) := by
    rw [translateWitt, translateWitt, smul_add, ← mul_smul, ← Nat.cast_smul_eq_nsmul ℝ, PiIExponential.sym_smul_left, PiIExponential.sym_smul_right]
    congr 2
    push_cast
    ring
  rw [IsLatticeSection, h.period]
  refine and_congr ⟨fun k => ?_, fun k => by simpa using holomorphic_of_scaled_argument (Ω := X.Ω) k ((16 * t : ℕ) : ℝ)⟩
    ⟨fun k l hl => funext fun a => ?_, fun k l hl => funext fun a => (key _ _).trans (congrFun (k _
      ((congrArg X.map ((smul_comm _ _ _).trans (nsmul_inv_cast_smul t₀ _))).trans ((h.mem_iff l).1 hl))) _)⟩
  · have := holomorphic_of_scaled_argument k ((16 * t : ℕ) : ℝ)⁻¹
    rwa [Nat.cast_pow, ← mul_pow, inv_mul_cancel₀ s₀, one_pow, funext fun a => congrArg F (smul_inv_smul₀ s₀ a)] at this
  obtain ⟨b, hb⟩ := X.exists_rational_eq one_ne_zero ((congrArg _ (one_smul _ _)).trans hl)
  replace hb : withTensor b = (t : ℝ)⁻¹ • l := hb
  rw [← smul_inv_smul₀ s₀ a, ← nsmul_inv_cast_smul t₀ l, ← hb, ← key, k b ((h.mem_iff b).2 (hb ▸ hl))]

theorem IsLaw2.invariant_system_of_spanning_sections {ι : Type} {ψ : ι → V (Fin g) → ℂ}
    (form : ∀ i, IsLatticeSection Y.Ω Y.lattice ((16 * t) ^ 2) (ψ i))
    (hSpan35 : ∀ F, IsLatticeSection Y.Ω Y.lattice ((16 * t) ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ))
    (fixed : ∀ σ i, ConjugateOnRationalClasses σ.1 (Y.action σ) (ψ i) (ψ i)) :
    (X.scale_transfer_props t₀).IsAdapted5 fun i a => ψ i (((16 * t : ℕ) : ℝ)⁻¹ • a) := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨fun i => (h.section_iff_scaled_lattice_theta t₀).1 (by simpa only [inv_smul_smul₀ s₀] using form i),
    fun σ i n a a' n₀ ha e => ?_, fun b => ?_⟩
  · have ha' := (map_nsmul_eq_zero_iff_of_action e _).2 ha
    obtain ⟨x, hx⟩ := X.exists_rational_eq (pow_ne_zero 2 n₀) ((congrArg _ (smul_comm _ _ _)).trans ha)
    obtain ⟨x', hx'⟩ := X.exists_rational_eq (pow_ne_zero 2 n₀) ((congrArg _ (smul_comm _ _ _)).trans ha')
    have value {a : V (Fin g)} {x} (hx : withTensor x = (t : ℝ)⁻¹ • a) :
        ((16 * t : ℕ) : ℝ)⁻¹ • (16 * n) • a = withTensor (n • x) := by
      rw [withTensor_nsmul2, hx, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
    have mem : n • n • x ∈ Y.lattice := by
      rw [h.mem_iff, ← mul_smul, ← sq, withTensor_nsmul2, hx, Nat.cast_smul_eq_nsmul, smul_comm]
      exact ha
    have move : HasLabelSymmetry (Y.action σ) n (n • x) (n • x') := by
      rw [HasLabelSymmetry, smul_comm, smul_comm _ n, nsmul_inv_smul n₀, nsmul_inv_smul n₀, h.actionIff, hx, hx']
      exact e
    obtain ⟨y, hy⟩ := Y.exists_labelSymmetry σ (mul_ne_zero two_ne_zero n₀) (n • x)
    obtain ⟨l, hl, rfl⟩ := move.exists_eq_add_nsmul (hy.mono (by omega) (dvd_mul_left n 2)) n₀
    obtain ⟨z, hz⟩ := Y.exists_int_symp hl (move.smul_mem_of_mem_integral_lattice n₀ mem)
    beta_reduce
    rw [value hx, value hx', ArithmeticThetaSystem.conj_eval_of_section (form i) (fixed σ i) n₀ mem hy,
      ← congrFun ((form i).2 _ (nsmul_mem hl n)) (withTensor (n • x')), translateWitt, withTensor_add2, sym_withTensor_eq_ratSymp, ratSymp_nsmul_left, ← ratSymp_nsmul_right, hz,
      PiIExponential.ex_eq_of_sub_even (t := 0) (128 * t ^ 2 * z) (by push_cast; ring), PiIExponential.ex_zero, one_mul]
  have := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun a => ((16 * t : ℕ) : ℝ)⁻¹ • a)
    (hSpan35 _ ((h.section_iff_scaled_lattice_theta t₀).2 (is_lattice_theta_translate_value b)))
  rw [Submodule.map_span, ← Set.range_comp] at this
  exact (funext fun a => congrArg _ (smul_inv_smul₀ s₀ a) : _ = (X.scale_transfer_props t₀).val_translate b) ▸ this

end PeriodLatticeRealization.ThetaCoverData
