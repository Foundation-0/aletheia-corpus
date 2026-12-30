import PCurvature.Hull.Lengths.Heights
import PCurvature.Hull.Descent.Main
import PCurvature.Hull.Discs.Main

noncomputable section
namespace PCurvatureTheory.Hull.Lengths
open GaussianFoundations GaussianFoundations.Galois Filter Topology NumberField GaussianVarieties RankTwoForms.Planes Setting Ground Steps Matrix
open GaussianFoundations.Motives (GalQ)
open Maass.AllFields (SizeOn)
open scoped Kronecker
variable [Ground] {F σ κ κ' : Type} [Field F] [NumberField F] [Algebra F Qbar] [Fintype σ] [DecidableEq σ] [Fintype κ] [Fintype κ']
  (B : Board σ) {s ε : ℝ} {φ : F ≃ₐ[ℚ] F} {g : GalQ}

local notation "𝔢" => algebraMap F Qbar

variable (φ g) in
abbrev Lifts : Prop := ∀ x, g (𝔢 x) = 𝔢 (φ x)

theorem size_of_digits {ι : τ → Type} [∀ i, Fintype (ι i)] {d : ∀ i, Matrix (ι i) (ι i) F} {D : ℕ} {n} (pos : 0 < D) (r : (Width.N τ).Ratio n s)
    (h : ∀ᶠ i in τ.𝒰, Digits ((D : F) ^ n i) (Real.exp (ε * τ.N i)) (d i)) :
    Entries (matrices.Size (s • (Real.log D • matrices.infty - matrices.size D) + ε • matrices.infty)) fun i => (d i).map 𝔢 := by
  refine entries_of fun y m => (((SizeOn.pow (D : Qbar)⁻¹ r).mul (.of_house 𝔢 (t := s * Real.log D + ε) (y := fun i => D ^ n i * y i) fun c l => ?_)).congr
    (.of_forall fun i => by simp [pos.ne'])).mono (le_of_eq ?_)
  · filter_upwards [m, h, ((r.mul_const _).add_const ε).eventually_le_const l] with i ⟨u, v, e⟩ h l
    have N := τ.N_pos i
    refine e ▸ ⟨h.integral u v, (house_mul_le ..).trans ?_⟩
    rw [show house ((D : F) ^ n i) = Real.exp (n i * Real.log D) by
      rw [Real.exp_nat_mul, Real.exp_log (mod_cast pos)]; simpa using house_intCast (K := F) (D ^ n i)]
    grw [h.house_le, ← l, ← Real.exp_add]
    exact le_of_eq (congrArg _ (by rw [Width.N_val]; field))
  rw [show matrices.size (D : Qbar)⁻¹ = -matrices.size D by simpa using matrices.size_rat_inv D]; module

variable (F) in
def params (K : ℕ) : Params F (ℕ × ℕ) (𝓞 F) := ⟨fun c => c.1 / K, fun _ a => a, fun _ => .const _⟩

theorem ratio_grid {K} (p : 0 < K) (c) : B.M.Ratio (fun i => grid K (B.M i) c) (c.1 / K) :=
  ((Fits.grid (γ := Empty) (share := 0) (M := id) (cut := 0) ⟨⟨1, one_pos, by simpa using tendsto_natCast_div_add_atTop (0 : ℝ)⟩, nofun⟩ le_rfl p).1.share
    (.inr c)).comp B.M.tendsto

abbrev fixedOp (f : Matrix κ' κ (𝓞 F)) : L.Map κ κ' := B.frame.op (B.space κ) (B.space κ') (up 𝔢 fun i => onJets f (B.M i))

omit [Fintype κ] [Fintype κ'] [NumberField F] in
theorem size_onJets [Finite κ] [Finite κ'] (f : Matrix κ' κ (𝓞 F)) : Entries (matrices.Size 0) (up 𝔢 fun i => onJets (σ := σ) f (B.M i)) := by
  refine Entries.of_entries (a := up 𝔢 fun _ => f) (fun x h => ?_) (.of_forall fun i u v => ?_)
  · simp only [Ultrafilter.eventually_exists_iff] at h
    obtain ⟨u, v, h⟩ := h
    exact (SizeOn.const _).congr h
  by_cases h : u.2 = v.2
  exacts [.inr ⟨u.1, v.1, by simp [onJets, blockDiagonal_apply, h]⟩, .inl (by simp [onJets, blockDiagonal_apply, h])]

theorem descends_fixedOp (f : Matrix κ' κ (𝓞 F)) : Descends F fun (B : Board σ) _ => (fixedOp B f).graph := by
  refine (Descends.op (params F 1) (f.map fun a => .of (.const a))).congr fun B g => congrArg _ ?_
  refine Eq.trans (by simp [Params.op, Params.letter]) (((params F 1).op_mat B (φ := 1) (g := 1) (fun _ => rfl) (ratio_grid B one_pos)
    (f.map fun a => .of (.const a))).symm.trans (congrArg _ ?_))
  ext i u v : 3
  by_cases h : u.2 = v.2 <;> simp [Env.mat, Word.eval, Letter.eval, params, onJets, blockDiagonal_apply, Matrix.one_apply, h]

variable [Nonempty σ]

variable (κ) in
theorem exists_power {β : F} (z : β ≠ 0) (p : 0 < s) (pos : 0 < ε) :
    ∃ T : Board σ → GalQ → L.Map κ κ, (Descends F fun B g => (T B g).graph) ∧ ∃ E ≥ 0, ddeg E ≤ 2 * ε ∧ ∀ φ g, Lifts φ g → ∃ c : L.Map κ κ,
      (∀ x, T B g (c x) = x) ∧ (c.Mor 0 fun _ => s • matrices.size (𝔢 (φ β)⁻¹) + E) ∧ (T B g).Mor 0 fun _ => s • matrices.size (𝔢 (φ β)) + E := by
  classical
  have t := B.pos
  obtain ⟨D, d, h⟩ := exists_scalar σ (𝓞 F) id z (div_pos p t).le
  obtain ⟨K, ⟨-, W, h⟩, k, small⟩ := ((h _ (div_pos (half_pos pos) t)).and ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat (B.M.scale * Real.log D)).eventually_le_const pos))).exists
  refine ⟨_, .op (params F K) (diagonal fun _ : κ => W), (1 / K * B.M.scale) • (Real.log D • matrices.infty - matrices.size D) + ε • matrices.infty,
    add_nonneg (smul_nonneg (by positivity) (by simpa using matrices.size_int_le D)) (smul_nonneg pos.le matrices.infty_nonneg), ?_, fun φ g lift => ?_⟩
  · simp [matrices.degree_size_nat]; linear_combination small
  obtain ⟨u, h⟩ := Filter.skolem.1 <| (B.M.tendsto.eventually_ge_atTop (K * K)).mono fun i l =>
    h ⟨φ, grid K (B.M i), fun a => a⟩ (B.M i) ⌊s / B.M.scale * B.M i⌋₊ (.of_le k l)
      ((Nat.abs_floor_sub_le (by positivity)).trans ((one_le_div (by positivity)).2 (Nat.cast_le.2 (K.le_mul_self.trans l))))
  have r := Width.ratio_N _ (B.M.ratio_floor (div_pos p t).le)
  rw [div_mul_cancel₀ _ t.ne'] at r
  have mor (b : F) {v : ∀ i, Matrix (σ → Fin (B.M i)) (σ → Fin (B.M i)) F}
      (h : ∀ᶠ i in τ.𝒰, Digits ((D : F) ^ (B.M i / K)) (Real.exp (ε / 2 / B.M.scale * B.M i)) (v i)) :
      Entries (matrices.Size (s • matrices.size (𝔢 b) + ((1 / K * B.M.scale) • (Real.log D • matrices.infty - matrices.size D) + ε • matrices.infty)))
        fun i => ((1 : Matrix κ κ F) ⊗ₖ (b ^ ⌊s / B.M.scale * B.M i⌋₊ • v i)).map 𝔢 := by
    refine (Entries.smul_of (SizeOn.pow (𝔢 b) r) (size_of_digits (d := v) (ε := ε) d (Width.ratio_N B.M (t := 1 / K) (n := fun i => B.M i / K)
      (by simpa [grid] using ratio_grid B k (1, 0))) ?_) fun _ _ => SizeOn.mul).of_entries (.of_forall fun i a c => ?_)
    · filter_upwards [h, B.M.ratio_scale.eventually_le_const (lt_two_mul_self t)] with i h l
      refine h.mono ?_
      grw [(div_le_iff₀ (Width.cast_pos _ i)).1 l]
      exact le_of_eq (congrArg _ (by rw [Width.N_val]; field))
    by_cases h : a.1 = c.1
    exacts [.inr ⟨a.2, c.2, by simp [Matrix.one_apply, h]⟩, .inl (by simp [h])]
  have m := mor (φ β) (h.mono fun _ h => h.2.1)
  have m' := mor (φ β)⁻¹ (h.mono fun _ h => h.2.2)
  rw [← (params F K).op_mat B lift (ratio_grid B k), Board.op, ← Acts.op_congr _ _ _ m.adm]
  · refine ⟨_, fun x => ?_, B.frame.mor (B.space κ) (B.space κ) m', B.frame.mor _ _ m⟩
    rw [Acts.op_op _ _ _ _ m.adm m'.adm]
    simpa [← Matrix.map_mul, ← mul_kronecker_mul, smul_smul, z] using (B.frame.mem_sub (B.space κ) (x := x)).1 (by simp)
  refine h.mono fun i h => congrArg (Matrix.map · _) (Matrix.ext fun a c => ?_)
  by_cases e : a.1 = c.1 <;> simp [Env.mat, params, Matrix.one_apply, e, h.1]

variable {X : Board σ → GalQ → L.Sub κ} (h : Descends F X) (b : Bdl (X B 1)) (f : Matrix κ' κ (𝓞 F)) (p : 0 < s) (lift : Lifts φ g) {β : 𝓞 F} (z : β ≠ 0)
include h b p lift z

theorem lenOf_conj_of_le (big : ∀ ψ : F →+* ℂ, 1 ≤ ‖ψ β‖) :
    lenOf (s • zeros matrices 𝔢 (φ β)) (fixedOp B f) (X B g) = lenOf (s • zeros matrices 𝔢 β) (fixedOp B f) (X B 1) := by
  refine eq_of_forall_dist_le fun δ pos => ?_
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt pos (4 * rk (X B 1))
  obtain ⟨T, t, E, e, l, k⟩ := exists_power κ' B (β := (β : F)) (by simpa) p pos
  let A B g := ((Lin.Map.ofMat .fst).pair ((T B g).comp (.ofMat .snd))).preimage (graphOn (fixedOp B f) (X B g))
  have mat {ι ι' : Type} [Finite ι] [Finite ι'] (a : Mat ι ι') : Descends F fun (_ : Board σ) _ => (Lin.Map.ofMat a).graph :=
    .const (Class.HasMap.ofMat a) (Class.HasMap.ofMat a)
  have a : Descends F A := (h.image (.pair (by simpa using mat (1 : Mat κ κ)) (descends_fixedOp f))).preimage ((mat _).pair (t.comp (mat _)))
  have key {φ g} (lift : Lifts φ g) : Bdl (A B g) ∧
      |ht (A B g) - ht (X B 1) - lenOf (s • zeros matrices 𝔢 (φ β)) (fixedOp B f) (X B g)| ≤ rk (X B 1) * ddeg E := by
    obtain ⟨c, inv, m, m'⟩ := k φ g lift
    obtain ⟨b, same⟩ := h.ht_eq b B g
    have mor := B.frame.mor (B.space κ) (B.space κ') (size_onJets B f)
    have inj := ((T B g).injective_iff_surjective rfl).2 fun x => ⟨_, inv x⟩
    rw [show A B g = graphOn (c.comp (fixedOp B f)) (X B g) by
        ext v; rw [← Sum.elim_comp_inl_inr v]; generalize v ∘ Sum.inl = x, v ∘ Sum.inr = y
        simp [A, graphOn, Sum.elim_eq_iff, ← inj.eq_iff (b := y), inv],
      ← (div_left_inj' B.pos.ne').1 same, h.rk_eq B 1 B g]
    refine ⟨((Lin.Map.Mor.one fun _ => le_rfl).pair (m.comp mor)).bundle_image b, abs_ht_sub_le b mor inv (m.mono (fun _ => le_rfl) fun _ => ?_)
      (m'.mono (fun _ => le_rfl) fun _ => ?_) (infty_inf_zeros matrices 𝔢 (φ • β) (mul_nonneg p.le (abs_nonneg (Real.log (house (φ β))))) p.le) e⟩
    · have : Real.log (house (φ β)⁻¹) ≤ 0 := Real.log_nonpos (house_nonneg _)
        (Steps.house_le.2 fun ψ => by simpa using inv_le_one_of_one_le₀ (big (ψ.comp φ)))
      grw [size_eq, zeros_inv, smul_nonpos_of_nonpos_of_nonneg this matrices.infty_nonneg, zero_sub, neg_neg]
    rw [size_eq, smul_sub, mul_smul]
    have := matrices.infty_nonneg
    gcongr; exact le_abs_self _
  obtain ⟨b, one⟩ := key (φ := 1) (g := 1) fun _ => rfl
  have two := (key lift).2
  rw [(div_left_inj' B.pos.ne').1 (a.ht_eq b B g).2] at two
  simp only [Real.dist_eq, abs_le, AlgEquiv.one_apply] at one two ⊢
  constructor <;> linarith [mul_le_mul_of_nonneg_left l (rk_nonneg (X B 1))]

theorem lenOf_conj : lenOf (s • zeros matrices 𝔢 (φ β)) (fixedOp B f) (X B g) = lenOf (s • zeros matrices 𝔢 β) (fixedOp B f) (X B 1) := by
  have big {c : 𝓞 F} (n : c ≠ 0) : ∀ᶠ j : ℕ in atTop, ∀ ψ : F →+* ℂ, 1 ≤ ‖ψ (c * (1 + β * j) : 𝓞 F)‖ := eventually_all.2 fun ψ => by
    have pos {c : 𝓞 F} (n : c ≠ 0) : 0 < ‖ψ c‖ := by simpa
    filter_upwards [((tendsto_atTop_add_const_right _ (-1) (tendsto_natCast_atTop_atTop.const_mul_atTop (pos z))).const_mul_atTop (pos n)).eventually_ge_atTop 1] with j l
    simpa using l.trans (mul_le_mul_of_nonneg_left (c := ‖1 + ψ β * j‖) (by simpa using norm_sub_le (1 + ψ β * j) 1) (pos n).le)
  obtain ⟨j, l, l'⟩ := ((big z).and (big one_ne_zero)).exists
  have co := (isCoprime_one_right (x := β)).add_mul_left_right j
  rw [one_mul] at l'
  generalize 1 + β * j = c at l l' co
  have n : c ≠ 0 := by rintro rfl; exact absurd (l' (Classical.arbitrary _)) (by simp)
  have add (φ : F ≃ₐ[ℚ] F) Y : lenOf (s • zeros matrices 𝔢 (φ (β * c : 𝓞 F))) (fixedOp B f) Y =
      lenOf (s • zeros matrices 𝔢 (φ β)) (fixedOp B f) Y + lenOf (s • zeros matrices 𝔢 (φ c)) (fixedOp B f) Y := by
    rw [show φ (β * c : 𝓞 F) = φ β * φ c by simp, zeros_mul _ _ (by simpa) (by simpa), smul_add]
    exact lenAt_add _ _ (zeros_inf matrices 𝔢 (co.map (MulSemiringAction.toRingHom _ _ φ)) p.le)
  have one := add 1 (X B 1)
  simp only [AlgEquiv.one_apply] at one
  linarith [add φ (X B g), lenOf_conj_of_le B h b f p lift (mul_ne_zero z n) l, lenOf_conj_of_le B h b f p lift n l']

end PCurvatureTheory.Hull.Lengths
