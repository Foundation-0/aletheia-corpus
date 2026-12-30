import PCurvature.Hull.Use.Defs
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.EquationalCriterion

noncomputable section
namespace PCurvatureTheory.Hull
open NumberField Module Real Submodule

variable {F κ Λ : Type} [Field F] [Fintype κ] [Fintype Λ] {Z Z' Z'' E : Submodule F (κ → F)} {d d' : ℝ} {𝔞 : Ideal (𝓞 F)}

theorem Use.finrank_map_add {V : Type} [AddCommGroup V] [Module F V] (f : (κ → F) →ₗ[F] V) (Z : Submodule F (κ → F)) :
    finrank F (Z.map f) + finrank F ↥(Z ⊓ f.ker) = finrank F Z := by
  rw [← (f ∘ₗ Z.subtype).finrank_range_add_finrank_ker, LinearMap.range_comp, range_subtype, LinearMap.ker_comp,
    ← finrank_map_subtype_eq Z, map_comap_subtype]

theorem almost_iff : Almost d Z Z' ↔ finrank F ↥(Z ⊔ Z') ≤ finrank F Z' + d := by
  have : (finrank F ↥(Z ⊔ Z') + finrank F ↥(Z ⊓ Z') : ℝ) = finrank F Z + finrank F Z' := mod_cast finrank_sup_add_finrank_inf_eq Z Z'
  unfold Almost; constructor <;> intro <;> linarith

namespace Almost

theorem of_le (h : Z ≤ Z') (hd : 0 ≤ d) : Almost d Z Z' := by rw [Almost, inf_of_le_left h]; simpa

theorem mono (h : Almost d Z Z') (le : d ≤ d') : Almost d' Z Z' := le_trans h (by gcongr)

theorem finrank_le (h : Almost d Z Z') : finrank F Z ≤ finrank F Z' + d := le_trans h (add_le_add (mod_cast finrank_mono inf_le_right) le_rfl)

theorem of_sup (h : Z ≤ Z' ⊔ E) (le : finrank F E ≤ d) : Almost d Z Z' :=
  mono (almost_iff.2 (mod_cast (finrank_mono (sup_le h le_sup_left)).trans (finrank_add_le_finrank_add_finrank Z' E))) le

theorem exists_sup (h : Almost d Z Z') : ∃ E : Submodule F (κ → F), Z ≤ Z' ⊔ E ∧ finrank F E ≤ d := by
  obtain ⟨E, dis, e⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_left : Z ⊓ Z' ≤ Z)
  have := finrank_sup_add_finrank_inf_eq (Z ⊓ Z') E
  rw [e, dis.eq_bot, finrank_bot, add_zero] at this
  exact ⟨E, e.ge.trans (sup_le_sup_right inf_le_right E), by simpa [Almost, this] using h⟩

theorem trans (h : Almost d Z Z') (h' : Almost d' Z' Z'') : Almost (d + d') Z Z'' := by
  obtain ⟨E, h, le⟩ := h.exists_sup
  obtain ⟨E', h', le'⟩ := h'.exists_sup
  exact of_sup (E := E ⊔ E') (by order) (le_trans (mod_cast finrank_add_le_finrank_add_finrank E E') (add_le_add le le'))

theorem symm (h : Almost d Z Z') (le : finrank F Z' ≤ finrank F Z + d') : Almost (d + d') Z' Z := by
  unfold Almost at *; rw [inf_comm]; linarith

theorem map (h : Almost d Z Z') (f : (κ → F) →ₗ[F] Λ → F) : Almost d (Z.map f) (Z'.map f) :=
  have ⟨E, h, le⟩ := h.exists_sup
  of_sup ((map_mono h).trans_eq (map_sup ..)) (le_trans (mod_cast finrank_map_le f E) le)

theorem congruent (h : Almost d Z Z') : Congruent 𝔞 d Z Z' := ⟨_, inf_le_left, h, fun v hv => ⟨v, hv.2, by simp⟩⟩

end Almost

variable [NumberField F]

variable (F κ) in
def Use.incl : (κ → 𝓞 F) →ₗ[𝓞 F] κ → F := (Algebra.linearMap (𝓞 F) F).compLeft κ

open Use

theorem Almost.length_le (h : Almost d Z Z') (h𝔞 : 𝔞 ≠ ⊥) (f : Matrix Λ κ (𝓞 F)) :
    Hull.length 𝔞 f Z ≤ Hull.length 𝔞 f Z' + d * finrank ℚ F * log (Ideal.absNorm 𝔞) := by
  obtain ⟨n, u, hn, gen⟩ : ∃ (n : ℕ) (u : Fin n → κ → 𝓞 F), n ≤ d * finrank ℚ F ∧ ∀ v ∈ lattice Z, ∃ c : Fin n → ℤ, v - ∑ i, c i • u i ∈ lattice Z' := by
    let q : (κ → 𝓞 F) →ₗ[ℤ] _ ⧸ Z' := (Z'.mkQ.toAddMonoidHom.comp (incl F κ).toAddMonoidHom).toIntLinearMap
    let Q := Z.map Z'.mkQ
    let M := q.range ⊓ Q.restrictScalars ℤ
    have : IsAddTorsionFree (_ ⧸ Z') := .of_isTorsionFree F _
    have : IsNoetherian ℤ M := isNoetherian_of_le inf_le_left
    let b := finBasis ℤ M
    choose u hu using fun i => (b i).2.1
    let j : M →ₗ[ℤ] Q := AddMonoidHom.toIntLinearMap (.mk' (fun x => ⟨x.1, x.2.2⟩) fun _ _ => rfl)
    have li := b.linearIndependent.map' j (LinearMap.ker_eq_bot.2 fun x y e => Subtype.ext (congrArg Subtype.val e :))
    have := Module.Finite.trans (R := ℚ) F Q
    have le := ((LinearIndependent.iff_fractionRing ℤ ℚ).1 li).fintype_card_le_finrank
    have e := finrank_map_add Z'.mkQ Z
    rw [ker_mkQ] at e
    rw [Fintype.card_fin, ← finrank_mul_finrank ℚ F Q, mul_comm] at le
    have : (finrank F Q : ℝ) ≤ d := by unfold Almost at h; rify at e; linarith
    refine ⟨_, u, le_trans (mod_cast le) (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)), fun v hv => ?_⟩
    let x : M := ⟨q v, ⟨v, rfl⟩, mem_map_of_mem (f := Z'.mkQ) hv⟩
    have zero (v) : q v = 0 → v ∈ lattice Z' := (Quotient.mk_eq_zero Z').1
    refine ⟨b.repr x, zero _ ?_⟩
    simpa only [map_sub, map_sum, map_smul, hu, sub_eq_zero] using! congrArg M.subtype (b.sum_repr x).symm
  have := (Ideal.absNorm_ne_zero_iff 𝔞).1 (mt Ideal.absNorm_eq_zero_iff.1 h𝔞)
  have pos : 0 < 𝔞.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 h𝔞)
  have := NeZero.of_pos pos
  let ρ : (κ → 𝓞 F) →+ Λ → 𝓞 F ⧸ 𝔞 := ((Ideal.Quotient.mk 𝔞).compLeft Λ).toAddMonoidHom.comp f.mulVecLin.toAddMonoidHom
  have ne (Z : Submodule F (κ → F)) : 0 < (ρ '' lattice Z).ncard := (Set.ncard_pos).2 ⟨_, 0, Z.zero_mem, rfl⟩
  have mod (c : ℤ) (x : Λ → 𝓞 F ⧸ 𝔞) : (c % 𝔞.absNorm) • x = c • x := by
    funext l; simp [Int.emod_def, show (𝔞.absNorm : 𝓞 F ⧸ 𝔞) = 0 from Ideal.Quotient.eq_zero_iff_mem.2 𝔞.absNorm_mem]
  have sub : ρ '' lattice Z ⊆ (fun x : _ × (Fin n → ZMod 𝔞.absNorm) => x.1 + ∑ i, ((x.2 i).val : ℤ) • ρ (u i)) '' (ρ '' lattice Z') ×ˢ .univ := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨c, hc⟩ := gen v hv
    exact ⟨(_, fun i => c i), ⟨⟨_, hc, rfl⟩, trivial⟩, by simp only [ZMod.val_intCast, mod, map_sub, map_sum, map_zsmul, sub_add_cancel]⟩
  have le : (ρ '' lattice Z).ncard ≤ (ρ '' lattice Z').ncard * 𝔞.absNorm ^ n := by
    simpa using (Set.ncard_le_ncard sub).trans Set.ncard_image_le
  refine (log_le_log (Nat.cast_pos.2 (ne Z)) (Nat.cast_le.2 le)).trans ?_
  rw [Nat.cast_mul, log_mul (Nat.cast_pos.2 (ne Z')).ne' (by positivity), Nat.cast_pow, log_pow]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hn (log_natCast_nonneg _))

theorem Use.exists_projection (Z : Submodule F (κ → F)) :
    ∃ P : (κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F, (∀ v, P v ∈ lattice Z) ∧ ∀ v ∈ lattice Z, P v = v := by
  let q := Z.mkQ.restrictScalars (𝓞 F) ∘ₗ incl F κ
  have : IsTorsionFree (𝓞 F) (_ ⧸ Z) := .trans_faithfulSMul _ F _
  have := finitePresentation_of_finite (𝓞 F) q.range
  have : Projective (𝓞 F) q.range := Flat.projective_of_finitePresentation
  obtain ⟨s, hs⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  have e (v) : v ∈ lattice Z ↔ q.rangeRestrict v = 0 := (Subtype.ext_iff.trans (Quotient.mk_eq_zero Z)).symm
  refine ⟨.id - s ∘ₗ q.rangeRestrict, fun v => ?_, by simp +contextual [e]⟩
  exact (e _).2 ((map_sub ..).trans (sub_eq_zero.2 (LinearMap.congr_fun hs (q.rangeRestrict v)).symm))

theorem Congruent.comp (h : Congruent 𝔞 d Z Z') (h' : Congruent 𝔞 d' Z' Z'') : Congruent 𝔞 (d + d') Z Z'' := by
  classical
  obtain ⟨Y, le, hd, h⟩ := h
  obtain ⟨Y', le', hd', h'⟩ := h'
  obtain ⟨P, mem, fix⟩ := exists_projection Y
  choose g hg near using fun k => h _ (mem (Pi.single k 1))
  let G := Fintype.linearCombination F fun k => incl F κ (g k)
  refine ⟨Y ⊓ (Y'.mkQ ∘ₗ G).ker, inf_le_left.trans le, ?_, fun v hv => ?_⟩
  · have a := finrank_map_add (Y'.mkQ ∘ₗ G) Y
    have b := finrank_map_add Y'.mkQ Z'
    have c := finrank_mono (s := Y.map (Y'.mkQ ∘ₗ G)) (t := Z'.map Y'.mkQ) fun _ ⟨v, _, e⟩ => ⟨G v, sum_mem fun k _ => smul_mem _ _ (hg k), e⟩
    rw [ker_mkQ, inf_of_le_right le'] at b
    rify at a b c; linarith
  obtain ⟨u, hu, H⟩ := h' (∑ k, v k • g k) (show incl F κ _ ∈ Y' by rw [map_sum]; exact (Quotient.mk_eq_zero Y').1 hv.2)
  have e : v = ∑ k, v k • P (Pi.single k 1) := by simpa only [← map_smul, ← map_sum, ← pi_eq_sum_univ'] using (fix v hv.1).symm
  refine ⟨u, hu, fun l => ?_⟩
  convert 𝔞.add_mem (𝔞.sum_mem (t := .univ) fun k _ => 𝔞.mul_mem_left (v k) (near k l)) (H l) using 1
  simpa [mul_sub] using congrFun e l

omit [NumberField F] [Fintype κ] in
theorem Congruent.weaken (h : Congruent 𝔞 d Z Z') (le : d ≤ d') : Congruent 𝔞 d' Z Z' :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans (by gcongr), h.2.2⟩

theorem Almost.lucas {m σ : Type} [Fintype m] [Fintype σ] [DecidableEq σ] {W : ℕ} {Z Z' : Submodule F (Jet m σ W F)} (h : Almost d Z Z')
    (p : ℕ) (φ : F ≃ₐ[ℚ] F) (W' : ℕ) : Almost (p ^ Fintype.card σ * d) (lucas p φ Z W') (lucas p φ Z' W') := by
  obtain ⟨E, h, le⟩ := h.exists_sup
  let f (i : σ → Fin p) : Jet m σ W F →ₛₗ[(φ : F →+* F)] Jet m σ W' F :=
    { toFun z k := ∑ l ∈ Finset.univ.filter fun l : σ → Fin W => ∀ s, (k.2 s : ℕ) = i s + p * l s, φ (z (k.1, l))
      map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
      map_smul' _ _ := by ext; simp [Finset.mul_sum] }
  let b := finBasis F E
  refine of_sup (E := span F (.range fun x : _ × _ => f x.1 (b x.2))) (span_le.2 ?_) ((Nat.cast_le.2 (finrank_range_le_card _)).trans (by simp; gcongr))
  rintro v ⟨i, z, hz, e⟩
  obtain rfl : v = f i z := funext fun k => e k.1 k.2
  obtain ⟨y, x, rfl⟩ := mem_sup'.1 (h hz)
  rw [map_add, ← b.sum_repr x, coe_sum, map_sum]
  exact add_mem_sup (subset_span ⟨i, y, y.2, fun _ _ => rfl⟩) (sum_mem fun j _ => by rw [coe_smul, map_smulₛₗ]; exact smul_mem _ _ (subset_span ⟨(i, j), rfl⟩))

end PCurvatureTheory.Hull
