/- Reading edition
Defines when a field automorphism transports period coordinates through an adelic limit
matrix in the level three subgroup, and proves uniqueness, composition and compatibility
with isogenies and closeness.
-/

import P.PureShimura.W.WittFamilyEquivalenceAndChartPoints

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.A
open Matrix Datum2 K
open Transfer4 (queryKey)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex SubFamily inSomeLocalChart GaussianRayAgreement)
variable {D : Datum2} {C : D.ThetaFamilyData} {p d n M : ℕ} {y y' y'' z z' : Vec2 D.n ℝ} {α β : SquareMatrix D.n ℚ} {a b u v : SquareMatrix D.n (HasBoundedProjectiveCoords p)}
  {τ τ₂ : ℂ ≃+* ℂ} {w w' : ℕ → SquareMatrix D.n ℤ}
theorem sameValueAt_iff_zmod_map {A B : SquareMatrix n ℤ} : sameValueAt M A B ↔ (Int.castRingHom (ZMod M)).mapMatrix A = (Int.castRingHom (ZMod M)).mapMatrix B :=
  ⟨fun h => Matrix.ext fun i j => ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).2 (h i j)).symm,
    fun h i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ M).1 (congrFun₂ h i j).symm⟩
theorem congruentMod_of_sameValueAt {A B : SquareMatrix n ℤ} (h : sameValueAt M A B) : congruentModAwayFromP M (auxWidth p (queryKey A)) (auxWidth p (queryKey B)) := fun i j q => by
  obtain ⟨z, e⟩ := h i j
  rw [show (auxWidth p (queryKey A) - auxWidth p (queryKey B)) i j q = (((A - B) i j : ℤ) : ℚ_[q.1.1]) by simp [auxWidth, queryKey], e, Int.cast_mul, norm_mul,
    Int.cast_natCast]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)
theorem taggedLimit_mul (h : HasTaggedMatrixLimit w a) (h' : HasTaggedMatrixLimit w' b) : HasTaggedMatrixLimit (fun N => w N * w' N) (a * b) := fun M m c => by
  have := sameValueAt_trans (congruentMod_mul_left (fun _ => int_matrix_entries_norm_le_one (w M)) (h' M m c)) (congr_mul_right (fun _ => h'.int) (h M m c))
  rwa [← adelic_map_mul, ← show queryKey _ = _ * normProduct.queryKey _ from castIntMatrix_mul _ _] at this
theorem taggedLimit_of_sameValue (h : HasTaggedMatrixLimit w a) (k : ∀ N, 0 < N → sameValueAt N (w' N) (w N)) : HasTaggedMatrixLimit w' a := fun M m c => sameValueAt_trans (congruentMod_of_sameValueAt (k M m)) (h M m c)
theorem padicCast_smul (c : ℚ) (α : SquareMatrix n ℚ) : auxWidth p (c • α) = diagonalRatCastHom p c • auxWidth p α := Matrix.ext fun i j => map_mul (diagonalRatCastHom p) c (α i j)
theorem exists_integral_scaling3 (l : IsRationallyIntertwined w w' α β) (m : C.GaloisCompatibleData τ y y' w) (h : ∃ A, queryKey A = (d : ℚ) • α) : ∃ B, queryKey B = (d : ℚ) • β := by
  obtain ⟨d₀, A, B, d0, e, e', l⟩ := l
  obtain ⟨A', h⟩ := h
  obtain ⟨i, -, hi⟩ := C.inv _ _ _ _ m
  have z : ∀ (k : ℕ) (A : SquareMatrix D.n ℤ), queryKey (k • A) = (k : ℚ) • queryKey A := fun k A =>
    (map_nsmul (Int.castRingHom ℚ).mapMatrix k A).trans (Nat.cast_smul_eq_nsmul ℚ k _).symm
  have s : d • A = d₀ • A' := intMatrixToRat_injective (by rw [z, z, h, show queryKey A = _ from e, smul_comm])
  have t := sameValueAt_iff_zmod_map.1 (hi d₀ d0)
  have t' := sameValueAt_iff_zmod_map.1 (l d₀ d0)
  rw [map_mul, map_one, mul_eq_one_comm] at t
  rw [map_mul, map_mul] at t'
  have : sameValueAt d₀ (d • B) 0 := sameValueAt_iff_zmod_map.2 (by
    rw [map_zero, map_nsmul, ← mul_one (RingHom.mapMatrix _ B), ← t, ← mul_assoc, ← t', ← smul_mul_assoc, ← mul_smul_comm, ← map_nsmul, s,
      map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod d₀), ZMod.natCast_self, zero_smul, mul_zero, zero_mul])
  choose Z hDataZ using this
  refine ⟨of Z, smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne' : (d₀ : ℚ) ≠ 0) ?_⟩
  change (d₀ : ℚ) • _ = (d₀ : ℚ) • _
  rw [smul_comm, ← e', ← z]
  exact (congrArg queryKey (Matrix.ext fun i j => (nsmul_eq_mul _ _).trans ((hDataZ i j).symm.trans (sub_zero _)))).trans (z d B)
variable (C τ y y' u) in
def IsTaggedLimit : Prop := u ∈ levelCongruenceSet D p 3 ∧ ∃ w, C.GaloisCompatibleData τ y y' w ∧ HasTaggedMatrixLimit w u
theorem IsTaggedLimit.X (h : IsTaggedLimit C y y' u τ) : y ∈ D.X ∧ y' ∈ D.X := let ⟨_, _, m, _⟩ := h; ⟨(C.wf _ _ _ _ m).1, (C.wf _ _ _ _ m).2.1⟩
variable [Fact p.Prime]
theorem IsTaggedLimit.mul (h : IsTaggedLimit C y y' u τ) (h' : IsTaggedLimit C y' y'' v τ₂) : IsTaggedLimit C y y'' (v * u) (τ.trans τ₂) :=
  let ⟨k, _, m, l⟩ := h; let ⟨k', _, m', l'⟩ := h'; ⟨levelSet_mul_mem k' k, _, C.mul _ _ _ _ _ _ _ m m', taggedLimit_mul l' l⟩
theorem IsTaggedLimit.split (haAux7 : ∀ y y' w, C.GaloisCompatibleData τ₂ y y' w → ∃ u ∈ levelCongruenceSet D p 3, HasTaggedMatrixLimit w u) (h : IsTaggedLimit C y y' u τ) (m : C.GaloisCompatibleData (τ.trans τ₂) y y'' w) :
    ∃ v, IsTaggedLimit C y' y'' v τ₂ ∧ HasTaggedMatrixLimit w (v * u) := by
  obtain ⟨-, w₁, m₁, l⟩ := h
  obtain ⟨i, mInv, hi⟩ := C.inv _ _ _ _ m₁
  have := C.mul _ _ _ _ _ _ _ mInv m
  rw [show τ.symm.trans (τ.trans τ₂) = τ₂ from RingEquiv.ext fun x => by simp] at this
  obtain ⟨v, k, l'⟩ := haAux7 _ _ _ this
  exact ⟨v, ⟨k, _, this, l'⟩, taggedLimit_of_sameValue (taggedLimit_mul l' l) fun N h => sameValueAt_iff_zmod_map.2 (by
    rw [mul_assoc, map_mul, sameValueAt_iff_zmod_map.1 (hi N h), map_one, mul_one])⟩
variable (e : Environment D C p)
structure TaggedIndex (τ : ℂ ≃+* ℂ) (τ' : e.w.V →+* e.w.V) : Prop where
  co : ∀ x, (τ' x : ℂ) = τ x
  nu : ∀ a, e.v.ν (τ a) = e.v.ν a
  algRoot : τ (C.ζ 3) = C.ζ 3
  haAux7 : ∀ y y' w, C.GaloisCompatibleData τ y y' w → ∃ u ∈ levelCongruenceSet D p 3, HasTaggedMatrixLimit w u
  sg : ∀ c ∈ e.𝒜 3, ∀ c' ∈ e.𝒜 3, ∀ d α β x x₁ y y' u u₁ E E₁ E' E₁' (k : SquareMatrix e.s.N ℂ), IsBoundedIsogeny D D d α → c.On2 x y E →
    c'.On2 x₁ (translateWitt α y) E₁ → IsTaggedLimit C y y' u τ → IsTaggedLimit C (translateWitt α y) (translateWitt β y') u₁ τ → auxWidth p β * u = u₁ * auxWidth p α → c.On2 (τ'.comp x) y' E' →
    c'.On2 (τ'.comp x₁) (translateWitt β y') E₁' → E₁ * ratMatrixToComplex α = k * E → E₁' * ratMatrixToComplex β = k.map τ * E'
  sp : ∀ M, 0 < M → M.Coprime p → ∀ y y' z z' (u v : SquareMatrix D.n (HasBoundedProjectiveCoords p)), IsTaggedLimit C y y' u τ → IsTaggedLimit C z z' v τ → congruentModAwayFromP (3 * M) u v →
    SubFamily e.w C (3 * M) 0 y z → SubFamily e.w C (3 * M) 0 y' z'
variable {e} {τ' τ₂' : e.w.V →+* e.w.V}
theorem TaggedIndex.ex (G : TaggedIndex e τ τ') (h : y ∈ D.X) : ∃ y', ∃ u : SquareMatrix D.n (HasBoundedProjectiveCoords p), IsTaggedLimit C y y' u τ :=
  let ⟨y', w, m, _⟩ := (C.ex 3 τ three_pos dvd_rfl G.algRoot).1 y h; let ⟨u, k, l⟩ := G.haAux7 _ _ _ m; ⟨y', u, k, w, m, l⟩
theorem TaggedIndex.on (G : TaggedIndex e τ τ') {c : GaussianRayAgreement e.w C e.s 3} (m : c ∈ e.𝒜 3) {x E} (o : c.On2 x y E) (h : IsTaggedLimit C y y' u τ) :
    ∃ E', c.On2 (τ'.comp x) y' E' := by
  obtain ⟨-, w, h, -⟩ := h
  obtain ⟨-, X', s, s0, hs⟩ := (C.ex 3 τ three_pos dvd_rfl G.algRoot).2 _ _ _ h (C.wf _ _ _ _ h).2.2.1
  obtain ⟨z, F, o'⟩ := e.approxData.all c m (τ'.comp x)
  obtain ⟨i, f, co, -⟩ := e.approxData.fn 3 c m
  obtain ⟨⟨-, n, -⟩, t⟩ := co _ _ _ o
  obtain ⟨⟨X, n', -⟩, t'⟩ := co _ _ _ o'
  have n1 := τ.map_ne_zero_iff.2 n
  obtain ⟨γ, g, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y' X' z X).1 ⟨C.θ 3 z i / (τ (C.θ 3 y i) * s),
    div_ne_zero n' (mul_ne_zero n1 s0), funext fun j => by
      have := (t' j).symm.trans ((G.co _).trans (congrArg τ (t j)))
      rw [map_div₀, div_eq_iff n'] at this
      rw [hs, this, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp⟩
  exact ⟨_, chart_of_action g o'⟩
theorem closeReduction_comp_auto (co : ∀ x, (τ' x : ℂ) = τ x) (nu : ∀ a, e.v.ν (τ a) = e.v.ν a) {R : Type} [CommRing R] {x x' : R →+* e.w.V}
    (h : ResiduallyEqual x x') : ResiduallyEqual (τ'.comp x) (τ'.comp x') := fun f => e.toLoc.lowerTail.2 (by
  rw [RingHom.comp_apply, RingHom.comp_apply, co, co, ← map_sub, nu]; exact e.toLoc.lowerTail.1 (h f))
variable (h3 : 3 < p)
include h3
theorem taggedLimit_unique (h : HasTaggedMatrixLimit w a) (h' : HasTaggedMatrixLimit w b) : a = b := eq_of_congruent_all_levels fact_prime h3 fun M l => sameValueAt_trans (sameValueAt_symm (h M l.1 l.2.2)) (h' M l.1 l.2.2)
theorem TaggedIndex.relation_of_limit (G : TaggedIndex e τ τ') (m : C.GaloisCompatibleData τ y y' w) (l : HasTaggedMatrixLimit w u) : IsTaggedLimit C y y' u τ :=
  let ⟨_, k, l'⟩ := G.haAux7 _ _ _ m; ⟨taggedLimit_unique h3 l' l ▸ k, w, m, l⟩
theorem TaggedIndex.ratio_scalar_descends (G : TaggedIndex e τ τ') (m : 0 < M) (c : M.Coprime p) (h : IsTaggedLimit C y y' u τ) (X : z ∈ D.X) :
    ∃ z' v, IsTaggedLimit C z z' v τ ∧ congruentModAwayFromP (3 * M) v u := by
  obtain ⟨-, w, h, l⟩ := h
  have m' : 0 < 3 * M := by omega
  obtain ⟨_, -, t⟩ := C.lin _ _ _ _ _ m' (Dvd.intro M rfl) h
  obtain ⟨z', w', h', s⟩ := (t z X).1
  obtain ⟨v, k, l'⟩ := G.haAux7 _ _ _ h'
  have c' := (finiteness_branch_of_auxiliary_results h3).mul_left c
  exact ⟨z', v, ⟨k, _, h', l'⟩, sameValueAt_trans (sameValueAt_symm (l' _ m' c')) (sameValueAt_trans (congruentMod_of_sameValueAt s) (l _ m' c'))⟩
theorem intertwine_of_shared_interval (l : IsRationallyIntertwined w w' α β) (h : HasTaggedMatrixLimit w u) (h' : HasTaggedMatrixLimit w' v) : auxWidth p β * u = v * auxWidth p α := by
  obtain ⟨d, A, B, d0, e, e', l⟩ := l
  have k : ∀ A : SquareMatrix D.n ℤ, HasTaggedMatrixLimit (fun _ => A) (auxWidth p (queryKey A)) := fun _ _ _ _ => congr_refl2
  have := taggedLimit_unique h3 (taggedLimit_mul h' (k A)) (taggedLimit_of_sameValue (taggedLimit_mul (k B) h) l)
  have n : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  rw [← inv_smul_smul₀ n α, ← inv_smul_smul₀ n β, ← e, ← e', padicCast_smul, padicCast_smul, smul_mul_assoc, mul_smul_comm]
  exact congrArg (_ • ·) this.symm
variable (fn : GaloisTransportOfHomomorphisms)
include fn
theorem exists_isogeny_of_transport (hk : IsBoundedIsogeny D D d α) (h : IsTaggedLimit C y y' u τ) (h' : IsTaggedLimit C (translateWitt α y) z' v τ) :
    ∃ β, IsBoundedIsogeny D D d β ∧ z' = translateWitt β y' ∧ auxWidth p β * u = v * auxWidth p α := by
  obtain ⟨k, w, m, l⟩ := h
  obtain ⟨-, w', m', l'⟩ := h'
  obtain ⟨d0, -, h1, h2, h4, h5⟩ := absoluteHeight_iff.1 hk
  obtain ⟨β, g, s, t⟩ := fn D D C C τ α y y' z' w w' h1 m m'
  obtain ⟨β', g', s', -⟩ := fn D D C C τ α⁻¹ _ z' y' w' w h2 m' (by
    rwa [show _ *ᵥ _ = y from (rational_action_mul α⁻¹ α y).symm.trans (by rw [admissible_inv_mul hk, rational_action_one])])
  have q := intertwine_of_shared_interval h3 s l l'
  have i : β' * β = 1 := ratVecEmbed_injective (right_cancel_of_mem_units h3 k.1 (by
    rw [adelic_map_mul, mul_assoc, q, ← mul_assoc, intertwine_of_shared_interval h3 s' l' l, mul_assoc, padic_inv_mul_of_admissible hk, adelic_map_one, mul_one, one_mul]))
  obtain rfl := inv_eq_left_inv i
  exact ⟨β, absoluteHeight_iff.2 ⟨d0, mul_eq_one_comm.1 i, g, g', exists_integral_scaling3 s m h4, exists_integral_scaling3 s' m' h5⟩, t, q⟩
theorem related_of_transport (t : HeckeRelated y a z b) (h : IsTaggedLimit C y y' u τ) (h' : IsTaggedLimit C z z' v τ) : HeckeRelated y' (u * a) z' (v * b) := by
  obtain ⟨d, α, c, hk, rfl, rfl⟩ := t
  obtain ⟨β, g, s, q⟩ := exists_isogeny_of_transport h3 fn hk h h'
  exact ⟨d, β, c, g, s, by rw [← mul_assoc, ← q, mul_assoc]⟩
theorem taggedIndex_of_compatible (f : e.w.IsThetaFrobCongruent τ ∨ e.w.IsInertiaOnAlgebraic τ) (co : ∀ x, (τ' x : ℂ) = τ x) (nu : ∀ a, e.v.ν (τ a) = e.v.ν a)
    (haAux7 : ∀ y y' w, C.GaloisCompatibleData τ y y' w → ∃ u ∈ levelCongruenceSet D p 3, HasTaggedMatrixLimit w u) : TaggedIndex e τ τ' := by
  refine ⟨co, nu, (e.exists_iterated_contraction.fix τ f).1, haAux7, ?_, ?_⟩
  · rintro c m c' m' d α β x x₁ y y' u u₁ E E₁ E' E₁' k hk o o₁ ⟨j, w, h, l⟩ ⟨-, w₁, h₁, l₁⟩ q
    obtain ⟨β', -, s, -⟩ := fn D D C C τ α y y' _ w w₁ hk.2.1 h h₁
    obtain rfl := ratVecEmbed_injective (right_cancel_of_mem_units h3 j.1 ((intertwine_of_shared_interval h3 s l l₁).trans q.symm))
    exact e.approxData.sg τ τ' f co c m c' m' d α _ x x₁ y y' w w₁ E E₁ E' E₁' k hk o o₁ h h₁ s
  rintro M m c y y' z z' u v ⟨-, w, h, l⟩ ⟨-, w', h', l'⟩ q s
  obtain ⟨a, relation_of_limit, x, E, o⟩ := e.approxData.cover M y c (inChart_of_chartClose s)
  obtain ⟨x', E', o', n⟩ := exists_onChart_of_close o s
  obtain ⟨b, -, ι, -, -, t⟩ := e.approxData.sig τ τ' _ y y' w f co h a relation_of_limit
  have m' : 0 < 3 * M := by omega
  have c' := (finiteness_branch_of_auxiliary_results h3).mul_left c
  obtain ⟨_, r⟩ := t x y E y' w o h (sameValueAt_iff_zmod_map.2 rfl)
  obtain ⟨_, r'⟩ := t x' z E' z' w' o' h' (sameValueAt_of_congr m' c' (sameValueAt_trans (l' _ m' c') (sameValueAt_symm (sameValueAt_trans (l _ m' c') q))))
  exact subFamily_of_residue_eq r r' fun f => closeReduction_comp_auto co nu n _
theorem TaggedIndex.comp (G : TaggedIndex e τ τ') (G' : TaggedIndex e τ₂ τ₂') : TaggedIndex e (τ.trans τ₂) (τ₂'.comp τ') := by
  have sp : ∀ {y y' y'' : Vec2 D.n ℝ} {u v : SquareMatrix D.n (HasBoundedProjectiveCoords p)}, IsTaggedLimit C y y' u τ → IsTaggedLimit C y y'' v (τ.trans τ₂) →
      ∃ v', IsTaggedLimit C y' y'' v' τ₂ ∧ v = v' * u := fun h ⟨_, _, m, l⟩ =>
    let ⟨v', s, t⟩ := h.split G'.haAux7 m; ⟨v', s, taggedLimit_unique h3 l t⟩
  refine ⟨fun x => (G'.co _).trans (congrArg τ₂ (G.co x)), fun a => (G'.nu _).trans (G.nu a), (congrArg τ₂ G.algRoot).trans G'.algRoot,
    fun y y' w m => ?_, fun c m c' m' d α β x x₁ y y' u u₁ E E₁ E' E₁' k hk o o₁ h h₁ q o' hoSpec f => ?_,
    fun M m c y y' z z' u v h h' q s => ?_⟩
  · obtain ⟨_, u, h⟩ := G.ex (C.wf _ _ _ _ m).1
    obtain ⟨v, s, t⟩ := h.split G'.haAux7 m
    exact ⟨_, levelSet_mul_mem s.1 h.1, t⟩
  · obtain ⟨z, a, r⟩ := G.ex h.X.1
    obtain ⟨z₁, a₁, r₁⟩ := G.ex h₁.X.1
    obtain ⟨δ, hk', rfl, q'⟩ := exists_isogeny_of_transport h3 fn hk r r₁
    obtain ⟨F, s⟩ := G.on m o r
    obtain ⟨F₁, s₁⟩ := G.on m' o₁ r₁
    obtain ⟨b, t, rfl⟩ := sp r h
    obtain ⟨b₁, t₁, rfl⟩ := sp r₁ h₁
    exact G'.sg c m c' m' d δ β _ _ z y' b b₁ F F₁ E' E₁' _ hk' s s₁ t t₁ (right_cancel_of_mem_units h3 r.1.1 (by
      rw [mul_assoc, q, mul_assoc, mul_assoc, q'])) o' hoSpec (G.sg c m c' m' d α δ x x₁ y z a a₁ E E₁ F F₁ k hk o o₁ r r₁ q' s s₁ f)
  obtain ⟨z₁, b, r'⟩ := G.ex h'.X.1
  obtain ⟨y₁, a, r, j⟩ := G.ratio_scalar_descends h3 m c r' h.X.1
  obtain ⟨u, t, rfl⟩ := sp r h
  obtain ⟨v, t', rfl⟩ := sp r' h'
  refine G'.sp M m c _ _ _ _ u v t t' ?_ (G.sp M m c _ _ _ _ a b r r' j s)
  simpa only [mul_assoc, gen_mul_inv h3 r'.1.1, mul_one] using
    congr_mul_right (congruent_one_zero_iff.1 r'.1.2.2) (sameValueAt_trans (sameValueAt_symm (congruentMod_mul_left (fun _ => entry_bound_one_of_mem_levelSet t.1) j)) q)
theorem exists_taggedIndex_pow (haAux7 : ∀ y y' w, C.GaloisCompatibleData e.v.σ y y' w → ∃ u ∈ levelCongruenceSet D p 3, HasTaggedMatrixLimit w u) :
    (∃ τ', TaggedIndex e e.v.σ τ') ∧ ∀ f : ℕ, ∃ τ', TaggedIndex e (e.v.σ ^ f) τ' := by
  have nu := fun a => (e.v.fr a).1
  have G : TaggedIndex e e.v.σ ((e.v.σ.toRingHom.comp e.w.V.subtype).codRestrict e.w.V fun a =>
      (e.hMemIff14 _).2 ((nu _).trans_le ((e.hMemIff14 _).1 a.2))) :=
    taggedIndex_of_compatible h3 fn (.inl fun x m => e.toLoc.lowerTail.2 ((e.v.fr x).2 ((e.hMemIff14 x).1 m))) (fun _ => rfl) nu haAux7
  refine ⟨⟨_, G⟩, fun f => ?_⟩
  induction f with
  | zero =>
    rw [pow_zero]
    refine ⟨.id _, taggedIndex_of_compatible (τ := .refl ℂ) h3 fn (.inr fun x _ => by simp) (fun _ => rfl) (fun _ => rfl) fun y y' w m => ?_⟩
    obtain ⟨γ, g, -, t⟩ := (C.one y (C.wf _ _ _ _ m).1 y' w).1 m
    exact ⟨_, levelSet_three_of_mem_closure h3 (mem_closure_of_mem_level3 g), fun M m _ => congruentMod_of_sameValueAt (t M m)⟩
  | succ f ih =>
    rw [pow_succ']
    exact ih.elim fun _ G' => ⟨_, G'.comp h3 fn G⟩

end PureShimura2.LatticeModel.A
