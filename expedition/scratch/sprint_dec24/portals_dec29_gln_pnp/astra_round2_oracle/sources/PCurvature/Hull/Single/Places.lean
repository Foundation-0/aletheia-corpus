import PCurvature.Hull.Single.Markers
import GaussianModel.Arakelov.Places.Orbits

noncomputable section

namespace PCurvatureTheory.Hull.Single

open GaussianFoundations GaussianFoundations.Places Filter Topology MeasureTheory GaussianVarieties Setting Ground Arakelov.Places NumberField
open GaussianVarieties.Pascal (galOf)
open GaussianFoundations.Motives (GalQ)
open Maass.Reduction.ValuationRanks.Valuations (SameValues)

variable [Ground] {E : Type} [Field E] {v v' : L.Place} {z c : Z}

def Sees (o : Over none v) (j : E →+* Qbar) (w : InfinitePlace E) : Prop := ∀ x, w x ≤ Real.exp (-12) → Tiny o (j x)

theorem exists_same : ∃ S ∈ ae (volume : Measure L.Place), ∀ v ∈ S, ∀ v' ∈ S, ∀ (o : Over none v) (o' : Over none v') z, modulus z = 1 → SameValues v v' (act z) →
    ∀ (E : Type) [Field E] (j : E →+* Qbar) w w', Sees o j w → Sees o' ((gal z).toRingHom.comp j) w' → w = w' := by
  obtain ⟨S, m, h⟩ := exists_good none
  refine ⟨S, m, fun v a v' b o o' z e same E _ j w w' s s' => by_contra fun ne => ?_⟩
  obtain ⟨x, big, small⟩ : ∃ x, 1 < w x ∧ w' x < 1 :=
    AbsoluteValue.exists_one_lt_lt_one_of_not_isEquiv w.isNontrivial w'.isNontrivial (mt InfinitePlace.eq_iff_isEquiv.2 ne)
  have lim {w : InfinitePlace E} {x} (l : w x < 1) : ∀ᶠ n : ℕ in atTop, w (x ^ n) ≤ Real.exp (-12) := by
    simpa only [_root_.map_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg w x) l).eventually_le_const (Real.exp_pos _)
  obtain ⟨n, p, q⟩ := ((lim (w := w) (x := x⁻¹) (by simpa using inv_lt_one_of_one_lt₀ big)).and (lim small)).exists
  exact h v a v' b o o' z e same (j (x ^ n)) (by simp [w.pos_iff.1 (one_pos.trans big)]) (by simpa using s _ p) (s' _ q)

theorem exists_embedding (o : Over none v) (h : ∀ T : Finset Qbar, ∃ w, Sees o (algebraMap (IntermediateField.adjoin ℚ (T : Set Qbar)) Qbar) w) :
    ∃ φ, Sees o (.id _) (.mk φ) := by
  choose w h using h
  let φ T := ComplexEmbedding.lift Qbar (w T).embedding
  have lim (x : Qbar) : ∃ c ∈ (minpoly ℚ x).rootSet ℂ, ∀ᶠ T in Ultrafilter.of (atTop : Filter (Finset Qbar)), φ T x = c :=
    (Ultrafilter.eventually_exists_mem_iff (Polynomial.rootSet_finite ..)).1 <| .of_forall fun T =>
      ⟨_, Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x), minpoly.aeval_algHom ℚ (φ T).toRatAlgHom x⟩, rfl⟩
  choose f _ e using lim
  have near x y z := ((e x).and ((e y).and (e z))).exists
  refine ⟨.mk' ⟨⟨f, ?_⟩, fun x y => ?_⟩ fun x y => ?_, fun x l => ?_⟩
  · obtain ⟨T, a⟩ := (e 1).exists; simp [← a]
  · obtain ⟨T, a, b, c⟩ := near x y (x * y); simp [← a, ← b, ← c]
  · obtain ⟨T, a, b, c⟩ := near x y (x + y); simp [← a, ← b, ← c]
  obtain ⟨T, a, m⟩ := ((e x).and (Ultrafilter.of_le _ (eventually_ge_atTop {x}))).exists
  refine h T ⟨x, IntermediateField.subset_adjoin _ _ (Finset.singleton_subset_iff.1 m)⟩ (le_of_eq_of_le ?_ l)
  rw [← InfinitePlace.norm_embedding_eq, ← ComplexEmbedding.lift_algebraMap_apply (K := Qbar)]
  exact congrArg norm a

theorem agree_mul (h : Agree v v' (act z)) (k : Fixes c v') : Agree v v' (act (c * z)) := fun _ _ _ x => by
  rw [act_mul _ _ x, k (act_mem z x)]; exact h x

theorem exists_time [NumberField E] (j : E →+* Qbar) (top : periods v = ⊤) (t) : ∃ z, modulus z = Real.exp t ∧ Fixes z v ∧ ∀ x, gal z (j x) = j x := by
  let _ : MulAction Z (E →+* Qbar) :=
    { smul z j := (gal z).toRingHom.comp j
      one_smul j := RingHom.ext fun x => DFunLike.congr_fun gal.map_one (j x)
      mul_smul z c j := RingHom.ext fun x => DFunLike.congr_fun (gal.map_mul z c) (j x) }
  have e (z : Z) := pow_card_eq_one' (x := MulAction.toPermHom Z (E →+* Qbar) z)
  have ne : Nat.card (Equiv.Perm (E →+* Qbar)) ≠ 0 := Nat.card_pos.ne'
  generalize Nat.card (Equiv.Perm (E →+* Qbar)) = n at e ne
  obtain ⟨z, mod, fix⟩ := exists_fixes (t := t / n) (top.ge trivial)
  refine ⟨z ^ n, by rw [_root_.map_pow, mod, ← Real.exp_nat_mul]; field_simp, fix.pow n, fun x => ?_⟩
  exact congr($((_root_.map_pow ..).trans (e z)) j x)

theorem exists_agreement [NumberField E] (j : E →+* Qbar) (w) (embeds : ∀ᵐ v, ∀ o : Over none v, ∃ φ, Sees o (.id _) (.mk φ))
    (moves : ∀ v, periods v = ⊤ → ∃ c, modulus c = 1 ∧ Fixes c v ∧ gal c ≠ 1) :
    ∃ S ∈ ae (volume : Measure L.Place), ∀ v ∈ S, ∀ v' ∈ S, ∀ (o : Over none v) (o' : Over none v'), Sees o j w → Sees o' j w →
      ∀ t, ∃ z, modulus z = Real.exp t ∧ Agree v v' (act z) ∧ ∀ x, gal z (j x) = j x := by
  obtain ⟨S, m, same⟩ := exists_same
  refine ⟨_, inter_mem m (embeds.and ae_periods), fun v ⟨a, φ, top, _⟩ v' ⟨b, φ', top', _⟩ o o' s s' t => ?_⟩
  replace top : periods v = ⊤ := top none o; replace top' : periods v' = ⊤ := top' none o'
  obtain ⟨φ, p⟩ := φ o; obtain ⟨φ', p'⟩ := φ' o'
  suffices ∃ z, modulus z = 1 ∧ Agree v v' (act z) ∧ ∀ x, φ' (gal z (j x)) = φ' (j x) by
    obtain ⟨z, one, h, e⟩ := this; obtain ⟨c, mod, fix, k⟩ := exists_time j top' t
    exact ⟨c * z, by rw [_root_.map_mul, one, mod, mul_one], agree_mul h fix, fun x => by simp [φ'.injective (e x), k]⟩
  obtain ⟨z, one, h⟩ : ∃ z, modulus z = 1 ∧ Agree v v' (act z) := by
    obtain ⟨z, h⟩ := exists_agree (top ▸ top_ne_bot) (top'.trans top.symm)
    obtain ⟨c, mod, fix⟩ := exists_fixes (t := -z.1.toAdd) (top'.ge trivial)
    exact ⟨c * z, by rw [_root_.map_mul, mod, modulus_apply, ← Real.exp_add]; simp, agree_mul h fix⟩
  have e := (same v a v' b o o' z one h.same E j w (.mk (φ'.comp ((gal z).toRingHom.comp j))) s fun _ => p' _).symm.trans
    (same v' b v' b o' o' 1 (by simp) (fixes_one v').same E j w (.mk (φ'.comp j)) s' fun x l => by simpa using p' (j x) l)
  obtain e | e := InfinitePlace.mk_eq_iff.1 e
  · exact ⟨z, one, h, RingHom.congr_fun e⟩
  obtain ⟨c, mod, fix, ne⟩ := moves v' top'
  obtain k | k := InfinitePlace.mk_eq_iff.1 (same v' b v' b o' o' c mod fix.same _ _ _ (.mk (φ'.comp (gal c).toRingHom)) p' fun _ => p' _)
  · exact (ne (RingEquiv.ext fun x => φ'.injective (RingHom.congr_fun k x).symm)).elim
  refine ⟨c * z, by rw [_root_.map_mul, one, mod, mul_one], agree_mul h fix, fun x => ?_⟩
  rw [_root_.map_mul]; exact (RingHom.congr_fun k (gal z (j x))).symm.trans (RingHom.congr_fun e x)

end PCurvatureTheory.Hull.Single
