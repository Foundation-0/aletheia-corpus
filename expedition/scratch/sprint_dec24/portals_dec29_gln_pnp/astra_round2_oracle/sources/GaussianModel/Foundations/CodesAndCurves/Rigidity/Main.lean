import GaussianModel.Foundations.CodesAndCurves.Rigidity.Defs
import GaussianModel.Foundations.CodesAndCurves.Rigidity.RankEstimatesPrice
import GaussianModel.Foundations.CodesAndCurves.Rigidity.Jets
import GaussianModel.Foundations.CodesAndCurves.Rigidity.KernelImages
import GaussianModel.Foundations.CodesAndCurves.Rigidity.Sheaves
import GaussianModel.Foundations.CurveSquare.Curve.Factor
import GaussianModel.Foundations.MovingDivisors.Main
import GaussianModel.Foundations.MovingDivisors.RegularDivisors.Main
import GaussianModel.Foundations.Fibres.Main
import GaussianModel.Foundations.Graphs.Main
import GaussianModel.Foundations.Graphs.Boxes.Main

noncomputable section
namespace GaussianFoundations.Rigid
open Lin.Sub Rules
variable {L K : Lin} [World L] [World K] [Sheaves L] [Sheaves K] [Places L] {Z : Flow} {c : Curve L Z} {φ : PartialRankEmbedding c.Alg K}

theorem IsImage.scales (H : IsImage c.C.toClass φ) (P : SmoothingHypothesisPrice K) (h : ∃ C, ∀ z, Bdl (φ (c.A z)) ∧ ht (φ (c.A z)) ≤ C * Z.exp z) : ∃ d, Scales φ d := by
  obtain ⟨C, C0, high⟩ := H.high_K (by simpa [Grows] using h)
  refine (exists_ratio (C := c.square) (φ := φ) P fun w => ?_).imp fun _ => Ratio.scales
  obtain ⟨f, e, -⟩ := exists_frame c (Nat.succ_pos ⌊w⌋₊) Set.countable_empty
  refine ⟨f.factor, show w ≤ f.k from e ▸ (Nat.lt_succ_floor w).le, C, H, C0, ?_⟩
  rintro _ h w ⟨t, l, l', rfl⟩ p le hk u
  replace high := high (k := f.k) u l l' p le hk
  generalize h • Z.shift u (c.S.bump t) = α at *
  have a : c.Alg (c.K f.k α ⊓ c.σ.T f.k w) := c.Alg.inf (Curve.Div.alg_K (c.graph α) f.k) (c.alg_of_const (c.σ.const_T ..))
  have a' := c.alg_of_const f.const; have q := isPacking_map φ a' f.packing
  have A := q.alike (H.neutral f.const) high.1 .bot_left (H.indep a a' (f.indep (f.off (Class.inf _ (c.on_K ..) (c.σ.on_T ..)))))
  change High ⊥ (φ (pack f.Φ _ ⊓ pack f.Φ _)) _
  rw [← f.packing.packs.pack_inf, map_pack φ a' a]
  exact ⟨isSubbundlePair_bot (Bdl.pack (H.neutral f.const).1 high.bundle_of_high), q.packs.pack_bot ▸ A.ge high.2⟩

theorem IsImage.scales_one (H : IsImage c.C.toClass φ) (P : SmoothingHypothesisPrice K) (h : ∃ C, ∀ z, Bdl (φ (c.A z)) ∧ ht (φ (c.A z)) ≤ C * Z.exp z) {z : Z}
    (n : ht (φ (c.A z)) ≠ 0) : ∃ u, Scales (φ.comp (c.tr u) fun _ _ _ => c.alg_tr u) 1 := by
  obtain ⟨d, S⟩ := H.scales P h
  have a := c.alg_code z
  rw [S.ht_eq a (c.bdl z), mul_ne_zero_iff] at n
  obtain ⟨u, e⟩ : ∃ u, Z.exp u = d⁻¹ := ⟨(Z.real d.log)⁻¹, by simp [Real.exp_log (S.nonneg.lt_of_ne' n.1)]⟩
  obtain ⟨C, h⟩ := h
  obtain ⟨d', S'⟩ := IsImage.scales (φ := φ.comp (c.tr u) fun _ _ _ => c.alg_tr u)
    ⟨fun g _ x => by simp [H.map_perm g (c.alg_tr u x)], fun x => by simpa [x] using H.neutral x⟩ P
    ⟨C * Z.exp u, fun z => by simpa [mul_assoc, mul_comm (Z.exp z)] using h (z * u)⟩
  have k : Bdl (c.tr u (c.A z)) ∧ ht (c.tr u (c.A z)) = _ := c.square.ht_tr a (c.bdl z) u
  have := S'.ht_eq a (c.bdl z)
  rw [PartialRankEmbedding.comp_apply, S.ht_eq (c.alg_tr u a) k.1, k.2, e, mul_inv_cancel_left₀ n.1] at this
  exact ⟨u, (mul_eq_right₀ n.2).1 this.symm ▸ S'⟩

instance : Rigidity where
  out {Z L K _ _ _ _ _} c ψ A P pm neutral b := fun ⟨C, h⟩ ⟨z, n⟩ ranks => by
    have s : SameRanks (ψ.toPartialRankEmbedding c.C.toClass) (fun p : Equiv.Perm Site × Z => perm p.1 (c.A p.2)) fun p => perm p.1 (A p.2) :=
      .of_pi fun n _ => ranks n _ _
    obtain ⟨φ, const, copy⟩ : ∃ φ : PartialRankEmbedding c.Alg K, (∀ {ι : Type} [Finite ι] {X : L.Sub ι}, c.C X → φ X = ψ X) ∧
      ∀ g z, φ (perm g (c.A z)) = perm g (A z) := ⟨s.extend, s.extend_const, fun g z => s.extend_gen (g, z)⟩
    have code z : φ (c.A z) = A z := by simpa using copy 1 z
    have H : IsImage c.C.toClass φ := ⟨fun g _ => c.alg_ext (φ.comp ((perm g).toPartialRankEmbedding c.Alg) fun _ _ _ => c.alg_perm.2) ((perm g).compPEmb φ)
      (fun X x => show φ (perm g X) = _ by simp [const x, const (c.C.perm g x), pm]) (fun _ _ => show φ (perm g _) = _ by simp [← perm_mul, copy]),
      fun x => const x ▸ neutral _⟩
    obtain ⟨u, S⟩ := H.scales_one (z := z) P ⟨C, by simp [code, b, h]⟩ (by rwa [code])
    let C' : Constants K := ⟨(ψ.toPartialRankEmbedding c.C.toClass).range, ⟨⟨PartialRankEmbedding.closed_range _ c.C.closed, fun g _ ⟨X, x, e⟩ => ⟨_, c.C.perm g x, e ▸ pm g X⟩⟩,
      fun ι _ _ => (c.C.ample.packing ι).elim fun Φ k => ⟨_, k.1.hom ψ.toHom, Φ, k.2, rfl⟩⟩, fun ⟨X, _, e⟩ => e ▸ neutral X⟩
    have same {ι : Type} [Finite ι] {X : L.Sub ι} (x : c.C X) : φ (c.tr u X) = ψ X := by rw [c.tr_const x, const x]
    have ra : c.Reg ≤ c.Alg := c.square.reg_alg
    have ca : c.C.toClass ≤ c.Alg := c.square.const_alg
    have steps : c.Alg.HasSteps := fun _ _ _ _ h y' y a => ra (Constants.regular_step h (c.reg_of_alg y') (c.reg_of_alg y) a)
    have back {ι : Type} [Finite ι] {X : L.Sub ι} := S.subbundle_of_image_subbundle (A := X)
      (fun t p => (hasManyDisjointDivisors_sheaves c t p).imp fun _ k => ⟨k.1, fun i => ⟨(k.2 i).1, (k.2 i).2.imp fun _ k =>
        ⟨fun n => have ⟨κ, _, X, f, r, k⟩ := k.1 n; ⟨κ, _, X, f, ra r, k⟩, k.2⟩⟩⟩)
      (fun _ a _ p => (Constants.exists_regular_subbundle_near c.bdl (c.reg_of_alg a) p).imp fun _ k => ⟨⟨ra k.1.1, k.1.2⟩, k.2⟩) ca
    have reg : C'.regular A ≤ (φ.comp (c.tr u) fun _ _ _ => c.alg_tr u).range := by
      refine Constants.regular_le (PartialRankEmbedding.closed_range _ c.closed_alg) ?_ (fun _ _ _ ⟨X, x, e⟩ => ⟨X, ca x, (same x).trans e⟩)
        fun g z => ⟨perm g (c.A (z * u⁻¹)), by simp, by simp [copy]⟩
      rintro ι _ _ _ q ⟨Y', y', rfl⟩ ⟨Y, y, rfl⟩ a
      have q' : IsSubbundlePair Y' Y := ⟨back y' q.1, back y q.2, (PartialRankEmbedding.le_iff _ y' y).1 q.3⟩
      exact ⟨_, steps q' y' y a, by rw [← S.step_eq y' y q' steps one_pos, one_mul]⟩
    obtain ⟨σ, e⟩ := S.sections (C' := C') (A' := A) c.σ ψ ca c.square.alg_reg same (fun _ => .rfl)
      fun r b => by obtain ⟨X, x, rfl⟩ := reg r; exact ⟨X, x, back x b, rfl⟩
    exact ⟨C', σ, fun _ => .rfl, fun z => e ▸ code z ▸ H.on (c.alg_code z) (c.off z)⟩

end GaussianFoundations.Rigid
