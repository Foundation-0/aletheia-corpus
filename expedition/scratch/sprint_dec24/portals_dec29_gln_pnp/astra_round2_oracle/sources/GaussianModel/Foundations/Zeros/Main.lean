import GaussianModel.Foundations.Zeros.Primes
import GaussianModel.Foundations.Zeros.RiemannZeta.RiemannHypothesisConsequences
import GaussianModel.Foundations.Zeros.EulerProduct.ClassicalFactors
import GaussianModel.Foundations.CurveSquare.Main
import GaussianModel.Foundations.Orbits.IndependentConditions
import GaussianModel.Foundations.Fibres.Packings

noncomputable section
namespace GaussianFoundations.Cross
open Filter Topology Rules MeasureTheory Set Lin.Sub
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [PurePlaces c] [Fibres c]
  [Graphs c] [GraphHeights c] [GraphBoxes c] {β : Type} [Fintype β] {ℓ : ℝ}

theorem pack_sup {F : Lin} [Tensor F] {ι : Type} [Finite ι] {Φ : F.Sub (ι ⊕ Unit)} (p : IsPacking Φ) {X Y : F.Sub ι} (i : Indep X Φ) (j : Indep Y Φ) :
    pack Φ (X ⊔ Y) = pack Φ X ⊔ pack Φ Y :=
  p.packs.pack_sup (Indep.of_apart (Class.packBase _ i.symm.apart)).symm (Indep.of_apart (Class.packBase _ j.symm.apart)).symm

theorem orbits_of {Φ : β → Lin} [∀ i, Tensor (Φ i)] (x : ∀ i, c.Valued (Φ i)) (l : ∀ i, Z.HasLength (c.periods (x i)) ℓ)
    (h : ∀ (n : β → ℕ) (A : ∀ i, Fin (n i) → Z → ℝ), (∀ i j, IsProfile (A i j) ∧ Continuous (A i j) ∧ tsupport (A i j) ⊆ Z.pos ⁻¹' Ioo 0 ℓ) →
      (∀ i, Pairwise fun j k => ∀ s ∈ tsupport (A i j), ∀ s' ∈ tsupport (A i k), s⁻¹ * s' ∉ c.periods (x i)) → ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
      ∀ E : L.Sub (Fin k), c.C E → ∑ i, ∑ j, (k - rk (x i E ⊔ x i (c.K k (A i j)))) ≤ k - rk E + ε) :
    Cross.Orbits (C := c.square) x (fun i => c.periods (x i)) ℓ := by
  refine ⟨fun i => c.isClosed_periods _, fun i => (l i).short, fun i u m X a => m X a, fun n A p far ε hε => frequently_wide fun S cS w => ?_⟩
  obtain ⟨k, h, pos, le⟩ := ((h n A p far ε hε).and ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop w))).exists
  obtain ⟨f, rfl, -⟩ := Rules.exists_frame c pos countable_empty
  obtain ⟨g, d⟩ := Site.exists_disjoint f.factor.countable cS
  refine ⟨f.factor.copy g, le, d, fun X Y => ?_⟩
  have ex X : ∃ E, c.C E ∧ On f.Sᶜ E ∧ f.Γ X = pack f.Φ E :=
    let ⟨_, b, e⟩ := f.exists_Γ X; ⟨_, Class.reindex _ (c.σ.const_Γ ..), Class.reindex _ (f.off_Γ (f.dom_sheaf b.1)), e⟩
  obtain ⟨E, k, o, e⟩ : ∃ E, c.C E ∧ On f.Sᶜ E ∧ (f.factor.copy g).Γ X ⊔ (f.factor.copy g).Γ Y = perm g (pack f.Φ E) := by
    obtain ⟨E, k, o, e⟩ := ex (perm g⁻¹ X); obtain ⟨E', k', o', e'⟩ := ex (perm g⁻¹ Y)
    exact ⟨_, Class.sup _ k k', Class.sup _ o o', by rw [pack_sup f.packing (f.indep o) (f.indep o'), Hom.map_sup, ← e, ← e']; rfl⟩
  have := f.pos
  rw [e]
  change ∑ i, ∑ j, (f.k : ℝ) * (1 - rk (x i _ ⊔ x i (perm g (pack f.Φ (c.K f.k (A i j)))))) ≤ f.k * _ + ε
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_) ((h E k).trans_eq ?_)
  · have a := c.alg_of_const f.const; have aE := c.alg_of_const k; have aK := c.alg_K f.k (A i j)
    have iK := f.indep (f.off (c.on_K f.k (A i j)))
    have i₁ := (x i).indep aE a (f.indep o); have i₂ := (x i).indep aK a iK; have q := (x i).isPacking f.const f.packing
    rw [(x i).map_perm g (Class.pack _ a aE), (x i).map_perm g (Class.pack _ a aK), ← Hom.map_sup, Emb.rk_eq,
      (x i).map_pack f.const f.packing aE (f.indep o), (x i).map_pack f.const f.packing aK iK, ← pack_sup q i₁ i₂, q.rk_pack (i₁.sup_left i₂), Nat.card_fin]
    field_simp
  · rw [Emb.rk_eq, f.packing.rk_pack (f.indep o), Nat.card_fin]; field_simp

theorem orbits_points {F : Lin} [Tensor F] (x : β → c.Valued F) (l : ∀ i, Z.HasLength (c.periods (x i)) ℓ)
    (same : ∀ i j, ∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), c.C X → x i X = x j X) (diff : ∀ i j s s', c.Meet (x i) s (x j) s' → i = j) :
    Cross.Orbits (C := c.square) x (fun i => c.periods (x i)) ℓ := orbits_of x l fun n A p far ε hε => by
  have t := c.tendsto_corank (β := Σ i, Fin (n i)) (x := fun a => x a.1) (D := fun a => c.graph (A a.1 a.2)) (fun _ _ => same _ _)
    (fun a => (p a.1 a.2).1.compact) (fun a => c.pureOn_graph (p a.1 a.2).1 (subset_tsupport _)) fun ⟨i, j⟩ ⟨i', j'⟩ ne s m s' m' e => by
      obtain rfl := diff i i' s s' e
      exact far i (by simpa using ne) s m s' m' (c.meet_self.1 e)
  simp only [c.mass_graph (p _ _).1] at t
  filter_upwards [t.eventually (le_mem_nhds (sub_lt_self _ hε))] with k h E cE
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty β
  · have := rk_le_card E; simp at this ⊢; linarith
  have le := sum_corank_le (x i E) (fun a : Σ i, Fin (n i) => x a.1 (c.K k (A a.1 a.2))) .univ
  have le' := Finset.sum_le_sum (s := .univ) fun (a : Σ i, Fin (n i)) _ => show k - rk (x a.1 (c.K k (A a.1 a.2))) ≤ ∫ σ, A a.1 a.2 σ by
    rw [(x _).rk_eq (c.alg_K _ _), c.rk_K (p _ _).1, sub_le_comm]; exact le_max_left ..
  rw [Fibres.corank, show (inter fun a : Σ i, Fin (n i) => x a.1 ((c.graph (A a.1 a.2)).K k)) = Finset.univ.inf fun a : Σ i, Fin (n i) =>
    x a.1 (c.K k (A a.1 a.2)) by ext; simp [Curve.K], Nat.card_fin] at h
  rw [rk_top, Nat.card_fin, (x i).rk_const cE, Fintype.sum_sigma] at le
  simp only [same _ i E cE]; linarith

theorem orbits_point {F : Lin} [Tensor F] (x : c.Valued F) (l : Z.HasLength (c.periods x) ℓ) :
    Cross.Orbits (C := c.square) (fun _ : Unit => x) (fun _ => c.periods x) ℓ := orbits_points _ (fun _ => l) (by simp) (by simp)

theorem orbits_places (v : β → c.Periodic) (l : ∀ i, Z.pos (v i).period = ℓ) (diff : ∀ i j, v i ≈ v j → i = j) :
    Cross.Orbits (C := c.square) (fun i => c.place (v i).place) (fun i => c.stab (v i).place) ℓ := by
  refine orbits_of (fun i => c.place (v i).place) (fun i => show Z.HasLength (c.stab _) ℓ from (v i).stab_eq ▸ l i ▸ Z.hasLength_zpowers (v i).pos)
    fun n A p far ε hε => ?_
  classical
  obtain ⟨τ, pos, le⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_all.2 fun i => eventually_all.2 fun j =>
    let ⟨y, h⟩ := (p i j).2.1.exists_forall_ge_of_hasCompactSupport (p i j).1.compact
    show ∀ᶠ τ in atTop, ∀ z, A i j z ≤ τ from (eventually_ge_atTop _).mono fun _ l z => (h z).trans l)).exists
  let P i : GaussianFoundations.Orbits.Packing (GaussianFoundations.Orbits.domain (v i).period) :=
    { ι := {j // (tsupport (A i j)).Nonempty}, set := fun j => tsupport (A i j.1), pt := fun j => j.2.some, compact := fun j => (p i j.1).1.compact,
      pt_mem := fun j => j.2.some_mem, subset := fun j => (p i j.1).2.2.trans (preimage_mono (l i ▸ Ioo_subset_Ico_self)),
      disjoint := fun j k ne => disjoint_left.2 fun s m m' => far i (Subtype.coe_ne_coe.2 ne) s m s m' (by simp) }
  filter_upwards [Curve.Periodic.sum_conditions_le .univ v (fun i _ j _ => diff i j) pos P hε] with k h E cE
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) ((h Unit (E.left Unit) (Class.left _ (c.C.neutral cE))).trans_eq (by simp [exc]))
  rw [← Finset.sum_filter_of_ne (p := fun j => (tsupport (A i j)).Nonempty) fun j _ => by
    contrapose!; rw [tsupport_eq_empty_iff]; intro e; simp [e], Finset.sum_subtype (F := inferInstance) (p := fun j => (tsupport (A i j)).Nonempty) _ (by simp)]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Curve.conditions, Curve.place_apply, Lax.map_left, ← left_sup, exc, top_sup_eq, rk_top, rk_left, Nat.card_prod, Nat.card_fin,
    Nat.card_unique, Nat.cast_one, mul_one, one_mul]
  gcongr
  exact c.K_anti (p i j.1).1 (GaussianFoundations.Orbits.isProfile_bar pos.le (p i j.1).1.compact)
    (le_indicator (fun z _ => le i j.1 z) fun z m => (image_eq_zero_of_notMem_tsupport m).le) k

instance [Zeros.Riemann] : HasZeros c := by
  refine ⟨fun ⟨⟨C, box⟩, primes⟩ => ?_⟩
  obtain ⟨κ, k⟩ := exists_crosses c.square
  obtain ⟨S, h⟩ := exists_solved k ⟨|C| + 1, primes.mono fun p h prime => let ⟨v, ℓ, n, l, e⟩ := h prime; ⟨ℓ, n, e, fun j q => by
    simpa using (orbits_point (c.place v) l).le_atom k (fun _ => l) l.pos q (weight_of_quadratic (C := c.square) box _)⟩⟩
  refine ⟨h.binomial, fun x _ l => (h.prime (orbits_point x l) fun _ => l).2, fun v v' e => ?_, fun x x' ℓ same l l' => ?_, fun {N θ} e => ?_, ?_⟩
  · by_contra ne
    have l : ∀ i, Z.pos (![v, v'] i).period = Z.pos v'.period := by simp [e]
    simpa using (h.prime (orbits_places ![v, v'] l (by simp [ne, mt Setoid.symm ne])) fun i =>
      (![v, v'] i).stab_eq ▸ l i ▸ Z.hasLength_zpowers (![v, v'] i).pos).1
  · by_contra! ne
    have l : ∀ i, Z.HasLength (c.periods (![x, x'] i)) ℓ := by simp [l, l']
    have ne' s s' : ¬c.Meet x' s x s' := fun m => ne s' s fun _ _ B a => (m B a).symm
    simpa using (h.prime (orbits_points ![x, x'] l (fun i j _ _ X k => by fin_cases i <;> fin_cases j <;> simp [same X k]) (by simp [ne, ne'])) l).1
  · refine Zeros.GivesEulerProducts.out k h.gives h.integral fun p prime le => ?_
    obtain ⟨e, v, s⟩ := e p prime le
    have pos : 0 < Z.pos (θ p) := e ▸ Real.log_pos (mod_cast prime.one_lt)
    have s : c.periods (c.place v) = _ := s
    exact ⟨e, fun j q => e ▸ h.frobenius pos (s ▸ orbits_point (c.place v) (s ▸ Z.hasLength_zpowers pos)) q⟩
  · intro ψ ψ' n d d' s s' p p' lt m
    obtain ⟨cr, e⟩ := h.cross (h.tame d s p) (h.tame d' s' p') lt
    have m : mass (0 + ψ ∘ Z.pos + ψ' ∘ Z.pos) < n := by
      rwa [zero_add, mass_add cr.2.profile cr.3.profile, show mass (ψ ∘ Z.pos) = _ from Zeros.Binom.mass_plain ψ,
        show mass (ψ' ∘ Z.pos) = _ from Zeros.Binom.mass_plain ψ']
    obtain ⟨f, rfl, -⟩ := Rules.exists_frame c (Nat.cast_pos.1 ((mass_nonneg cr.fin.profile).trans_lt m)) countable_empty
    have i φ := f.indep (f.off (c.on_K f.k φ)); have n := c.C.neutral f.const
    have b {φ} (h : c.square.Fin φ) := f.packing.bundle_of_bundle_pack n (i φ) (f.factor.bundle_kernel_of_finite h)
    refine ⟨b cr.2, b cr.3, ?_⟩
    rw [← e, ← (cr.plain f.factor m).2.1, Sheaf.top_len, Sheaf.height_sheaf_sup (b cr.2) (b cr.3), Sheaf.height_sheaf_sup (f.factor.bundle_kernel_of_finite cr.2) (f.factor.bundle_kernel_of_finite cr.3)]
    change _ = (f.k : ℝ) * (ht (pack f.Φ (c.K _ _)) + ht (pack f.Φ (c.K _ _)) - ht (pack f.Φ (c.K _ _) ⊓ pack f.Φ (c.K _ _)))
    rw [← f.packing.packs.pack_inf, f.packing.ht_pack n (b cr.2) (i _), f.packing.ht_pack n (b cr.3) (i _),
      f.packing.ht_pack n (Class.inf _ (b cr.2) (b cr.3)) ((i _).inf_left (i _)), Nat.card_fin]
    have := f.pos; field_simp

end Cross

theorem Curve.hasZeros {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} (c : Curve L Z) [MovingDivisors c] [PurePlaces c]
    [Fibres c] [Graphs c] [GraphHeights c] [GraphBoxes c] (rh : _root_.RiemannHypothesis) : HasZeros c :=
  have := GaussianFoundations.Zeros.riemann rh; inferInstance

end GaussianFoundations
