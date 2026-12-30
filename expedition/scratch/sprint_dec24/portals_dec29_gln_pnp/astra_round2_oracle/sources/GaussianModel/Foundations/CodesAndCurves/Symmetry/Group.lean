import GaussianModel.Foundations.CodesAndCurves.Symmetry.Weights
import GaussianModel.Foundations.Galois.CompactGroups.SplitExtension
import GaussianModel.Foundations.Flow.Constructions

noncomputable section
namespace GaussianFoundations.Integers.Symmetry
open Lin.Sub Filter Topology MeasureTheory Function
variable {L : Lin} [World L] {ι α : Type} [Finite ι] {Z Z' : Flow} {A : Z → L.Sub ι} {r : Z → ℝ} {u : Z}

theorem exists_subflow (S : Subgroup Z) (c : IsClosed (S : Set Z)) (onto : ∀ t, ∃ u ∈ S, Z.pos u = t) :
    ∃ (Z' : Flow) (i : Z' →ₜ* Z), Injective i ∧ (∀ u, Z.pos (i u) = Z'.pos u) ∧ Set.range i = S := by
  have proper : IsProperMap fun u : S => Z.pos u := Z.isProperMap_pos.comp c.isProperMap_subtypeVal
  obtain ⟨s, cont, pos, comm⟩ := Galois.exists_section (Z.posHom.comp S.subtype) proper fun t => have ⟨u, m, e⟩ := onto t; ⟨⟨u, m⟩, e⟩
  let P : Flow.Pre S := ⟨fun u => Z.pos u, fun _ _ => Z.pos_mul .., proper.continuous, proper.isCompact_preimage isCompact_singleton,
    fun t => s (.ofAdd t), s.map_mul, pos, comm, cont⟩
  let ν : GroupSeminorm S := ⟨fun u => dist u.1 1, by simp, fun a b => by simpa using Z.dist_mul_mul_le a b 1 1,
    fun a => by simpa only [inv_one, Subgroup.coe_inv] using dist_inv_inv a.1 1⟩
  have n := P.isNorm_supNorm ν (fun _ _ h => Subtype.ext (dist_eq_zero.1 h)) (fun a b => by
    change dist (a.1 * b) 1 = dist (b.1 * a) 1
    rw [← dist_mul_right _ _ a.1, ← dist_mul_left a.1 _ 1]; simp only [mul_assoc, one_mul, mul_one]) (continuous_subtype_val.dist continuous_const)
  exact ⟨n.flow, ⟨S.subtype, continuous_subtype_val⟩, Subtype.val_injective, fun _ => rfl, Subtype.range_coe⟩

def rankFunctions (A : Z → L.Sub ι) : Set (Z → ℝ) := {r | ∃ (n : ℕ) (g : Fin n → Equiv.Perm Site) (z : Fin n → Z) (K : L.Sub (Fin n × ι)),
  Neutral K ∧ r = fun u => dist (pi fun k => perm (g k) (A (z k * u))) K}

theorem translate_mem (h : r ∈ rankFunctions A) (u : Z) : (fun z => r (u * z)) ∈ rankFunctions A := by
  obtain ⟨n, g, z, K, k, rfl⟩ := h
  exact ⟨n, g, (z · * u), K, k, by simp only [mul_assoc]⟩

theorem mem_symmetries_iff : u ∈ symmetries A ↔ ∀ r ∈ rankFunctions A, r u = r 1 := by
  refine ⟨?_, fun h => mem_symmetries fun n g z K k => ?_⟩
  · rintro ⟨τ, const, gen⟩ _ ⟨n, g, z, K, k, rfl⟩
    have m k : fieldOf A (perm (g k) (A (z k))) := by simp
    have := τ.dist_eq ((fieldOf A).pi m) (constants_le_fieldOf A k)
    simpa only [τ.map_pi m, τ.map_perm _ (fieldOf_self A _), gen, const _ K k, mul_one]
  · have a := h _ ⟨n, g, z, K, k, rfl⟩
    have b := h _ ⟨n, g, z, ⊥, Class.bot _, rfl⟩
    simp only [dist_bot, mul_one] at a b
    simp only [rk_inf_eq_dist, a, b]

def group (A : Z → L.Sub ι) : Subgroup Z where
  carrier := {u | ∀ r ∈ rankFunctions A, r u = r 1}
  one_mem' _ _ := rfl
  mul_mem' {u _} a b r h := (b _ (translate_mem h u)).trans (by rw [mul_one, a r h])
  inv_mem' {u} a r h := by simpa using (a _ (translate_mem h u⁻¹)).symm

theorem coe_group : group A = symmetries A := Set.ext fun _ => mem_symmetries_iff.symm

def RankTendsToIdentity (A : Z → L.Sub ι) (l : Filter α) (a : α → Z) : Prop := ∀ r ∈ rankFunctions A, Tendsto (fun x => r (a x)) l (𝓝 (r 1))

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {θ : Classes D Z} (c : θ.IsCode A)
include c

theorem uniformContinuous_of_mem (h : r ∈ rankFunctions A) : UniformContinuous r := by
  obtain ⟨n, g, z, K, -, rfl⟩ := h
  exact (Classes.IsCode.pi fun k => (c.translate (z k)).perm (g k)).1.dist uniformContinuous_const

theorem rankTendsToIdentity_inv_class : RankTendsToIdentity A (most D ⊓ 𝓟 θ.given) fun x => (θ.cls x)⁻¹ := by
  rintro _ ⟨n, g, z, K, k, rfl⟩
  exact (Classes.IsCode.pi fun k => (c.translate (z k)).perm (g k)).tendsto_dist k

theorem isClosed_group : IsClosed (group A : Set Z) := by
  change IsClosed {u | ∀ r ∈ rankFunctions A, r u = r 1}
  simp only [Set.ofPred_forall]
  exact isClosed_biInter fun r h => isClosed_eq (uniformContinuous_of_mem c h).continuous continuous_const

theorem exists_symmetry {l : Filter α} {a b : α → Z} (ha : RankTendsToIdentity A l a) (hb : RankTendsToIdentity A l b) {K : Set Z} (k : IsCompact K)
    (h : ∃ᶠ x in l, a x * (b x)⁻¹ ∈ K) : ∃ u ∈ K, u ∈ group A := by
  obtain ⟨u, m, p⟩ := k.exists_mapClusterPt_of_frequently h
  obtain ⟨U, le, t⟩ := mapClusterPt_iff_ultrafilter.1 p
  refine ⟨u, m, fun r h => ?_⟩
  have near : Tendsto (fun x => (a x, u * b x)) U (uniformity Z) := tendsto_uniformity_iff_dist_tendsto_zero.2 <|
    (tendsto_iff_dist_tendsto_zero.1 t).congr fun x => by rw [← dist_mul_right _ _ (b x), inv_mul_cancel_right]
  simpa using tendsto_nhds_unique ((hb _ (translate_mem h u)).mono_left le)
    (((ha r h).mono_left le).congr_uniformity (Tendsto.comp (uniformContinuous_of_mem c h) near))

theorem exists_pos_eq [PrimeNumbers] (t) : ∃ u ∈ group A, Z.pos u = t := by
  let T : AddSubgroup ℝ := ((group A).map Z.posHom).toAddSubgroup'
  refine (Z.isProperMap_pos.isClosedMap _ (isClosed_group c)).closure_subset (T.dense_of_not_isolated_zero (fun δ d => ?_) t)
  obtain ⟨η, e, H⟩ := θ.exists_gap (half_pos d)
  obtain ⟨u, ⟨a, b⟩, m⟩ := exists_symmetry c (a := fun x : _ × _ => (θ.cls x.1)⁻¹) (b := fun x => (θ.cls x.2)⁻¹)
    (fun r h => (rankTendsToIdentity_inv_class c r h).comp tendsto_fst) (fun r h => (rankTendsToIdentity_inv_class c r h).comp tendsto_snd)
    (Z.isCompact_setOf_pos_mem_Icc η (δ / 2)) (H.mono fun x m => by rwa [Set.mem_ofPred, inv_inv, Z.pos_mul, Z.pos_inv, θ.pos_cls, θ.pos_cls, neg_add_eq_sub])
  exact ⟨Z.pos u, ⟨u, m, rfl⟩, e.trans_le a, by linarith⟩

theorem exists_moved (i : Z' →ₜ* Z) (pos : ∀ u, Z.pos (i u) = Z'.pos u) (range : Set.range i = group A) : ∃ θ', Moved θ i θ' := by
  classical
  obtain ⟨k, dense⟩ := TopologicalSpace.exists_dense_seq Z'.ker
  let f n (x : PrimePlace L) : Z' := Z'.real (Real.log x.1) * (k n : Z')⁻¹
  let d n x := dist (i (f n x)) (θ.cls x)
  have ml : Measurable fun x : PrimePlace L => Real.log x.1 := (Measurable.of_discrete (f := fun p : Nat.Primes => Real.log p)).comp measurable_fst
  have mf n : Measurable (f n) := (Z'.continuous_real.measurable.comp ml).mul_const _
  have md n : Measurable (d n) := (i.continuous.measurable.comp (mf n)).dist θ.measurable
  have ex x : ∃ n, d n x < (⨅ n, d n x) + (Real.log x.1)⁻¹ := exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (inv_pos.2 (log_prime_pos _)))
  refine ⟨⟨θ.given, fun x => f (Nat.find (ex x)) x, θ.measurableSet, .find mf (fun n => measurableSet_lt (md n) ((Measurable.iInf md).add ml.inv)) ex,
    fun x => by simp [f, Z'.mem_ker.1 (k _).2], θ.length, θ.heavy⟩, pos, rfl, rfl, fun ε e => eventually_inf_principal.1 ?_⟩
  have near : ∀ᶠ x in most D ⊓ 𝓟 θ.given, ∃ n, d n x < ε / 2 := by
    by_contra! n
    obtain ⟨_, ⟨p, far⟩, m⟩ := exists_symmetry c (rankTendsToIdentity_inv_class c) (b := fun x => i (Z'.real (Real.log x.1))⁻¹)
      (fun r h => tendsto_const_nhds.congr fun x => (range.le ⟨_, rfl⟩ r h).symm)
      (Z.isCompact_ker.inter_right (isClosed_iInter fun n => (Metric.isOpen_ball (x := i (k n)) (ε := ε / 2)).isClosed_compl))
      (n.mono fun x h => ⟨by simp [pos, θ.pos_cls], Set.mem_iInter.2 fun n => not_lt.2 <| (h n).trans_eq <| by
        rw [← dist_mul_left (θ.cls x), ← dist_mul_right _ _ (i (k n))⁻¹]; simp [d, f, -dist_mul_right]⟩)
    obtain ⟨u, rfl⟩ := range.ge m
    obtain ⟨n, l⟩ := dense.exists_mem_open (s := {g : Z'.ker | dist (i u) (i g) < ε / 2}) (isOpen_lt (by fun_prop) continuous_const)
      ⟨⟨u, (pos u).symm.trans p⟩, by simpa⟩
    exact Set.mem_iInter.1 far n l
  filter_upwards [near, (tendsto_log_most.inv_tendsto_atTop.eventually_lt_const (half_pos e)).filter_mono inf_le_left] with x ⟨n, l⟩ s
  exact (Nat.find_spec (ex x)).trans
    ((add_lt_add ((ciInf_le (f := (d · x)) ⟨0, Set.forall_mem_range.2 fun _ => dist_nonneg⟩ n).trans_lt l) s).trans_eq (add_halves ε))

theorem exists_symmetries [PrimeNumbers] : ∃ (Z' : Flow) (i : Z' →ₜ* Z) (ρ : Acts Z' (fieldOf A)) (θ' : Classes D Z'),
    Injective i ∧ Set.range i = symmetries A ∧ (∀ u z, ρ u (A z) = A (z * i u)) ∧ Moved θ i θ' ∧
      ∀ (κ : Type) [Finite κ] (B : L.Sub κ), fieldOf A B → θ'.IsCode fun u => ρ u B := by
  obtain ⟨Z', i, inj, pos, range⟩ := exists_subflow _ (isClosed_group c) (exists_pos_eq c)
  obtain ⟨θ', m⟩ := exists_moved c i pos range
  rw [coe_group] at range
  obtain ⟨ρ, gen⟩ := exists_acts c.1.continuous i fun u => range.le ⟨u, rfl⟩
  exact ⟨Z', i, ρ, θ', inj, range, gen, m, fun _ _ _ => ρ.isCode fun z => ⟨by simp, by simpa only [gen] using c.moved m z⟩⟩

omit c in
theorem codeSymmetries [PrimeNumbers] : CodeSymmetries := ⟨fun _ _ _ _ c =>
  have ⟨Z', i, ρ, θ', inj, range, gen, m, code⟩ := exists_symmetries c
  ⟨Z', i, ρ, θ', inj, m.pos, range, gen, m.given, m.length, fun ε e => most_iff.2 ((m.near ε e).mono fun _ h g => (h g).le), code⟩⟩

end GaussianFoundations.Integers.Symmetry
