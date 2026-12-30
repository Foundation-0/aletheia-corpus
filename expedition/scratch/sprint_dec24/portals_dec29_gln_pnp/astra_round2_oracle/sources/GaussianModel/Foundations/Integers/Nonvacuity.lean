import GaussianModel.Foundations.Integers.Main

namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Places MeasureTheory Set

section
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

theorem exists_full (D : PrimeDivisors L Nat.Primes) (f : Nat.Primes → Z) (pos : ∀ p, Z.pos (f p) = Real.log p) :
    ∃ θ : Classes D Z, θ.Full ∧ ∀ x, θ.cls x = f x.1 :=
  ⟨⟨univ, fun x => f x.1, .univ, (measurable_from_top (f := f)).comp measurable_fst, fun _ => pos _, 1, exists_pos_eventually_le_window_univ _ one_pos⟩,
    most_iff.2 (by simp), fun _ => rfl⟩

theorem Theta.is_code (Θ : Theta L) : ∃ θ : Classes Θ.primes .line, let A := fun z => Θ.A (Flow.line.pos z)
    θ.IsCode A ∧ (∀ z, ¬Neutral (A z)) ∧ θ.Full ∧ Integers.Faithful A :=
  let ⟨θ, full, _⟩ := exists_full Θ.primes (fun p => Flow.line.real (Real.log p)) fun _ => rfl
  ⟨θ, θ.isCode_theta, fun z n => (Θ.code.ht_pos z).ne' n.2, full, fun _ h _ => h⟩

end

theorem cyclotomic {N : ℕ} (n : N ≠ 0) : ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (_ : Large L) (Θ : Theta L)
    (Z Z' : Flow) (q : Ideles.Onto ℚ Z) (M : Cover Θ Z') (i : Z' →ₜ* Z), (∀ u, q.map u = 1 → u ∈ Ideles.U ℚ N) ∧ Finite Z.ker ∧ Z'.Lie ∧
      Function.Bijective i ∧ (∀ u, Z.pos (i u) = Z'.pos u) ∧ ∀ Fr : ℕ → Z', (∀ p, Z'.pos (Fr p) = Real.log p) →
        Tendsto (fun p => placesOver Θ.primes p {v | ¬∃ u ∈ M.act.periods v, IsConj (Fr p) u}) cofinite (𝓝 0) →
          HoldsForMostPlaces Θ.primes fun x => i (Fr x.1) = q.map (Ideles.primeClass (GaussianFoundations.Theta.ratPrimes x.1).1) := by
  obtain ⟨L, _, large, Θ, Z, q, c, primes, lie, ⟨C, k⟩, faithful, ker⟩ := exists_level n
  have fin := GaussianFoundations.Theta.finite_ker q lie
  have := q.isMulCommutative
  let f (p : Nat.Primes) := q.map (Ideles.primeClass (GaussianFoundations.Theta.ratPrimes p).1)
  have pos (p : Nat.Primes) : Z.pos (f p) = Real.log p := GaussianFoundations.Theta.pos_ratPrimes q p
  obtain ⟨θ, full, cls⟩ := exists_full Θ.primes f pos
  have code : θ.IsCode c.A := θ.isCode_of_lipschitz (C := C) pos (by simp [cls]) c.uniformContinuous (c.ht_le.imp fun _ h z => ⟨c.bdl z, h z⟩)
    fun h p => (k h p).mono fun p k z => by replace k := k z 1 le_rfl; rw [pow_one] at k; rw [← pos p, ← primes]; exact k
  obtain ⟨Z', i, M, inj, ip, range, -, -, near⟩ := (theorem3 Θ).symmetries code ⟨1, fun n => (c.ht_pos 1).ne' n.2⟩ full faithful
  have surj : Function.Surjective i := fun u => range.ge (mem_symmetries fun _ g z _ n => c.rk_translate g z n u)
  refine ⟨L, _, inferInstance, inferInstance, large, Θ, Z, Z', q, M, i, ker, fin, ?_, ⟨inj, surj⟩, ip, fun Fr fp lim => ?_⟩
  · obtain ⟨V, m, h⟩ := lie
    refine ⟨i ⁻¹' V, i.continuous.continuousAt.preimage_mem_nhds (by simpa using m), fun S l => ?_⟩
    exact (S.map_eq_bot_iff_of_injective (f := i.toMonoidHom) inj).1 (h _ (by rintro _ ⟨x, s, rfl⟩; exact l s))
  obtain ⟨ε, e, small⟩ := Metric.isOpen_iff.1 ((Z.ker : Set Z).toFinite.sdiff (t := {1})).isClosed.isOpen_compl 1 (by simp)
  have lim := most_le_likely ((likely_iff (Q := fun x => ∃ u ∈ M.act.periods x.2, IsConj (Fr x.1) u)).2 lim)
  rw [most_iff]
  filter_upwards [most_iff.1 (near _ (half_pos e)), lim] with x ⟨_, h⟩ ⟨u, m, conj⟩
  obtain ⟨w, rfl⟩ := isConj_iff.1 conj
  have d := h _ m (by simp [fp])
  rw [map_mul, map_mul, mul_comm' (i w), map_inv, mul_inv_cancel_right, cls] at d
  by_contra ne
  refine small (a := i (Fr x.1) * (f x.1)⁻¹) ?_ ⟨?_, fun h => ne (mul_inv_eq_one.1 h)⟩
  · rw [Metric.mem_ball, ← dist_mul_right _ _ (f x.1), inv_mul_cancel_right, one_mul]; linarith
  · change Z.pos _ = 0; rw [Z.pos_mul, Z.pos_inv, ip, fp, pos, add_neg_cancel]

theorem proper_cover : ∃ (L : Lin) (_ : World L) (_ : Large L) (Θ : Theta L) (F : SubField L), IsGaloisExt Θ.field F ∧ Θ.field < F := by
  let x : Ideles.Idele ℚ := Ideles.archIdele (-1)
  have ne : (x : Ideles.Class ℚ) ≠ 1 := fun h => by
    obtain ⟨a, e⟩ := (QuotientGroup.eq_one_iff _).1 h
    replace e : Ideles.diag a = x := e
    have h1 := congrArg (fun y : Ideles.Idele ℚ => Ideles.ev (GaussianFoundations.Theta.ratPrimes ⟨2, Nat.prime_two⟩).1 y.1) e
    have : a = 1 := Units.ext ((algebraMap ℚ ((GaussianFoundations.Theta.ratPrimes ⟨2, Nat.prime_two⟩).1.adicCompletion ℚ)).injective (by simpa [x] using h1))
    have h2 := congrArg (fun y : Ideles.Idele ℚ => Ideles.arch y.1) e
    have : (1 : ℝ) = -1 := (algebraMap ℝ (NumberField.mixedEmbedding.mixedSpace ℚ)).injective (by
      rw [map_neg, _root_.map_one]; simpa [x, this] using h2)
    norm_num at this
  have zero : Ideles.pos (x : Ideles.Class ℚ) = 0 := by
    have := Ideles.pos_mul (x : Ideles.Class ℚ) x
    rw [← QuotientGroup.mk_mul, ← map_mul, neg_one_mul, neg_neg, _root_.map_one, QuotientGroup.mk_one, Ideles.pos_one] at this
    linarith
  have : T2Space (Ideles.Class ℚ) := Ideles.Facts.t2
  obtain ⟨N, n, sub⟩ := Ideles.Facts.exists_U_subset (compl_singleton_mem_nhds ne.symm)
  obtain ⟨L, _, _, _, large, Θ, Z, Z', q, M, i, ker, -, -, bij, ip, -⟩ := cyclotomic n
  obtain ⟨g, e⟩ := bij.2 (q.map x)
  have p : Z'.pos g = 0 := by rw [← ip, e, q.pos_map, zero]
  refine ⟨L, _, large, Θ, M.field, ⟨_, _, _, inferInstance, inferInstance, inferInstance, ⟨M.galExt⟩⟩, M.le.lt_of_not_ge fun l => sub (ker x ?_) rfl⟩
  rw [← e, M.faithful g p fun _ _ X m => (M.galExt.fixed_iff.1 (l m)).2 ⟨g, p⟩, _root_.map_one]

theorem exists_proper_large {L : Lin} [World L] (π : PrimeDivisors L Nat.Primes) (s : (Neutral : Class L).HasSwaps) :
    ∃ (L' : Lin) (_ : World L') (φ : Ext L L'), φ.Keeps ∧ Large L' ∧ ∃ Y : L'.Sub Unit, ∀ X, φ X ≠ Y := by
  obtain ⟨L₁, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun _ => 1) Nat.hyperfilter_le_atTop fun _ => one_pos
  obtain ⟨φ, k, -, diag⟩ := Λ.exists_ext
  obtain ⟨L', _, ψ, k', large⟩ := GaussianFoundations.Large.exists_large (φ.weak.primes π) (Λ.hasSwaps_neutral fun _ => s)
  obtain ⟨b, n, -, half⟩ := (hasPackings (L := L) le_rfl).exists_coin countable_empty
  obtain ⟨g, -, i⟩ := exists_indep_family countable_empty fun _ : ℕ => b {true}
  obtain ⟨Y, t⟩ := Λ.exists_lim (X := fun n => perm (g n) (b {true}))
    (.of_ht_le (C := 0) (.of_forall fun m => by simpa only [div_one] using neutral_iff_le.1 ((neutral_perm (g m)).2 (n {true}))))
  refine ⟨L', _, ψ.comp φ, k'.comp k, large, ψ Y, fun X e => ?_⟩
  obtain rfl := ψ.eq_iff.1 e
  have near := (t.dist_zero (diag X)).eventually_lt_const (u := 4⁻¹) (by simp)
  obtain ⟨m, d⟩ := near.exists
  obtain ⟨n, d', l⟩ := (near.and (Λ.le_atTop (eventually_gt_atTop m))).exists
  have := (dist_triangle_right ..).trans_lt (add_lt_add d d')
  norm_num [dist_eq_rk, (i l.ne).rk_inf, (i l.ne).rk_sup, half] at this

end GaussianFoundations.Integers
