import PCurvature.Hull.Steps.Spans
import PCurvature.Hull.Steps.Forms
namespace PCurvatureTheory.Hull.Steps
open GaussianFoundations GaussianFoundations.Rules Maass RankTwoForms.Planes Filter Matrix Real
open GaussianFoundations.Motives (Qbar)

variable {L : Lin} [World L] {κ κ' : Type} [Finite κ] [Finite κ'] {f g : L.Map κ κ'} {D D' : L.Div} {Γ : L.Sub κ} {a a' : ℝ}

theorem range_le_peak (m : f.Mor 0 fun _ => D) {Γ} (l : f.range ≤ Γ) : f.range ≤ peak Γ (ddeg D) := by
  have b := subbundle_peak Γ (ddeg D)
  refine le_sup_left.trans (le_peak (Bdl.sup (m.bundle_image (Class.top _)) b) (sup_le l (peak_le ..)) ?_)
  have := m.fibre (Class.top _) b
  simp only [deg_zero, deg_const, top_inf_eq, Degrees.ht_top] at this
  rw [h0_eq_peak]; linarith [ht_nonneg (m.bundle_preimage₂ b)]

theorem peak_le_ker (m : f.Mor 0 fun _ => D) (n : g.Mor 0 fun _ => D') (e : ∀ x ∈ Γ, g x = f x) (l : a + ddeg (D ⊓ D') < 0) : peak Γ a ≤ f.ker := by
  have b := subbundle_peak Γ a
  have e x m := e x (peak_le Γ a m)
  have k := (m.pair n).exact b
  have h := le_h0_bot (Bdl.inf b (m.bundle_preimage₂ (Class.bot _))) (inf_le_of_left_le (peak_le Γ a)) a
  have v : vol (Sum.elim (fun _ => D) fun _ => D') ((f.pair g).image (peak Γ a)) = rk (f.image (peak Γ a)) * ddeg (D ⊓ D') := by
    refine .trans (congrArg _ ?_) ((vol_diag ..).trans (vol_const ..))
    ext; simpa using exists_congr fun x => and_congr_right fun m => by rw [e x m]
  rw [show peak Γ a ⊓ (f.pair g).ker = peak Γ a ⊓ f.ker by ext; simp +contextual [e, funext_iff], deg_zero, deg_zero, deg, v] at k
  rw [h0_eq_peak, ← f.rk_exact (peak Γ a)] at h
  exact Lin.Map.image_le_iff.1 (rk_eq_zero.1 (le_antisymm (by nlinarith [ht_nonneg ((m.pair n).bundle_image b)]) (rk_nonneg _))).le

variable {F : Type} [Field F] [NumberField F] {τ : Scale} {W : AllFields τ L} {Q : Width τ} {ι ι' : τ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)]
  (Φ : Frame W Q) {e : F →+* Qbar} (A : Space Q ι κ) (B : Space Q ι' κ') {E : ∀ i, Matrix (ι' i) (ι i) F}

theorem exists_equations (w : Whole E) (l : Γ ≤ (Φ.op A B fun i => (E i).map e).ker) (lt : a' < a) :
    ∃ Ψ : ∀ i, Matrix (ι i) (ι i) F, (Entries Adm fun i => (Ψ i).map e) ∧ peak Γ a' ≤ (Φ.op A A fun i => (Ψ i).map e).ker ∧
      ∀ᶠ i in τ.𝒰, LinearMap.ker (Ψ i).mulVecLin ≤ .span F {v | Low (exp (a * τ.N i)) v ∧ E i *ᵥ v = 0} := by
  classical
  obtain a0 | a0 := lt_or_ge a' 0
  · have m := Φ.mor A A (D := 0) .one
    exact ⟨fun _ => 1, by simp, by simpa using peak_le_ker (Γ := Γ) m m (fun _ _ => rfl) (by simpa), by simp⟩
  obtain ⟨b, lt, lt'⟩ := exists_between lt
  have hE := w.adm e
  obtain ⟨c, w⟩ := w
  obtain ⟨q, big, prime⟩ := Nat.exists_infinite_primes ⌈exp (c + 2 * a)⌉₊
  have := NeZero.mk prime.ne_zero
  obtain ⟨μ, h⟩ := skolem.1 (exists_forms (q := q) τ.tendsto_N (fun _ => A.poly.le_exp) (fun _ => B.poly.le_exp) w (a0.trans lt.le) lt'
    ((le_log_iff_exp_le (mod_cast prime.pos)).2 (Nat.ceil_le.1 big)))
  obtain ⟨φ, h⟩ := skolem.1 h
  simp only [eventually_and] at h
  obtain ⟨hμ, hφ, hψ, ker⟩ := h
  let Ψ i := ((q : F)⁻¹ ^ τ.N i) • (μ i * E i + (q ^ τ.N i : F) • φ i)
  have inv : W.Size _ fun i => (q : Qbar)⁻¹ ^ τ.N i := .pow _ (Width.N τ).ratio_self
  have size : Entries (W.Size _) fun i => (Ψ i).map e :=
    (Entries.smul_of inv (size_of_low W e (a := log q - b) fun c l => hψ.mono fun i h u => low_mono (h u) (by gcongr)) fun _ _ => AllFields.SizeOn.mul).congr
      (.of_forall fun i => by ext; simp [Ψ, -smul_add])
  have hμ := (Whole.adm e ⟨_, hμ⟩).smul inv.adm
  have eq : (fun i => (φ i).map e) = fun i => (Ψ i).map e - (q : Qbar)⁻¹ ^ τ.N i • (μ i).map e * (E i).map e := by ext; simp [Ψ, prime.ne_zero, mul_apply]
  obtain ⟨C, hφ⟩ := whole_of_adm (e := e) (T := φ) (eq ▸ size.adm.sub (hμ.mul hE B.poly)) hφ
  refine ⟨Ψ, size.adm, peak_le_ker (Φ.mor A A size) (Φ.mor A A (size_of_low W e (a := C) fun c l => hφ.mono fun i h u => low_mono (h u) (by gcongr))) (fun x m => ?_) ?_,
    ker.mono fun i h x m => h ?_⟩
  · rw [eq, Φ.op_sub A A size.adm (hμ.mul hE B.poly), ← Φ.op_comp A B A hμ hE]
    simp [show Φ.op A B (fun i => (E i).map e) x = 0 by simpa using l m]
  · refine (add_le_add_right (divisor_degree_mono (V := -b • W.infty) fun z => ?_) _).trans_lt (by simpa)
    have s := W.size_rat_inv q
    rw [Rat.cast_natCast, W.size_prime ⟨q, prime⟩] at s
    by_cases n : (W.splitting.div ⟨q, prime⟩).1 z = 0
    · simp [s, n]; left; linarith
    · simp [AllFields.eq_zero_of_inf (W.infty_inf_div _) n]
  · exact (smul_eq_zero.1 ((smul_mulVec ..).symm.trans (m : Ψ i *ᵥ x = 0))).resolve_left (by simp [prime.ne_zero])

end PCurvatureTheory.Hull.Steps
