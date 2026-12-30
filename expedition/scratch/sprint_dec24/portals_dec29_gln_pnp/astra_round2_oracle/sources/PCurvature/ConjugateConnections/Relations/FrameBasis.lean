import PCurvature.ConjugateConnections.Relations.SmallIntegerPolynomials
import PCurvature.ConjugateConnections.Relations.SiegelLemma

namespace PCurvatureTheory.Conjugate.Relations
open Polynomial Matrix Filter Real NumberField Hull
open scoped PowerSeries

variable {F μ : Type} [Field F] [NumberField F] [Fintype μ] [DecidableEq μ] {T : Sol ℂ μ} (e : F →+* ℂ)

theorem rigid (hR : Rigid T.y) (d : ℕ) : ∀ᶠ w in atTop, ∀ ⦃ι : Type⦄ ⦃N : ι → ℕ⦄ (h : ι → μ → ℂ[X]), (∀ j, Poly N d (h · j)) →
    Tiny N w (fun i => comb (h i) T.y) → ∀ a, ∀ᶠ i in large N, ∀ j k, ‖(h i j).coeff k‖ ≤ exp (a * N i) := by
  obtain ⟨w₀, C, hR⟩ := hR
  filter_upwards [eventually_ge_atTop (w₀ * (d + 1))] with w hw ι N h hh ht a
  filter_upwards [ht.mono hw (a - C * (d + 1)), eventually_all.2 fun j => ((hh j).mono d.le_succ).deg, large_ge N 1] with i ht hd hN j k
  refine (hR ((d + 1) * N i) (by nlinarith) (h i) (exp ((a - C * (d + 1)) * N i)) (exp_nonneg _) hd (fun k hk => ?_) j k).trans ?_
  · rw [map_zero, sub_zero]
    exact ht k (by linarith)
  · rw [← exp_add, exp_le_exp]
    push_cast
    linarith

def Free (n W : ℕ) (v : μ → F⟦X⟧) : Prop := ∀ b : μ → F[X], (∀ j, (b j).natDegree ≤ n) → PowerSeries.X ^ W ∣ comb b v → ∀ j, b j = 0

theorem independent (hR : Rigid T.y) (d t : ℕ) : ∀ᶠ w in atTop, ∀ ⦃ι : Type⦄ ⦃N : ι → ℕ⦄ ⦃v : ι → μ → F⟦X⟧⦄, Frame T e N d w v →
    ∀ᶠ i in large N, Free (t * N i) (w * N i) (v i) := by
  filter_upwards [rigid hR (t + d)] with w hw ι N v hv
  have key (j : μ) : ∀ᶠ i in large N, ∀ b : μ → ℂ[X], ¬((∀ k, (b k).natDegree ≤ t * N i ∧ (b k).mahlerMeasure ≤ 1) ∧ (b j).mahlerMeasure = 1 ∧
      PowerSeries.X ^ (w * N i) ∣ comb b fun k => PowerSeries.map e (v i k)) := by
    let I := {x : ι × (μ → ℂ[X]) // (∀ k, (x.2 k).natDegree ≤ t * N x.1 ∧ (x.2 k).mahlerMeasure ≤ 1) ∧ (x.2 j).mahlerMeasure = 1 ∧
      PowerSeries.X ^ (w * N x.1) ∣ comb x.2 fun k => PowerSeries.map e (v x.1 k)}
    let M (x : I) := N x.1.1
    suffices ∀ᶠ _ in large M, False from
      eventually_comap.2 ((eventually_comap.1 this).mono fun n h i hi b hb => h ⟨(i, b), hb⟩ hi)
    obtain ⟨Q, H, hQ, -, hH, hdet, ht⟩ := (hv.reindex fun x : I => x.1.1).full
    have hb k : Poly M t fun x => x.1.2 k := ⟨.of_forall fun x => (x.2.1 k).1, t, .of_forall fun x l =>
      (coeff_le_measure (x.2.1 k).1 l).trans (by simpa [M, exp_pos] using (x.2.1 k).2)⟩
    have h1 := hw (N := M) (fun x k => ∑ l, x.1.2 l * H x l k) (fun k => .sum (fun l => (hb l).mul (hH l k)) _) fun a =>
      (Tiny.comb ht hb a).of_dvd (.of_forall fun x => by rw [comb_comb, comb_sub, sub_sub_cancel, comb_mul]; exact x.2.2.2.mul_left _)
    have h2 k : Poly M (Fintype.card μ * d) fun x => (H x).adjugate k j := by
      simp only [adjugate_apply]
      refine .det fun l l' => ?_
      simp only [updateRow_apply, Pi.single_apply]
      split_ifs
      exacts [by simpa using Poly.int 1, by simpa using Poly.int 0, hH l l']
    refine (Big.mul ⟨0, .of_forall fun x => by simp [x.2.2.1]⟩ hdet).not_tiny ((hb j).mul (.det hH)) ?_
    refine (Tiny.comb (f := fun x k => ((x.1.2 ᵥ* H x) k : ℂ[X])) (fun k a => (h1 a).mono fun x h l _ => ?_) h2).congr fun x => ?_
    · rw [coeff_coe]
      exact h k l
    · have := congrFun (vecMul_vecMul x.1.2 (H x) (H x).adjugate) j
      rw [mul_adjugate, vecMul_smul, vecMul_one, Pi.smul_apply, smul_eq_mul] at this
      rw [mul_comm, ← this]
      generalize x.1.2 ᵥ* H x = c
      simp [comb, vecMul, dotProduct, mul_comm]
  filter_upwards [eventually_all.2 key] with i h b hd hb j₀
  by_contra h0
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun j => ((b j).map e).mahlerMeasure) ⟨j₀, by simp⟩
  have hr := (mahlerMeasure_pos_of_ne_zero (by simpa)).trans_le (hj j₀ (by simp))
  refine h j (fun k => C (((b j).map e).mahlerMeasure : ℂ)⁻¹ * (b k).map e) ⟨fun k => ⟨(natDegree_C_mul_le ..).trans (by simpa using hd k), ?_⟩, ?_, ?_⟩
  · simpa [mahlerMeasure_mul, abs_of_pos hr, inv_mul_le_one₀ hr] using hj k
  · simp [mahlerMeasure_mul, abs_of_pos hr, hr.ne']
  · rw [mul_comb, ← map_comb]
    exact .mul_left (by simpa using map_dvd (PowerSeries.map e) hb) _

theorem relation (T : Sol ℂ μ) (d : ℕ) : ∃ t, ∀ ⦃w⦄ ⦃ι : Type⦄ ⦃N : ι → ℕ⦄ (u : ι → Option μ → F⟦X⟧), (∀ j, Near T e N d w (u · j)) →
    ∃ b : ι → Option μ → F[X], (∀ j, IntPoly N t (b · j)) ∧ ∀ᶠ i in large N, b i ≠ 0 ∧ PowerSeries.X ^ (w * N i) ∣ comb (b i) (u i) := by
  obtain ⟨t, ht⟩ : ∃ t, t = Fintype.card μ * (d + T.deg * d + 1) + 2 := ⟨_, rfl⟩
  refine ⟨t, fun w ι N u hu => ?_⟩
  have h1 j σ : ∀ᶠ a in atTop, Rate N w a fun i => PowerSeries.map σ (u i j) :=
    let ⟨a, h⟩ := (hu j).size σ
    (eventually_ge_atTop a).mono fun _ => h.mono le_rfl
  obtain ⟨a, ha, h1⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun j => eventually_all.2 (h1 j))).exists
  obtain ⟨L, C, h⟩ := exists_relation e (Option μ) w t ha
  choose f hf hL using fun j => (hu j).near
  have : ∀ᶠ i in large N, ∃ b : Option μ → F[X], b ≠ 0 ∧ PowerSeries.X ^ (w * N i) ∣ comb b (u i) ∧
      ∀ j, (b j).natDegree ≤ t * N i ∧ Low (exp (C * N i)) fun k => (b j).coeff k := by
    filter_upwards [h.comap N, eventually_all.2 hf, eventually_all.2 fun j => hL j L, eventually_all.2 fun j => (hu j).int,
      eventually_all.2 fun j => eventually_all.2 (h1 j), large_ge N 1] with i h hf hL hi h1 hN
    obtain ⟨h2, h3⟩ := T.finrank_level (t * N i + d * N i) (d * N i)
    refine h (u i) (f · i) _ h2 ?_ (fun j s hs => ?_) fun j k hk =>
      ⟨⟨hi j k hk, house_le fun σ => by simpa using h1 j σ k hk⟩, by simpa using hL j k hk⟩
    · rw [Fintype.card_option]
      linarith [congrArg (· * N i) ht, Nat.mul_le_mul_left (Fintype.card μ) hN]
    · simpa using Sol.mul_mem_level (p := X ^ s) (c' := t * N i) (by simpa using hs.le) (hf j)
  obtain ⟨b, hb⟩ := Filter.skolem.1 this
  exact ⟨b, fun j => .of_low (hb.mono fun i h => h.2.2 j), hb.mono fun i h => ⟨h.1, h.2.1⟩⟩

theorem express (hR : Rigid T.y) (d : ℕ) : ∃ t, ∀ᶠ w in atTop, ∀ ⦃ι : Type⦄ ⦃N : ι → ℕ⦄ ⦃v : ι → μ → F⟦X⟧⦄, Frame T e N d w v →
    ∀ u : ι → μ → F⟦X⟧, (∀ j, Near T e N d w (u · j)) → ∃ (δ : ι → F[X]) (B : ι → Matrix μ μ F[X]), IntPoly N t δ ∧ (∀ j k, IntPoly N t (B · j k)) ∧
      ∀ᶠ i in large N, δ i ≠ 0 ∧ ∀ j, PowerSeries.X ^ (w * N i) ∣ (δ i : F⟦X⟧) * u i j - comb (B i j) (v i) := by
  obtain ⟨t, ht⟩ := relation e T d
  refine ⟨Fintype.card μ * t + t, ?_⟩
  filter_upwards [independent e hR d t] with w hw ι N v hv u hu
  choose b hb h using fun j => ht (w := w) (N := N) (fun i o => o.elim (u i j) (v i)) (Option.forall.2 ⟨hu j, hv.near⟩)
  refine ⟨fun i => ∏ l, b l i none, fun i j k => (∏ l ∈ Finset.univ.erase j, b l i none) * -b j i k,
    (IntPoly.prod (hb · none) _).mono (by simp), fun j k => (IntPoly.prod (hb · none) _).mul (hb j k).neg, ?_⟩
  filter_upwards [hw hv, eventually_all.2 h, eventually_all.2 fun j => eventually_all.2 fun k => (hb j k).deg] with i hv h hd
  have h1 j : PowerSeries.X ^ (w * N i) ∣ (b j i none : F⟦X⟧) * u i j + comb (fun k => b j i (some k)) (v i) := by simpa [comb] using (h j).2
  refine ⟨Finset.prod_ne_zero_iff.2 fun j _ h0 => (h j).1 (funext (Option.forall.2 ⟨h0, hv _ (fun k => hd j k) (by simpa [h0] using h1 j)⟩)), fun j => ?_⟩
  rw [mul_comb, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Polynomial.coe_mul, mul_assoc, ← mul_sub]
  exact .mul_left (by simpa [comb] using h1 j) _

theorem dvd_comb {f g : F⟦X⟧} {u v : μ → F⟦X⟧} (h : ∀ j, f ∣ g * u j - v j) (b : μ → F[X]) : f ∣ g * comb b u - comb b v := by
  rw [← comb_mul, ← comb_sub]
  exact Finset.dvd_sum fun j _ => (h j).mul_left _

theorem transition (hR : Rigid T.y) (d : ℕ) : ∃ t, ∀ᶠ w in atTop, ∀ ⦃ι : Type⦄ ⦃N : ι → ℕ⦄ ⦃u v : ι → μ → F⟦X⟧⦄, Frame T e N d w u → Frame T e N d w v →
    ∃ (δ : ι → F[X]) (B : ι → Matrix μ μ F[X]), IntPoly N t δ ∧ (∀ j k, IntPoly N t (B · j k)) ∧
      ∀ᶠ i in large N, (B i).det ≠ 0 ∧ δ i ≠ 0 ∧ ∀ j, PowerSeries.X ^ (w * N i) ∣ (δ i : F⟦X⟧) * u i j - comb (B i j) (v i) := by
  obtain ⟨t, ht⟩ := express e hR d
  refine ⟨t, ?_⟩
  filter_upwards [ht, independent e hR d (t + t)] with w ht hw ι N u v hu hv
  obtain ⟨δ, B, hδ, hB, h⟩ := ht hv u hu.near
  obtain ⟨δ', B', hδ', hB', h'⟩ := ht hu v hv.near
  refine ⟨δ, B, hδ, hB, ?_⟩
  filter_upwards [h, h', hw hu, (hδ.mul hδ').deg,
    eventually_all.2 fun j => eventually_all.2 fun l => eventually_all.2 fun k => ((hB j l).mul (hB' l k)).deg] with i h h' hu h1 h2
  have : (δ i * δ' i) • 1 = B i * B' i := Matrix.ext fun j k => sub_eq_zero.1 <|
    hu (fun k => δ i * δ' i * (1 : Matrix μ μ F[X]) j k - ∑ l, B i j l * B' i l k)
      (fun k => (natDegree_sub_le ..).trans (max_le (by by_cases hk : j = k <;> simp [one_apply, hk, h1]) (natDegree_sum_le_of_forall_le _ _ fun l _ => h2 j l k))) (by
        rw [sub_comb, mul_comb, comb_comb, one_comb, Polynomial.coe_mul]
        exact (((h.2 j).mul_left (δ' i : F⟦X⟧)).add (dvd_comb h'.2 (B i j))).trans (dvd_of_eq (by ring))) k
  exact ⟨fun h0 => by simpa [h0, h.1, h'.1] using congrArg det this, h⟩

end PCurvatureTheory.Conjugate.Relations
