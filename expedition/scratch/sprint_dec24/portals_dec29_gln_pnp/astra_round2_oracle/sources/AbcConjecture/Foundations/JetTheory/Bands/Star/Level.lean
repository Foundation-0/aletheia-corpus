module

public import AbcConjecture.Foundations.JetTheory.Bands.Star.Curve
import AbcConjecture.Foundations.JetTheory.Bands.Degenerations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard HarderNarasimhan

theorem nrm_box_level_sq {X : Type*} [MetricSpace X] [HCone X] [Hadamard X] {n n' x : X} (h : n ⊞₂ n' = 0)
    (hx : Par n n' x) (a b : ℝ≥0) :
    nrm (x ⊞₂ a • n ⊞₂ b • n') ^ 2 = nrm x ^ 2 + 2 * (a - b) * ip x n + (a - b) ^ 2 * nrm n ^ 2 := by
  have hn : Par n n' (a • n) := (par_self h).smul a
  have h₁ : ip (x ⊞₂ a • n) n + ip (x ⊞₂ a • n) n' = 0 := Par.box h hx hn
  have h₂ := Par.inner_box_left_of_parallel h hx hn
  rw [coneInner_smul_right, coneInner_self, coneInner_comm, coneInner_comm n x] at h₂
  rw [nrm_box_sq, nrm_box_sq, nrm_smul, nrm_smul, coneInner_smul_right, coneInner_smul_right, (opp_nrm h).1,
    show ip (x ⊞₂ a • n) n' = -(ip x n + a * nrm n ^ 2) by linarith]
  ring

variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N : Finset (OnePoint K)} {z y : OnePoint K → FiberFiltration M} {n n' : FiberFiltration M}

omit [Infinite K] in
theorem keeps_iff_par (h : Fil.Opp n n') {x : FiberFiltration M} : Fil.Keeps n n' x ↔ Par n n' x := h.keeps_iff x
omit [Infinite K] in
theorem opp_symm (h : Fil.Opp n n') : Fil.Opp n' n := (box_comm _ _).trans h

theorem inner_hInf_level_eq_sum (h : Fil.Opp n n') (hk : ∀ v ∈ N, Fil.Keeps n n' (z v)) (s) :
    ip (hInf p N z s) n = ∑ v ∈ N, ip (z v) n := by
  have h₁ := hInf_pos p N z s n
  have h₂ := hInf_pos p N z s n'
  have h₃ := h.ip_add_ip_nonpos (hInf p N z s)
  have h₄ : ∑ v ∈ N, ip (z v) n + ∑ v ∈ N, ip (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v hv => (h.keeps_iff _).1 (hk v hv)
  linarith

theorem nrm_hInf_level_sq (h : Fil.Opp n n') (hk : ∀ v ∈ N, Fil.Keeps n n' (z v)) (a b : OnePoint K → ℝ≥0) (s) :
    nrm (hInf p N (fun v => z v ⊞₂ a v • n ⊞₂ b v • n') s) ^ 2 = nrm (hInf p N z s) ^ 2 +
      2 * ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) * ∑ v ∈ N, ip (z v) n +
      ((∑ v ∈ N, a v : ℝ≥0) - (∑ v ∈ N, b v : ℝ≥0)) ^ 2 * nrm n ^ 2 := by
  have hk' : ∀ v ∈ N, Fil.Keeps n' n (z v ⊞₂ a v • n) := fun v hv => (keeps_iff_par (opp_symm h)).2
    (Par.box h ((keeps_iff_par h).1 (hk v hv)) ((par_self h).smul _)).symm
  rw [hInf_keep p N _ s (opp_symm h) hk' b, hInf_keep p N z s h hk a,
    nrm_box_level_sq h ((keeps_iff_par h).1 (hInf_keeps p N z s h hk)), inner_hInf_level_eq_sum h hk]

section OneNode
open Classical
variable {a : OnePoint K}
omit [Field K] [Infinite K] in
private theorem sum_at (ha : a ∈ N) : ∑ v ∈ N, (if v = a then 1 else 0 : ℝ≥0) = 1 := by simp [ha]
omit [Field K] [Infinite K] in
private theorem sum_off (ha : a ∈ N) (c : ℝ≥0) :
    ((∑ v ∈ N, (if v = a then 0 else c) : ℝ≥0) : ℝ) = (N.card - 1) * c := by
  rw [← Finset.add_sum_erase _ _ ha, ite_eq_left rfl, zero_add,
    Finset.sum_congr rfl (g := fun _ => c) fun v hv => ite_eq_right (Finset.ne_of_mem_erase hv), Finset.sum_const,
    Finset.card_erase_of_mem ha, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
    Nat.cast_sub (Finset.card_pos.2 ⟨a, ha⟩), Nat.cast_one]

theorem nrm_hInf_le_of_level (h : Fil.Opp n n') (hk : ∀ v ∈ N, Fil.Keeps n n' (z v)) (ha : a ∈ N) (hza : z a = n)
    {c : ℝ≥0} (hc : (N.card - 1 : ℝ) * c = 1) (s) :
    nrm (hInf p N z s) ≤ ∑ v ∈ N.erase a, nrm (z v ⊞₂ c • n) := by
  set u : OnePoint K → FiberFiltration M := fun v => if v = a then 0 else z v ⊞₂ c • n with hu
  have hku : ∀ v ∈ N, Fil.Keeps n n' (u v) := fun v hv => (keeps_iff_par h).2 <| by
    simp only [hu]
    split_ifs
    exacts [par_zero _ _, Par.box h ((keeps_iff_par h).1 (hk v hv)) ((par_self h).smul _)]
  have e : ∀ v ∈ N, z v = u v ⊞₂ (if v = a then 1 else 0 : ℝ≥0) • n ⊞₂ (if v = a then 0 else c) • n' := by
    intro v hv
    by_cases hva : v = a
    · simp [hu, hva, hza]
    · simpa [hu, hva] using
        (Par.cancel (opp_smul h c) (x := z v) (((keeps_iff_par h).1 (hk v hv)).smul_left c)).symm
  have h₁ := nrm_hInf_level_sq (p := p) h hku (fun v => if v = a then 1 else 0) (fun v => if v = a then 0 else c) s
  rw [← hInf_congr p N z _ s e, sum_at ha, sum_off ha, hc] at h₁
  have h₂ : nrm (hInf p N z s) = nrm (hInf p N u s) :=
    (sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 (by simpa using h₁)
  refine h₂.trans_le ((nrm_hInf_le p N u s).trans_eq ?_)
  rw [← Finset.add_sum_erase _ _ ha, show u a = 0 from ite_eq_left rfl, nrm_zero, zero_add]
  exact Finset.sum_congr rfl fun v hv => congrArg nrm (ite_eq_right (Finset.ne_of_mem_erase hv))

theorem nrm_hInf_sq_le_of_pair {q : ℕ} (hq : N.card = q + 1) (h0 : 0 < q) {m t : ℝ} (hm : ∀ v ∈ N, nrm (z v) ^ 2 = m)
    (ht : ∀ v ∈ N, ∀ v' ∈ N, v ≠ v' → ip (z v) (z v') = t) (s) :
    nrm (hInf p N z s) ^ 2 ≤ (q ^ 2 + 1) * m + 2 * q * t := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  obtain ⟨M', d, V', hd⟩ := FiniteLengthSystem.exists_grAlong M (z a)
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have h₁ := nrm_hInf_le_of_level (p := p) (z := fun v => d.fil (z v)) hd.opp (fun v _ => hd.keeps _) ha rfl
    (c := (q : ℝ≥0)⁻¹) (by rw [hq]; push_cast; field_simp; ring) s
  set r := √(m + m / q ^ 2 + 2 * t / q) with hr
  have each : ∀ v ∈ N.erase a, nrm (d.fil (z v) ⊞₂ (q : ℝ≥0)⁻¹ • d.fil (z a)) ^ 2 = m + m / q ^ 2 + 2 * t / q := by
    intro v hv
    have hvN := Finset.mem_of_mem_erase hv
    rw [nrm_box_sq, nrm_smul, coneInner_smul_right, hd.ip_eq, degen_nrm, degen_nrm, mul_pow, hm v hvN, hm a ha,
      ht v hvN a ha (Finset.ne_of_mem_erase hv)]
    push_cast
    ring
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (show 0 < (N.erase a).card by rw [Finset.card_erase_of_mem ha]; omega)
  have hr2 : r ^ 2 = m + m / q ^ 2 + 2 * t / q := Real.sq_sqrt (each b hb ▸ sq_nonneg _)
  rw [Finset.sum_congr rfl (g := fun _ => r) fun v hv => by rw [hr, ← each v hv, Real.sqrt_sq (nrm_nonneg _)],
    Finset.sum_const, Finset.card_erase_of_mem ha, hq, Nat.add_sub_cancel, nsmul_eq_mul] at h₁
  calc nrm (hInf p N z s) ^ 2 ≤ (q * r) ^ 2 :=
        pow_le_pow_left₀ (nrm_nonneg _) ((hInf_degen p N z s d s).trans h₁) 2
    _ = (q ^ 2 + 1) * m + 2 * q * t := by rw [mul_pow, hr2]; field_simp

theorem nrm_hInf_sq_signs (h : Fil.Opp n n') (hk : ∀ v ∈ N, Fil.Keeps n n' (z v)) (h0 : ∀ v ∈ N, ip (z v) n = 0)
    (ha : a ∈ N) (hya : y a = z a ⊞₂ n) (hy : ∀ v ∈ N, v ≠ a → y v = z v ⊞₂ n') (s) :
    nrm (hInf p N y s) ^ 2 = nrm (hInf p N z s) ^ 2 + (N.card - 2) ^ 2 * nrm n ^ 2 := by
  have e : ∀ v ∈ N, y v = z v ⊞₂ (if v = a then 1 else 0 : ℝ≥0) • n ⊞₂ (if v = a then 0 else 1 : ℝ≥0) • n' := by
    intro v hv
    by_cases hva : v = a
    · simp [hva, hya]
    · simp [hva, hy v hv hva]
  rw [hInf_congr p N y _ s e, nrm_hInf_level_sq h hk, sum_at ha, sum_off ha, Finset.sum_eq_zero h0]
  push_cast
  ring
end OneNode

omit [Infinite K] in
theorem exists_inAlong' (hM : M.mass = 1) {b b' : FiberFiltration M} (h : Fil.Opp b b') :
    ∃ (M' : FiniteLengthSystem.{0} K) (φ : M.toPP.Hom M'.toPP) (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := M') (φ.app Unit A) = FiniteLengthSystem.lg A)
      (c : FiniteLengthSystem.Degen M M'), FiniteLengthSystem.IsGrAlong c b (FiniteLengthSystem.mapFiltration₂ φ hφ b') ∧
        ∀ x, Fil.Keeps b b' x → c.fil x = FiniteLengthSystem.mapFiltration₂ φ hφ x := by
  let a : Act PUnit.{1} M :=
    { hom _ := { app ι _ := BoundedLatticeHom.id _, app_map _ _ := rfl, app_comap _ _ := rfl }
      one _ _ _ := rfl, mul _ _ _ _ _ := rfl, lg _ _ _ _ := rfl }
  obtain ⟨T, E, c, h₁, h₂, -⟩ := exists_inAlong (Obj.stage ⟨M, a, hM⟩) b b' h (fun _ => rfl) fun _ => rfl
  exact ⟨T.src.M, E.i.hom, E.i.lg Unit, c.toDegen, h₁, h₂⟩

theorem nrm_hInf_sq_box_le (hM : M.mass = 1) {m : ℝ} (hy : IsStar N y m) (h2 : 2 ≤ N.card)
    (h0 : ∀ v ∈ N, ∀ v' ∈ N, ip (z v) (y v') = 0) (s) :
    nrm (hInf p N (fun v => z v ⊞₂ y v) s) ^ 2 ≤ nrm (hInf p N z s) ^ 2 + (N.card - 2) ^ 2 * m ^ 2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card from h2)
  have ho := hy.opp a ha b hb hab
  obtain ⟨M', φ, hφ, c, hc, hi⟩ := exists_inAlong' hM ho
  have kz : ∀ v ∈ N, Fil.Keeps (y a) (y b) (z v) := fun v hv =>
    (ho.keeps_iff _).2 (by rw [h0 v hv a ha, h0 v hv b hb, add_zero])
  have ca : c.fil (y a) = FiniteLengthSystem.mapFiltration₂ φ hφ (y a) := hi _ ((keeps_iff_par ho).2 (par_self ho))
  have cv : ∀ v ∈ N, v ≠ a → c.fil (y v) = FiniteLengthSystem.mapFiltration₂ φ hφ (y b) := fun v hv hva => by
    have hav := hy.opp a ha v hv hva.symm
    have h₁ := (grAlong_opp hc hav ((keeps_iff_par hav).2 (par_self hav))).1
    exact hc.opp.cancel (hc.keeps _) ((keeps_iff_par hc.opp).2 (par_self (opp_symm hc.opp)).symm)
      (Eq.trans (opp_symm h₁) (Eq.symm (opp_symm hc.opp)))
  have box : ∀ v ∈ N, ∀ u ∈ N, c.fil (y v) = FiniteLengthSystem.mapFiltration₂ φ hφ (y u) →
      c.fil (z v ⊞₂ y v) = FiniteLengthSystem.mapFiltration₂ φ hφ (z v) ⊞₂ FiniteLengthSystem.mapFiltration₂ φ hφ (y u) := fun v hv u hu e => by
    rw [degen_box c (by rw [hi _ (kz v hv), e, inner_mapFiltration₂, h0 v hv u hu, h0 v hv v hv]), hi _ (kz v hv), e]
  have h₁ := nrm_hInf_sq_signs (p := p) (z := fun v => FiniteLengthSystem.mapFiltration₂ φ hφ (z v)) (y := fun v => c.fil (z v ⊞₂ y v))
    ((opp_mapFiltration_iff φ hφ).2 ho) (fun v hv => (keeps_mapFiltration_iff φ hφ).2 (kz v hv))
    (fun v hv => (inner_mapFiltration₂ φ hφ _ _).trans (h0 v hv a ha)) ha (box a ha a ha ca)
    (fun v hv hva => box v hv b hb (cv v hv hva)) s
  rw [hInf_hom, norm_mapFiltration₂, norm_mapFiltration₂, hy.norm a ha] at h₁
  exact h₁ ▸ pow_le_pow_left₀ (nrm_nonneg _) (hInf_degen p N _ s c s) 2

end AbcFoundations.JetTheory
