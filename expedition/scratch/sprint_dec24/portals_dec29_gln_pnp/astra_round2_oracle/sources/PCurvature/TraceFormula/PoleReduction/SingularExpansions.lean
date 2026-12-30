import PCurvature.TraceFormula.PoleReduction.LaurentExpansion

namespace PCurvatureTheory.Trace.Poles
open Polynomial Finset
open HahnSeries (single ofPowerSeries)
open scoped PowerSeries LaurentSeries
noncomputable section

section
variable {K : Type*} [Field K] {q : K[X]} {p : Option K} {f : K⟦X⟧} {n : ℕ}

def Place (q : K[X]) (p : Option K) : Prop := ∀ s ∈ p, q.IsRoot s

def weight (q : K[X]) : Option K → ℤ
  | none => 1
  | some s => (ev (some s) q).order

theorem ev_self (s : K) : ev (some s) (X - C s) = single 1 1 := by simp [ev_X, ev_C, coord]

theorem ge_one_iff {s : K} : ev (some s) q ∈ ge K 1 ↔ q.IsRoot s := by
  refine ⟨fun h => by simpa [ev_some, PowerSeries.coeff_coe] using h 0 one_pos, fun h => ?_⟩
  obtain ⟨R, rfl⟩ := dvd_iff_isRoot.2 h
  rw [map_mul, ev_self, ev_some]
  exact ge_mul (ge_single _ _) (ge_coe _) le_rfl

theorem Place.one_le (h : Place q p) (hq : q ≠ 0) : 1 ≤ weight q p := by
  cases p with
  | none => rfl
  | some s => exact not_lt.1 fun h1 => ev_ne _ hq (HahnSeries.coeff_order_eq_zero.1 (ge_one_iff.2 (h s rfl) _ h1))

theorem ge_ev_none {P : K[X]} (h : P.natDegree ≤ n) : ev none P ∈ ge K (-n) := fun k hk => by
  rw [coeff_ev_none, coeff_eq_zero_of_natDegree_lt (by omega), ite_self]

theorem exists_numerator (h : f ∈ poles q n) : ∃ P : K[X], (q ^ n : K[X]) * f = P ∧ P.natDegree ≤ (q.natDegree + 1) * n := by
  refine ⟨PowerSeries.trunc ((q.natDegree + 1) * n) ((q : K⟦X⟧) ^ n * f), ?_, natDegree_le_of_degree_le (PowerSeries.degree_trunc_lt _ _).le⟩
  ext k
  rw [coeff_coe, PowerSeries.coeff_trunc, Polynomial.coe_pow]
  split_ifs with hk
  exacts [rfl, h k (not_lt.1 hk)]

theorem rat_of_poles (h : f ∈ poles q n) : f ∈ rat q := ⟨n, (exists_numerator h).imp fun _ h => h.1⟩

theorem ge_of_poles (hq : q ≠ 0) (h : f ∈ poles q n) (p : Option K) : at' p f ∈ ge K (-(n * weight q p)) := by
  obtain ⟨P, e, hP⟩ := exists_numerator h
  have : at' p f = (ev p q)⁻¹ ^ n * ev p P := by
    rw [← at_coe p P, ← e, at_coe_mul, map_pow, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (ev_ne p hq))]
  rw [this]
  have h1 := ge_pow (ge_inv (ev_ne p hq)) n
  cases p with
  | none =>
    have : (ev none q).order ≤ -q.natDegree := HahnSeries.order_le_of_coeff_ne_zero (by simpa [coeff_ev_none] using hq)
    exact ge_mul h1 (ge_ev_none hP) (by simp only [weight]; push_cast; nlinarith)
  | some s => rw [ev_some P]; exact ge_mul h1 (ge_coe _) (by simp [weight])

theorem exists_polynomial (hq : q ≠ 0) (hs : q.Splits) (hf : f ∈ rat q) (h : ∀ s, q.IsRoot s → at' (some s) f ∈ ge K 0) :
    ∃ P : K[X], f = P := by
  let M : Submonoid K[X] :=
    { carrier := {D | ∀ R P : K[X], (D * R : K[X]) * f = P → ∃ P : K[X], R * f = P}
      one_mem' := fun R P h => ⟨P, by simpa using h⟩
      mul_mem' := fun hD hE R P h => (hD _ P (by rwa [mul_assoc _ _ R] at h)).elim (hE R) }
  have hM : q ∈ M := by
    rw [hs.eq_prod_roots]
    refine mul_mem (fun R P e => ⟨C q.leadingCoeff⁻¹ * P, ?_⟩) (multiset_prod_mem _ fun D hD R P e => ?_)
    · rw [Polynomial.coe_mul, ← e, ← mul_assoc, ← Polynomial.coe_mul, ← mul_assoc, ← C_mul]; simp [hq]
    obtain ⟨s, root, rfl⟩ := Multiset.mem_map.1 hD
    obtain ⟨P, rfl⟩ : X - C s ∣ P := by
      rw [dvd_iff_isRoot, ← ge_one_iff, ← at_coe, ← e, at_coe_mul, map_mul, ev_self, ev_some]
      exact ge_mul (ge_mul (ge_single _ _) (ge_coe _) le_rfl) (h s (isRoot_of_mem_roots root)) le_rfl
    rw [Polynomial.coe_mul, Polynomial.coe_mul, mul_assoc] at e
    exact ⟨P, mul_left_cancel₀ (mt coe_eq_zero_iff.1 (X_sub_C_ne_zero s)) e⟩
  obtain ⟨n, P, e⟩ := hf
  simpa using (pow_mem hM n) 1 P (by simpa using e)

theorem poles_of_ge (hq : q ≠ 0) (hs : q.Splits) (hf : f ∈ rat q) (h : ∀ p, Place q p → at' p f ∈ ge K (-(n * weight q p))) :
    f ∈ poles q (n + 1) := fun k hk => by
  obtain ⟨P, e⟩ := exists_polynomial hq hs (mul_mem (rat_coe (q ^ (n + 1))) hf) fun s root => by
    have hp : Place q (some s) := by simpa [Place] using root
    rw [at_coe_mul, map_pow]
    refine ge_mul (ge_pow (ge_order _) _) (h _ hp) ?_
    have := hp.one_le hq
    simp only [weight] at *; push_cast; linarith
  have := ge_mul (ge_pow (ge_ev_none (P := q) le_rfl) (n + 1)) (h none (by simp [Place])) le_rfl (-k) (by
    simp only [weight]; zify at hk; push_cast; linarith)
  rw [← map_pow, ← at_coe_mul, e, at_coe, coeff_ev_none] at this
  rw [← Polynomial.coe_pow, e]
  simpa using this

def simple : Option K → K⟦X⟧
  | none => PowerSeries.X
  | some s => ((X - C s : K[X]) : K⟦X⟧)⁻¹

theorem mul_simple {s : K} (h0 : q.coeff 0 ≠ 0) (h : q.IsRoot s) : (X - C s : K[X]) * simple (some s) = 1 := by
  have : s ≠ 0 := by rintro rfl; exact h0 (by rwa [coeff_zero_eq_eval_zero])
  exact PowerSeries.mul_inv_cancel _ (by simpa using this)

theorem at_simple {s : K} (h0 : q.coeff 0 ≠ 0) (h : q.IsRoot s) (p : Option K) : at' p (simple (some s)) = (ev p (X - C s))⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← at_coe_mul, mul_simple h0 h, at_one])

theorem Place.rat (h : Place q p) (h0 : q.coeff 0 ≠ 0) : simple p ∈ rat q := by
  cases p with
  | none => simpa [simple] using rat_coe (q := q) X
  | some s =>
    obtain ⟨R, e⟩ := dvd_iff_isRoot.2 (h s rfl)
    exact ⟨1, R, by rw [pow_one, e, Polynomial.coe_mul, mul_right_comm, mul_simple h0 (h s rfl), one_mul]⟩

theorem Place.at_self (h : Place q p) (h0 : q.coeff 0 ≠ 0) : at' p (simple p) = coord none := by
  cases p with
  | none => simpa [simple, ev_X] using at_coe none (X : K[X])
  | some s => rw [at_simple h0 (h s rfl), ev_self]; simp [coord]

end

variable {K : Type*} [NormedField K] {q : K[X]} {p p' : Option K} {f : K⟦X⟧} {s : K} {b : ℝ} {F G : K⸨X⸩}

def Bd (b : ℝ) (F : K⸨X⸩) : Prop := ∀ k, ‖F.coeff k‖ ≤ b

theorem GaussNormLe₃.bd (h : GaussNormLe₃ b f) : Bd b (ofPowerSeries ℤ K f) := fun k => by
  rw [PowerSeries.coeff_coe]; split_ifs
  exacts [by simpa using h.nonneg, h _]

theorem bd_single (a : ℤ) (h : ‖s‖ ≤ b) : Bd b (single a s) := fun k => by
  rw [HahnSeries.coeff_single]; split_ifs
  exacts [h, by simpa using (norm_nonneg _).trans h]

variable [IsUltrametricDist K]

theorem Bd.mul (hF : Bd 1 F) (hG : Bd b G) : Bd b (F * G) := fun k => by
  rw [HahnSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (hG 0)) fun l _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hF _)).trans (hG _)

theorem Bd.pow (h : Bd 1 F) (n : ℕ) : Bd 1 (F ^ n) := by
  induction n with
  | zero => exact bd_single 0 norm_one.le
  | succ n ih => rw [pow_succ]; exact ih.mul h

variable (hq : Unital q) (apart : Apart q)
include hq apart

theorem norm_root (h : q.IsRoot s) : ‖s‖ = 1 := by
  have key {P : K[X]} {x : K} (h1 : ∀ k, ‖P.coeff k‖ ≤ 1) (h0 : ‖P.coeff 0‖ = 1) (hx : P.eval x = 0) : 1 ≤ ‖x‖ := by
    by_contra! small
    rw [eval_eq_sum_range, sum_range_succ', pow_zero, mul_one] at hx
    rw [eq_neg_of_add_eq_zero_right hx, norm_neg] at h0
    refine small.not_ge (h0 ▸ IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => ?_)
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (h1 _)).trans (pow_le_of_le_one (norm_nonneg _) small.le k.succ_ne_zero)
  have h1 := key hq.le_one hq.zero h
  let _ := invertibleOfNonzero (norm_pos_iff.1 (one_pos.trans_le h1))
  have h2 := key (P := q.reverse) (x := ⅟s) (fun k => by rw [coeff_reverse]; exact hq.le_one _) (by simpa using apart.leading)
    ((eval₂_reverse_eq_zero_iff _ _ _).2 h)
  rw [invOf_eq_inv, norm_inv, one_le_inv_iff₀] at h2
  exact h2.2.antisymm h1

theorem Place.norm_le (h : Place q p) : ‖p.getD 0‖ ≤ 1 := by
  cases p with
  | none => simp
  | some s => exact (norm_root hq apart (h s rfl)).le

theorem Place.le (h : Place q p) : GaussNormLe₃ 1 (simple p) := by
  cases p with
  | none => exact GaussNormLe₃.X
  | some s => have := norm_root hq apart (h s rfl); exact (le_linear this.le).inv (by simpa using this)

theorem Place.at_other (h : Place q p) (h' : Place q p') (ne : p ≠ p') : ∃ g, GaussNormLe₃ 1 g ∧ at' p' (simple p) = ofPowerSeries ℤ K g := by
  have inv {g : K⟦X⟧} (h : ‖PowerSeries.constantCoeff g‖ = 1) : ofPowerSeries ℤ K g⁻¹ = (ofPowerSeries ℤ K g)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, PowerSeries.mul_inv_cancel _ (fun e => by simp [e] at h), map_one])
  match p, p' with
  | none, none => exact (ne rfl).elim
  | none, some t =>
    refine ⟨_, le_linear (s := -t) (by simpa using h'.norm_le hq apart), ?_⟩
    rw [simple, ← coe_X, at_coe, ev_some]; simp
  | some s, none =>
    have h1 : ‖PowerSeries.constantCoeff ((reflect 1 (X - C s) : K[X]) : K⟦X⟧)‖ = 1 := by simp
    refine ⟨_, GaussNormLe₃.X.one_mul (GaussNormLe₃.inv (fun k => ?_) h1), ?_⟩
    · rw [coeff_coe, coeff_reflect, ← coeff_coe]; exact le_linear (h.norm_le hq apart) _
    rw [at_simple (unital_ne hq) (h s rfl), map_mul, inv h1, coe_reflect _ (natDegree_X_sub_C_le s), mul_inv,
      HahnSeries.ofPowerSeries_X, Nat.cast_one, mul_inv_cancel_left₀ (by simp)]
  | some s, some t =>
    have h0 := apart.roots s t (h s rfl) (h' t rfl) (by simpa using ne)
    have h1 : ‖PowerSeries.constantCoeff ((X - C (s - t) : K[X]) : K⟦X⟧)‖ = 1 := by simpa [norm_sub_rev] using h0
    refine ⟨_, (le_linear h0.le).inv h1, ?_⟩
    rw [at_simple (unital_ne hq) (h s rfl), inv h1, ev_some]
    congr 3; simp; ring

theorem Place.bd_simple (h : Place q p) (h' : Place q p') : Bd 1 (at' p' (simple p)) := by
  obtain rfl | ne := eq_or_ne p p'
  · rw [h.at_self (unital_ne hq)]; exact bd_single _ norm_one.le
  obtain ⟨g, hg, e⟩ := h.at_other hq apart h' ne
  exact e ▸ hg.bd

theorem Place.bd (h : Place q p) (hs : q.Splits) (hf : f ∈ Poles.rat q) (hb : GaussNormLe₃ b f) : Bd b (at' p f) := by
  obtain ⟨n, P, e⟩ := hf
  have h0 : q ≠ 0 := fun e => unital_ne hq (by simp [e])
  have hP : GaussNormLe₃ b (P : K⟦X⟧) := by rw [← e, Polynomial.coe_pow]; exact ((le_unital hq).pow n).one_mul hb
  have : at' p f = (ev p q)⁻¹ ^ n * ev p P := by
    rw [← at_coe p P, ← e, at_coe_mul, map_pow, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (ev_ne p h0))]
  rw [this]
  refine (Bd.pow ?_ n).mul fun k => ?_
  · rw [hs.eq_prod_roots, map_mul, mul_inv, ev_C, ← map_inv₀]
    refine (bd_single 0 (by simp [apart.leading])).mul (Multiset.prod_induction (fun D => Bd 1 (ev p D)⁻¹) _ ?_ ?_ fun D hD => ?_)
    · exact fun D E hD hE => by rw [map_mul, mul_inv]; exact hD.mul hE
    · rw [map_one, inv_one]; exact bd_single 0 norm_one.le
    obtain ⟨s, root, rfl⟩ := Multiset.mem_map.1 hD
    rw [← at_simple (unital_ne hq) (isRoot_of_mem_roots root)]
    exact Place.bd_simple hq apart (by simpa [Place] using isRoot_of_mem_roots root) h
  · have hx : Bd 1 (coord p) := by
      rw [← ev_X, ← at_coe, coe_X]; exact Place.bd_simple (p := none) hq apart (by simp [Place]) h
    rw [ev, coe_eval₂RingHom, eval₂_eq_sum_range, HahnSeries.coeff_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hb.nonneg fun l _ => ?_
    rw [mul_comm]
    exact (hx.pow l).mul (bd_single 0 (by simpa using hP l)) k

end
end PCurvatureTheory.Trace.Poles
