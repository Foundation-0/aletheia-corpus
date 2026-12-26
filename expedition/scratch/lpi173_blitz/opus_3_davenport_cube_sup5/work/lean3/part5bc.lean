theorem rank3_min5_det012_decomp {m1 m2 m3 : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    {v : Fin 5 → Int × Int × Int} {a : Fin 5 → Int}
    (hb : ∀ i, InBox3 m1 m2 m3 (v i).1 (v i).2.1 (v i).2.2)
    (hinj : ∀ i j, i ≠ j → v i ≠ v j)
    (ha : ∀ i, 0 < a i)
    (hz : ZeroSum5_3D v a)
    (hmin : Minimal5_3D v a)
    (hdet : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 ≠ 0) :
    (∀ i, v i ≠ (0, 0, 0)) ∧
    ∃ (p q : Fin 5) (r s ur us : Fin 5 → Int) (d u vv : Int),
      p ≠ q ∧ (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ s i) ∧ r p = 0 ∧ s q = 0 ∧
      ZeroSum5_3D v r ∧ ZeroSum5_3D v s ∧ Minimal5_3D v r ∧ Minimal5_3D v s ∧
      sum5 (fun i => ur i * r i) = 1 ∧ sum5 (fun i => us i * s i) = 1 ∧
      0 < d ∧ 0 < u ∧ 0 < vv ∧ u + vv ≤ d ∧ (∀ i, d * a i = u * r i + vv * s i) := by
  have hnz : ∀ i, v i ≠ (0, 0, 0) := by
    intro i h0
    let b : Fin 5 → Int := fun t => if t = i then 1 else 0
    have hb_bnd : ∀ t, 0 ≤ b t ∧ b t ≤ a t := fun t => by
      dsimp [b]; by_cases ht : t = i
      · subst ht; have := ha t; simp; omega
      · have := ha t; simp [ht]; omega
    have hb_pos : 0 < sum5 b := by dsimp [b]; rw [sum5_ite1]; omega
    have hb_z : ZeroSum5_3D v b := by
      have ex : (v i).1 = 0 := by rw [h0]
      have ey : (v i).2.1 = 0 := by rw [h0]
      have ez : (v i).2.2 = 0 := by rw [h0]
      refine ⟨?_, ?_, ?_⟩
      · rw [sum5_eq_single (f := fun t => b t * (v t).1) (i := i) (fun t ht => by dsimp [b]; simp [ht]),
            show b i = 1 by dsimp [b]; simp, ex]; omega
      · rw [sum5_eq_single (f := fun t => b t * (v t).2.1) (i := i) (fun t ht => by dsimp [b]; simp [ht]),
            show b i = 1 by dsimp [b]; simp, ey]; omega
      · rw [sum5_eq_single (f := fun t => b t * (v t).2.2) (i := i) (fun t ht => by dsimp [b]; simp [ht]),
            show b i = 1 by dsimp [b]; simp, ez]; omega
    have heq := hmin b hb_bnd hb_pos hb_z
    -- Pick any j ≠ i: b j = 0 = a j contradicts ha j!
    by_cases hi0 : i = 0
    · have := heq 1; dsimp [b] at this; subst hi0; simp at this; have := ha 1; omega
    · have := heq 0; dsimp [b] at this; simp [Ne.symm hi0] at this; have := ha 0; omega
  -- Explicit second kernel vector w supported on {0, 1, 2, 3} with w 3 = -det3 ≠ 0, w 4 = 0!
  let w : Fin 5 → Int
    | ⟨0, _⟩ => det3 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    | ⟨1, _⟩ => -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    | ⟨2, _⟩ => det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    | ⟨3, _⟩ => -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2
    | ⟨4, _⟩ => 0
  have hw4 : w 4 = 0 := rfl
  have hw3 : w 3 ≠ 0 := by dsimp [w]; omega
  have hzw : ZeroSum5_3D v w := by
    obtain ⟨cx, cy, cz⟩ := cramer4_3d (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2
                                     (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    refine ⟨?_, ?_, ?_⟩
    · dsimp [sum5, w]; omega
    · dsimp [sum5, w]; omega
    · dsimp [sum5, w]; omega
  have hne_ratio : ∃ i j : Fin 5, w i * a j ≠ w j * a i := by
    refine ⟨3, 4, ?_⟩
    rw [hw4, Int.zero_mul]
    intro h0
    rcases Int.mul_eq_zero.1 h0 with h | h
    · exact hw3 h
    · have := ha 4; omega
  obtain ⟨p, q, hpq, hlt_pq, hp_min, hq_max⟩ := min_max_ratio5_fin ha hne_ratio
  let y : Fin 5 → Int := fun i => a p * w i - w p * a i
  let z : Fin 5 → Int := fun i => w q * a i - a q * w i
  have hy_nn : ∀ i, 0 ≤ y i := fun i => by dsimp [y]; have := hp_min i; grind
  have hz_nn : ∀ i, 0 ≤ z i := fun i => by dsimp [z]; have := hq_max i; grind
  have hyp : y p = 0 := by dsimp [y]; grind
  have hzq : z q = 0 := by dsimp [z]; grind
  have hyq : 0 < y q := by dsimp [y]; grind
  have hzp : 0 < z p := by dsimp [z]; grind
  have hy_pos : 0 < sum5 y := by
    have h0 := hy_nn 0; have h1 := hy_nn 1; have h2 := hy_nn 2; have h3 := hy_nn 3; have h4 := hy_nn 4
    dsimp [sum5]
    rcases fin5_elim q with rfl | rfl | rfl | rfl | rfl <;> omega
  have hz_pos : 0 < sum5 z := by
    have h0 := hz_nn 0; have h1 := hz_nn 1; have h2 := hz_nn 2; have h3 := hz_nn 3; have h4 := hz_nn 4
    dsimp [sum5]
    rcases fin5_elim p with rfl | rfl | rfl | rfl | rfl <;> omega
  obtain ⟨g1, r, u1, hg1, hr_nn, hy_eq, hbez_r⟩ := int_prim5 hy_nn hy_pos
  obtain ⟨g2, s, u2, hg2, hs_nn, hz_eq, hbez_s⟩ := int_prim5 hz_nn hz_pos
  have hrp : r p = 0 := by
    have := hy_eq p; rw [hyp] at this
    rcases Int.mul_eq_zero.1 this.symm with h | h <;> omega
  have hsq : s q = 0 := by
    have := hz_eq q; rw [hzq] at this
    rcases Int.mul_eq_zero.1 this.symm with h | h <;> omega
  have hrq : 0 < r q := Int.pos_of_mul_pos_right (show 0 < g1 * r q by rw [← hy_eq q]; exact hyq) hg1
  have hsp : 0 < s p := Int.pos_of_mul_pos_right (show 0 < g2 * s p by rw [← hz_eq p]; exact hzp) hg2
  have hzr : ZeroSum5_3D v r := by
    refine ⟨?_, ?_, ?_⟩
    · have h1 : g1 * sum5 (fun i => r i * (v i).1) = 0 := by
        rw [← sum5_mul]
        have heq : sum5 (fun i => g1 * (r i * (v i).1)) =
                   a p * sum5 (fun i => w i * (v i).1) - w p * sum5 (fun i => a i * (v i).1) := by
          dsimp [sum5]
          have e0 := hy_eq 0; have e1 := hy_eq 1; have e2 := hy_eq 2; have e3 := hy_eq 3; have e4 := hy_eq 4
          dsimp [y] at e0 e1 e2 e3 e4; clear hmin; grind
        rw [heq, hzw.1, hz.1]; omega
      rcases Int.mul_eq_zero.1 h1 with h | h <;> omega
    · have h1 : g1 * sum5 (fun i => r i * (v i).2.1) = 0 := by
        rw [← sum5_mul]
        have heq : sum5 (fun i => g1 * (r i * (v i).2.1)) =
                   a p * sum5 (fun i => w i * (v i).2.1) - w p * sum5 (fun i => a i * (v i).2.1) := by
          dsimp [sum5]
          have e0 := hy_eq 0; have e1 := hy_eq 1; have e2 := hy_eq 2; have e3 := hy_eq 3; have e4 := hy_eq 4
          dsimp [y] at e0 e1 e2 e3 e4; clear hmin; grind
        rw [heq, hzw.2.1, hz.2.1]; omega
      rcases Int.mul_eq_zero.1 h1 with h | h <;> omega
    · have h1 : g1 * sum5 (fun i => r i * (v i).2.2) = 0 := by
        rw [← sum5_mul]
        have heq : sum5 (fun i => g1 * (r i * (v i).2.2)) =
                   a p * sum5 (fun i => w i * (v i).2.2) - w p * sum5 (fun i => a i * (v i).2.2) := by
          dsimp [sum5]
          have e0 := hy_eq 0; have e1 := hy_eq 1; have e2 := hy_eq 2; have e3 := hy_eq 3; have e4 := hy_eq 4
          dsimp [y] at e0 e1 e2 e3 e4; clear hmin; grind
        rw [heq, hzw.2.2, hz.2.2]; omega
      rcases Int.mul_eq_zero.1 h1 with h | h <;> omega
  have hzs : ZeroSum5_3D v s := by
    refine ⟨?_, ?_, ?_⟩
    · have h1 : g2 * sum5 (fun i => s i * (v i).1) = 0 := by
        rw [← sum5_mul]
        have heq : sum5 (fun i => g2 * (s i * (v i).1)) =
                   w q * sum5 (fun i => a i * (v i).1) - a q * sum5 (fun i => w i * (v i).1) := by
          dsimp [sum5]
          have e0 := hz_eq 0; have e1 := hz_eq 1; have e2 := hz_eq 2; have e3 := hz_eq 3; have e4 := hz_eq 4
          dsimp [z] at e0 e1 e2 e3 e4; clear hmin; grind
        rw [heq, hz.1, hzw.1]; omega
      rcases Int.mul_eq_zero.1 h1 with h | h <;> omega
    · have h1 : g2 * sum5 (fun i => s i * (v i).2.1) = 0 := by
        rw [← sum5_mul]
        have heq : sum5 (fun i => g2 * (s i * (v i).2.1)) =
                   w q * sum5 (fun i => a i * (v i).2.1) - a q * sum5 (fun i => w i * (v i).2.1) := by
          dsimp [sum5]
          have e0 := hz_eq 0; have e1 := hz_eq 1; have e2 := hz_eq 2; have e3 := hz_eq 3; have e4 := hz_eq 4
          dsimp [z] at e0 e1 e2 e3 e4; clear hmin; grind
        rw [heq, hz.2.1, hzw.2.1]; omega
      rcases Int.mul_eq_zero.1 h1 with h | h <;> omega
    · have h1 : g2 * sum5 (fun i => s i * (v i).2.2) = 0 := by
        rw [← sum5_mul]
        have heq : sum5 (fun i => g2 * (s i * (v i).2.2)) =
                   w q * sum5 (fun i => a i * (v i).2.2) - a q * sum5 (fun i => w i * (v i).2.2) := by
          dsimp [sum5]
          have e0 := hz_eq 0; have e1 := hz_eq 1; have e2 := hz_eq 2; have e3 := hz_eq 3; have e4 := hz_eq 4
          dsimp [z] at e0 e1 e2 e3 e4; clear hmin; grind
        rw [heq, hz.2.2, hzw.2.2]; omega
      rcases Int.mul_eq_zero.1 h1 with h | h <;> omega
  -- Minimality of r and s via ker5_span_det012!
  have hmin_r : Minimal5_3D v r := by
    intro b hb_bnd hb_pos hzb
    have hbp : b p = 0 := by have := hb_bnd p; omega
    have hspan := ker5_span_det012 hdet hz hzw hzb hw4
    have hspan_p := hspan p; rw [hbp, Int.mul_zero] at hspan_p
    let M := (a 4 * w 3) * a p
    let B := (a 4 * b 3 - b 4 * a 3) * g1
    have hMne : M ≠ 0 := by
      dsimp [M]; intro h0
      rcases Int.mul_eq_zero.1 h0 with h1 | h1
      · rcases Int.mul_eq_zero.1 h1 with h2 | h2
        · have := ha 4; omega
        · exact hw3 h2
      · have := ha p; omega
    have hprop : ∀ i, M * b i = B * r i := fun i =>
      alg5_prop_zero (hspan i) hspan_p (hy_eq i)
    let t := sum5 (fun i => u1 i * b i)
    have hMt : M * t = B :=
      alg5_bez_step (hprop 0) (hprop 1) (hprop 2) (hprop 3) (hprop 4) hbez_r
    have hbt : ∀ i, b i = t * r i := fun i => by
      have h0 := alg_mul_eq_of_Mt (hprop i) hMt
      rcases Int.mul_eq_zero.1 h0 with h | h
      · exact False.elim (hMne h)
      · omega
    have hbq_eq : b q = t * r q := hbt q
    have hsum_eq : sum5 b = t * sum5 r := by
      rw [sum5_congr hbt, sum5_mul]
    have hsum_r_pos : 0 < sum5 r := Int.pos_of_mul_pos_right (show 0 < g1 * sum5 r by
      rw [← sum5_mul, sum5_congr (fun i => (hy_eq i).symm)]; exact hy_pos) hg1
    have ht_pos : 0 < t := Int.pos_of_mul_pos_left (show 0 < t * sum5 r by omega) hsum_r_pos
    have ht_le : t ≤ 1 := by
      by_cases h2 : 2 ≤ t
      · have := Int.mul_le_mul_of_nonneg_right h2 (show 0 ≤ r q by omega)
        have := (hb_bnd q).2; omega
      · omega
    have ht1 : t = 1 := by omega
    intro i; rw [hbt i, ht1, Int.one_mul]
  have hmin_s : Minimal5_3D v s := by
    intro b hb_bnd hb_pos hzb
    have hbq : b q = 0 := by have := hb_bnd q; omega
    have hspan := ker5_span_det012 hdet hz hzw hzb hw4
    have hspan_q := hspan q; rw [hbq, Int.mul_zero] at hspan_q
    let M := (a 4 * w 3) * a q
    let B := -(a 4 * b 3 - b 4 * a 3) * g2
    have hMne : M ≠ 0 := by
      dsimp [M]; intro h0
      rcases Int.mul_eq_zero.1 h0 with h1 | h1
      · rcases Int.mul_eq_zero.1 h1 with h2 | h2
        · have := ha 4; omega
        · exact hw3 h2
      · have := ha q; omega
    have hprop : ∀ i, M * b i = B * s i := fun i => by
      have h3 : a q * w i - w q * a i = -(g2 * s i) := by have := hz_eq i; dsimp [z] at this; omega
      have h1 := hspan i
      dsimp [M, B]; clear hmin hmin_r; grind
    let t := sum5 (fun i => u2 i * b i)
    have hMt : M * t = B :=
      alg5_bez_step (hprop 0) (hprop 1) (hprop 2) (hprop 3) (hprop 4) hbez_s
    have hbt : ∀ i, b i = t * s i := fun i => by
      have h0 := alg_mul_eq_of_Mt (hprop i) hMt
      rcases Int.mul_eq_zero.1 h0 with h | h
      · exact False.elim (hMne h)
      · omega
    have hsum_eq : sum5 b = t * sum5 s := by
      rw [sum5_congr hbt, sum5_mul]
    have hsum_s_pos : 0 < sum5 s := Int.pos_of_mul_pos_right (show 0 < g2 * sum5 s by
      rw [← sum5_mul, sum5_congr (fun i => (hz_eq i).symm)]; exact hz_pos) hg2
    have ht_pos : 0 < t := Int.pos_of_mul_pos_left (show 0 < t * sum5 s by omega) hsum_s_pos
    have ht_le : t ≤ 1 := by
      by_cases h2 : 2 ≤ t
      · have hbp_eq : b p = t * s p := hbt p
        have := Int.mul_le_mul_of_nonneg_right h2 (show 0 ≤ s p by omega)
        have := (hb_bnd p).2; omega
      · omega
    have ht1 : t = 1 := by omega
    intro i; rw [hbt i, ht1, Int.one_mul]
  -- Primitive cone decomposition d * a = u * r + v' * s with u + v' ≤ d via int_cone_pigeonhole!
  let G := w q * a p - w p * a q
  let A1 := a q * g1
  let A2 := a p * g2
  have hG_pos : 0 < G := by dsimp [G]; omega
  have hA1_pos : 0 < A1 := Int.mul_pos (ha q) hg1
  have hA2_pos : 0 < A2 := Int.mul_pos (ha p) hg2
  obtain ⟨gd, d, u, vv, pd, pu, pv, hgd, hd, hu, hvv, hGeq, hA1eq, hA2eq, hbez_duv⟩ :=
    int_prim3 hG_pos hA1_pos hA2_pos
  have hdecomp : ∀ i, d * a i = u * r i + vv * s i := fun i => by
    have hstep := alg_decomp_step hGeq hA1eq hA2eq (hy_eq i) (hz_eq i)
    rcases Int.mul_eq_zero.1 hstep with h | h <;> omega
  have hcop_u : Int.gcd u d = 1 := by
    refine (int_gcd_eq_one_iff u d).2 ?_
    have hstep := alg5_coprime_step hbez_duv hbez_s
      (hdecomp 0) (hdecomp 1) (hdecomp 2) (hdecomp 3) (hdecomp 4)
    exact ⟨pu - pv * sum5 (fun i => u2 i * r i),
           pd + pv * sum5 (fun i => u2 i * a i), by dsimp [sum5]; omega⟩
  have hcop_v : Int.gcd vv d = 1 := by
    refine (int_gcd_eq_one_iff vv d).2 ?_
    have hbez_swap : pd * d + pv * vv + pu * u = 1 := by omega
    have hd_swap : ∀ i, d * a i = vv * s i + u * r i := fun i => by have := hdecomp i; omega
    have hstep := alg5_coprime_step hbez_swap hbez_r
      (hd_swap 0) (hd_swap 1) (hd_swap 2) (hd_swap 3) (hd_swap 4)
    exact ⟨pv - pu * sum5 (fun i => u1 i * s i),
           pd + pu * sum5 (fun i => u1 i * a i), by dsimp [sum5]; omega⟩
  have huv_le_d : u + vv ≤ d := by
    by_cases hgt : d < u + vv
    · exfalso
      have hd2 : 2 ≤ d := by
        by_cases hd1 : d = 1
        · subst hd1
          -- If d = 1, then a = u*r + vv*s with u ≥ 1, vv ≥ 1, so r ≤ a and r p = 0 < a p contradicts Minimal5_3D!
          have hr_le : ∀ i, 0 ≤ r i ∧ r i ≤ a i := fun i => by
            have e := hdecomp i; rw [Int.one_mul] at e
            have h1 := Int.mul_le_mul_of_nonneg_right (show 1 ≤ u by omega) (hr_nn i)
            rw [Int.one_mul] at h1
            have h2 := Int.mul_nonneg (by omega : 0 ≤ vv) (hs_nn i)
            exact ⟨hr_nn i, by omega⟩
          have hsum_r_pos : 0 < sum5 r := Int.pos_of_mul_pos_right (show 0 < g1 * sum5 r by
            rw [← sum5_mul, sum5_congr (fun i => (hy_eq i).symm)]; exact hy_pos) hg1
          have heq := hmin r hr_le hsum_r_pos hzr p
          have := ha p; omega
        · omega
      have h_no_le : u < d ∧ vv < d := by
        constructor
        · by_cases hdu : d ≤ u
          · exfalso
            have hr_le : ∀ i, 0 ≤ r i ∧ r i ≤ a i := fun i => by
              have e := hdecomp i
              have h1 := Int.mul_le_mul_of_nonneg_right hdu (hr_nn i)
              have h2 := Int.mul_nonneg (by omega : 0 ≤ vv) (hs_nn i)
              have hle_mul : d * r i ≤ d * a i := by omega
              have hle : r i ≤ a i := by
                by_cases hlt : a i < r i
                · have := Int.mul_lt_mul_of_pos_left hlt hd; omega
                · omega
              exact ⟨hr_nn i, hle⟩
            have hsum_r_pos : 0 < sum5 r := Int.pos_of_mul_pos_right (show 0 < g1 * sum5 r by
              rw [← sum5_mul, sum5_congr (fun i => (hy_eq i).symm)]; exact hy_pos) hg1
            have heq := hmin r hr_le hsum_r_pos hzr p
            have := ha p; omega
          · omega
        · by_cases hdv : d ≤ vv
          · exfalso
            have hs_le : ∀ i, 0 ≤ s i ∧ s i ≤ a i := fun i => by
              have e := hdecomp i
              have h1 := Int.mul_le_mul_of_nonneg_right hdv (hs_nn i)
              have h2 := Int.mul_nonneg (by omega : 0 ≤ u) (hr_nn i)
              have hle_mul : d * s i ≤ d * a i := by omega
              have hle : s i ≤ a i := by
                by_cases hlt : a i < s i
                · have := Int.mul_lt_mul_of_pos_left hlt hd; omega
                · omega
              exact ⟨hs_nn i, hle⟩
            have hsum_s_pos : 0 < sum5 s := Int.pos_of_mul_pos_right (show 0 < g2 * sum5 s by
              rw [← sum5_mul, sum5_congr (fun i => (hz_eq i).symm)]; exact hz_pos) hg2
            have heq := hmin s hs_le hsum_s_pos hzs q
            have := ha q; omega
          · omega
      obtain ⟨k, qu, qv, u', v', _, _, hu'_pos, hu'_lt, hv'_pos, hv'_lt, hku, hkv⟩ :=
        int_cone_pigeonhole hd2 hu h_no_le.1 hvv h_no_le.2 hcop_u hcop_v hgt
      let b : Fin 5 → Int := fun i => k * a i - qu * r i - qv * s i
      have hdb : ∀ i, d * b i = u' * r i + v' * s i := fun i =>
        alg_cone_b_step (hdecomp i) hku hkv
      have hb_bnd : ∀ i, 0 ≤ b i ∧ b i ≤ a i := fun i => by
        have h1 := hdb i; have h2 := hdecomp i
        have hnn : 0 ≤ d * b i := by
          have p1 := Int.mul_nonneg (by omega : 0 ≤ u') (hr_nn i)
          have p2 := Int.mul_nonneg (by omega : 0 ≤ v') (hs_nn i)
          omega
        have hle_m : d * b i ≤ d * a i := by
          have p1 := Int.mul_le_mul_of_nonneg_right (show u' ≤ u by omega) (hr_nn i)
          have p2 := Int.mul_le_mul_of_nonneg_right (show v' ≤ vv by omega) (hs_nn i)
          omega
        constructor
        · by_cases hneg : b i < 0
          · have := Int.mul_neg_of_pos_of_neg hd hneg; omega
          · omega
        · by_cases hgt' : a i < b i
          · have := Int.mul_lt_mul_of_pos_left hgt' hd; omega
          · omega
      have hbp_pos : 0 < b p := by
        have h1 := hdb p; rw [hrp, Int.mul_zero, Int.zero_add] at h1
        have hpos' := Int.mul_pos hv'_pos hsp
        exact Int.pos_of_mul_pos_right (show 0 < d * b p by omega) hd
      have hbp_lt : b p < a p := by
        have h1 := hdb p; have h2 := hdecomp p
        rw [hrp, Int.mul_zero, Int.zero_add] at h1 h2
        have hlt' := Int.mul_lt_mul_of_pos_right hv'_lt hsp
        by_cases hge : a p ≤ b p
        · have := Int.mul_le_mul_of_nonneg_left hge (by omega : 0 ≤ d); omega
        · omega
      have hb_pos : 0 < sum5 b := by
        have b0 := (hb_bnd 0).1; have b1 := (hb_bnd 1).1; have b2 := (hb_bnd 2).1
        have b3 := (hb_bnd 3).1; have b4 := (hb_bnd 4).1
        dsimp [sum5]
        rcases fin5_elim p with rfl | rfl | rfl | rfl | rfl <;> omega
      have hb_z : ZeroSum5_3D v b := by
        have step : ∀ (x : Fin 5 → Int),
            sum5 (fun i => r i * x i) = 0 → sum5 (fun i => s i * x i) = 0 →
            sum5 (fun i => b i * x i) = 0 := fun x hr0 hs0 => by
          have h1 : d * sum5 (fun i => b i * x i) = 0 := by
            rw [← sum5_mul]
            have hc : ∀ i, d * (b i * x i) = u' * (r i * x i) + v' * (s i * x i) := fun i => by
              have ei := hdb i
              have hL : d * (b i * x i) = (d * b i) * x i := (Int.mul_assoc d (b i) (x i)).symm
              rw [hL, ei, Int.add_mul, Int.mul_assoc, Int.mul_assoc]
            rw [sum5_congr hc, sum5_add, sum5_mul, sum5_mul, hr0, hs0]; omega
          rcases Int.mul_eq_zero.1 h1 with h | h <;> omega
        exact ⟨step (fun i => (v i).1) hzr.1 hzs.1,
               step (fun i => (v i).2.1) hzr.2.1 hzs.2.1,
               step (fun i => (v i).2.2) hzr.2.2 hzs.2.2⟩
      have heq := hmin b hb_bnd hb_pos hb_z p
      omega
    · omega
  exact ⟨hnz, p, q, r, s, u1, u2, d, u, vv, hpq, hr_nn, hs_nn, hrp, hsq, hzr, hzs, hmin_r, hmin_s,
    hbez_r, hbez_s, hd, hu, hvv, huv_le_d, hdecomp⟩

/-- Near-ceiling support-5 atoms contain a chiral ceiling circuit on four of their vectors. -/
theorem near_ceiling_chiral {m1 m2 m3 : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    {v : Fin 5 → Int × Int × Int} {a : Fin 5 → Int}
    (hb : ∀ i, InBox3 m1 m2 m3 (v i).1 (v i).2.1 (v i).2.2)
    (hinj : ∀ i j, i ≠ j → v i ≠ v j)
    (ha : ∀ i, 0 < a i) (hz : ZeroSum5_3D v a) (hmin : Minimal5_3D v a)
    (hdet : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 ≠ 0)
    (hL : Ceiling3D m1 m2 m3 - 1 ≤ sum5 a) :
    (∀ i, v i ≠ (0, 0, 0)) ∧
    ∃ (p : Fin 5) (r ur : Fin 5 → Int) (vC vX vY vZ : Int × Int × Int),
      r p = 0 ∧ (∀ i, 0 ≤ r i) ∧ ZeroSum5_3D v r ∧ sum5 r = Ceiling3D m1 m2 m3 ∧
      sum5 (fun i => ur i * r i) = 1 ∧ ChiralCeilTuple m1 m2 m3 vC vX vY vZ ∧
      ∀ i, i ≠ p → v i = vC ∨ v i = vX ∨ v i = vY ∨ v i = vZ := by
  obtain ⟨hnz, p, q, r, s, ur, us, d, u, vv, hpq, hr_nn, hs_nn, hrp, hsq, hzr, hzs, hmin_r, hmin_s,
    hbez_r, hbez_s, hd, hu, hvv, huv, hdec⟩ := rank3_min5_det012_decomp hm1 hm2 hm3 hb hinj ha hz hmin hdet
  have pos_of_bez : ∀ x y : Fin 5 → Int, (∀ i, 0 ≤ x i) → sum5 (fun i => y i * x i) = 1 →
      0 < sum5 x := by
    intro x y hx hbz
    by_cases h : 0 < sum5 x
    · exact h
    · exfalso
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3; have h4 := hx 4
      dsimp [sum5] at h hbz
      have e0 : x 0 = 0 := by omega
      have e1 : x 1 = 0 := by omega
      have e2 : x 2 = 0 := by omega
      have e3 : x 3 = 0 := by omega
      have e4 : x 4 = 0 := by omega
      rw [e0, e1, e2, e3, e4] at hbz; simp at hbz
  have hrpos := pos_of_bez r ur hr_nn hbez_r
  have hspos := pos_of_bez s us hs_nn hbez_s
  obtain ⟨_, lr, gr⟩ := sub_minimal_5_3d_gap hm1 hm2 hm3 hb hinj hnz hr_nn hrpos hzr hmin_r hrp
  obtain ⟨_, ls, gs⟩ := sub_minimal_5_3d_gap hm1 hm2 hm3 hb hinj hnz hs_nn hspos hzs hmin_s hsq
  refine ⟨hnz, ?_⟩
  by_cases hR : Ceiling3D m1 m2 m3 - 1 ≤ sum5 r
  · have hRC := gr hR
    obtain ⟨vC, vX, vY, vZ, ht, hmem⟩ := lr hRC
    exact ⟨p, r, ur, vC, vX, vY, vZ, hrp, hr_nn, hzr, hRC, hbez_r, ht, hmem⟩
  by_cases hS : Ceiling3D m1 m2 m3 - 1 ≤ sum5 s
  · have hSC := gs hS
    obtain ⟨vC, vX, vY, vZ, ht, hmem⟩ := ls hSC
    exact ⟨q, s, us, vC, vX, vY, vZ, hsq, hs_nn, hzs, hSC, hbez_s, ht, hmem⟩
  exfalso
  have hsum : d * sum5 a = u * sum5 r + vv * sum5 s := by
    have e0 := hdec 0; have e1 := hdec 1; have e2 := hdec 2; have e3 := hdec 3; have e4 := hdec 4
    dsimp [sum5]; grind
  have hC2 : 2 ≤ Ceiling3D m1 m2 m3 := by have := four_m3_gap hm1 hm2 hm3; omega
  have q1 : u * sum5 r ≤ u * (Ceiling3D m1 m2 m3 - 2) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have q2 : vv * sum5 s ≤ vv * (Ceiling3D m1 m2 m3 - 2) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have q3 : (u + vv) * (Ceiling3D m1 m2 m3 - 2) ≤ d * (Ceiling3D m1 m2 m3 - 2) :=
    Int.mul_le_mul_of_nonneg_right huv (by omega)
  have q4 : d * (Ceiling3D m1 m2 m3 - 1) ≤ d * sum5 a := Int.mul_le_mul_of_nonneg_left hL (by omega)
  have e1 : (u + vv) * (Ceiling3D m1 m2 m3 - 2) =
      u * (Ceiling3D m1 m2 m3 - 2) + vv * (Ceiling3D m1 m2 m3 - 2) := Int.add_mul _ _ _
  have e2 : d * (Ceiling3D m1 m2 m3 - 1) = d * (Ceiling3D m1 m2 m3 - 2) + d := by grind
  omega

/-! ## Part 6: Index normalisation and the unconditional closure theorem -/

/-- Data carried through index swaps. -/
def Bundle5 (m1 m2 m3 C L : Int) (v : Fin 5 → Int × Int × Int) (a r ur : Fin 5 → Int)
    (p : Fin 5) : Prop :=
  (∀ i, InBox3 m1 m2 m3 (v i).1 (v i).2.1 (v i).2.2) ∧ (∀ i j, i ≠ j → v i ≠ v j) ∧
  (∀ i, v i ≠ (0, 0, 0)) ∧ (∀ i, 0 < a i) ∧ ZeroSum5_3D v a ∧ Minimal5_3D v a ∧ sum5 a = L ∧
  r p = 0 ∧ (∀ i, 0 ≤ r i) ∧ ZeroSum5_3D v r ∧ sum5 r = C ∧ sum5 (fun i => ur i * r i) = 1

theorem bundle_swap {m1 m2 m3 C L : Int} {v : Fin 5 → Int × Int × Int} {a r ur : Fin 5 → Int}
    {p : Fin 5} (i j : Fin 5) (hB : Bundle5 m1 m2 m3 C L v a r ur p) :
    Bundle5 m1 m2 m3 C L (fun t => v (swap5 i j t)) (fun t => a (swap5 i j t))
      (fun t => r (swap5 i j t)) (fun t => ur (swap5 i j t)) (swap5 i j p) := by
  obtain ⟨hb, hinj, hnz, ha, hz, hmin, hL, hrp, hr, hzr, hrs, hbez⟩ := hB
  refine ⟨fun t => hb _, fun t1 t2 hne => hinj _ _ (fun h => hne (swap5_inj h)), fun t => hnz _,
    fun t => ha _, zeroSum5_swap i j hz, minimal5_swap i j hmin, (sum5_swap i j a).trans hL,
    ?_, fun t => hr _, zeroSum5_swap i j hzr, (sum5_swap i j r).trans hrs,
    (sum5_swap i j (fun t => ur t * r t)).trans hbez⟩
  show r (swap5 i j (swap5 i j p)) = 0
  rw [swap5_invol]; exact hrp

theorem swap_ne4 {k i t : Fin 5} (hk : k ≠ 4) (hi : i ≠ 4) (ht : t ≠ 4) : swap5 k i t ≠ 4 := by
  intro h
  have : swap5 k i (swap5 k i t) = swap5 k i 4 := by rw [h]
  rw [swap5_invol, swap5_other (Ne.symm hk) (Ne.symm hi)] at this
  exact ht this

theorem swap_fix4 {k i : Fin 5} (hk : k ≠ 4) (hi : i ≠ 4) : swap5 k i 4 = 4 :=
  swap5_other (Ne.symm hk) (Ne.symm hi)

/-- One normalisation step: move a vector from index `i` to index `k` (both `≠ 4`). -/
theorem bundle_step {m1 m2 m3 C L : Int} {v : Fin 5 → Int × Int × Int} {a r ur : Fin 5 → Int}
    {vC vX vY vZ : Int × Int × Int} (k i : Fin 5) (hk : k ≠ 4) (hi : i ≠ 4)
    (hB : Bundle5 m1 m2 m3 C L v a r ur 4)
    (hmem : ∀ t, t ≠ 4 → v t = vC ∨ v t = vX ∨ v t = vY ∨ v t = vZ) :
    Bundle5 m1 m2 m3 C L (fun t => v (swap5 k i t)) (fun t => a (swap5 k i t))
      (fun t => r (swap5 k i t)) (fun t => ur (swap5 k i t)) 4 ∧
    (∀ t, t ≠ 4 → v (swap5 k i t) = vC ∨ v (swap5 k i t) = vX ∨ v (swap5 k i t) = vY ∨
      v (swap5 k i t) = vZ) ∧
    v (swap5 k i k) = v i ∧ (∀ t, t ≠ k → t ≠ i → v (swap5 k i t) = v t) := by
  have h := bundle_swap k i hB
  rw [swap_fix4 hk hi] at h
  refine ⟨h, fun t ht => hmem _ (swap_ne4 hk hi ht), by rw [(swap5_self k i).1], ?_⟩
  intro t h1 h2; rw [swap5_other h1 h2]

theorem reindex {m1 m2 m3 C L : Int} {v : Fin 5 → Int × Int × Int} {a r ur : Fin 5 → Int}
    {p : Fin 5} {vC vX vY vZ : Int × Int × Int}
    (hB : Bundle5 m1 m2 m3 C L v a r ur p)
    (hmem : ∀ i, i ≠ p → v i = vC ∨ v i = vX ∨ v i = vY ∨ v i = vZ) :
    ∃ (v' : Fin 5 → Int × Int × Int) (a' r' ur' : Fin 5 → Int),
      Bundle5 m1 m2 m3 C L v' a' r' ur' 4 ∧ v' 0 = vC ∧ v' 1 = vX ∧ v' 2 = vY ∧ v' 3 = vZ := by
  -- Step 0: move the extra vector to index 4.
  have hB0 := bundle_swap p 4 hB
  rw [(swap5_self p 4).1] at hB0
  have hmem0 : ∀ t, t ≠ 4 → v (swap5 p 4 t) = vC ∨ v (swap5 p 4 t) = vX ∨
      v (swap5 p 4 t) = vY ∨ v (swap5 p 4 t) = vZ := by
    intro t ht; apply hmem
    intro h; apply ht
    have : swap5 p 4 (swap5 p 4 t) = swap5 p 4 p := by rw [h]
    rw [swap5_invol, (swap5_self p 4).1] at this; exact this
  generalize hw0 : (fun t => v (swap5 p 4 t)) = w0 at hB0 hmem0
  generalize (fun t => a (swap5 p 4 t)) = a0 at hB0
  generalize (fun t => r (swap5 p 4 t)) = r0 at hB0
  generalize (fun t => ur (swap5 p 4 t)) = u0 at hB0
  have hmem0' : ∀ t, t ≠ 4 → w0 t = vC ∨ w0 t = vX ∨ w0 t = vY ∨ w0 t = vZ := by
    intro t ht; rw [← hw0]; exact hmem0 t ht
  clear hmem0 hw0
  have hinj0 := hB0.2.1
  -- Step 1: `vC` to index 0.
  have ex0 : ∃ i, i ≠ 4 ∧ w0 i = vC := by
    by_cases h : ∃ i, i ≠ 4 ∧ w0 i = vC
    · exact h
    · exfalso
      have m : ∀ t, t ≠ 4 → w0 t = vX ∨ w0 t = vY ∨ w0 t = vZ := by
        intro t ht
        rcases hmem0' t ht with e | e
        · exact absurd ⟨t, ht, e⟩ h
        · exact e
      exact pigeonhole_4_in_3 (hinj0 0 1 (by decide)) (hinj0 0 2 (by decide)) (hinj0 0 3 (by decide))
        (hinj0 1 2 (by decide)) (hinj0 1 3 (by decide)) (hinj0 2 3 (by decide))
        (m 0 (by decide)) (m 1 (by decide)) (m 2 (by decide)) (m 3 (by decide))
  obtain ⟨i0, hi0, hwi0⟩ := ex0
  obtain ⟨hB1, hmem1, hk1, _⟩ := bundle_step (vC := vC) (vX := vX) (vY := vY) (vZ := vZ)
    0 i0 (by decide) hi0 hB0 hmem0'
  generalize hw1 : (fun t => w0 (swap5 0 i0 t)) = w1 at hB1
  generalize (fun t => a0 (swap5 0 i0 t)) = a1 at hB1
  generalize (fun t => r0 (swap5 0 i0 t)) = r1 at hB1
  generalize (fun t => u0 (swap5 0 i0 t)) = u1 at hB1
  have hm1 : ∀ t, t ≠ 4 → w1 t = vC ∨ w1 t = vX ∨ w1 t = vY ∨ w1 t = vZ := by
    intro t ht; rw [← hw1]; exact hmem1 t ht
  have h10 : w1 0 = vC := by rw [← hw1]; exact hk1.trans hwi0
  clear hmem1 hk1 hw1
  have hinj1 := hB1.2.1
  -- Step 2: `vX` to index 1.
  have notC1 : ∀ t, t ≠ 4 → t ≠ 0 → w1 t = vX ∨ w1 t = vY ∨ w1 t = vZ := by
    intro t ht ht0
    rcases hm1 t ht with e | e
    · exact absurd (e.trans h10.symm) (hinj1 t 0 ht0)
    · exact e
  have ex1 : ∃ i, i ≠ 4 ∧ i ≠ 0 ∧ w1 i = vX := by
    by_cases h : ∃ i, i ≠ 4 ∧ i ≠ 0 ∧ w1 i = vX
    · exact h
    · exfalso
      have m : ∀ t, t ≠ 4 → t ≠ 0 → w1 t = vY ∨ w1 t = vZ := by
        intro t ht ht0
        rcases notC1 t ht ht0 with e | e
        · exact absurd ⟨t, ht, ht0, e⟩ h
        · exact e
      exact pigeonhole_3_in_2 (hinj1 1 2 (by decide)) (hinj1 1 3 (by decide)) (hinj1 2 3 (by decide))
        (m 1 (by decide) (by decide)) (m 2 (by decide) (by decide)) (m 3 (by decide) (by decide))
  obtain ⟨i1, hi1, hi10, hwi1⟩ := ex1
  obtain ⟨hB2, hmem2, hk2, hfix2⟩ := bundle_step (vC := vC) (vX := vX) (vY := vY) (vZ := vZ)
    1 i1 (by decide) hi1 hB1 hm1
  have h20' := hfix2 0 (by decide) (Ne.symm hi10)
  generalize hw2 : (fun t => w1 (swap5 1 i1 t)) = w2 at hB2
  generalize (fun t => a1 (swap5 1 i1 t)) = a2 at hB2
  generalize (fun t => r1 (swap5 1 i1 t)) = r2 at hB2
  generalize (fun t => u1 (swap5 1 i1 t)) = u2 at hB2
  have hm2 : ∀ t, t ≠ 4 → w2 t = vC ∨ w2 t = vX ∨ w2 t = vY ∨ w2 t = vZ := by
    intro t ht; rw [← hw2]; exact hmem2 t ht
  have h20 : w2 0 = vC := by rw [← hw2]; exact h20'.trans h10
  have h21 : w2 1 = vX := by rw [← hw2]; exact hk2.trans hwi1
  clear hmem2 hk2 hfix2 h20' hw2
  have hinj2 := hB2.2.1
  -- Step 3: `vY` to index 2.
  have notCX : ∀ t, t ≠ 4 → t ≠ 0 → t ≠ 1 → w2 t = vY ∨ w2 t = vZ := by
    intro t ht ht0 ht1
    rcases hm2 t ht with e | e | e
    · exact absurd (e.trans h20.symm) (hinj2 t 0 ht0)
    · exact absurd (e.trans h21.symm) (hinj2 t 1 ht1)
    · exact e
  have ex2 : ∃ i, i ≠ 4 ∧ i ≠ 0 ∧ i ≠ 1 ∧ w2 i = vY := by
    by_cases h : ∃ i, i ≠ 4 ∧ i ≠ 0 ∧ i ≠ 1 ∧ w2 i = vY
    · exact h
    · exfalso
      have m : ∀ t, t ≠ 4 → t ≠ 0 → t ≠ 1 → w2 t = vZ := by
        intro t ht ht0 ht1
        rcases notCX t ht ht0 ht1 with e | e
        · exact absurd ⟨t, ht, ht0, ht1, e⟩ h
        · exact e
      exact hinj2 2 3 (by decide)
        ((m 2 (by decide) (by decide) (by decide)).trans (m 3 (by decide) (by decide) (by decide)).symm)
  obtain ⟨i2, hi2, hi20, hi21, hwi2⟩ := ex2
  obtain ⟨hB3, hmem3, hk3, hfix3⟩ := bundle_step (vC := vC) (vX := vX) (vY := vY) (vZ := vZ)
    2 i2 (by decide) hi2 hB2 hm2
  have h30' := hfix3 0 (by decide) (Ne.symm hi20)
  have h31' := hfix3 1 (by decide) (Ne.symm hi21)
  generalize hw3 : (fun t => w2 (swap5 2 i2 t)) = w3 at hB3
  generalize (fun t => a2 (swap5 2 i2 t)) = a3 at hB3
  generalize (fun t => r2 (swap5 2 i2 t)) = r3 at hB3
  generalize (fun t => u2 (swap5 2 i2 t)) = u3 at hB3
  have hm3 : ∀ t, t ≠ 4 → w3 t = vC ∨ w3 t = vX ∨ w3 t = vY ∨ w3 t = vZ := by
    intro t ht; rw [← hw3]; exact hmem3 t ht
  have h30 : w3 0 = vC := by rw [← hw3]; exact h30'.trans h20
  have h31 : w3 1 = vX := by rw [← hw3]; exact h31'.trans h21
  have h32 : w3 2 = vY := by rw [← hw3]; exact hk3.trans hwi2
  have hinj3 := hB3.2.1
  have h33 : w3 3 = vZ := by
    rcases hm3 3 (by decide) with e | e | e | e
    · exact absurd (e.trans h30.symm) (hinj3 3 0 (by decide))
    · exact absurd (e.trans h31.symm) (hinj3 3 1 (by decide))
    · exact absurd (e.trans h32.symm) (hinj3 3 2 (by decide))
    · exact e
  exact ⟨w3, a3, r3, u3, hB3, h30, h31, h32, h33⟩

/-- **Main Theorem A (support-5 gap closure).**  For every box `2 ≤ m₁ ≤ m₂ ≤ m₃`, every minimal
    zero-sum sequence of full rank with exactly five distinct support vectors in
    `[-m₁,m₁]×[-m₂,m₂]×[-m₃,m₃]` has length at most `Ceiling3D m₁ m₂ m₃ - 2`. -/
theorem box3d_rank3_support5_le_ceiling_sub_two {m1 m2 m3 L : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    (h5 : MinZeroSum5_3D_Rank3 m1 m2 m3 L) :
    L ≤ Ceiling3D m1 m2 m3 - 2 := by
  rcases h5 with ⟨v, a, hb, hinj, ha, hLeq, hz, hmin, i, j, k, hdet⟩
  have hij : i ≠ j := by
    intro h; subst h; apply hdet; dsimp [det3]; grind
  have hik : i ≠ k := by
    intro h; subst h; apply hdet; dsimp [det3]; grind
  have hjk : j ≠ k := by
    intro h; subst h; apply hdet; dsimp [det3]; grind
  let v1 := fun t => v (swap5 0 i t)
  let a1 := fun t => a (swap5 0 i t)
  let j1 := swap5 0 i j
  let k1 := swap5 0 i k
  have hv1_0 : v1 0 = v i := by dsimp [v1]; rw [(swap5_self 0 i).1]
  have hv1_j1 : v1 j1 = v j := by dsimp [v1, j1]; rw [swap5_invol]
  have hv1_k1 : v1 k1 = v k := by dsimp [v1, k1]; rw [swap5_invol]
  have hj1_ne0 : j1 ≠ 0 := by
    intro h; exact hij (swap5_inj (h.trans (swap5_self 0 i).2.symm)).symm
  have hk1_ne0 : k1 ≠ 0 := by
    intro h; exact hik (swap5_inj (h.trans (swap5_self 0 i).2.symm)).symm
  have hj1k1 : j1 ≠ k1 := fun h => hjk (swap5_inj h)
  let v2 := fun t => v1 (swap5 1 j1 t)
  let a2 := fun t => a1 (swap5 1 j1 t)
  let k2 := swap5 1 j1 k1
  have hv2_0 : v2 0 = v i := by
    dsimp only [v2]; rw [swap5_other (by decide) hj1_ne0.symm]; exact hv1_0
  have hv2_1 : v2 1 = v j := by
    dsimp only [v2]; rw [(swap5_self 1 j1).1]; exact hv1_j1
  have hv2_k2 : v2 k2 = v k := by
    dsimp only [v2, k2]; rw [swap5_invol]; exact hv1_k1
  have hk2_ne0 : k2 ≠ 0 := by
    by_cases h1 : k1 = 1
    · dsimp only [k2]; rw [h1, (swap5_self 1 j1).1]; exact hj1_ne0
    · by_cases h2 : k1 = j1
      · exact False.elim (hj1k1 h2.symm)
      · dsimp only [k2]; rw [swap5_other h1 h2]; exact hk1_ne0
  have hk2_ne1 : k2 ≠ 1 := by
    intro h
    have := swap5_inj (h.trans (swap5_self 1 j1).2.symm)
    exact hj1k1 this.symm
  let v3 := fun t => v2 (swap5 2 k2 t)
  let a3 := fun t => a2 (swap5 2 k2 t)
  have hv3_0 : v3 0 = v i := by
    dsimp only [v3]; rw [swap5_other (by decide) hk2_ne0.symm]; exact hv2_0
  have hv3_1 : v3 1 = v j := by
    dsimp only [v3]; rw [swap5_other (by decide) hk2_ne1.symm]; exact hv2_1
  have hv3_2 : v3 2 = v k := by
    dsimp only [v3]; rw [(swap5_self 2 k2).1]; exact hv2_k2
  have hdet3 : det3 (v3 0).1 (v3 0).2.1 (v3 0).2.2 (v3 1).1 (v3 1).2.1 (v3 1).2.2
                    (v3 2).1 (v3 2).2.1 (v3 2).2.2 ≠ 0 := by
    rw [hv3_0, hv3_1, hv3_2]; exact hdet
  have hsum_eq : sum5 a3 = sum5 a := by
    have e3 : sum5 a3 = sum5 a2 := sum5_swap 2 k2 a2
    have e2 : sum5 a2 = sum5 a1 := sum5_swap 1 j1 a1
    have e1 : sum5 a1 = sum5 a := sum5_swap 0 i a
    omega
  have hb3 : ∀ t, InBox3 m1 m2 m3 (v3 t).1 (v3 t).2.1 (v3 t).2.2 := fun t => hb _
  have hinj3 : ∀ t1 t2, t1 ≠ t2 → v3 t1 ≠ v3 t2 := fun t1 t2 hne =>
    hinj _ _ (fun h => hne (swap5_inj (swap5_inj (swap5_inj h))))
  have ha3 : ∀ t, 0 < a3 t := fun t => ha _
  have hz3 : ZeroSum5_3D v3 a3 := zeroSum5_swap 2 k2 (zeroSum5_swap 1 j1 (zeroSum5_swap 0 i hz))
  have hmin3 : Minimal5_3D v3 a3 :=
    minimal5_swap 2 k2 (minimal5_swap 1 j1 (minimal5_swap 0 i hmin))
  by_cases hc : L ≤ Ceiling3D m1 m2 m3 - 2
  · exact hc
  exfalso
  obtain ⟨hnz, p, r, ur, vC, vX, vY, vZ, hrp, hr, hzr, hrs, hbez, ht, hmem⟩ :=
    near_ceiling_chiral hm1 hm2 hm3 hb3 hinj3 ha3 hz3 hmin3 hdet3 (by omega)
  have hB : Bundle5 m1 m2 m3 (Ceiling3D m1 m2 m3) L v3 a3 r ur p :=
    ⟨hb3, hinj3, hnz, ha3, hz3, hmin3, by omega, hrp, hr, hzr, hrs, hbez⟩
  obtain ⟨v', a', r', ur', hB', h0, h1, h2, h3⟩ := reindex hB hmem
  obtain ⟨hb', hinj', hnz', ha', hz', hmin', hL', hrp', _, hzr', hrs', hbez'⟩ := hB'
  have := normalized_gap hm1 hm2 hm3 hb' hinj' hnz' ha' hz' hmin' hrp' hzr' hrs' hbez' ht h0 h1 h2 h3
  omega

/-- **Main Theorem B (exact rank-3 support-5 value).**  On every box attaining the ceiling,
    the maximal length of a full-rank support-5 minimal zero-sum is exactly `Ceiling3D - 2`. -/
theorem box3d_rank3_support5_exact {m1 m2 m3 : Int}
    (hm1 : 2 ≤ m1) (hm2 : m1 ≤ m2) (hm3 : m2 ≤ m3)
    (hatt : Box3DAttainsCeiling m1 m2 m3) :
    MinZeroSum5_3D_Rank3 m1 m2 m3 (Ceiling3D m1 m2 m3 - 2) ∧
    ∀ L, MinZeroSum5_3D_Rank3 m1 m2 m3 L → L ≤ Ceiling3D m1 m2 m3 - 2 :=
  ⟨box3d_rank3_support5_exists_ceiling_sub_two hm1 hm2 hm3 hatt,
   fun _ h => box3d_rank3_support5_le_ceiling_sub_two hm1 hm2 hm3 h⟩
