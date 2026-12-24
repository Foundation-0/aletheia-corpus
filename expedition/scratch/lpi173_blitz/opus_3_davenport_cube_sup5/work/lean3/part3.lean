
/-! ## Part 3: The level argument for a ceiling circuit plus one extra vector -/

/-- Core level theorem.  Let `v₀,…,v₃` have cofactor vector `ε·(D₀,…,D₃)` with all `Dᵢ > 0`,
    `∑ Dᵢ = C`, and let `r` be the corresponding primitive circuit (Bézout coefficients `ur`).
    Assume (H4) minimal zero-sums missing one of `v₀,…,v₃` have length `≤ C - 2`,
    (H5) `v₄` is not of the form `∑ eᵢ vᵢ` with `∑ eᵢ = 2`, and (H6) full-support minimal
    zero-sums have length `≤ C - 1`.  Then every full-support minimal zero-sum has length `≤ C - 2`. -/
theorem core_level {C ε D0 D1 D2 D3 : Int} {v : Fin 5 → Int × Int × Int} {a r ur : Fin 5 → Int}
    (hε : ε = 1 ∨ ε = -1)
    (hc0 : det3 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = ε * D0) (hc1 : -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = ε * D1)
    (hc2 : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 3).1 (v 3).2.1 (v 3).2.2 = ε * D2) (hc3 : -det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 = ε * D3)
    (hD0 : 0 < D0) (hD1 : 0 < D1) (hD2 : 0 < D2) (hD3 : 0 < D3) (hDs : D0 + D1 + D2 + D3 = C)
    (hr4 : r 4 = 0) (hzr : ZeroSum5_3D v r) (hrs : sum5 r = C)
    (hbez : sum5 (fun i => ur i * r i) = 1)
    (ha : ∀ i, 0 < a i) (hza : ZeroSum5_3D v a) (hmin : Minimal5_3D v a)
    (H4 : ∀ b : Fin 5 → Int, (∀ i, 0 ≤ b i) → 0 < sum5 b → ZeroSum5_3D v b → Minimal5_3D v b →
      (b 0 = 0 ∨ b 1 = 0 ∨ b 2 = 0 ∨ b 3 = 0) → sum5 b ≤ C - 2)
    (H5 : ∀ x : Fin 5 → Int, ZeroSum5_3D v x → x 4 = -1 → sum5 x = 1 → False)
    (H6 : ∀ b : Fin 5 → Int, (∀ i, 0 < b i) → ZeroSum5_3D v b → Minimal5_3D v b →
      sum5 b ≤ C - 1) :
    sum5 a ≤ C - 2 := by
  have hdet : det3 (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 ≠ 0 := by
    intro h; rw [h] at hc3; rcases hε with rfl | rfl <;> omega
  -- Step 1: `r` is the cofactor circuit `D`.
  let dv : Fin 5 → Int
    | ⟨0, _⟩ => D0
    | ⟨1, _⟩ => D1
    | ⟨2, _⟩ => D2
    | ⟨3, _⟩ => D3
    | ⟨4, _⟩ => 0
  have hzd : ZeroSum5_3D v dv := by
    obtain ⟨cx, cy, cz, _⟩ := cramer4_3d (v 0).1 (v 0).2.1 (v 0).2.2 (v 1).1 (v 1).2.1 (v 1).2.2 (v 2).1 (v 2).2.1 (v 2).2.2 (v 3).1 (v 3).2.1 (v 3).2.2
    rw [hc0, hc1, hc2, hc3] at cx cy cz
    have ex : D0 * (v 0).1 + D1 * (v 1).1 + D2 * (v 2).1 + D3 * (v 3).1 = 0 := by
      rcases hε with rfl | rfl <;> grind
    have ey : D0 * (v 0).2.1 + D1 * (v 1).2.1 + D2 * (v 2).2.1 + D3 * (v 3).2.1 = 0 := by
      rcases hε with rfl | rfl <;> grind
    have ez : D0 * (v 0).2.2 + D1 * (v 1).2.2 + D2 * (v 2).2.2 + D3 * (v 3).2.2 = 0 := by
      rcases hε with rfl | rfl <;> grind
    exact ⟨by dsimp [sum5, dv]; omega, by dsimp [sum5, dv]; omega, by dsimp [sum5, dv]; omega⟩
  have hp := ker_prop hdet hzr hzd hr4 rfl
  have hp0 : D3 * r 0 = r 3 * D0 := hp 0
  have hp1 : D3 * r 1 = r 3 * D1 := hp 1
  have hp2 : D3 * r 2 = r 3 * D2 := hp 2
  have hr3 : r 3 = D3 := by
    have hs : r 0 + r 1 + r 2 + r 3 = C := by dsimp [sum5] at hrs; rw [hr4] at hrs; omega
    have e : C * D3 = C * r 3 := by
      have : D3 * (r 0 + r 1 + r 2 + r 3) = r 3 * (D0 + D1 + D2 + D3) := by grind
      rw [hs, hDs] at this; grind
    exact (Int.eq_of_mul_eq_mul_left (by omega) e).symm
  have hr0 : r 0 = D0 := by
    rw [hr3] at hp0; exact Int.eq_of_mul_eq_mul_left (by omega) (hp0.trans (Int.mul_comm _ _))
  have hr1 : r 1 = D1 := by
    rw [hr3] at hp1; exact Int.eq_of_mul_eq_mul_left (by omega) (hp1.trans (Int.mul_comm _ _))
  have hr2 : r 2 = D2 := by
    rw [hr3] at hp2; exact Int.eq_of_mul_eq_mul_left (by omega) (hp2.trans (Int.mul_comm _ _))
  have hrpos : ∀ i, i ≠ 4 → 0 < r i := by
    intro i hi; rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · exact absurd rfl hi
  have hrnn : ∀ i, 0 ≤ r i := by
    intro i; rcases Classical.em (i = 4) with h | h
    · rw [h, hr4]; omega
    · have := hrpos i h; omega
  -- Step 2: kernel vectors vanishing at `4` are integer multiples of `r`.
  have krep : ∀ x : Fin 5 → Int, ZeroSum5_3D v x → x 4 = 0 →
      ∀ i, x i = sum5 (fun k => ur k * x k) * r i := by
    intro x hx hx4 i
    have hq := ker_prop hdet hx hzr hx4 hr4
    have pk : ∀ k, x i * r k = x k * r i := by
      intro k
      have h1 := hq i
      have h2 := hq k
      have e : r 3 * (x i * r k - x k * r i) = 0 := by grind
      rcases Int.mul_eq_zero.1 e with h | h
      · omega
      · omega
    have p0 := pk 0
    have p1 := pk 1
    have p2 := pk 2
    have p3 := pk 3
    have p4 := pk 4
    dsimp [sum5] at hbez ⊢
    grind
  -- Step 3: a level-one kernel vector `y`.
  obtain ⟨y, hzy, hy4⟩ := gen_level_one (r := r) (ur := ur) hε (by rw [hr0]; exact hc0)
    (by rw [hr1]; exact hc1) (by rw [hr2]; exact hc2) (by rw [hr3]; exact hc3) hr4 hbez
  have rep : ∀ x : Fin 5 → Int, ZeroSum5_3D v x → ∃ μ : Int, ∀ i, x i = x 4 * y i + μ * r i := by
    intro x hx
    have hx' := zs_lin 1 (-(x 4)) hx hzy
    have h4 : 1 * x 4 + -(x 4) * y 4 = 0 := by rw [hy4]; omega
    refine ⟨sum5 (fun k => ur k * (1 * x k + -(x 4) * y k)), fun i => ?_⟩
    have := krep _ hx' h4 i
    simp only [Int.neg_mul, Int.one_mul] at this ⊢
    omega
  -- Step 4: the binding coordinate `j`.
  obtain ⟨j, hj4, hrj, hjmin⟩ := argmin4 (y := y) (hrpos 0 (by decide)) (hrpos 1 (by decide))
    (hrpos 2 (by decide)) (hrpos 3 (by decide))
  have bind : ∀ x : Fin 5 → Int, ZeroSum5_3D v x → 0 ≤ x 4 → 0 ≤ x j → ∀ i, 0 ≤ x i := by
    intro x hx hx4 hxj i
    obtain ⟨μ, hμ⟩ := rep x hx
    rcases Classical.em (i = 4) with hi | hi
    · rw [hi]; exact hx4
    · have hmi := hjmin i hi
      have e1 := hμ i
      have e2 := hμ j
      have key : x i * r j = r i * x j + x 4 * (y i * r j - y j * r i) := by grind
      have q1 : 0 ≤ x 4 * (y i * r j - y j * r i) := Int.mul_nonneg hx4 (by omega)
      have q2 : 0 ≤ r i * x j := Int.mul_nonneg (hrnn i) hxj
      by_cases hneg : 0 ≤ x i
      · exact hneg
      · have := Int.mul_neg_of_neg_of_pos (show x i < 0 by omega) hrj
        omega
  -- Step 5: the least level `β` of the second extreme ray.
  obtain ⟨β, ⟨hβ1, η, hη⟩, hβmin⟩ := int_least (fun k => 1 ≤ k ∧ ∃ q, k * y j = r j * q)
    (fun k h => h.1) (r j).toNat (r j) (by omega) ⟨by omega, y j, Int.mul_comm _ _⟩
  have hβdiv : ∀ k, 1 ≤ k → k < β → ∀ q, k * y j ≠ r j * q :=
    fun k hk1 hkβ q hq => hβmin k hkβ ⟨hk1, q, hq⟩
  -- Step 6: the second extreme ray `s` and its length bound.
  let s : Fin 5 → Int := fun i => β * y i + (-η) * r i
  have hzs : ZeroSum5_3D v s := zs_lin β (-η) hzy hzr
  have hse : ∀ i, s i = β * y i - η * r i := fun i => by
    simp only [s, Int.neg_mul]; omega
  have hs4 : s 4 = β := by rw [hse, hy4, hr4]; omega
  have hsj : s j = 0 := by rw [hse, hη]; grind
  have hsnn : ∀ i, 0 ≤ s i := bind s hzs (by omega) (by omega)
  have hsmin : Minimal5_3D v s := by
    intro b hb hpos hzb i
    obtain ⟨μ, hμ⟩ := rep b hzb
    have hbj : b j = 0 := by have := hb j; omega
    have hb4 : 0 ≤ b 4 ∧ b 4 ≤ β := by have := hb 4; omega
    have hbj' := hμ j
    rcases Classical.em (b 4 = 0) with h0 | h0
    · exfalso
      have hμ0 : μ = 0 := by
        have e : μ * r j = 0 := by rw [h0] at hbj'; omega
        rcases Int.mul_eq_zero.1 e with h | h
        · exact h
        · omega
      have hall : ∀ k, b k = 0 := fun k => by rw [hμ k, h0, hμ0]; simp
      dsimp [sum5] at hpos
      rw [hall 0, hall 1, hall 2, hall 3, hall 4] at hpos
      omega
    · have hb4β : b 4 = β := by
        by_cases hne : b 4 = β
        · exact hne
        · exact absurd (by grind) (hβdiv (b 4) (by omega) (by omega) (-μ))
      have hμη : μ = -η := by
        have e : r j * (μ + η) = 0 := by rw [hb4β] at hbj'; grind
        rcases Int.mul_eq_zero.1 e with h | h
        · omega
        · omega
      rw [hμ i, hb4β, hμη]
  have hspos : 0 < sum5 s := by
    have := hsnn 0; have := hsnn 1; have := hsnn 2; have := hsnn 3
    dsimp [sum5]; omega
  have hsz : s 0 = 0 ∨ s 1 = 0 ∨ s 2 = 0 ∨ s 3 = 0 := by
    rcases fin5_elim j with h | h | h | h | h <;> rw [h] at hsj
    · exact Or.inl hsj
    · exact Or.inr (Or.inl hsj)
    · exact Or.inr (Or.inr (Or.inl hsj))
    · exact Or.inr (Or.inr (Or.inr hsj))
    · exact absurd h hj4
  have hSle : sum5 s ≤ C - 2 := H4 s hsnn hspos hzs hsmin hsz
  have hSge : β ≤ sum5 s := by
    have := hsnn 0; have := hsnn 1; have := hsnn 2; have := hsnn 3
    dsimp [sum5]; omega
  -- Step 7: the least level-one vector `b1`.
  let k1 := y j / r j
  let b1 : Fin 5 → Int := fun i => 1 * y i + (-k1) * r i
  have hzb1 : ZeroSum5_3D v b1 := zs_lin 1 (-k1) hzy hzr
  have hb1e : ∀ i, b1 i = y i - k1 * r i := fun i => by
    simp only [b1, Int.neg_mul, Int.one_mul]; omega
  have hb14 : b1 4 = 1 := by rw [hb1e, hy4, hr4]; omega
  have hb1j : b1 j = y j % r j := by rw [hb1e, Int.emod_def]; grind
  have hb1j0 : 0 ≤ b1 j := by rw [hb1j]; exact Int.emod_nonneg _ (by omega)
  have hb1jl : b1 j < r j := by rw [hb1j]; exact Int.emod_lt_of_pos _ hrj
  have hb1nn : ∀ i, 0 ≤ b1 i := bind b1 hzb1 (by omega) hb1j0
  have hb1min : Minimal5_3D v b1 := by
    intro b hb hpos hzb i
    obtain ⟨μ, hμ⟩ := rep b hzb
    have hb4 : b 4 = 0 ∨ b 4 = 1 := by have := hb 4; omega
    have hbj := hμ j
    have hbjb := hb j
    rcases hb4 with h0 | h1
    · exfalso
      rw [h0] at hbj
      have hμ0 : μ = 0 := by
        have hlo : 0 ≤ μ * r j := by omega
        have hhi : μ * r j < 1 * r j := by omega
        have q1 : 0 ≤ μ := by
          by_cases h : 0 ≤ μ
          · exact h
          · have := Int.mul_neg_of_neg_of_pos (show μ < 0 by omega) hrj; omega
        have q2 : μ < 1 := Int.lt_of_mul_lt_mul_right hhi (by omega)
        omega
      have hall : ∀ k, b k = 0 := fun k => by rw [hμ k, h0, hμ0]; simp
      dsimp [sum5] at hpos
      rw [hall 0, hall 1, hall 2, hall 3, hall 4] at hpos
      omega
    · rw [h1] at hbj
      have hb1jv := hb1e j
      have e : b j - b1 j = (μ + k1) * r j := by grind
      have hlo : (-1) * r j < (μ + k1) * r j := by omega
      have hhi : (μ + k1) * r j ≤ 0 := by omega
      have q1 : μ + k1 ≤ 0 := by
        by_cases h : μ + k1 ≤ 0
        · exact h
        · have := Int.mul_pos (show 0 < μ + k1 by omega) hrj; omega
      have q2 : -1 < μ + k1 := Int.lt_of_mul_lt_mul_right hlo (by omega)
      have hμk : μ = -k1 := by omega
      rw [hμ i, h1, hμk]
  have hb1pos : 0 < sum5 b1 := by
    have := hb1nn 0; have := hb1nn 1; have := hb1nn 2; have := hb1nn 3
    dsimp [sum5]; omega
  have hσ1 : sum5 b1 ≤ C - 1 := by
    rcases Classical.em (b1 0 = 0 ∨ b1 1 = 0 ∨ b1 2 = 0 ∨ b1 3 = 0) with hz | hz
    · have := H4 b1 hb1nn hb1pos hzb1 hb1min hz; omega
    · have hall : ∀ i, 0 < b1 i := by
        intro i
        have := hb1nn i
        rcases fin5_elim i with rfl | rfl | rfl | rfl | rfl
        · by_cases h : b1 0 = 0
          · exact absurd (Or.inl h) hz
          · omega
        · by_cases h : b1 1 = 0
          · exact absurd (Or.inr (Or.inl h)) hz
          · omega
        · by_cases h : b1 2 = 0
          · exact absurd (Or.inr (Or.inr (Or.inl h))) hz
          · omega
        · by_cases h : b1 3 = 0
          · exact absurd (Or.inr (Or.inr (Or.inr h))) hz
          · omega
        · omega
      exact H6 b1 hall hzb1 hb1min
  -- Step 8: the atom `a` at level `t = a 4`.
  by_cases hcon : sum5 a ≤ C - 2
  · exact hcon
  exfalso
  have hσa : C - 1 ≤ sum5 a := by omega
  obtain ⟨la, hla⟩ := rep a hza
  have ht1 : 1 ≤ a 4 := ha 4
  have haj : 0 < a j := ha j
  have hajr : a j < r j := by
    by_cases hlt : a j < r j
    · exact hlt
    · exfalso
      let b : Fin 5 → Int := fun i => 1 * a i + (-1) * r i
      have hzb : ZeroSum5_3D v b := zs_lin 1 (-1) hza hzr
      have hbe : ∀ i, b i = a i - r i := fun i => by simp only [b]; omega
      have hbnn := bind b hzb (by rw [hbe, hr4]; omega) (by rw [hbe]; omega)
      have hb_bnd : ∀ i, 0 ≤ b i ∧ b i ≤ a i := fun i =>
        ⟨hbnn i, by rw [hbe]; have := hrnn i; omega⟩
      have hbpos : 0 < sum5 b := by
        have := hbnn 0; have := hbnn 1; have := hbnn 2; have := hbnn 3
        have h4 : b 4 = a 4 := by rw [hbe, hr4]; omega
        dsimp [sum5]; omega
      have := hmin b hb_bnd hbpos hzb 0
      rw [hbe] at this; omega
  have hrecA : ∀ ℓ μ : Int, 1 ≤ ℓ → ℓ < a 4 → 0 ≤ ℓ * y j + μ * r j →
      ℓ * y j + μ * r j ≤ a j → False := by
    intro ℓ μ hl1 hlt hx0 hxa
    let x : Fin 5 → Int := fun i => ℓ * y i + μ * r i
    have hzx : ZeroSum5_3D v x := zs_lin ℓ μ hzy hzr
    have hx4 : x 4 = ℓ := by simp only [x]; rw [hy4, hr4]; omega
    have hxnn := bind x hzx (by omega) hx0
    let w : Fin 5 → Int := fun i => 1 * a i + (-1) * x i
    have hzw : ZeroSum5_3D v w := zs_lin 1 (-1) hza hzx
    have hwe : ∀ i, w i = a i - x i := fun i => by simp only [w]; omega
    have hwnn := bind w hzw (by rw [hwe, hx4]; omega)
      (by rw [hwe]; show 0 ≤ a j - (ℓ * y j + μ * r j); omega)
    have hx_bnd : ∀ i, 0 ≤ x i ∧ x i ≤ a i := fun i =>
      ⟨hxnn i, by have := hwnn i; rw [hwe] at this; omega⟩
    have hxpos : 0 < sum5 x := by
      have := hxnn 0; have := hxnn 1; have := hxnn 2; have := hxnn 3
      dsimp [sum5]; omega
    have := hmin x hx_bnd hxpos hzx 4
    omega
  -- Step 9: normalised data for the abstract level lemma.
  let ca := β * la + a 4 * η
  let c1 := η - β * k1
  have hlaj := hla j
  have hrjca : r j * ca = β * a j := by grind
  have hrjc1 : r j * c1 = β * b1 j := by rw [hb1e]; grind
  have hca0 : 0 < ca := by
    have : 0 < r j * ca := by rw [hrjca]; exact Int.mul_pos (by omega) haj
    exact Int.pos_of_mul_pos_right this hrj
  have hcaβ : ca < β := by
    have : r j * ca < r j * β := by
      rw [hrjca]
      have := Int.mul_lt_mul_of_pos_left hajr (show 0 < β by omega)
      grind
    exact Int.lt_of_mul_lt_mul_left this (by omega)
  have hc10 : 0 ≤ c1 := by
    by_cases h : 0 ≤ c1
    · exact h
    · have : r j * c1 < 0 := Int.mul_neg_of_pos_of_neg hrj (by omega)
      have : 0 ≤ β * b1 j := Int.mul_nonneg (by omega) hb1j0
      omega
  have hc1β : c1 < β := by
    have : r j * c1 < r j * β := by
      rw [hrjc1]
      have := Int.mul_lt_mul_of_pos_left hb1jl (show 0 < β by omega)
      grind
    exact Int.lt_of_mul_lt_mul_left this (by omega)
  have hsa : sum5 a = a 4 * sum5 y + la * C := by
    have e0 := hla 0
    have e1 := hla 1
    have e2 := hla 2
    have e3 := hla 3
    rw [← hrs]; dsimp [sum5]; rw [hy4, hr4]; grind
  have hss : sum5 s = β * sum5 y - η * C := by
    rw [← hrs]; dsimp [sum5]; rw [hse 0, hse 1, hse 2, hse 3, hse 4]; grind
  have hsb1 : sum5 b1 = sum5 y - k1 * C := by
    rw [← hrs]; dsimp [sum5]; rw [hb1e 0, hb1e 1, hb1e 2, hb1e 3, hb1e 4]; grind
  have hE : β * sum5 a = a 4 * sum5 s + ca * C := by rw [hsa, hss]; grind
  have hb1E : β * sum5 b1 = sum5 s + c1 * C := by rw [hsb1, hss]; grind
  have hrec : ∀ ℓ q : Int, 1 ≤ ℓ → ℓ < a 4 → 0 ≤ β * q + ℓ * η → β * q + ℓ * η ≤ ca → False := by
    intro ℓ q h1 h2 h3 h4
    have e : r j * (β * q + ℓ * η) = β * (ℓ * y j + q * r j) := by grind
    apply hrecA ℓ q h1 h2
    · have : 0 ≤ r j * (β * q + ℓ * η) := Int.mul_nonneg (by omega) h3
      by_cases hneg : 0 ≤ ℓ * y j + q * r j
      · exact hneg
      · have := Int.mul_neg_of_pos_of_neg (show 0 < β by omega) (show ℓ * y j + q * r j < 0 by omega)
        omega
    · have : r j * (β * q + ℓ * η) ≤ r j * ca := Int.mul_le_mul_of_nonneg_left h4 (by omega)
      exact Int.le_of_mul_le_mul_left (show β * (ℓ * y j + q * r j) ≤ β * a j by omega) (by omega)
  -- Step 10: `t < β` and the pigeonhole bound `ca + t ≤ β`.
  have htβ : a 4 < β := by
    by_cases hlt : a 4 < β
    · exact hlt
    · exfalso
      rcases Classical.em (a 4 = β) with heq | hne
      · have e : ca = β * (la + η) := by
          show β * la + a 4 * η = β * (la + η); rw [heq]; grind
        by_cases hk : 1 ≤ la + η
        · have := Int.mul_le_mul_of_nonneg_left hk (show 0 ≤ β by omega); omega
        · have := Int.mul_le_mul_of_nonneg_left (show la + η ≤ 0 by omega) (show 0 ≤ β by omega)
          omega
      · exact hrec β (-η) (by omega) (by omega) (by rw [Int.mul_neg]; grind)
          (by rw [Int.mul_neg]; have : β * η = β * η := rfl; omega)
  have htri : ca + a 4 ≤ β := by
    let f : Int → Int := fun ℓ => (ℓ * η) % β
    have hrange : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ ((a 4).toNat : Int) → ca ≤ f ℓ ∧ f ℓ < ca + (β - ca) := by
      intro ℓ hl1 hln
      have hlt' : f ℓ < β := Int.emod_lt_of_pos _ (by omega)
      refine ⟨?_, by omega⟩
      rcases Classical.em (ℓ = a 4) with heq | hne
      · have e : ℓ * η = ca + β * (-la) := by rw [heq]; show a 4 * η = β * la + a 4 * η + β * (-la); grind
        show ca ≤ (ℓ * η) % β
        rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) hcaβ]
        omega
      · by_cases hge : ca ≤ f ℓ
        · exact hge
        · exfalso
          have hdef : (ℓ * η) % β = ℓ * η - β * (ℓ * η / β) := Int.emod_def _ _
          have hnn : 0 ≤ (ℓ * η) % β := Int.emod_nonneg _ (by omega)
          exact hrec ℓ (-(ℓ * η / β)) hl1 (by omega) (by rw [Int.mul_neg]; omega)
            (by rw [Int.mul_neg]; show -(β * (ℓ * η / β)) + ℓ * η ≤ ca; omega)
    have hinj : ∀ i k, 1 ≤ i → i ≤ ((a 4).toNat : Int) → 1 ≤ k → k ≤ ((a 4).toNat : Int) →
        f i = f k → i = k := by
      intro i k hi1 hin hk1 hkn hf
      have hdi : (i * η) % β = i * η - β * (i * η / β) := Int.emod_def _ _
      have hdk : (k * η) % β = k * η - β * (k * η / β) := Int.emod_def _ _
      have hf' : (i * η) % β = (k * η) % β := hf
      have key : ∀ i k : Int, 1 ≤ i → i < k → k < β →
          i * η - β * (i * η / β) = k * η - β * (k * η / β) → False := by
        intro i k hi hik hkβ heq
        have hM : (k - i) * η = β * (k * η / β - i * η / β) := by grind
        have hd : β * ((k - i) * y j) = β * (r j * (k * η / β - i * η / β)) := by grind
        exact hβdiv (k - i) (by omega) (by omega) _ (Int.eq_of_mul_eq_mul_left (by omega) hd)
      rcases Int.lt_trichotomy i k with h | h | h
      · exact absurd (by omega) (key i k hi1 h (by omega))
      · exact h
      · exact absurd (by omega) (key k i hk1 h (by omega))
    have hpig := pigeon_int (a 4).toNat f ca (β - ca) (by omega) hrange hinj
    omega
  -- Step 11: the abstract level lemma forces `t = 1`, contradicting (H5).
  have hlev := level_one_of_gap (β := β) (κ := η) (t := a 4) (qa := la) (ca := ca) (C := C)
    (σS := sum5 s) (σa := sum5 a) (c1 := c1) (k1 := k1) (σ1 := sum5 b1)
    (by omega) ht1 rfl htri hE hσa hSle hSge (by show η = β * k1 + (η - β * k1); omega)
    hc10 hc1β hb1E hσ1 hrec
  have hsa1 : sum5 a = C - 1 := by have := H6 a ha hza hmin; omega
  let x : Fin 5 → Int := fun i => 1 * r i + (-1) * a i
  have hzx : ZeroSum5_3D v x := zs_lin 1 (-1) hzr hza
  apply H5 x hzx
  · show 1 * r 4 + (-1) * a 4 = -1; rw [hr4, hlev]; omega
  · dsimp [sum5] at hrs hsa1 ⊢; omega
