import Mathlib
import ZilberPink.ModularCurves.Counting.Statements
import ZilberPink.ModularCurves.LocalBranches.UpperHalfPlane

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.E.CurveCountAndShearLemmas

open ZilberPinkModularCurves

noncomputable section

theorem notScalar_of {g : Matrix (Fin 2) (Fin 2) ℤ} {N : ℕ} (hg : ZilberPinkModularCurves.J.Prim g)
    (hd : g.det = (N : ℤ)) (h2 : 2 ≤ N) : ZilberPinkModularCurves.H.NotScalar g := by
  rintro ⟨m, rfl⟩
  have hu : IsUnit m := hg m (fun a b => by
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs <;> simp)
  have hdet : (Matrix.scalar (Fin 2) m).det = m * m := by
    rw [Matrix.scalar_apply, Matrix.det_diagonal, Fin.prod_univ_two]
  rw [hdet] at hd
  rcases Int.isUnit_iff.mp hu with rfl | rfl <;> omega

theorem mem_pieceRelationSet (hJ : ZilberPinkModularCurves.J.MatrixOfModularRel) {n : ℕ} (P : Piece n) (i k i' k' : Fin n) (X : ℝ) {u : ℂ}
    (hu : u ∈ R) {N N' : ℕ} (hN : (N : ℝ) ≤ X) (hN' : (N' : ℝ) ≤ X)
    (hr : Rel N (modularJTuple₂ (P.β u)) i k) (hr' : Rel N' (modularJTuple₂ (P.β u)) i' k') :
    u ∈ ZilberPinkModularCurves.H.PieceRelationSet P i k i' k' X := by
  have hc : ∀ m, P.β u m ∈ UpperHalfPlaneSet₅ := fun m => ZilberPinkModularCurves.P.LocalBranches.beta_mem_Hc P (R_subset_Hc hu) m
  obtain ⟨g, hg, hgd, hgm⟩ := hJ N _ _ (hc i) (hc k) hr.1
  obtain ⟨g', hg', hgd', hgm'⟩ := hJ N' _ _ (hc i') (hc k') hr'.1
  refine ⟨hu, g, g', ?_, ?_, hgm, hgm', fun h => notScalar_of hg hgd (hr.2 h),
    fun h => notScalar_of hg' hgd' (hr'.2 h)⟩
  · rw [hgd]; push_cast; exact hN
  · rw [hgd']; push_cast; exact hN'

theorem countSetC_swap {n : ℕ} (C : Curve n) (i k i' k' : Fin n) (X : ℝ) :
    CountSetC C i k i' k' X = CountSetC C i' k' i k X := by
  ext x
  constructor
  · rintro ⟨hx, N, N', h1, h2, h3, h4⟩
    exact ⟨hx, N', N, h2, h1, h4, h3⟩
  · rintro ⟨hx, N, N', h1, h2, h3, h4⟩
    exact ⟨hx, N', N, h2, h1, h4, h3⟩

theorem s0_swap {n : ℕ} (S : Finset (Fin n)) (i k i' k' : Fin n) :
    ZilberPinkModularCurves.H.S0 S i k i' k' = ZilberPinkModularCurves.H.S0 S i' k' i k := by
  unfold ZilberPinkModularCurves.H.S0
  congr 1
  ext a
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem count_of_v (hP5 : ZilberPinkModularCurves.P.P5) (hJ : ZilberPinkModularCurves.J.MatrixOfModularRel) (hH8 : ZilberPinkModularCurves.H.H8) {n : ℕ} (C : Curve n)
    (i k i' k' v1 v2 : Fin n)
    (hInd : ∀ P : Piece n, Over P C → Indep P (ZilberPinkModularCurves.H.S0 C.S i k i' k'))
    (hv1S : v1 ∈ C.S) (hv1 : v1 = i ∨ v1 = k) (hv1i : v1 ≠ i') (hv1k : v1 ≠ k')
    (hv2S : v2 ∈ C.S) (hv2 : v2 = i' ∨ v2 = k') (ε : ℝ) (hε : 0 < ε) :
    ∃ C0 : ℝ, ∀ X : ℝ, 1 ≤ X →
      (CountSetC C i k i' k' X).Finite ∧ ((CountSetC C i k i' k' X).ncard : ℝ) ≤ C0 * X ^ ε := by
  classical
  obtain ⟨B, hBfin, hBover, V0, hV0, hcov⟩ := hP5 n C ⟨v1, hv1S⟩
  have hH : ∀ β ∈ B, ∃ Cb : ℝ, ∀ X : ℝ, 1 ≤ X →
      (ZilberPinkModularCurves.H.PieceRelationSet β i k i' k' X).Finite ∧
        ((ZilberPinkModularCurves.H.PieceRelationSet β i k i' k' X).ncard : ℝ) ≤ Cb * X ^ ε := fun β hβ =>
    hH8 n β C.S i k i' k' v1 v2 (fun k₀ hk₀ => ((hBover β hβ).2.1 k₀ hk₀).2)
      (hInd β (hBover β hβ)) hv1S hv1 hv1i hv1k hv2S hv2 ε hε
  choose! Cb hCb using hH
  set s : Finset (Piece n) := hBfin.toFinset with hs
  refine ⟨(V0.ncard : ℝ) + ∑ β ∈ s, max (Cb β) 0, fun X hX => ?_⟩
  set W : Set (Fin n → ℂ) :=
    V0 ∪ ⋃ β ∈ s, (fun u => modularJTuple₂ (β.β u)) '' ZilberPinkModularCurves.H.PieceRelationSet β i k i' k' X with hW
  have hsub : CountSetC C i k i' k' X ⊆ W := by
    rintro x ⟨hxV, N, N', hN, hN', hr, hr'⟩
    rcases hcov hxV with hx0 | hx
    · exact Or.inl hx0
    · right
      simp only [Set.mem_iUnion] at hx
      obtain ⟨β, hβ, z, ⟨u, hu, rfl⟩, rfl⟩ := hx
      exact Set.mem_biUnion (hBfin.mem_toFinset.2 hβ) ⟨u, mem_pieceRelationSet hJ β i k i' k' X hu hN hN' hr hr', rfl⟩
  have hfinβ : ∀ β ∈ s, ((fun u => modularJTuple₂ (β.β u)) '' ZilberPinkModularCurves.H.PieceRelationSet β i k i' k' X).Finite :=
    fun β hβ => ((hCb β (hBfin.mem_toFinset.1 hβ) X hX).1).image _
  have hUfin : (⋃ β ∈ s, (fun u => modularJTuple₂ (β.β u)) '' ZilberPinkModularCurves.H.PieceRelationSet β i k i' k' X).Finite :=
    Set.Finite.biUnion s.finite_toSet fun β hβ => hfinβ β hβ
  have hWfin : W.Finite := hV0.union hUfin
  refine ⟨hWfin.subset hsub, ?_⟩
  have h1 : (CountSetC C i k i' k' X).ncard ≤ W.ncard := Set.ncard_le_ncard hsub hWfin
  have h2 : W.ncard ≤ V0.ncard +
      (⋃ β ∈ s, (fun u => modularJTuple₂ (β.β u)) '' ZilberPinkModularCurves.H.PieceRelationSet β i k i' k' X).ncard :=
    Set.ncard_union_le _ _
  have h3 := Finset.set_ncard_biUnion_le s
    (fun β => (fun u => modularJTuple₂ (β.β u)) '' ZilberPinkModularCurves.H.PieceRelationSet β i k i' k' X)
  have h4 : ∀ β ∈ s, (((fun u => modularJTuple₂ (β.β u)) '' ZilberPinkModularCurves.H.PieceRelationSet β i k i' k' X).ncard : ℝ) ≤
      max (Cb β) 0 * X ^ ε := by
    intro β hβ
    have hb := hCb β (hBfin.mem_toFinset.1 hβ) X hX
    have hi : ((fun u => modularJTuple₂ (β.β u)) '' ZilberPinkModularCurves.H.PieceRelationSet β i k i' k' X).ncard ≤
        (ZilberPinkModularCurves.H.PieceRelationSet β i k i' k' X).ncard := Set.ncard_image_le hb.1
    have hXe : 0 ≤ X ^ ε := Real.rpow_nonneg (by linarith) ε
    calc (((fun u => modularJTuple₂ (β.β u)) '' ZilberPinkModularCurves.H.PieceRelationSet β i k i' k' X).ncard : ℝ)
        ≤ (ZilberPinkModularCurves.H.PieceRelationSet β i k i' k' X).ncard := by exact_mod_cast hi
      _ ≤ Cb β * X ^ ε := hb.2
      _ ≤ max (Cb β) 0 * X ^ ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hXe
  have hX1 : (1 : ℝ) ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have h5 : ((CountSetC C i k i' k' X).ncard : ℝ) ≤ (V0.ncard : ℝ) +
      ∑ β ∈ s, (((fun u => modularJTuple₂ (β.β u)) '' ZilberPinkModularCurves.H.PieceRelationSet β i k i' k' X).ncard : ℝ) := by
    have := h1.trans (h2.trans (Nat.add_le_add_left h3 _))
    exact_mod_cast this
  calc ((CountSetC C i k i' k' X).ncard : ℝ)
      ≤ (V0.ncard : ℝ) +
        ∑ β ∈ s, (((fun u => modularJTuple₂ (β.β u)) '' ZilberPinkModularCurves.H.PieceRelationSet β i k i' k' X).ncard : ℝ) := h5
    _ ≤ (V0.ncard : ℝ) * X ^ ε + ∑ β ∈ s, max (Cb β) 0 * X ^ ε := by
        gcongr with β hβ
        · exact le_mul_of_one_le_right (Nat.cast_nonneg _) hX1
        · exact h4 β hβ
    _ = ((V0.ncard : ℝ) + ∑ β ∈ s, max (Cb β) 0) * X ^ ε := by
        rw [add_mul, Finset.sum_mul]

theorem pair_bad (hJd2 : ZilberPinkModularCurves.J.IsCMIffModularRelSelf) {n : ℕ} (C : Curve n) (T : Fin n → Prop)
    (hCM : ∀ a, T a → a ∉ C.S → ¬ IsCMValue (C.c a))
    (hMR : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ ModRel N (C.c a) (C.c b))
    {x : Fin n → ℂ} (hx : x ∈ C.V) {a b : Fin n} (ha : T a) (hb : T b) (haS : a ∉ C.S)
    (hbS : b ∉ C.S) {M : ℕ} (hr : Rel M x a b) : False := by
  have hxa : x a = C.c a := C.const a haS x hx
  have hxb : x b = C.c b := C.const b hbS x hx
  have hm := hr.1
  rw [hxa, hxb] at hm
  by_cases hab : a = b
  · subst hab
    exact hCM a ha haS ((hJd2 _).2 ⟨M, hr.2 rfl, hm⟩)
  · exact hMR a b ha hb haS hbS hab M hm

theorem core (hJc : ZilberPinkModularCurves.J.J5c) (hJd2 : ZilberPinkModularCurves.J.IsCMIffModularRelSelf) {n : ℕ} (C : Curve n) (T : Fin n → Prop)
    (hCM : ∀ a, T a → a ∉ C.S → ¬ IsCMValue (C.c a))
    (hMR : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ ModRel N (C.c a) (C.c b))
    (i k i' k' : Fin n) (hTi : T i) (hTk : T k) (hTi' : T i') (hTk' : T k')
    {x : Fin n → ℂ} (hx : x ∈ C.V) {N N' : ℕ} (hr : Rel N x i k) (hr' : Rel N' x i' k')
    (a v : Fin n) (ha : a = i ∨ a = k) (ha1 : a ≠ i') (ha2 : a ≠ k') (haS : a ∉ C.S)
    (hvS : v ∈ C.S) (hv : v = i ∨ v = k) (hv' : v = i' ∨ v = k')
    (hback : ∀ w ∈ C.S, (w = i' ∨ w = k') → (w = i ∨ w = k)) : False := by
  have hTa : T a := by rcases ha with rfl | rfl <;> assumption
  have hav : a ≠ v := fun h => haS (h ▸ hvS)
  have hva : ModRel N (x v) (x a) := by
    rcases ha with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl hav
    · exact hJc.1 _ _ _ hr.1
    · exact hr.1
    · exact absurd rfl hav
  obtain ⟨a', ha', hva', hrefl⟩ : ∃ a', (a' = i' ∨ a' = k') ∧ ModRel N' (x v) (x a') ∧
      (v = a' → 2 ≤ N') := by
    rcases hv' with rfl | rfl
    · exact ⟨k', Or.inr rfl, hr'.1, hr'.2⟩
    · exact ⟨i', Or.inl rfl, hJc.1 _ _ _ hr'.1, fun h => hr'.2 h.symm⟩
  have hTa' : T a' := by rcases ha' with rfl | rfl <;> assumption
  have hxa : x a = C.c a := C.const a haS x hx
  by_cases hvv : v = a'
  · have hcm : IsCMValue (x v) := (hJd2 _).2 ⟨N', hrefl hvv, by rw [hvv] at hva' ⊢; exact hva'⟩
    have hcma : IsCMValue (x a) := (hJc.2.2 _ _ _ hva).1 hcm
    rw [hxa] at hcma
    exact hCM a hTa haS hcma
  · have ha'S : a' ∉ C.S := by
      intro h
      have h1 := hback a' h ha'
      have : a' = a := by
        simp only [Fin.ext_iff] at *
        omega
      rw [this] at ha'
      rcases ha' with h | h
      · exact ha1 h
      · exact ha2 h
    have haa' : a ≠ a' := by
      intro h
      rw [← h] at ha'
      rcases ha' with h | h
      · exact ha1 h
      · exact ha2 h
    obtain ⟨K, hK⟩ := hJc.2.1 _ _ _ _ _ (hJc.1 _ _ _ hva) hva'
    have hxa' : x a' = C.c a' := C.const a' ha'S x hx
    rw [hxa, hxa'] at hK
    exact hMR a a' hTa hTa' haS ha'S haa' K hK

theorem no_point (hJc : ZilberPinkModularCurves.J.J5c) (hJd2 : ZilberPinkModularCurves.J.IsCMIffModularRelSelf) {n : ℕ} (C : Curve n) (T : Fin n → Prop)
    (hCM : ∀ a, T a → a ∉ C.S → ¬ IsCMValue (C.c a))
    (hMR : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ, ¬ ModRel N (C.c a) (C.c b))
    (i k i' k' : Fin n) (hTi : T i) (hTk : T k) (hTi' : T i') (hTk' : T k')
    (hne : s(i, k) ≠ s(i', k'))
    (h1 : ¬ ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧
      v2 ∈ C.S ∧ (v2 = i' ∨ v2 = k'))
    (h2 : ¬ ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i' ∨ v1 = k') ∧ v1 ≠ i ∧ v1 ≠ k ∧
      v2 ∈ C.S ∧ (v2 = i ∨ v2 = k))
    {x : Fin n → ℂ} (hx : x ∈ C.V) {N N' : ℕ} (hr : Rel N x i k) (hr' : Rel N' x i' k') :
    False := by
  by_cases hA : ∃ v, v ∈ C.S ∧ (v = i ∨ v = k)
  swap
  · have hi : i ∉ C.S := fun h => hA ⟨i, h, Or.inl rfl⟩
    have hk : k ∉ C.S := fun h => hA ⟨k, h, Or.inr rfl⟩
    exact pair_bad hJd2 C T hCM hMR hx hTi hTk hi hk hr
  by_cases hB : ∃ v, v ∈ C.S ∧ (v = i' ∨ v = k')
  swap
  · have hi : i' ∉ C.S := fun h => hB ⟨i', h, Or.inl rfl⟩
    have hk : k' ∉ C.S := fun h => hB ⟨k', h, Or.inr rfl⟩
    exact pair_bad hJd2 C T hCM hMR hx hTi' hTk' hi hk hr'
  obtain ⟨v, hvS, hv⟩ := hA
  obtain ⟨w, hwS, hw⟩ := hB
  have hfwd : ∀ u ∈ C.S, (u = i ∨ u = k) → (u = i' ∨ u = k') := by
    intro u hu hu'
    by_contra hc
    exact h1 ⟨u, w, hu, hu', fun e => hc (Or.inl e), fun e => hc (Or.inr e), hwS, hw⟩
  have hbwd : ∀ u ∈ C.S, (u = i' ∨ u = k') → (u = i ∨ u = k) := by
    intro u hu hu'
    by_contra hc
    exact h2 ⟨u, v, hu, hu', fun e => hc (Or.inl e), fun e => hc (Or.inr e), hvS, hv⟩
  have four : ¬ ((i = i' ∨ i = k') ∧ (k = i' ∨ k = k') ∧ (i' = i ∨ i' = k) ∧
      (k' = i ∨ k' = k)) := by
    intro h
    apply hne
    rw [Sym2.eq_iff]
    simp only [Fin.ext_iff] at h ⊢
    omega
  by_cases c1 : i = i' ∨ i = k'
  · by_cases c2 : k = i' ∨ k = k'
    · by_cases c3 : i' = i ∨ i' = k
      · by_cases c4 : k' = i ∨ k' = k
        · exact four ⟨c1, c2, c3, c4⟩
        · replace c4 := not_or.1 c4
          have hS : k' ∉ C.S := fun h => by
            rcases hbwd k' h (Or.inr rfl) with h' | h'
            · exact c4.1 h'
            · exact c4.2 h'
          exact core hJc hJd2 C T hCM hMR i' k' i k hTi' hTk' hTi hTk hx hr' hr k' w
            (Or.inr rfl) c4.1 c4.2 hS hwS hw (hbwd w hwS hw) hfwd
      · replace c3 := not_or.1 c3
        have hS : i' ∉ C.S := fun h => by
          rcases hbwd i' h (Or.inl rfl) with h' | h'
          · exact c3.1 h'
          · exact c3.2 h'
        exact core hJc hJd2 C T hCM hMR i' k' i k hTi' hTk' hTi hTk hx hr' hr i' w
          (Or.inl rfl) c3.1 c3.2 hS hwS hw (hbwd w hwS hw) hfwd
    · replace c2 := not_or.1 c2
      have hS : k ∉ C.S := fun h => by
        rcases hfwd k h (Or.inr rfl) with h' | h'
        · exact c2.1 h'
        · exact c2.2 h'
      exact core hJc hJd2 C T hCM hMR i k i' k' hTi hTk hTi' hTk' hx hr hr' k v
        (Or.inr rfl) c2.1 c2.2 hS hvS hv (hfwd v hvS hv) hbwd
  · replace c1 := not_or.1 c1
    have hS : i ∉ C.S := fun h => by
      rcases hfwd i h (Or.inl rfl) with h' | h'
      · exact c1.1 h'
      · exact c1.2 h'
    exact core hJc hJd2 C T hCM hMR i k i' k' hTi hTk hTi' hTk' hx hr hr' i v
      (Or.inl rfl) c1.1 c1.2 hS hvS hv (hfwd v hvS hv) hbwd

end

end ZilberPinkModularCurves.E.CurveCountAndShearLemmas

namespace ZilberPinkModularCurves.E

open ZilberPinkModularCurves

theorem curveCountOfPieces_holds : CurveCountOfPieces := by
  intro hP5 hJ5b hJ5c hJ5d hH8 n C i k i' k' hne hInd hCM hMR ε hε
  classical
  let T : Fin n → Prop := fun a => a = i ∨ a = k ∨ a = i' ∨ a = k'
  have hT : ∀ a, T a → a ∈ ({i, k, i', k'} : Finset (Fin n)) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have hCM' : ∀ a, T a → a ∉ C.S → ¬ IsCMValue (C.c a) := fun a ha haS => hCM a (hT a ha) haS
  have hMR' : ∀ a b, T a → T b → a ∉ C.S → b ∉ C.S → a ≠ b → ∀ N : ℕ,
      ¬ ModRel N (C.c a) (C.c b) := fun a b ha hb haS hbS hab =>
    hMR a (hT a ha) b (hT b hb) haS hbS hab
  have hTi : T i := Or.inl rfl
  have hTk : T k := Or.inr (Or.inl rfl)
  have hTi' : T i' := Or.inr (Or.inr (Or.inl rfl))
  have hTk' : T k' := Or.inr (Or.inr (Or.inr rfl))
  by_cases h1 : ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧
      v2 ∈ C.S ∧ (v2 = i' ∨ v2 = k')
  · obtain ⟨v1, v2, a1, a2, a3, a4, a5, a6⟩ := h1
    exact CurveCountAndShearLemmas.count_of_v hP5 hJ5b.2 hH8 C i k i' k' v1 v2 hInd a1 a2 a3 a4 a5 a6 ε hε
  by_cases h2 : ∃ v1 v2 : Fin n, v1 ∈ C.S ∧ (v1 = i' ∨ v1 = k') ∧ v1 ≠ i ∧ v1 ≠ k ∧
      v2 ∈ C.S ∧ (v2 = i ∨ v2 = k)
  · obtain ⟨v1, v2, a1, a2, a3, a4, a5, a6⟩ := h2
    have hInd' : ∀ P : Piece n, Over P C → Indep P (ZilberPinkModularCurves.H.S0 C.S i' k' i k) := fun P hP => by
      rw [← CurveCountAndShearLemmas.s0_swap]
      exact hInd P hP
    obtain ⟨C0, hC0⟩ :=
      CurveCountAndShearLemmas.count_of_v hP5 hJ5b.2 hH8 C i' k' i k v1 v2 hInd' a1 a2 a3 a4 a5 a6 ε hε
    refine ⟨C0, fun X hX => ?_⟩
    rw [CurveCountAndShearLemmas.countSetC_swap]
    exact hC0 X hX
  have hempty : ∀ X : ℝ, CountSetC C i k i' k' X = ∅ := by
    intro X
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx, N, N', -, -, hr, hr'⟩
    exact CurveCountAndShearLemmas.no_point hJ5c hJ5d.2.1 C T hCM' hMR' i k i' k' hTi hTk hTi' hTk' hne h1 h2
      hx hr hr'
  refine ⟨0, fun X _ => ?_⟩
  rw [hempty X]
  simp

end ZilberPinkModularCurves.E
