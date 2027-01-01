import V3Transfer.Generate
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
open UniversalDet.Boundary
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Λ" => κ.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {Z₁ Z₂ Z₃ Z₄ : Z}

theorem inter_in (m : ModelsZF M) (a : A ∈ M) (b : B ∈ M) : A ∩ B ∈ M := by
  rw [show A ∩ B = A.sep (fun i => i ∈ B) by ext i; rw [mem_inter,mem_sep]]
  exact Rel.sep m a (by zf)

theorem diff_in (m : ModelsZF M) (a : A ∈ M) (b : B ∈ M) : A \ B ∈ M := by
  rw [show A \ B = A.sep (fun i => i ∉ B) by ext i; rw [mem_sdiff,mem_sep]]
  exact Rel.sep m a (by zf)

/-- Point evaluation represents the restriction of any normal measure to any short list. -/
theorem eval_short (v : ModelsZFC V) (k : Λ ∈ V) (u : OrdNormal V Λ H)
    (x : X ∈ V) (l : Short V κ X) :
    ∃ i ∈ Λ, ∀ A ∈ X, A ⊆ Λ → (i ∈ A ↔ A ∈ H) := by
  obtain ⟨α,t,F,f,q,r⟩ := l
  have m := v.1
  have h := u.internal
  have a := Ordinal.toZFSet_mem_toZFSet_iff.mpr t
  let φ := fun (i B : Z) => ∀ A ∈ X, pair i A ∈ F → (∀ y ∈ A, y ∈ Λ) → ∀ y ∈ B, (y ∈ A ↔ A ∈ H)
  have ex (i) (j : i ∈ α.toZFSet) : ∃ B ∈ H, φ i B := by
    obtain ⟨A,d,y⟩ := q.2 i j
    have w : A ∈ X := (pair_mem_prod.mp (q.1 d)).2
    by_cases l : A ⊆ Λ
    · by_cases p : A ∈ H
      · refine ⟨_,p,?_⟩
        intro B _ e _ z b
        rw [y B e]
        exact iff_of_true b p
      have c := (u.decides _ (mem_powers.mpr ⟨m.trans _ x w,l⟩)).resolve_left p
      refine ⟨_,c,?_⟩
      intro B _ e _ z b
      rw [y B e]
      exact iff_of_false (mem_sdiff.mp b).2 p
    refine ⟨_,u.unit,?_⟩
    intro B _ e g
    rw [y B e] at g
    exact (l (fun _ d => g _ d)).elim
  obtain ⟨D,d,s,z⟩ := choose v (m.trans _ k a) h (f := φ) (by unfold Pred₂ φ; zf) ex
  obtain ⟨T,w,b⟩ := u.complete_below m (isOrdinal_toZFSet _) _ a _ d s
  obtain ⟨i,h'⟩ := u.toIsMeasure.nonempty w
  refine ⟨_,(u.toIsMeasure.parts w).2 h',?_⟩
  intro A p g
  obtain ⟨j,t',l'⟩ := r _ p
  obtain ⟨B,d',_⟩ := s.2 j t'
  exact z _ _ d' _ p l' (fun _ c => g c) _ (b _ t' _ d' h')

theorem restricted_mem (m : ModelsZFC M) (o : Base M P R) (g : Generic M P R G) (l : Short M κ P)
    (k : Λ ∈ M) (u : OrdNormal (extension M G) Λ H) :
    restrictTo M Λ H ∈ M := by
  have s := o.ground g
  have v := o.zfc g m.2
  have m₀ := m.1
  have m₁ := v.1
  have w : powers M Λ ∈ M := m₀.power _ k
  have h := u.internal
  refine Gap.approximated m o g l _ (Rel.sep m₁ (s w) (by zf))
    (fun _ p => m₀.trans _ w (mem_sep.mp p).1) ?_
  intro X x a
  obtain ⟨i,d,r⟩ := eval_short v (s k) u (s x) (Gap.small_up s a)
  have hi := m₀.trans _ k d
  have eq : restrictTo M Λ H ∩ X = (powers M Λ ∩ X).sep (fun A => i ∈ A) := by
    ext A
    rw [restrictTo,mem_inter,mem_sep,mem_sep,mem_inter]
    exact ⟨fun ⟨⟨p,q⟩,l⟩ => ⟨⟨p,l⟩,(r _ l (mem_powers.mp p).2).mpr q⟩,
      fun ⟨⟨p,l⟩,q⟩ => ⟨⟨p,(r _ l (mem_powers.mp p).2).mp q⟩,l⟩⟩
  rw [eq]
  exact Rel.sep m₀ (inter_in m₀ w x) (by zf)

theorem normal_restrict (m : ModelsZF M) (v : ModelsZF V) (s : M ⊆ V) (k : I ∈ M) (w : omegaZ ∈ I)
    (ord : I.IsOrdinal) (u : OrdNormal V I H) (a : restrictTo M I H ∈ M) :
    OrdNormal M I (restrictTo M I H) := by
  have sub : restrictTo M I H ⊆ H := fun _ h => (mem_sep.mp h).2
  have pr (A) (h : A ∈ restrictTo M I H) : A ∈ M ∧ A ⊆ I := mem_powers.mp (mem_sep.mp h).1
  have incl (A) (h : A ∈ M) (q : A ∈ H) : A ∈ restrictTo M I H :=
    mem_sep.mpr ⟨mem_powers.mpr ⟨h,(u.toIsMeasure.parts q).2⟩,q⟩
  have f : Cutoffs.FilterOn M I (restrictTo M I H) := by
    refine ⟨a,fun _ p => (mem_sep.mp p).1,incl _ k u.unit,fun l => u.proper (sub l),
      fun _ h _ d t => mem_sep.mpr ⟨d,u.upward _ (sub h) _ (upwards s d) t⟩,
      fun A h B q => incl _ (inter_in m (pr _ h).1 (pr _ q).1) (u.inter _ (sub h) _ (sub q)),?_⟩
    intro A h
    exact (u.decides _ (upwards s h)).imp (incl _ (mem_powers.mp h).1)
      (incl _ (diff_in m k (mem_powers.mp h).1))
  refine ⟨Cutoffs.FilterOn.measure m f w ?_,?_,?_⟩
  · intro J j F d q
    have h := m.trans _ k j
    obtain ⟨S,t,r⟩ := u.complete_below v ord _ j _ (s d) (Companion.widen sub q)
    let T := I.sep (fun x => ∀ i ∈ J, ∀ A ∈ restrictTo M I H, pair i A ∈ F → x ∈ A)
    have l : T ∈ M := Rel.sep m k (by zf)
    have n : T ∈ H := u.upward _ t _ (mem_powers.mpr ⟨s l,fun _ p => (mem_sep.mp p).1⟩)
      (fun _ x => mem_sep.mpr ⟨(u.toIsMeasure.parts t).2 x,fun _ i _ _ y => r _ i _ y x⟩)
    exact ⟨_,incl _ l n,fun _ i _ y _ z => (mem_sep.mp z).2 _ i _ (pair_mem_prod.mp (q.1 y)).2 y⟩
  · intro x j
    have d := m.trans _ k j
    exact incl _ (Rel.sep m k (by zf)) (u.tails _ j)
  intro F d q
  have e : ordDiagonal I (restrictTo M I H) F = ordDiagonal I H F := by
    ext i
    rw [ordDiagonal,ordDiagonal,mem_sep,mem_sep]
    exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ => exists_congr fun _ =>
      ⟨fun ⟨w,p⟩ => ⟨sub w,p⟩, fun ⟨_,e,h⟩ => ⟨(pair_mem_prod.mp (q.1 e)).2,e,h⟩⟩
  exact incl _ (Rel.sep m k (by zf)) (e.symm ▸ u.diagonal _ (s d) (Companion.widen sub q))

theorem normal_old (m : ModelsZFC M) (o : Base M P R) (g : Generic M P R G) (l : Short M κ P)
    (b : Omega.Big M κ) (u : OrdNormal (extension M G) Λ H) :
    OrdNormal M Λ (restrictTo M Λ H) ∧ plus (extension M G) Λ (restrictTo M Λ H) = H := by
  have t := normal_restrict m.1 (o.zf g) (o.ground g) b.card.1
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr b.uncountable) (isOrdinal_toZFSet _) u
    (restricted_mem m o g l b.card.1 u)
  refine ⟨t, (normal_plus m o g l b t).toIsMeasure.equal_of_subset u.toIsMeasure ?_⟩
  intro A a
  obtain ⟨w,B,h,k⟩ := mem_sep.mp a
  exact u.upward _ (mem_sep.mp h).2 _ w k

end
end V3Transfer
