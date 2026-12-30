import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.Statement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA)
open Matrix

namespace UnimodularReach

variable {p : ℕ} [Fact p.Prime]

def spread {B : Type} [Fintype B] (ν : B → ℕ) (x : B → Witt p) : WittVec p :=
  Finsupp.mapDomain ν (Finsupp.equivFunOnFinite.symm x)

def Keeps {B : Type} [Fintype B] (ν : B → ℕ) (C : Set (WittVec p)) (M : Matrix B B (Witt p)) : Prop :=
  ∀ x : B → Witt p, spread ν x ∈ C → spread ν (M *ᵥ x) ∈ C

variable {B : Type} [Fintype B] {ν : B → ℕ}

theorem spread_apply (hν : ν.Injective) (x : B → Witt p) (b : B) : spread ν x (ν b) = x b := by
  rw [spread, Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hν.injOn (Set.mem_univ b)]
  simp

theorem spread_apply_of_notMem (x : B → Witt p) {l : ℕ} (hl : l ∉ Set.range ν) : spread ν x l = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ hl

theorem spread_apply_of_forall_ne (x : B → Witt p) {l : ℕ} (hl : ∀ b, ν b ≠ l) : spread ν x l = 0 :=
  spread_apply_of_notMem x (by rintro ⟨b, rfl⟩; exact hl b rfl)

theorem eq_spread (hν : ν.Injective) {w : WittVec p} {x : B → Witt p} (h : ∀ b, w (ν b) = x b)
    (h' : ∀ l ∉ Set.range ν, w l = 0) : w = spread ν x := by
  ext l
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨b, rfl⟩ := hl
    rw [h, spread_apply hν]
  · rw [h' l hl, spread_apply_of_notMem x hl]

theorem liftVec_apply {m : ℕ} (a : AA p m) (l : ℕ) : liftVec a l = ((a l).val : Witt p) := by
  simp [liftVec]

theorem liftVec_single {m : ℕ} (l : ℕ) (c : ZMod (p ^ (m + 1))) :
    liftVec (Finsupp.single l c) = Finsupp.single l (c.val : Witt p) := by
  ext k
  rw [liftVec_apply]
  by_cases h : l = k <;> simp [h]

theorem liftVec_basis {m : ℕ} (l : ℕ) : liftVec (eA l : AA p m) = Finsupp.single l 1 := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  rw [liftVec_single, ZMod.val_one, Nat.cast_one]

theorem moveVec_shear {m : ℕ} (j : ℕ) (u : AA p m) (w : WittVec p) :
    moveVec (basisShear j u) w = w + w j • liftVec (u.erase j) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  have key : ∀ l, liftVec ((basisShear j u).1 (eA l)) =
      Finsupp.single l 1 + if l = j then liftVec (u.erase j) else 0 := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simp only [shear_apply_eA_self, ↓reduceIte]
      ext k
      rw [liftVec_apply, Finsupp.add_apply, Finsupp.add_apply, liftVec_apply]
      rcases eq_or_ne k l with rfl | hk
      · simp [ZMod.val_one]
      · simp [Ne.symm hk]
    · simp only [shear_apply_eA_of_ne u hl, hl, ↓reduceIte, add_zero, liftVec_basis]
  unfold moveVec
  simp_rw [key, smul_add, smul_ite, smul_zero, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [Finsupp.sum_add, Finsupp.sum_single, Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_smul]

theorem dvd_val_sub {m : ℕ} (c : ℤ) :
    (p : Witt p) ^ (m + 1) ∣ (((c : ZMod (p ^ (m + 1))).val : ℕ) : Witt p) - (c : Witt p) := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((c : ZMod (p ^ (m + 1))).val : ℤ) - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sub_self]
  simpa using (Int.castRingHom (Witt p)).map_dvd h

omit [Fact p.Prime] in
theorem move_shear_hyperplane {m j f : ℕ} {u : AA p m} (hu : u f = 0) : mv (basisShear j u) (hyp 1 f) = hyp 1 f :=
  mv_eq_of_iff fun v => by
    rw [mem_hyp, mem_hyp, basisShear_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_apply]
    split_ifs <;> simp [hu]

theorem transvection_mulVec_apply [DecidableEq B] (a b : B) (c : Witt p) (x : B → Witt p) (k : B) :
    (transvection a b c *ᵥ x) k = x k + if k = a then c * x b else 0 := by
  rw [transvection, add_mulVec, one_mulVec, Pi.add_apply, single_mulVec, Function.update_apply, Pi.zero_apply]

variable {m : ℕ} {F : Finset ℕ} {C : Set (WittVec p)}

theorem keeps_of_congr (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : WittVec p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.Congr (m + 1) v' → v' ∈ C)
    {g h : Matrix B B (Witt p)} (hgh : ∀ a b, (p : Witt p) ^ (m + 1) ∣ g a b - h a b) (hg : Keeps ν C g) :
    Keeps ν C h := by
  intro x hx
  refine hcong _ _ (hg x hx) (fun f hf => spread_apply_of_forall_ne _ (hF f hf))
    (fun f hf => spread_apply_of_forall_ne _ (hF f hf)) fun l => ?_
  by_cases hl : l ∈ Set.range ν
  · obtain ⟨k, rfl⟩ := hl
    rw [spread_apply hν, spread_apply hν]
    simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
    exact Finset.dvd_sum fun c _ => (hgh k c).mul_right _
  · rw [spread_apply_of_notMem _ hl, spread_apply_of_notMem _ hl, sub_zero]
    exact dvd_zero _

theorem keeps_transvection [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (hcong : ∀ v v' : WittVec p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.Congr (m + 1) v' → v' ∈ C)
    (hmove : ∀ (g : FinitaryGLZModPow p m) (v : WittVec p), v ∈ C → (∀ f ∈ F, v f = 0) →
      (∀ f ∈ F, g.1 (eA f) = eA f ∧ mv g (hyp 1 f) = hyp 1 f) → moveVec g v ∈ C)
    {a b : B} (hab : a ≠ b) (c : ℤ) : Keeps ν C (transvection a b (c : Witt p)) := by
  intro x hx
  have hne : ν a ≠ ν b := hν.ne hab
  have hvan : ∀ f ∈ F, spread ν x f = 0 := fun f hf => spread_apply_of_forall_ne _ (hF f hf)
  have hm := hmove (basisShear (ν b) (Finsupp.single (ν a) (c : ZMod (p ^ (m + 1))))) _ hx hvan fun f hf =>
    ⟨shear_apply_eA_of_ne _ (hF f hf b).symm, move_shear_hyperplane (Finsupp.single_eq_of_ne (hF f hf a).symm)⟩
  rw [moveVec_shear, Finsupp.erase_single_ne hne.symm, liftVec_single, spread_apply hν] at hm
  refine hcong _ _ hm (fun f hf => ?_) (fun f hf => spread_apply_of_forall_ne _ (hF f hf)) fun l => ?_
  · simp [hvan f hf, Finsupp.single_eq_of_ne (hF f hf a).symm]
  · by_cases hl : l ∈ Set.range ν
    · obtain ⟨k, rfl⟩ := hl
      rw [spread_apply hν, transvection_mulVec_apply, Finsupp.add_apply, spread_apply hν, Finsupp.smul_apply]
      by_cases hk : k = a
      · subst hk
        rw [Finsupp.single_eq_same]
        simp only [↓reduceIte]
        rw [smul_eq_mul, add_sub_add_left_eq_sub, mul_comm (c : Witt p),
          ← mul_sub]
        exact (dvd_val_sub c).mul_left _
      · simp [Finsupp.single_eq_of_ne (hν.ne hk), hk]
    · have hla : l ≠ ν a := fun h => hl ⟨a, h.symm⟩
      rw [Finsupp.add_apply, spread_apply_of_notMem _ hl, spread_apply_of_notMem _ hl, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne hla]
      simp

theorem keeps_diagonal [DecidableEq B] (hν : ν.Injective) (hF : ∀ f ∈ F, ∀ b, ν b ≠ f)
    (exists_pow_mul_mem₂ : ∀ (a : ℕ) (t : (Kb p)ˣ) (v : WittVec p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
      v.update a (WittVector.teichmuller p (t : Kb p) * v a) ∈ C) (a : B) (t : (Kb p)ˣ) :
    Keeps ν C (diagonal (Function.update 1 a (WittVector.teichmuller p (t : Kb p)))) := by
  intro x hx
  have hs := exists_pow_mul_mem₂ (ν a) t _ hx (fun f hf => spread_apply_of_forall_ne _ (hF f hf)) fun h => hF _ h a rfl
  convert hs using 1
  symm
  refine eq_spread hν (fun k => ?_) fun l hl => ?_
  · rw [Finsupp.update_apply, mulVec_diagonal, spread_apply hν, spread_apply hν]
    by_cases hk : k = a
    · subst hk
      simp
    · simp [hν.ne hk, Function.update_of_ne hk]
  · have hla : l ≠ ν a := by rintro rfl; exact hl ⟨a, rfl⟩
    simp [Finsupp.update_apply, hla, spread_apply_of_notMem _ hl]

end UnimodularReach

open UnimodularReach in
theorem unimodularReach : UnimodularReach := by
  intro hEW hFC p _ m F C hint hcong hmove exists_pow_mul_mem₂ v hv hvF
  classical
  obtain ⟨e, he⟩ := Infinite.exists_notMem_finset (F ∪ v.support)
  have heF : e ∉ F := fun h => he (Finset.mem_union_left _ h)
  have hev : v e = 0 := Finsupp.notMem_support_iff.1 fun h => he (Finset.mem_union_right _ h)
  let ν : Option v.support → ℕ := fun o => o.elim e Subtype.val
  have hν : ν.Injective := by
    rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) h
    · rfl
    · exact (Finsupp.mem_support_iff.1 hb ((show b = e from h.symm) ▸ hev)).elim
    · exact (Finsupp.mem_support_iff.1 ha ((show a = e from h) ▸ hev)).elim
    · exact congrArg some (Subtype.ext h)
  have hF : ∀ f ∈ F, ∀ b, ν b ≠ f := by
    rintro f hf (_ | ⟨a, ha⟩) rfl
    · exact heF hf
    · exact Finsupp.mem_support_iff.1 ha (hvF _ hf)
  let w : Matrix Unit v.support (Witt p) := fun _ l => v l
  have hw : IsFrame w := by
    obtain ⟨l0, hl0⟩ := hv
    rw [IsFrame, linearIndependent_unique_iff]
    intro h
    have h0 := congrFun h ⟨l0, Finsupp.mem_support_iff.2 hl0.ne_zero⟩
    exact (hl0.map WittVector.constantCoeff).ne_zero (by simpa [WittVector.constantCoeff_apply, w] using h0)
  obtain ⟨i, g, hg, hrow⟩ := hFC p v.support Unit w hw
  have hQ := (hEW p (m + 1) (Option v.support) (Keeps ν C)
    (fun a b c hab => keeps_transvection hν hF hcong hmove hab c) (fun a t => keeps_diagonal hν hF exists_pow_mul_mem₂ a t)
    (fun x hx => by rwa [one_mulVec]) (fun g h hg hh x hx => by rw [← mulVec_mulVec]; exact hg _ (hh x hx))
    (fun g h hgh hg => keeps_of_congr hν hF hcong hgh hg)).2 gᵀ (by rw [det_transpose, hg])
  set r : Option v.support := some (i ())
  have hbasis : spread ν (Pi.single r 1) ∈ C := by
    have hmem := hint (eA (ν r)) ⟨swp p m 0 (ν r), by simp [JetTheory.fr, swap_basis]⟩
      fun f hf => Finsupp.single_eq_of_ne (hF f hf r).symm
    rw [liftVec_basis] at hmem
    convert hmem using 1
    symm
    refine eq_spread hν (fun k => ?_) fun l hl => ?_
    · by_cases hk : k = r
      · subst hk
        simp
      · rw [Finsupp.single_eq_of_ne (hν.ne hk), Pi.single_eq_of_ne hk]
    · exact Finsupp.single_eq_of_ne fun h => hl ⟨r, h.symm⟩
  convert hQ _ hbasis using 1
  rw [mulVec_single_one]
  refine eq_spread hν (fun k => ?_) fun l hl => ?_
  · rcases k with _ | l
    · simp [ν, hev, r, (hrow ()).1]
    · simp [ν, r, (hrow ()).2, w]
  · by_contra h
    exact hl ⟨some ⟨l, Finsupp.mem_support_iff.2 h⟩, rfl⟩

end AbcNumberFields.DegreeFree.Continued.Line
