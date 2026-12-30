module

public import AbcConjecture.Foundations.Tiling.PencilLaws.LocalImages

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.End
variable {A ι P : Type} [Fintype ι] [Fintype P]

open Classical in
def emb (a : ι → End A) (i : ι) (y : ∀ l, (a i).X l) : ∀ o, (blk a).X o :=
  Option.rec i fun p => Function.update (fun j (l : (a j).L) => (none : Option ((a j).X l))) i (fun l => some (y l))
    p.1 p.2

section emb
variable {a : ι → End A} {i j : ι} (y : ∀ l, (a i).X l)

open Classical in
theorem emb_self (l) : emb a i y (some ⟨i, l⟩) = some (y l) :=
  congrFun (Function.update_self (β := fun j => ∀ l : (a j).L, Option ((a j).X l)) i (fun l => some (y l))
    fun _ _ => none) l

open Classical in
theorem emb_ne (h : j ≠ i) (l) : emb a i y (some ⟨j, l⟩) = none :=
  congrFun (Function.update_of_ne (β := fun j => ∀ l : (a j).L, Option ((a j).X l)) h (fun l => some (y l))
    fun _ _ => none) l

theorem eq_emb_iff {z : ∀ o, (blk a).X o} : z = emb a i y ↔
    z none = i ∧ (∀ j l, j ≠ i → z (some ⟨j, l⟩) = none) ∧ ∀ l, z (some ⟨i, l⟩) = some (y l) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ l h => emb_ne y h l, emb_self y⟩
  · rintro ⟨h₀, h₁, h₂⟩
    funext o
    rcases o with _ | ⟨j, l⟩
    · exact h₀
    · by_cases h : j = i
      · subst h
        exact (h₂ l).trans (emb_self y l).symm
      · exact (h₁ j l h).trans (emb_ne y h l).symm

theorem emb_injective : Function.Injective (emb a i) := fun y y' h => funext fun l =>
  Option.some.inj ((emb_self y l).symm.trans ((congrFun h (some ⟨i, l⟩)).trans (emb_self y' l)))

theorem tot_emb : (blk a).tot (emb a i y) = (a i).tot y := by
  classical
  have h₁ : ∑ p : Σ j, (a j).L, (blk a).wt (some p) (emb a i y (some p)) = ∑ l, (a i).wt l (y l) := by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single i fun j h => sum_eq_zero fun l _ => by rw [emb_ne y h l]; rfl]
    exact sum_congr rfl fun l _ => by rw [emb_self y l]; rfl
  refine (add_zero _).trans ((Fintype.sum_option fun o => (blk a).wt o (emb a i y o)).trans ?_)
  rw [h₁]
  exact add_comm _ _
end emb

theorem blk_T (a : ι → End A) (ω : ι × A) (z) :
    (blk a).T ω z = ∑ y, chi (z = emb a ω.1 y) * (a ω.1).T ω.2 y := by
  refine (ite_eq_chi_mul _).trans ((congrArg _ ((ite_eq_chi_mul _).trans
    (congrArg _ (sum_congr rfl fun _ _ => ite_eq_chi_mul _)))).trans ?_)
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [eq_emb_iff, chi_and, mul_assoc]
  rfl

theorem blk_T_emb (a : ι → End A) (i : ι) (ω : A) (y) : (blk a).T (i, ω) (emb a i y) = (a i).T ω y := by
  simp only [blk_T, emb_injective.eq_iff, sum_chi_mul']

theorem exists_emb {a : ι → End A} {ω : ι × A} {z} (h : (blk a).T ω z ≠ 0) : ∃ y, z = emb a ω.1 y := by
  obtain ⟨y, -, hy⟩ := exists_ne_zero_of_sum_ne_zero (blk_T a ω z ▸ h)
  exact ⟨y, chi_ne_zero.1 (left_ne_zero_of_mul hy)⟩

theorem blk_T_of_ne {a : ι → End A} {ω : ι × A} {z : ∀ o, (blk a).X o} (h : z none ≠ ω.1) : (blk a).T ω z = 0 :=
  not_not.1 fun h' => let ⟨_, hy⟩ := exists_emb h'; h (hy ▸ rfl)

theorem sum_blk [Fintype A] (a : ι → End A) (f : ι × A → ℚ) (z : ∀ o, (blk a).X o) :
    ∑ α, f α * (blk a).T α z = ∑ ω, f (z none, ω) * (blk a).T (z none, ω) z := by
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_eq_single (α := ι) (z none) fun i hi => sum_eq_zero fun ω _ => ?_
  rw [blk_T_of_ne hi.symm, mul_zero]

theorem emb_mem (a : ι → End A) (i : ι) :
    (fun z y => chi (z = emb a i y)) ∈ localKernelSubmonoid (blk a).X (a i).X (blk a).d (a i).d := by
  refine indicator_mem_localKernelSubmonoid (blk a).d (fun o z y => z o = emb a i y o) (fun o _ _ y y' h h' => ?_) fun _ _ => funext_iff
  have e : emb a i y o = emb a i y' o := by
    rcases o with _ | ⟨j, l⟩
    · rfl
    · by_cases hj : j = i
      · subst hj
        rw [emb_self, emb_self, h' l rfl]
      · rw [emb_ne y hj, emb_ne y' hj]
  simp only [e, h o rfl]

theorem blk_slice_loc (a : ι → End A) (i : ι) : ((blk a).comap (Prod.mk i)).Loc (a i) :=
  ⟨_, emb_mem a i, fun ω z => blk_T a (i, ω) z, fun _ _ y _ h => (chi_ne_zero.1 h).symm ▸ (tot_emb y).le⟩

theorem loc_blk_slice (a : ι → End A) (i : ι) : (a i).Loc ((blk a).comap (Prod.mk i)) := by
  refine Loc.of_basis (fun _ => emb a i) (a i).T (fun ω z => blk_T a (i, ω) z) (swap_mem_localKernelSubmonoid (emb_mem a i))
    (fun ω y => ?_) fun ω y y' _ h => ?_
  · simp only [emb_injective.eq_iff, sum_chi_mul]
  · obtain rfl : y' = y := emb_injective (chi_ne_zero.1 h)
    exact (tot_emb y').ge

theorem Loc.of_blk {a : ι → End A} {e : End (ι × A)} (n : ∀ i, (∀ l, (a i).X l) → ∀ l, e.X l)
    (hT : ∀ ω x, e.T ω x = ∑ y, chi (x = n ω.1 y) * (a ω.1).T ω.2 y) (hw : ∀ i y, e.tot (n i y) ≤ (a i).tot y)
    {J : Type} [Finite J] (z : J → E2) (R : J → (∀ l, e.X l) → (∀ o, (blk a).X o) → Prop)
    (hR : ∀ j, LocAt e.d (blk a).d (z j) (R j)) (h : ∀ i y x, (∀ j, R j x (emb a i y)) ↔ x = n i y) :
    e.Loc (blk a) := by
  refine Loc.of_basis (fun ω => emb a ω.1) (fun ω => (a ω.1).T ω.2) (blk_T a) (indicator_mem_localKernelSubmonoid z R hR fun _ _ => Iff.rfl)
    (fun ω x => by simp only [hT, h]) fun ω x y _ hx => ?_
  obtain rfl := (h _ _ _).1 (chi_ne_zero.1 hx)
  exact (hw _ y).trans (tot_emb y).ge

theorem blk_merge (a : ι → End A) (g : P → ι) : ((blk a).comap (Prod.map g id)).Loc (blk fun p => a (g p)) := by
  refine Loc.of_blk (fun p => emb a (g p)) (fun ω => blk_T a _) (fun _ y => (tot_emb y).le)
    (J := Option ((Σ p, (a (g p)).L) ⊕ Σ i, (a i).L))
    (fun o => o.elim 0 (Sum.elim (fun q => (a (g q.1)).d q.2) fun q => (a q.1).d q.2))
    (fun o z z' => o.elim (z none = g (z' none)) (Sum.elim
      (fun q => z' (some q) = none ∨ z (some ⟨g q.1, q.2⟩) = z' (some q))
      fun q => z (some q) = none ∨ ∃ q' : Σ p, (a (g p)).L, (⟨g q'.1, q'.2⟩ : Σ i, (a i).L) = q ∧
        z' (some q') ≠ none)) ?_ fun p y z => ⟨fun h => (eq_emb_iff y).2 ⟨h none, fun j l hj => ?_, fun l => ?_⟩, ?_⟩
  · rintro (_ | q | q) z₁ z₂ z₁' z₂' h h'
    · exact congrArg₂ (fun (i : ι) p => i = g p) (h none rfl) (h' none rfl)
    · exact congrArg₂ (fun (c c' : Option _) => c' = none ∨ c = c') (h (some ⟨g q.1, q.2⟩) rfl) (h' (some q) rfl)
    · refine congrArg₂ Or (congrArg (· = none) (h (some q) rfl)) (congrArg Exists (funext fun q' => propext ?_))
      refine and_congr_right fun e => ?_
      subst e
      rw [h' (some q') rfl]
  · refine (h (some (.inr ⟨j, l⟩))).resolve_right ?_
    rintro ⟨⟨p', l'⟩, e, hne⟩
    refine hne (emb_ne (a := fun p => a (g p)) y (fun hp => hj ?_) l')
    exact (congrArg Sigma.fst e).symm.trans (congrArg g hp)
  · have e := emb_self (a := fun p => a (g p)) y l
    exact ((h (some (.inl ⟨p, l⟩))).resolve_left fun e' => by cases e.symm.trans e').trans e
  · rintro rfl (_ | ⟨p', l⟩ | ⟨j, l⟩)
    · rfl
    · by_cases hp : p' = p
      · subst hp
        exact Or.inr ((emb_self y l).trans (emb_self (a := fun p => a (g p)) y l).symm)
      · exact Or.inl (emb_ne (a := fun p => a (g p)) y hp l)
    · by_cases hj : j = g p
      · subst hj
        exact Or.inr ⟨⟨p, l⟩, rfl, fun e => by cases (emb_self (a := fun p => a (g p)) y l).symm.trans e⟩
      · exact Or.inl (emb_ne y hj l)

open Classical in
private def pick {Y Y' : Type} (B : Y → Y' → ℚ) (Q : Y × Y' → Prop) : ℚ :=
  if h : ∃ p, Q p then B h.choose.1 h.choose.2 else 0

private def Seen (a : ι → End A) (i : ι) (z : E2) (x : ∀ o, (blk a).X o) : Prop :=
  (z = 0 → x none = i) ∧ ∀ l, (a i).d l = z → x (some ⟨i, l⟩) ≠ none

private def Shows (a : ι → End A) (i : ι) (z : E2) (x : ∀ o, (blk a).X o) (y : ∀ l, (a i).X l) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = some (y l)

private def Blank (a : ι → End A) (i : ι) (z : E2) (x : ∀ o, (blk a).X o) : Prop :=
  ∀ l, (a i).d l = z → x (some ⟨i, l⟩) = none

private def memberFactor (a a' : ι → End A) (i : ι) (B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ) (z : E2)
    (x : ∀ o, (blk a).X o) (x' : ∀ o, (blk a').X o) : ℚ :=
  chi (Seen a' i z x') * pick B (fun p => Shows a i z x p.1 ∧ Shows a' i z x' p.2) +
    chi (¬Seen a' i z x') * chi (Blank a i z x)

section factor
variable {a a' : ι → End A} {i : ι} {B : (∀ l, (a i).X l) → (∀ l, (a' i).X l) → ℚ} {z : E2}

private theorem member_congr {x₁ x₂ : ∀ o, (blk a).X o} (h : ∀ o, (blk a).d o = z → x₁ o = x₂ o) :
    Seen a i z x₁ = Seen a i z x₂ ∧ Shows a i z x₁ = Shows a i z x₂ ∧ Blank a i z x₁ = Blank a i z x₂ := by
  have e (c : ∀ l, Option ((a i).X l) → Prop) : (∀ l, (a i).d l = z → c l (x₁ (some ⟨i, l⟩))) ↔
      ∀ l, (a i).d l = z → c l (x₂ (some ⟨i, l⟩)) :=
    forall_congr' fun l => imp_congr_right fun hl => by rw [h (some ⟨i, l⟩) hl]
  exact ⟨propext (and_congr (imp_congr_right fun hz => by rw [h none hz.symm]) (e fun _ c => c ≠ none)),
    funext fun y => propext (e fun l c => c = some (y l)), propext (e fun _ c => c = none)⟩

private theorem memberFactor_loc : LocAt (blk a).d (blk a').d z (memberFactor a a' i B z) := fun _ _ _ _ h h' => by
  rw [memberFactor, memberFactor, (member_congr h').1, (member_congr h').2.1, (member_congr h).2.1,
    (member_congr h).2.2]

private theorem memberFactor_other {j : ι} (hj : i ≠ j) (hz : z = 0 ∨ ∃ l, (a' i).d l = z) (x) (y') :
    memberFactor a a' i B z x (emb a' j y') = chi (Blank a i z x) := by
  have h : ¬Seen a' i z (emb a' j y') := fun h =>
    hz.elim (fun hz => hj (h.1 hz).symm) fun ⟨l, hl⟩ => h.2 l hl (emb_ne y' hj l)
  rw [memberFactor, chi_neg h, chi_pos h, zero_mul, zero_add, one_mul]

private theorem memberFactor_active (x) (y' : ∀ l, (a' i).X l) : memberFactor a a' i B z x (emb a' i y') =
    pick B fun p => Shows a i z x p.1 ∧ Shows a' i z (emb a' i y') p.2 := by
  have h : Seen a' i z (emb a' i y') := ⟨fun _ => rfl, fun l _ e => by cases (emb_self y' l).symm.trans e⟩
  rw [memberFactor, chi_pos h, chi_neg (not_not.2 h), zero_mul, add_zero, one_mul]

private theorem memberFactor_self (hB : LocAt (a i).d (a' i).d z B) (y) (y') :
    memberFactor a a' i B z (emb a i y) (emb a' i y') = B y y' := by
  have h : ∃ p : (∀ l, (a i).X l) × ∀ l, (a' i).X l, Shows a i z (emb a i y) p.1 ∧ Shows a' i z (emb a' i y') p.2 :=
    ⟨(y, y'), fun l _ => emb_self y l, fun l _ => emb_self y' l⟩
  refine (memberFactor_active _ y').trans ((dite_eq_left h).trans (hB _ _ _ _ (fun l hl => ?_) fun l hl => ?_))
  · exact Option.some.inj ((h.choose_spec.1 l hl).symm.trans (emb_self y l))
  · exact Option.some.inj ((h.choose_spec.2 l hl).symm.trans (emb_self y' l))

private theorem shown_of_memberFactor {x} {y'} (h : memberFactor a a' i B z x (emb a' i y') ≠ 0) {l}
    (hl : (a i).d l = z) : ∃ c, x (some ⟨i, l⟩) = some c := by
  by_contra hc
  exact h ((memberFactor_active x y').trans (dite_eq_right fun ⟨p, hp, _⟩ => hc ⟨_, hp l hl⟩))
end factor

theorem blk_old_blk_of_forall {a a' : ι → End A} (h : ∀ i, (a i).HasNoNewPlace (a' i)) : (blk a).HasNoNewPlace (blk a') := by
  rintro (_ | ⟨i, l⟩)
  · exact Or.inl rfl
  · exact (h i l).imp_right fun ⟨l', hl⟩ => ⟨some ⟨i, l'⟩, hl⟩

theorem blk_loc {a a' : ι → End A} (ho : ∀ i, (a i).HasNoNewPlace (a' i)) (h : ∀ i, (a i).Loc (a' i)) :
    (blk a).Loc (blk a') := by
  classical
  choose K hK hT hw using h
  let Z : ι → Finset E2 := fun i => insert 0 (univ.image (a' i).d)
  have hZ (i z) : z ∈ Z i ↔ z = 0 ∨ ∃ l, (a' i).d l = z := by simp [Z]
  choose B hB hKB using fun i => exists_prod_locAt_of_mem_localKernelSubmonoid (hK i) (Z i) ((hZ i 0).2 (Or.inl rfl)) (fun l => (hZ i _).2 (ho i l))
    fun l => (hZ i _).2 (Or.inr ⟨l, rfl⟩)
  let L : (∀ o, (blk a).X o) → (∀ o, (blk a').X o) → ℚ := fun x x' =>
    chi ((x none : ι) = x' none) * ∏ i, ∏ z ∈ Z i, memberFactor a a' i (B i z) z x x'
  have hL : L ∈ localKernelSubmonoid (blk a).X (blk a').X (blk a).d (blk a').d :=
    mul_mem_localKernelSubmonoid (LocAt.mem (z := 0) fun _ _ _ _ h h' => by rw [h none rfl, h' none rfl])
      (prod_mem_localKernelSubmonoid _ fun i _ => prod_mem_localKernelSubmonoid _ fun z _ => memberFactor_loc.mem)
  have hemb (i y y') : L (emb a i y) (emb a' i y') = K i y y' := by
    refine (congrArg₂ (· * ·) (chi_pos rfl) (Fintype.prod_eq_single i fun j hj => prod_eq_one fun z hz => ?_)).trans ?_
    · exact (memberFactor_other hj ((hZ j z).1 hz) _ _).trans (chi_pos fun l _ => emb_ne y hj l)
    · rw [one_mul, hKB]
      exact prod_congr rfl fun z _ => memberFactor_self (hB i z) y y'
  have hsupp (i x y') (h : L x (emb a' i y') ≠ 0) : ∃ y, x = emb a i y := by
    have hf (j l) := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul h) j (mem_univ j)) _
      ((hZ j _).2 (ho j l))
    choose y hy using fun l => shown_of_memberFactor (hf i l) rfl
    refine ⟨y, (eq_emb_iff y).2 ⟨chi_ne_zero.1 (left_ne_zero_of_mul h), fun j l hj => ?_, hy⟩⟩
    exact chi_ne_zero.1 ((memberFactor_other hj (ho j l) x y').symm.trans_ne (hf j l)) l rfl
  refine Loc.of_basis (fun ω => emb a' ω.1) (fun ω => (a' ω.1).T ω.2) (blk_T a') hL (fun ω x => ?_)
    fun ω x y' h h' => ?_
  · by_cases hx : ∃ y, x = emb a ω.1 y
    · obtain ⟨y, rfl⟩ := hx
      simp only [hemb, ← hT]
      exact blk_T_emb a ω.1 ω.2 y
    · rw [not_not.1 (mt exists_emb hx)]
      exact (sum_eq_zero fun y' _ => by rw [not_not.1 (mt (hsupp _ x y') hx), zero_mul]).symm
  · obtain ⟨y, rfl⟩ := hsupp _ _ _ h'
    rw [tot_emb, tot_emb]
    exact hw _ _ y y' h (hemb _ y y' ▸ h')

theorem blk_img {a a' : ι → End A} (h : ∀ i, (a i).Img (a' i)) : (blk a).Img (blk a') :=
  Relation.ReflTransGen.lift blk (fun _ _ h => step_iff.2 ⟨blk_old_blk_of_forall fun i => (step_iff.1 (h i)).1,
    blk_loc (fun i => (step_iff.1 (h i)).1) fun i => (step_iff.1 (h i)).2⟩) _ _
    (reflTransGen_pi (r := fun _ => Step) (fun _ => Step.refl) h)

end AbcFoundations.Tiling.End
