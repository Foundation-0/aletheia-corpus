import V3Invariant.Capture
import V3Reflection.World
import Continuum.OwnInaccessible
import Cutoffs.Order
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}

abbrev Elem := Elementary (fun _ => False)
abbrev Hod (M A : Z) := Fixed (J M) A

theorem fixed_empty (m : ModelsZF M) : Fixed M ∅ = HOD M := by
  rw [← Parameters.hod m]
  refine ZFSet.ext fun x=>⟨?_,fun h=>Labels.mono m (fun _ p=>(notMem_empty _ p).elim) h⟩
  intro a
  obtain ⟨B,h,b,e,f⟩ := (Parameters.hereditary_iff m).mp a
  refine (Parameters.hereditary_iff m).mpr ⟨_,h,b,e,fun _ t=>(f _ t).compose ?_⟩
  rintro _ i (o|r)
  · exact parameter i (.inl o)
  obtain rfl := mem_singleton.mp r
  exact parameter m.empty (.inl (by simp))

theorem Situation.hod (d : Situation M) (a : A ∈ J M) : ModelsZFC (Hod M A) :=
  V3Reflection.fixedZFC d.inner.zf a

theorem Situation.ord (d : Situation M) (h : x ∈ M) (o : x.IsOrdinal) :
    x ∈ Hod M A := Parameters.ord_mem d.inner.zf (d.inner.ordinals _ h o) o

theorem hod_sub (M A : Z) : Hod M A ⊆ M :=
  fun _ i=>Berkeley.sub M (Parameters.sub i)

theorem pointwise {F G : Z → (ι → Z) → Prop} (c : Expressible F)
    (h : ∀ M v, F M v ↔ G M v) : Expressible G := by
  obtain ⟨p,d⟩ := c
  exact ⟨p,fun _ t _ v i=>(d _ t _ v i).trans (h _ _)⟩

theorem relative {P : Z → Z → Z → Prop}
    (c : ∀ {ι : Type} (a x : ι), Expressible (fun M v=> P M (v a) (v x)))
    (φ : Form ι) (a : τ) (r : ι → τ) :
    Expressible (fun M (v : τ → Z)=> Holds (M.sep (P M (v a))) φ (v ∘ r)) := by
  induction φ generalizing τ with
  | eq i j => exact pure_expr (.eq i j) r
  | mem i j => exact pure_expr (.mem i j) r
  | pred i => exact pure_expr (.pred i) r
  | neg _ ih => exact (ih a r).neg
  | conj _ _ ih jh => exact (ih a r).conj (jh a r)
  | ex q ih =>
    have u : Expressible (fun M (v : τ → Z) =>
        ∃ x ∈ M, P M (v a) x ∧ Holds (M.sep (P M (v a))) q (bindVar x (v ∘ r))) := by
      apply Expressible.bound
      apply Expressible.conj (c _ _)
      apply pointwise (ih (some a) (Option.map r))
      intro M v
      have k : v ∘ Option.map r = bindVar (v none) (v ∘ some ∘ r) := by
        funext i
        cases i <;> rfl
      rw [k]
      rfl
    apply pointwise u
    intro M v
    unfold Holds
    rw [Form.sat]
    simp only [mem_sep,and_assoc]

theorem restrict_def {P : Z → Z → Z → Prop}
    (c : ∀ {ι : Type} (a x : ι), Expressible (fun M v=> P M (v a) (v x)))
    (m : M.IsTransitive) (v : V.IsTransitive)
    (e : Elem M V j) (a : A ∈ M) :
    Elem (M.sep (P M A)) (V.sep (P V (j A))) j := by
  constructor
  · intro x h
    obtain ⟨i,k⟩ := mem_sep.mp h
    exact mem_sep.mpr ⟨e.maps i,((c 0 1).transfer e m v (![A,x] : Fin 2 → Z)
      (by intro l; fin_cases l; exact a; exact i)).mp k⟩
  intro n φ z h
  let f : Fin (n+1) → Z := Fin.cases A z
  have i : InModel M f := Fin.cases a (fun i=>(mem_sep.mp (h i)).1)
  have b := (relative (@c) φ (0 : Fin (n+1)) Fin.succ).transfer e m v f i
  have y : f ∘ Fin.succ = z := funext fun _=>Fin.cases_succ _
  have w : (j ∘ f) ∘ Fin.succ = j ∘ z := by rw [Function.comp_assoc,y]
  rw [w,y] at b
  exact b

theorem singleton_image (m : ModelsZF M) (v : ModelsZF V) (e : Elem M V j) (a : A ∈ M) :
    j {A} = {j A} := by
  have c : Expressible (fun _ (r : Fin 2 → Z)=> r 0 ∈ r 1 ∧ ∀ x ∈ r 1, x = r 0) := by firstOrder
  have b : j A ∈ j {A} ∧ ∀ x ∈ j {A}, x = j A :=
    (c.transfer e m.trans v.trans ![A,{A}] (by intro i; fin_cases i; exact a; exact m.sing a)).mp
      ⟨mem_singleton.mpr rfl,fun _ h=>mem_singleton.mp h⟩
  exact ZFSet.ext fun _=>⟨fun h=>mem_singleton.mpr (b.2 _ h),
    fun h=>(mem_singleton.mp h).symm ▸ b.1⟩

theorem fixed_restrict (m : ModelsZF M) (v : ModelsZF V) (e : Elem M V j) (a : A ∈ M) :
    Elem (Fixed M A) (Fixed V (j A)) j := by
  have b := restrict_def (@Parameters.code) m.trans v.trans e (m.sing a)
  rw [singleton_image m v e a] at b
  exact b

theorem j_restrict (m : ModelsZF M) (i : Image M) (v : ModelsZF i.target) :
    Elem (J M) (J i.target) i.map := by
  have h := expanded_map (i := i) (describes m) (describes v)
  exact ⟨h.1,fun n p u l=>
    (erase_eq p (J M) (N M).predicate u).symm.trans
      ((h.2 n (erase p) u l).trans (erase_eq p (J i.target) (N i.target).predicate (i.map ∘ u)))⟩

end
end V3Invariant
