import UniversalDet.ForceReplacement
/-!
# Set forcing preserves ZF on the actual transitive carriers

For Power Set, a name for a subset of the interpretation of τ may be
replaced by a subset of the product of the subname bound and the order.
-/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Iteration Search.Code
variable {M P R L g t X Y : Z} {α : Type}

namespace Base
variable (b : Base M P R) (gen : Generic M P R g)
include b gen

theorem collected [Fintype α] (hl : L ∈ M)
    {T : Z → Env (Option α) → Prop} (h : Expressible T)
    (v : Env α) (hv : InModel (extension M g) v)
    (bounded : ∀ z ∈ Y, ∃ a ∈ L, val g a = z)
    (test : ∀ z ∈ extension M g, z ∈ Y ↔ T (extension M g) (bindVar z v)) :
    Y ∈ extension M g := by
  obtain ⟨a,ha,_,e⟩ := b.collect gen hl h v hv bounded test
  exact (eval_extension _ _ _).mpr ⟨a,ha,e⟩

theorem separation : Separates (extension M g) := by
  intro n φ v hv X hx
  obtain ⟨t,ht,e⟩ := (eval_extension _ _ _).mp hx
  have h : Expressible (fun W (w : Two (Fin n) → Z) =>
      w none ∈ w (some none) ∧ Holds W φ (bindVar (w none) (w ∘ some ∘ some))) :=
    (Expressible.member _ _).conj (Limit.Down.code_one φ (some ∘ some) none)
  exact b.collected gen (coords_mem b.model ht) h _ (hv.cons hx)
    (fun z hz => value_bound e z (mem_sep.mp hz).1) (fun _ _ => mem_sep)

theorem shrink (ht : t ∈ M) (hy : Y ∈ extension M g) (h : Y ⊆ val g t) :
    ∃ a ∈ M, a ⊆ prod (coords t) P ∧ val g a = Y :=
  b.collect gen (coords_mem b.model ht) (Expressible.member none (some 0))
    (fun _ : Fin 1 => Y) (fun _ => hy) (fun x hx => value_bound rfl x (h hx))
    (fun _ _ => Iff.rfl)

theorem power (hx : X ∈ extension M g) :
    X.powerset ∩ extension M g ∈ extension M g := by
  obtain ⟨t,ht,rfl⟩ := (eval_extension _ _ _).mp hx
  have bound := b.model.power _ (b.model.product (coords_mem b.model ht) b.order.conditions)
  have k : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∀ z ∈ v none, z ∈ v (some 0)) := by firstOrder
  apply b.collected gen bound k (fun _ => val g t) (fun _ => hx)
  · intro y hy
    obtain ⟨sub,hw⟩ := mem_inter.mp hy
    obtain ⟨a,ha,h,e⟩ := b.shrink gen ht hw (mem_powerset.mp sub)
    exact ⟨a,mem_inter.mpr ⟨mem_powerset.mpr h,ha⟩,e⟩
  · intro z hz
    rw [mem_inter,and_iff_left hz,mem_powerset]
    exact ⟨fun h _ hz => h hz,fun h _ hz => h _ hz⟩

theorem pairing (hx : X ∈ extension M g) (hy : Y ∈ extension M g) :
    ({X,Y} : Z) ∈ extension M g := by
  obtain ⟨t,ht,rfl⟩ := (eval_extension _ _ _).mp hx
  obtain ⟨u,hu,rfl⟩ := (eval_extension _ _ _).mp hy
  have h : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      v none = v (some 0) ∨ v none = v (some 1)) := by firstOrder
  apply b.collected gen (b.model.pair _ ht _ hu) h ![val g t,val g u]
    (by intro i; fin_cases i; exact hx; exact hy) _ (fun _ _ => mem_pair)
  intro z hz
  rcases mem_pair.mp hz with eq|eq
  · exact ⟨t,mem_pair.mpr (.inl rfl),eq.symm⟩
  · exact ⟨u,mem_pair.mpr (.inr rfl),eq.symm⟩

theorem unions (hx : X ∈ extension M g) : ⋃₀ X ∈ extension M g := by
  obtain ⟨t,ht,rfl⟩ := (eval_extension _ _ _).mp hx
  have h : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∃ y ∈ v (some 0), v none ∈ y) := by firstOrder
  have l := coords_mem b.model (b.model.union _ (coords_mem b.model ht))
  apply b.collected gen l h (fun _ => val g t) (fun _ => hx) _ (fun _ _ => mem_sUnion)
  intro z hz
  obtain ⟨y,hy,hz⟩ := mem_sUnion.mp hz
  obtain ⟨u,hu,rfl⟩ := value_bound (g := g) (t := t) rfl y hy
  obtain ⟨a,p,_,k,rfl⟩ := mem_val.mp hz
  exact ⟨a,(components (mem_sUnion_of_mem k hu)).1,rfl⟩

theorem zf : ModelsZF (extension M g) :=
  ⟨b.transitive g,b.ground gen b.model.empty,
    fun _ hx _ hy => b.pairing gen hx hy,
    fun _ hx => b.unions gen hx,fun _ hx => b.power gen hx,
    b.ground gen b.model.infinity,b.separation gen,b.replacement gen⟩

theorem generic_mem : g ∈ extension M g := by
  obtain ⟨p,hp⟩ := gen.nonempty
  have hm := b.point (gen.cond _ hp)
  let name := ZFSet.range fun q : P => pair (check p q.val) q.val
  have h : Expressible (fun W (w : Two (Fin 1) → Z) =>
      ∃ y ∈ W, Trace Collects W (w (some (some 0))) (w (some none)) y ∧
      w none = pair y (w (some none))) := by
    apply Expressible.bound
    apply Expressible.conj
    · apply trace_code collects_code
    · apply Expressible.ordered
  have hn : name ∈ M := by
    apply image_in b.model b.order.conditions (fun _ => p) (fun _ => hm) h
      (fun q => pair (check p q) q)
      (fun q hq => b.model.ordered (check_mem b.model hm (b.point hq)) (b.point hq))
    intro q hq y _
    constructor
    · rintro ⟨a,ha,k,e⟩
      have l := (check_iff b.model hm (b.point hq) ha).mp k
      exact (congrArg (fun x => pair x q) l.symm).trans e.symm
    · intro eq
      obtain ⟨k,l⟩ := (check_recursive b.model hm).total (b.point hq)
      exact ⟨_,k,l,eq.symm⟩
  apply (eval_extension _ _ _).mpr
  refine ⟨name,hn,?_⟩
  ext z
  rw [mem_val]
  constructor
  · rintro ⟨u,q,hq,e,rfl⟩
    obtain ⟨a,k⟩ := mem_range.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp k
    rwa [val_check hp]
  · intro hz
    exact ⟨_,z,hz,mem_range.mpr ⟨⟨z,gen.cond _ hz⟩,rfl⟩,val_check hp z⟩

theorem prefixExtension : PrefixExtension M g (extension M g) :=
  ⟨b.zf gen,b.ground gen,b.generic_mem gen,eval_extension _ _⟩
end Base
end
end UniversalDet.Forcing
