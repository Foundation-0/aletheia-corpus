import UniversalDet.LimitResponses
import UniversalDet.CollectNames

/-!
# Rank boundedness in a prefix extension

Restrict a ground table of positive membership decisions to a cone
forcing functionality of a name. Incompatible answers then define an
Answers table in the actual ground. Only this table, not the sequence
of values in the generic extension, needs to be transported upstairs.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Search.Code Forcing Iteration
variable {M N D P R X I G T p : Z} {π : Z → Z} {κ : Ord}

def cone (T R p : Z) : Z := filterPairs T (fun _ q => relates R q p)

theorem cone_mem (m : ModelsZF D) (ht : T ∈ D) (hr : R ∈ D) (hp : p ∈ D) :
    cone T R p ∈ D := by
  let v := ![R,p]
  have hv : InModel D v := by
    intro i
    fin_cases i
    · exact hr
    · exact hp
  let r : Fin 2 → Option (Option (Option (Fin 2))) := some ∘ some ∘ some
  obtain ⟨φ,hφ⟩ := Expressible.link none (r 1) (r 0)
  apply m.filter ht _ v hv φ
  intro x hx y hy z hz
  exact hφ D m.trans (fun _ => False) (bindVar y (bindVar x (bindVar z v)))
    (((hv.cons (m.trans _ ht hz)).cons hx).cons hy)

theorem decisions (b : Base D P R) (cnt : (D : Set Z).Countable) (gen : Generic D P R G)
    (hx : X ∈ D) (hi : I ∈ D) {f : Z} (hf : f ∈ extension D G) (unique : UniqueValues f) :
    ∃ F ∈ D, Answers F X I P R ∧
      ∀ x ∈ X, ∀ i ∈ I, pair x i ∈ f → ∃ p ∈ P, pair (pair x i) p ∈ F := by
  obtain ⟨τ,hτ,rfl⟩ := (eval_extension _ _ _).mp hf
  let v : Fin 1 → Z := fun _ => τ
  let φ := Form.uniqueValues (0 : Fin 1)
  have hv : InModel D v := fun _ => hτ
  have iff (g : Z) : Holds (extension D g) φ (val g ∘ v) ↔ UniqueValues (val g τ) :=
    Form.sat_unique (b.transitive g) _ _ _ ((eval_extension _ _ _).mpr ⟨τ,hτ,rfl⟩)
  obtain ⟨p,hp,force⟩ := (b.truth gen φ v hv).mp ((iff G).mpr unique)
  have hpd := b.point (gen.cond _ hp)
  let T := Forcing.table D P R p τ (prod X I)
  have hT : T ∈ D := table_mem b hpd hτ (b.model.product hx hi)
  have read (g : Z) (hg : Generic D P R g) (pg : p ∈ g) :
      TableFor P R g (prod X I) τ T :=
    reads b hg pg hτ (b.model.product hx hi)
  refine ⟨_,cone_mem b.model hT b.order.order hpd,?_,?_⟩
  · intro x hX i hI u hu e j hj v' hv' e' c
    obtain ⟨e,hup⟩ := pair_filterPairs.mp e
    obtain ⟨e',_⟩ := pair_filterPairs.mp e'
    obtain ⟨r,hr,r₁,r₂⟩ := c
    obtain ⟨g,hg,hgr⟩ := b.through cnt hr
    have gu := hg.upward _ hgr _ hu r₁
    have gv := hg.upward _ hgr _ hv' r₂
    have gp := hg.upward _ gu _ (gen.cond _ hp) hup
    have uniq := (iff g).mp (b.sound hg gp φ v hv force)
    have t := read g hg gp
    exact uniq ((t.truth _ (pair_mem_prod.mpr ⟨hX,hI⟩)).mpr ⟨u,gu,e⟩)
      ((t.truth _ (pair_mem_prod.mpr ⟨hX,hj⟩)).mpr ⟨v',gv,e'⟩)
  · intro x hX i hI h
    have hxi := pair_mem_prod.mpr ⟨hX,hI⟩
    have t := read G gen hp
    obtain ⟨u,hu,he⟩ := (t.truth _ hxi).mp h
    obtain ⟨r,hr,hru,hrp⟩ := gen.directed u hu p hp
    exact ⟨r,gen.cond _ hr,pair_filterPairs.mpr
      ⟨t.decreasing _ hxi u (gen.cond _ hu) r (gen.cond _ hr) hru he,hrp⟩⟩

/-- Boundedness of internal partial functions with bounded ground input. -/
def Regular (D V : Z) (κ : Ord) : Prop :=
  ∀ X ∈ rankIn D κ, ∀ f ∈ V, UniqueValues f →
    ∃ a < κ, ∀ x ∈ X, ∀ i < κ, pair x i.toZFSet ∈ f → i < a

theorem Map.regular (e : Map M N π)
    (hd : D ∈ M) (n : ModelsZF (π D)) (hk : κ.toZFSet ∈ D)
    (b : Base D P R) (gen : Generic D P R G)
    (o : RegularOrder (up π κ) (π P) (π R)) :
    Regular D (extension D G) κ := by
  intro X hx f hf uniq
  have ed := Iteration.restriction e.elem e.left e.right hd
  have hX := (rankIn_iff.mp hx).1
  have small : (π X).rank < up π κ := by
    have he := Iteration.map_rankIn ed b.model n.trans hk
    have h := (ed.mem hX (b.model.rank_mem hk)).mp hx
    rw [he] at h
    exact (rankIn_iff.mp h).2
  have cnt : (D : Set Z).Countable := e.count.mono fun _ h => e.left _ hd h
  obtain ⟨F,hF,ans,hit⟩ := decisions b cnt gen hX hk hf uniq
  obtain ⟨u,hu,k⟩ := e.bound_answers (e.left _ hd hF) (e.left _ hd hX) (e.left _ hd hk)
    (e.left _ hd b.order.conditions) (e.left _ hd b.order.order) o small ans
  obtain ⟨a,ha,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
  refine ⟨a,ha,?_⟩
  intro x h i hi hp
  have hi' := Ordinal.toZFSet_mem_toZFSet_iff.mpr hi
  obtain ⟨p,hp',e'⟩ := hit x h _ hi' hp
  exact Ordinal.toZFSet_mem_toZFSet_iff.mp (k _ h _ hi' p hp' e')

end
end UniversalDet.Limit
