import Continuum.RankGraphs
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {E₀ : Expanded} {L₀ : Language}
local notation "J₀" => E₀.carrier
local notation "K₀" => world V J₀ I
open CanonicalContinuum.Definition
variable {π : Z → Prop} {n : ℕ} {C : Z}
variable {C₁ C₂ D₁ D₂ q₁ q₂ c d e f g h w : Z}
local notation "Y₀" => lists V I X
variable {σ : Z → Z} {Δ : UniversalDet.Ord → Z} {θ : UniversalDet.Ord}
local notation "src" => rankIn V η
local notation "tgt" => rankIn V ν

variable {Ω : Cardinal.{0}}
local notation "V₀" => vonNeumann Ω.ord
open UniversalDet.Limit

theorem flat_tower (s : Stage Ω K) (lim : Order.IsSuccLimit Ω.ord) :
    Tower Ω.ord (fun _ => K) (fun _ => 0) := by
  refine ⟨lim,fun _ _ => s.same,fun _ _ => lim.pos,?_⟩
  intro a _
  refine ⟨rfl,fun _ _ _ _ _ z => z,fun _ _ => s.model,?_,?_⟩
  · intro b _ l x
    exact ⟨fun z _ _ => z,fun h => h 0 l.pos⟩
  intro t _
  exact ⟨fun _ z => (not_lt_of_ge bot_le z).elim,K,fun _ z => z,fun _ h _ _ => h⟩

/-- The tall ambient structures can name an arbitrary countable collection
of extra sets. The list of rank links is included before taking the hull. -/
theorem outer_copy (v : Vopenka Ω) {A : Set Z} (a : A.Countable) :
    ∃ (M N : Z) (σ : Z → Z) (V : Z), Limit.Map M N σ ∧ V ∈ M ∧ σ V = V₀ ∧
      ModelsZFC V ∧ (V : Set Z).Countable ∧ UnboundedExtendibles V ∧
      ∀ x ∈ A, Limit.Named M σ x := by
  have t := flat_tower (base_stage v.1) (Cardinal.isSuccLimit_ord v.1.aleph0_lt.le)
  obtain ⟨_,h⟩ := Exterior.initial (E := fun _ => V₀) v rfl
  obtain ⟨L,l⟩ := h.ladders t.lim.pos
  obtain ⟨M,N,σ,θ,D,d,T,c,n,_⟩ := countable_tower t ((ladderNames_countable L).union a)
    (fun _ _ => False)
  exact ⟨M,N,σ,D 0,c.toMap,c.inside _ c.limit.pos,c.origin,Exterior.zfc c v rfl,
    c.stage_count c.limit.pos,
    Exterior.unbounded c.collapsed (Exterior.descend c L l (fun _ i => n _ (Or.inl i))),
    fun _ i => n _ (Or.inr i)⟩

theorem pull_defined (e : Limit.Map M N σ) (a : V ∈ M) {φ : Limit.Rule}
    (h : Limit.Named M σ X) (s : X ⊆ σ V) (r : ∀ x ∈ σ V, Holds (σ V) φ (fun _ => x) ↔ x ∈ X)
    (t : J ⊆ V) (q : ∀ x ∈ V, Holds V φ (fun _ => x) ↔ x ∈ J) : J ∈ M ∧ σ J = X := by
  obtain ⟨Y,y,rfl⟩ := h
  have p : Expressible (fun _ (v : Fin 2 → Z) =>
      ∀ x ∈ v 0, Holds (v 0) φ (fun _ => x) ↔ x ∈ v 1) := by
    apply Expressible.boundedAll
    apply Expressible.iff
    · apply Limit.expresses_rule
    · apply Expressible.member
  have z : ∀ x ∈ V, Holds V φ (fun _ => x) ↔ x ∈ Y :=
    (p.transfer e.elem e.left e.right ![V,Y] (by intro i; fin_cases i; exact a; exact y)).mpr r
  have d := (e.subset y a).mpr s
  have eq : J = Y := ZFSet.ext fun x => ⟨fun i => (z _ (t i)).mp ((q _ (t i)).mpr i),
    fun i => (q _ (d i)).mp ((z _ (d i)).mpr i)⟩
  exact ⟨eq.symm ▸ y,congrArg σ eq⟩

theorem ascend_approximation (e : Limit.Map M N σ) (a : V ∈ M) (j : J ∈ M)
    (m : ModelsZF J) (d : δ.toZFSet ∈ J) (p : Approx.Property V J δ) :
    ModelsZF (σ J) ∧ ∃ b : UniversalDet.Ord, b.toZFSet ∈ σ J ∧ Approx.Property (σ V) (σ J) b := by
  have f : Expressible (fun _ (v : Fin 1 → Z) => ∀ x ∈ v 0, ∀ y ∈ x, y ∈ v 0) := by firstOrder
  have tr : (σ J).IsTransitive :=
    (f.transfer e.elem e.left e.right (fun _ => J) (fun _ => j)).mp
      (fun _ i _ k => m.trans _ i k)
  have z := (Iteration.restriction e.elem e.left e.right j).zf_up m tr
    (e.fix ▸ (e.elem.mem e.omega j).mp m.omega_mem)
  have b := e.left _ j d
  exact ⟨z,Limit.up σ δ,e.ord b ▸ (e.elem.mem b j).mp d,
    (Limit.Test.transfer e.elem e.left e.right a j b (e.ord b) m z d).mp p⟩

theorem original_approximation (v : Vopenka Ω) :
    ModelsZF (Berkeley.N V₀).carrier ∧
    ∃ d : UniversalDet.Ord, d.toZFSet ∈ (Berkeley.N V₀).carrier ∧
      Approx.Property V₀ (Berkeley.N V₀).carrier d := by
  obtain ⟨M,N,σ,V,e,a,f,m,c,u,h⟩ := outer_copy v (Set.countable_singleton (Berkeley.N V₀).carrier)
  have z := Berkeley.describes (base_zf v.1)
  have y := Berkeley.describes m.1
  obtain ⟨j,r⟩ := pull_defined e a (φ := Berkeley.language.inside)
    (h _ rfl) (by rw [f]; exact z.sub) (by rw [f]; exact z.inside) y.sub y.inside
  obtain ⟨w,d,k,p⟩ := berkeley_input m c u
  have l := ascend_approximation e a j w k p
  rwa [f,r] at l
end
end CanonicalContinuum.Long
