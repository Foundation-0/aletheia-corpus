import V3Main.OrderCode
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open CanonicalContinuum.Arithmetic CanonicalContinuum.Matrix CanonicalContinuum.Labels
open V3Reflection UniversalDet.OrdinalDefinition
variable {T Y c : Z}
open UniversalDet.Search.Code.Small CanonicalContinuum.Long
variable {L E U V q₀ : Z}
local notation "w₀" => omegaZ

open Tracks

theorem widen (a : R ⊆ K) (u : IsFunc w₀ R x) : IsFunc w₀ K x := by
  refine ⟨?_,u.2⟩
  intro p h
  obtain ⟨i,l,y,r,rfl⟩ := mem_prod.mp (u.1 h)
  exact pair_mem_prod.mpr ⟨l,a r⟩

theorem range_in (m : ModelsZF M) (k : K ∈ M) (l : L ⊆ K) (e : E ∈ M)
    (q : Approx.Surjects w₀ L E) : L ∈ M := by
  have p : L = K.sep (fun a => ∃ i ∈ w₀, pair i a ∈ E) := by
    ext a
    exact ⟨fun h => mem_sep.mpr ⟨l h,q.2 _ h⟩,fun h => by
      obtain ⟨_,_,_,v⟩ := mem_sep.mp h
      exact (pair_mem_prod.mp (q.1.1 v)).2⟩
  rw [p]
  have t : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ i ∈ v (some 0), pair i (v none) ∈ v (some 1)) := by firstOrder
  exact t.sep m k ![w₀,E] (by intro i; fin_cases i; exact m.omega_mem; exact e)

theorem in_relative (m : ModelsZF M) (l : L ∈ M) (o : ∀ a ∈ L, a.IsOrdinal)
    (e : E ∈ M) (q : Approx.Surjects w₀ L E) (i : x ∈ V3Reflection.reals M)
    (c : Referee.Chart M w₀ F) (p : Computes x (code M L F E)) :
    E ∈ Fixed M (pair L x) ∧ L ∈ Fixed M (pair L x) ∧ x ∈ Fixed M (pair L x) := by
  obtain ⟨a,u⟩ := word.mp i
  have h := m.ordered l a
  have t := fixedZF m h
  obtain ⟨ld,xd⟩ := Labels.components m (own h)
  have hl : L ∈ Fixed M (pair L x) :=
    Parameters.introduce m (m.sing h) ld (fun b hb => Parameters.ord_mem m (m.trans _ l hb) (o _ hb))
  have hx : x ∈ Fixed M (pair L x) := (graph_iff m h m.omega_mem (isOrdinal_toZFSet Ω₀) u).mpr xd
  have d := computed_mem t hx p
  obtain ⟨G,g,gg⟩ := Referee.chart_exists t (Branches.omega_card t) le_rfl
  obtain rfl := Referee.chart_agree m t m.omega_mem t.omega_mem c gg
  have expr : Expressible (fun M (v : Option (Fin 5) → Z) =>
      matchesData M (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4)) (v none)) := by
    unfold matchesData orderData; firstOrder
  have src := coding m c q
  have defE : Def M (Params {pair L x}) E := by
    apply Def.by_unique m e expr ![w₀,L,F,code M L F E,natZ 1]
    · intro j; apply Parameters.definable m
      fin_cases j
      · exact t.omega_mem
      · exact hl
      · exact g
      · exact d
      · exact natZ_mem t _
    · intro B _
      exact ⟨fun b => data_unique o b src,by rintro rfl; exact src⟩
  exact ⟨Parameters.introduce m (m.sing h) defE
    (fun _ j => t.trans _ (t.product t.omega_mem hl) (q.1.1 j)),hl,hx⟩

/-- Exact positions and equality of relative HOD. A surjection onto L suffices.
    The code records the pullback order on the interleaving of z and E. -/
theorem extraction {P₀ : Z → Prop} (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal)
    (l : L ∈ M) (b : L ⊆ K) (w : w₀ ⊆ L) (e : E ∈ M) (onto : Approx.Surjects w₀ L E)
    (a : z ∈ sequences M L)
    (cone : V3Reflection.Cone M (fun x => P₀ (Fixed M (pair L x)))) :
    ∃ x ∈ V3Reflection.reals M, ∃ y ∈ sequences M K,
      (∀ n t, pair (natZ (2*n)) t ∈ y ↔ pair (natZ n) t ∈ z) ∧
      (∀ n t, pair (natZ (4*n+1)) t ∈ y ↔ pair (natZ n) t ∈ E) ∧
      (∀ n t, pair (natZ (4*n+3)) t ∈ y ↔ pair (natZ n) t ∈ x) ∧
      Fixed M y = Fixed M (pair L x) ∧ rows M z ⊆ rows M y ∧ P₀ (Fixed M y) := by
  obtain ⟨j,g⟩ := word.mp a
  have h := weave_mem m l j e
  have q : Approx.Surjects w₀ L (weave L z E) := by
    refine ⟨weave_graph g onto.1,?_⟩
    intro v hv
    obtain ⟨i,hi,t⟩ := onto.2 _ hv
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    exact ⟨_,natZ_in_omega _,(weave_at g onto.1 .second n _).mpr t⟩
  obtain ⟨F,f,c⟩ := Referee.chart_exists m (Branches.omega_card m) le_rfl
  obtain ⟨base,i,all⟩ := cone
  obtain ⟨x,rx,p,cp⟩ := V3Reflection.join m i (code_mem m l f h)
  obtain ⟨d,hl,hx⟩ := in_relative m l (fun _ t => o.mem (b t)) h q rx c cp
  obtain ⟨u,r⟩ := word.mp rx
  have x₁ := widen (show w₀ ⊆ K from fun _ v => b (w v)) r
  have e₁ := widen b onto.1
  have z₁ := widen b g
  have e₂ := weave_graph e₁ x₁
  let y := weave K z (weave K E x)
  have y₁ : y ∈ sequences M K :=
    word.mpr ⟨weave_mem m k j (weave_mem m k e u),weave_graph z₁ e₂⟩
  have self := (word.mp (generator m k o y₁)).1
  have ty := fixedZF m (word.mp y₁).1
  have ky : K ∈ Fixed M y := Parameters.ord_mem m k o
  obtain ⟨zy,dy⟩ := unweave ty ky z₁ e₂ self
  obtain ⟨ey,xy⟩ := unweave ty ky e₁ x₁ dy
  have lower := V3Reflection.mono m (Parameters.definable m (ty.ordered (range_in ty ky b ey onto) xy))
  have other := fixedZF m (m.ordered l u)
  obtain ⟨z',e'⟩ := unweave other hl g onto.1 d
  have ko : K ∈ Fixed M (pair L x) := Parameters.ord_mem m k o
  have y' : y ∈ Fixed M (pair L x) := weave_mem other ko z' (weave_mem other ko e' hx)
  have eq : Fixed M y = Fixed M (pair L x) :=
    by ext v; exact ⟨fun h => V3Reflection.mono m (Parameters.definable m y') h,fun h => lower h⟩
  refine ⟨x,rx,y,y₁,weave_at z₁ e₂ .first,?_,?_,eq,?_,eq.symm ▸ all x rx p⟩
  · intro n t
    rw [show 4*n+1 = playerIndex .second (playerIndex .first n) by simp only [playerIndex]; omega]
    exact (weave_at z₁ e₂ .second _ _).trans (weave_at e₁ x₁ .first _ _)
  · intro n t
    rw [show 4*n+3 = playerIndex .second (playerIndex .second n) by simp only [playerIndex]; omega]
    exact (weave_at z₁ e₂ .second _ _).trans (weave_at e₁ x₁ .second _ _)
  · intro v hv
    obtain ⟨s,t⟩ := word.mp hv
    exact word.mpr ⟨V3Reflection.mono m (Parameters.definable m zy) s,t⟩

end
end V3Main
