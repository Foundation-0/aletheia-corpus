import Foundations.SimultaneousLimit

/-! Obtain a stationary condition whose samples capture the
specified starting condition and every sampled dense trace. -/
namespace UniversalDet.Foundations.Simultaneous
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda

def witnesses (M U E p : Z) := (CountableIn M U).sep fun a =>
  Captures M a p ∧ ∀ D ∈ a, D ∈ E → ∃ q ∈ D, Captures M a q

theorem witnesses_mem (m : ModelsZF M) (hu : U ∈ M) (he : E ∈ M) (hp : p ∈ M) :
    witnesses M U E p ∈ M := by
  have c : Expressible (fun W (v : Option (Fin 2) → Z) =>
    Captures W (v none) (v (some 0)) ∧ ∀ D ∈ v none, D ∈ v (some 1) →
      ∃ q ∈ D, Captures W (v none) q) := by
    unfold Captures Restricts
    firstOrder
  exact c.sep m (countable_in m hu) ![p,E] (by intro i; fin_cases i; exact hp; exact he)

theorem positive (m : ModelsZFC M) (unb : UnboundedSupercompacts M) (sk : SupercompactIn M κ)
    (hs : S ∈ M) (sub : S ⊆ rankIn M κ) (he : E ∈ M)
    (d : ∀ D ∈ E, D ⊆ space M κ) (r : ∀ D ∈ E, Useful M S D)
    (hu : U ∈ rankIn M κ) (t : U.IsTransitive) (u : S ⊆ U)
    (hp : pair Y A ∈ space M κ) (p : pair Y A ∈ S) (z : X ∈ S) (x : Y ∈ X) :
    Positive M U (witnesses M U E (pair Y A)) := by
  have k := Magidor.cut m.1 sk
  have hk := m.1.rank_mem sk.2.1.1
  have y := u p
  refine ⟨witnesses_mem m.1 (low hu) he (low (sub p)),
    by unfold witnesses; exact sep_subset,?_⟩
  intro C c
  obtain ⟨W,s,_⟩ := stage_exists m unb hk k hk
  have v := s.prepare.and s ((Poveda.restricts s).and s
    (s.supports.and s (informed s hs sub he r)))
  have extra := (s.maintain (s.sub hu) c).and s
    ((s.includes (s.sub (sub p))).and s (s.includes (s.sub (sub z))))
  obtain ⟨T,b,g⟩ := v.and s extra
  have l : Plan M κ W S E T := ⟨s,hs,sub,he,d,b,fun _ a => (g _ a).1⟩
  obtain ⟨i,j⟩ := positive_of_pair m.1 hp
  obtain ⟨a,ha,w⟩ := (j.lift m (low i) s.member (fun _ q => s.sub (Tower.inside m.1 sk i q))).meets
    _ b.toClosedUnbounded
  have f := (captures_iff m.1 hp).mpr ⟨(g _ ha).2.2.1,(pull_iff (b.domain ha)).mp w⟩
  obtain ⟨a',ha',e,ans⟩ := l.limit sk ha z (g _ ha).2.2.2
  have q := keep m.1 sk (g _ ha).1.2.2.1 e hp x f
  have tr : (a' ∩ U) ∩ U = a' ∩ U := trace_trace (fun _ k => k)
  have ca := (g _ ha').2.1
  refine ⟨_,ca,mem_sep.mpr ⟨c.domain ca,move_capture m.1 hp t y tr q,?_⟩⟩
  intro D hd de
  obtain ⟨q,hq,v⟩ := ans _ (mem_inter.mp hd).1 de
  exact ⟨_,hq,move_capture m.1 (d _ de hq) t (t _ (mem_inter.mp hd).2 hq) tr v⟩

end
end UniversalDet.Foundations.Simultaneous
