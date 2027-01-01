import Literature.HeightTape
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Heights
variable {h l n p q r u v c d e T : Z}


theorem safe_mem (w : omegaZ ∈ K) (y : Z) : safe K y ∈ K := by
  unfold safe
  split
  · assumption
  · exact w

theorem pack (m : ModelsZF D) (k : OmegaOne D K) (d : x ∈ D) (e : y ∈ D)
    (r : R ∈ D) (p : a ∈ K) (q : j ∈ omegaZ) (f : F ∈ D)
    (g : Ranks D x a (ev F)) (s : Simulation D x y R) :
    ∃ t ∈ sequences D K, boundAt D t = a ∧ rootAt D t = j ∧
      Ranks D x a (levelAt D t) ∧
      ∀ i ∈ omegaZ, ∀ u ∈ omegaZ, replyAt D t i u = move D x y R i u := by
  let b := fun n => safe K (tape D x y R a j F n)
  let t := graphOn omegaZ b
  have z := natZ_in_omega 0
  have o := natZ_in_omega 1
  have c := natZ_in_omega 2
  have h := uncountable m k
  have l := k.ord.mem_trans q h
  have w := tape_fn m k.old d e r (m.trans _ k.old p) (m.trans _ m.omega_mem q) f
  have val (i) (u : i ∈ omegaZ) (v : Node D x i) : levelAt D t i = ev F i := by
    have y' := k.ord.mem_trans (g _ u v).1 p
    simp [levelAt,t,b,ev_graph (num_mem m o u),tape,safe,(decodes m o u).1,
      (decodes m o u).2,natZ_inj,y']
  refine ⟨t,Fusion.Labels.stream.mpr ⟨graph_mem m m.omega_mem w, graph_fn fun _ _ => safe_mem h _⟩,
    ?_,?_,?_,?_⟩
  · simp [boundAt,t,b,ev_graph (num_mem m z z),tape,safe,(decodes m z z).1,
      (decodes m z z).2,p]
  · simp [rootAt,t,b,ev_graph (num_mem m z o),tape,safe,(decodes m z o).1,
      (decodes m z o).2,natZ_inj,l]
  · intro i u v
    rw [val _ u v]
    exact ⟨(g _ u v).1,fun _ s' d' => by rw [val _ s' d'.1]; exact (g _ u v).2 _ s' d'⟩
  · intro i u v v'
    have b' := num_mem m u v'
    have l' : move D x y R i v ∈ K := by
      by_cases a' : pair i v ∈ R
      · exact k.ord.mem_trans ((answer_valid u v' s).1.mpr a') h
      · simp [move,a',h]
    simp [replyAt,t,b,ev_graph (num_mem m c b'),tape,safe,(decodes m c b').1,
      (decodes m c b').2,(decodes m u v').1,(decodes m u v').2,natZ_inj,l']

theorem complete (m : ModelsZF D) (k : OmegaOne D K) (d : x ∈ D) (e : y ∈ D)
    (lt : height D K x ∈ height D K y) : ∃ t ∈ sequences D K, Valid D K x y t := by
  have p := height_le k.ord lt
  obtain ⟨F,f,g⟩ := bound k.ord p
  obtain ⟨j,q,n,a⟩ := starts m k d e lt
  obtain ⟨t,l,b,u,c,z⟩ := pack m k d e (pool_old m d e) p q f g pool_sim
  have iff (i) (s : i ∈ omegaZ) (v) (w : v ∈ omegaZ) :
      pair i v ∈ relation D t ↔ pair i v ∈ pool D x y := by
    rw [active s w,z _ s _ w]
    exact (answer_valid s w pool_sim).1
  refine ⟨t,l,?_⟩
  unfold Valid
  rw [b,u]
  refine ⟨p,c,⟨q,n,fun _ h b' => (iff _ h _ q).mpr (a _ h b')⟩,?_⟩
  intro i s v w h
  rw [z _ s _ w] at h ⊢
  have t' := answer_valid (x := x) (y := y) (D := D) s w pool_sim
  obtain ⟨i',l'⟩ := t'.2 (t'.1.mp h)
  exact ⟨i',fun _ d' e' => (iff _ d' _ h).mpr (l' _ d' e')⟩

end Heights
end
end UniversalDet.Literature
