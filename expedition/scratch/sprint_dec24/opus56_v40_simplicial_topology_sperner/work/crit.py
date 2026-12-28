import sys,itertools; sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v40_simplicial_topology_sperner/work')
from surf import S,edges,analyse,linkok
def flips(T):
    E={}
    for t in T:
        for e in itertools.combinations(t,2): E.setdefault(e,[]).append(t)
    for e,(a,b) in E.items():
        c,=set(a)-set(e); d,=set(b)-set(e)
        if tuple(sorted((c,d))) in E: continue
        yield frozenset((T-{a,b})|{tuple(sorted((e[0],c,d))),tuple(sorted((e[1],c,d)))})
want={(a,b) for a in(0,1,2) for b in (3,4,5)}-{(2,5)}
seen={frozenset(S['octa'])}; q=list(seen)
for T in q:
    if want<=set(edges(T)): print(sorted(T)); break
    for U in flips(T):
        if U not in seen: seen.add(U); q.append(U)
T5=sorted([(0,1,3),(0,2,3),(1,2,3),(0,1,4),(0,2,4),(1,2,4)])
def fmt(L,pre="    "):
    line=pre;out=[]
    for i,x in enumerate(L):
        p="("+", ".join(map(str,x))+")"+(", " if i<len(L)-1 else "]")
        if len(line+p)>98: out.append(line.rstrip()); line=pre
        line+=("[" if i==0 else "")+p
    out.append(line); return "\n".join(out)
o="/-! ## Both graphs are critical -/\n\n"
for n,T,doc in(('sphere5',T5,"The double pyramid over a triangle, a sphere on five vertices with every edge except `(3, 4)`."),('sphere6b',sorted(T),"A sphere on six vertices that carries `K₃,₃` without the edge `(2, 5)`.")):
    assert linkok(T); ori,sg=analyse(sorted(T)); assert ori
    V=sorted({x for t in T for x in t}); assert len(V)-len(edges(T))+len(T)==2
    o+=f"/-- {doc} -/\ndef {n} : ClosedSurface where\n  verts := {V}\n  edges :=\n{fmt(edges(T))}\n  tris :=\n{fmt(sorted(T))}\n  tets := []\n"
    for f in "verts_nodup edges_nodup edge_lt edge_left edge_right tris_nodup tets_nodup tri_lt tet_lt tri_faces tet_faces".split(): o+=f"  {f} := by decide +kernel\n"
    o+="  no_tets := rfl\n  two := by decide +kernel\n\n"
o+="""/-- Remove one edge from a graph and keep all vertices. -/
def Graph.deleteEdge (G : Graph) (e : Edge) : Graph where
  verts := G.verts
  edges := G.edges.erase e
  verts_nodup := G.verts_nodup
  edges_nodup := G.edges_nodup.erase e
  edge_lt := fun f hf => G.edge_lt f (List.mem_of_mem_erase hf)
  edge_left := fun f hf => G.edge_left f (List.mem_of_mem_erase hf)
  edge_right := fun f hf => G.edge_right f (List.mem_of_mem_erase hf)

/-- **One edge less and both graphs are planar.** All edges of `K₅` are alike, and so are all edges
of `K₃,₃`, so the removed edge stands for any of them. -/
theorem kuratowski_critical :
    (K5.deleteEdge (3, 4)).Planar ∧ (K33.deleteEdge (2, 5)).Planar := by
  have h5 : sphere5.toGraph.Planar := sphere5.planar_of_chi_two
    (connectedB_sound _ (by decide +kernel)) (by decide +kernel)
  have h6 : sphere6b.toGraph.Planar := sphere6b.planar_of_chi_two
    (connectedB_sound _ (by decide +kernel)) (by decide +kernel)
  exact ⟨h5.subgraph (by decide +kernel), h6.subgraph (by decide +kernel)⟩

"""
p='SimplicialTopology/Planarity.lean'; s=open(p).read()
s=s.replace("/-! ## Degrees, degeneracy and colourings -/",o+"/-! ## Degrees, degeneracy and colourings -/")
open(p,'w').write(s)
