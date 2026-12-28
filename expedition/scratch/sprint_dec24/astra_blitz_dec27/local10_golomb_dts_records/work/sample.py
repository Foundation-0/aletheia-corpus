def render(g,n,m,a,b):
    from collections import Counter
    ds = Counter(y-x for x in a for y in a if x<y)
    if len(a)!=n or max(ds.values()) != g or a[-1]!=m or m>=b: raise ValueError(a)
    d=min(x for x in ds if ds[x]==g)
    mem='.tail _ ('*(n-1)+'.head _'+')'*(n-1)
    key=f'{g}_{n}'
    return f"""
def a{key} : List Nat := {a}

theorem bound{key} : Ruler {g} {n} {m} a{key} ∧ {m} < {b} := by
  have hm : ∀ x ∈ a{key}, x ≤ {m} := by decide
  refine ⟨⟨rfl, by decide, .head _, {mem}, hm, ?_, ⟨{d}, by decide, by decide⟩⟩, by decide⟩
  exact cover {sum(1<<x for x in a)} hm (by decide +kernel) (by decide +kernel)

#print axioms bound{key}
"""
if __name__=='__main__':print(render(3,23,132,[0,1,2,9,16,20,23,26,36,41,53,62,67,84,90,96,100,108,119,127,128,130,132],144))
