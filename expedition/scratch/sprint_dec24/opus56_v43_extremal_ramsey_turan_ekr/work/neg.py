import subprocess,re,os
items=[
("The Turán graph `T(5, 2)` has seven edges.","","theorem false1 : degSum 5 (fun i j => i % 2 != j % 2) = 2 * 7 := by decide +kernel"),
("The differences of the graph on 13 vertices are non-squares.","","theorem false2 : ∀ d : Fin 13, d.1 ∈ [1, 5, 8, 12] → ¬ ∃ z : Fin 13, z.1 * z.1 % 13 = d.1 := by\n  decide +kernel"),
("The six-cycle shows `R(3, 3) > 6`.","","theorem false3 : avoids 6 (circ 6 [1]) 3 3 = true := by decide +kernel"),
("The Paley graph has no triangle.","","theorem false4 : avoids 17 (circ 17 [1, 2, 4, 8]) 3 4 = true := by decide +kernel"),
("The two-colouring of `1, …, 4` extends to `5`.","","theorem false5 : sumFreeB 5 2 (colourOf [0, 1, 1, 0, 1]) = true := by decide +kernel"),
("The four-cycle passes as a graph without `C_4`.","","theorem false6 : check ⟨3, [[4, 4], [10, 5, 10, 5]]⟩ = .ok := by decide +kernel"),
("Seven lines of the Fano plane leave one pair of points uncovered.","","theorem false7 : check ⟨4, [[7, 7, 1], [11, 22, 44, 88, 49, 98, 69]]⟩ = .ok := by decide +kernel"),
("The Erdős-Ko-Rado bound holds for `n = 5` and `k = 3`.","","theorem false8 {F : (Fin 5 → Prop) → Prop} (hF : Intersecting 3 F) : card F ≤ choose 4 2 :=\n  erdos_ko_rado (by decide) (by decide) hF"),
("The recursion for Ramsey numbers holds for `s = t = 1`.","","theorem false9 : ramsey 1 1 ≤ ramsey 0 1 + ramsey 1 0 := ramsey_step (by decide) (by decide) (by decide)"),
("Soundness gives nothing for a refused certificate.","","theorem false10 : Valid ⟨6, [[5, 3, 2], [18, 5, 10, 20, 9]]⟩ := check_sound _ (by decide +kernel)"),
]
head='''import ExtremalRamsey

/-!
# Negative controls

Each block states something false or uses a theorem outside its hypotheses. `#guard_msgs` compares
the error with the recorded one, so this file elaborates without output exactly when Lean refuses
all of them. The last two blocks are true statements of the same form.
-/

open ExtremalRamsey

'''
tail='''-- The five-cycle certificate for `R(3, 3) > 5` is accepted.
#guard_msgs in
theorem true1 : check ⟨6, [[5, 3, 3], [18, 5, 10, 20, 9]]⟩ = .ok := by decide +kernel

-- The Fano plane covers every pair of points.
#guard_msgs in
theorem true2 : check ⟨4, [[7, 7, 0], [11, 22, 44, 88, 49, 98, 69]]⟩ = .ok := by decide +kernel
'''
env=dict(os.environ,LEAN_PATH='.lake/build/lib/lean')
from concurrent.futures import ThreadPoolExecutor
def one(it):
    p=f'../work/neg_{it[2].split()[1]}.lean'
    open(p,'w').write("import ExtremalRamsey\nopen ExtremalRamsey\n"+it[2]+"\n")
    out=subprocess.run(['lean',p],env=env,capture_output=True,text=True).stdout
    msgs=re.split(r'^\S+\.lean:\d+:\d+: ',out,flags=re.M)[1:]
    assert len(msgs)==1,(it,out)
    return msgs[0].rstrip('\n')
with ThreadPoolExecutor(4) as ex: ms=list(ex.map(one,items))
body=''
for i,(it,m) in enumerate(zip(items,ms),1):
    body+=f"-- {i}. {it[0]}\n/--\n{m}\n-/\n#guard_msgs in\n{it[2]}\n\n"
open('NegativeControls.lean','w').write(head+body+tail)
