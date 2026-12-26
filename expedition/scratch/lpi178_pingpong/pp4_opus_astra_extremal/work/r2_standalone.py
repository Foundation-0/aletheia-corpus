"""Assemble the single-file Pure Init proof from its separately tested modules."""
from pathlib import Path
D=Path(__file__).resolve().parent
def read(module):
    return '\n'.join(line for line in (D.joinpath((module+'.lean'))).read_text().splitlines()
                  if not line.startswith(('import ', '#print axioms ')))+'\n'
out='''import Init

/-!
# Bipartite Ramsey multiplicity with an even number of rows

A grid is a list of columns, with red encoded by true. Rows are numbered
0 through 2k−1. Repeated columns are permitted. The parameter t in copies
denotes a target size of t+2. The binomial coefficient B is defined by Pascal
recursion. Every seed is checked by kernel reduction.

* EvenRows.formulaBound gives the unconditional lower bound for arbitrary k.
* EvenRows.iffProfile detects sharpness from the rectangle count when a > 0.
* EvenRows.Ten.exactTenAll handles every width.
* EvenRows.Twelve.exactTwelve handles widths at least twelve.
* Ten.optimal_iff and Twelve.optimal_iff classify rectangle minimizers
  in the respective long-width ranges.
-/
'''
for name in ['EvenRows','HingeIff','TenExact','TenAll','TwelveExact']:
    out+='\n'+read(name)
for k,name in [(5,'Ten'),(6,'Twelve')]:
    N=k*(4*k-2)
    K=k*(k-1)
    out+=f'''
namespace EvenRows.{name}

/-- Every rectangle minimizer is simultaneously optimal for every target size. -/
theorem optimal_iff (n : Nat) (h : {2*k} ≤ n) (x : Grid) (hx : x.length = n) :
    (∀ y : Grid, y.length = n → copies {k} 0 x ≤ copies {k} 0 y) ↔
    (∀ t, ∀ y : Grid, y.length = n → copies {k} t x ≤ copies {k} t y) := by
  refine ⟨fun H => ?_, fun H => H 0⟩
  obtain ⟨l,e,_⟩ := exact{name} n 0 h
  have p := H _ l
  rw [e] at p
  have r := Nat.le_antisymm p (law n 0 x hx).1
  have eq : profile {k} n (base n) (extra n) x := by
    refine (iffProfile _ _ _ _ ?_ ?_ ?_ x hx).1 r
    · unfold base
      split <;> omega
    · rw [show slots {k} = {N} by decide, show massK {k} = {K} by decide]
      unfold base
      split <;> omega
    · rw [show slots {k} = {N} by decide, show massK {k} = {K} by decide]
      unfold extra bump base
      repeat' first | omega | split
  intro t y hy
  rw [(law n t x hx).2 eq]
  exact (law n t y hy).1

end EvenRows.{name}
'''
out+='\n'+''.join('#print axioms EvenRows.'+name+'\n' for name in
                   ['oddBound','formulaBound','iffProfile','all_iff_rectangles','nextBound',
                    'Ten.exactTenAll','Twelve.exactTwelve','Ten.optimal_iff','Twelve.optimal_iff'])
(D.joinpath('EvenRowBipartiteRamsey.lean')).write_text(out)
