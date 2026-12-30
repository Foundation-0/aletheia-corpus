"""Build a proposed diff in a separate working copy, never write to the source."""
import difflib,hashlib
from pathlib import Path
here=Path(__file__).resolve().parent
base=here/'suite'
out=here/'patched'
h='HAGIHARA_CONJ33_COMPLETE_REPORT.md'
L=(base/h).read_text().splitlines()
def span(i,j,msg):
    L[i-1:j]=[msg]+[None]*(j-i)
def edit(i,old,new):
    if old not in L[i-1]:raise ValueError(i)
    L[i-1]=L[i-1].replace(old,new)
edit(3,'Holonomic Sequences*','Holonomic Sequences via Differences Scaled by Rational Functions*')
edit(11,'whose authors state that their technique','whose author states that the technique')
span(18,22,r'''- The two programs check the algebraic claims specified in `CLAIMS_SPEC.md` and the 16 supplied
  rational witnesses using exact arithmetic. See §11 for the respective coverage.
  The explanatory estimates and the passage from the identities to the theorem require proof by hand.''')
edit(49,'In the proof of Theorem 3.4','In Lemma 5.6')
edit(71,'as published','as stated in v2')
edit(94,'By the leading-term rule of §1:',r'''The simultaneous bounds force $P$ to be bounded at infinity. With that understood,
the leading-term rule of §1 gives the following equivalences.''')
edit(132,'§9 audits every degenerate parameter value.',r'''At $p_0=1$, condition (I) cannot conflict with this table. Indeed,
$-P-R_P=(2+p_1)^2/(8x^2)+O(x^{-3})>0$ eventually. See §9 for degeneracies.''')
edit(139,'every real solution','in a common coordinate system with common bounds, every real solution')
edit(165,'for some','for a nonzero solution at some')
edit(263,'larger one, $a$,','larger one, $a$, for $s>0$,')
edit(308,'because',r'''trivially if $B\equiv0$, and otherwise because''')
edit(321,'h_n$. Also',r'h_n$ eventually, since $0<h_n<1$ and $|1+h_n\omega|\le1+h_n$. Also')
edit(327,r', for every $p_2\ge-\frac19$.',r'''. The restriction $p_2\ge-\frac19$ applies only to (II-3).''')
span(346,346,r'''the lower discriminant boundary. All roots are real exactly for $-2t^3\le C\le 2t^3$.
Above the upper boundary a complex pair reappears with smaller real part than the real root.''')
edit(369,'a double real root','a double real root for $t>0$ and a triple root at $1$ for $t=0$')
span(415,418,r'''**Purpose of refinement.** After the slow scalings below, and before fast scaling, the
Euler cross-block norms are initially $O(1)$ and $O(n^{-2})$, with possible cancellation.
Refinement gives $O(n^{-1})$ and $O(n^{-2})$. In the square-root case they change from
$O(n^{-1/2})$ and $O(n^{-1})$ to $O(n^{-1})$ and $O(n^{-3/2})$.
The fast scalings in §§8.3–8.4 balance these upper bounds.''')
edit(440,'Admissible scalings are','Sufficient scalings are')
edit(463,'with eigenvalue',r'with the plus vector giving eigenvalue')
edit(464,r'Every cross-coupling',r'''Write $\widehat S=(I+K)(Y_0,Y_1/h)^T$. Since $K=O(\varepsilon)$, both $I+K$ and its inverse
are eventually bounded. Put $\rho_n=(1+1/n)^{1/4}N_{22}$. Every cross-coupling''')
edit(465,'order $','both $O(')
edit(465,'}$;', '})$.')
edit(466,r'order $\le\varepsilon^{7/2}$',r'both $O(\varepsilon^{7/2})$ before the bounded change')
edit(469,r'$\varepsilon/\psi',r'$\varepsilon_n/\psi')
edit(474,r'$\varepsilon/\delta',r'$\varepsilon_n/\delta')
edit(475,'Admissible scalings are','Sufficient scalings are')
span(477,478,r'''**Purpose of the K-transform.** The unaveraged error is generally of order $\varepsilon^2$.
For $a=1$ this bound alone does not give a little-oh estimate relative to the gap.
If $c=0$, the transformation is already the identity.''')
edit(481,'The DPL applies.',r'The remaining $Y_2$ term in §8.3 is $O(n^{-1/4})|r|$. The DPL applies.')
edit(497,'h,v','h,v=\\operatorname{Im}\\gamma_c')
span(509,510,r'''- If (II) fails, the ultimately positive solutions lie in a line. This can be sharp.
  For W2 we have $A\equiv0$, so $g\equiv1$ and $f(n)=3^{-n}$ give a positive ray.''')
edit(514,'as published','as stated in v2')
edit(516,'exact identities they rest on are machine-checked twice','specified algebraic checks are described below')
edit(521,'Ch. 8','3rd ed., Ch. 8')
edit(523,'The novel ingredients relative to','The reductions used here to go beyond the partial necessity results of')
edit(524,'the root-reality threshold','the lower discriminant boundary')
span(549,549,'  final newline).')
span(553,554,r'''`MANIFEST`, `STATEMENTS` (7 short summaries read under §§1–9) and `PROTO` are pinned.
V00 compares text. The mathematical hypotheses are in the report. V12 and V13 check
the supplied records for consistency. Use `SHA256SUMS` to identify the exact inputs.
The verifier reports the exceptions listed in its entry point as `REJECT`.''')
edit(590,'$N=4$ minimal','$N=4$ minimal for $L=5$')
span(594,596,'Exact orbits (V13) show sign changes for W4, W5, W8 and W10 over the specified finite ranges.')
edit(601,'file was read) and shares no code with the verifier: it transcribes every claim into literal','file was read). It transcribes the claims into literal')
edit(602,'`(Laurent-)polynomials','(Laurent-)polynomials')
edit(644,'(exit 0, empty stderr)','(the harness exits 0 with empty stderr)')
span(661,674,r'''Use `SHA256SUMS` for the eight versioned files. The runner generates `R4.json` and
`R4_logs/` locally. The measurements in §§11.4–11.5 describe the original snapshot.
Reproduce the checks in a writable copy with the following commands.''')
(out/h).write_text('\n'.join(l for l in L if l is not None)+'\n')
spec='CLAIMS_SPEC.md'
c=(base/spec).read_text()
c=c.replace('P, Q ∈ Q(x).','P, Q ∈ ℝ(x). The witnesses use ℚ(x).').replace('With k, β(n)','With k ≠ 0, β(n)').replace('and |P| ≤ 1','and abs(P) ≤ 1')
c=c.replace('## R12. Exact rational witnesses','## R12. Exact rational witnesses\n\nHere d is fixed by the case even when a displayed coefficient vanishes. In II-1, disc denotes the numerator (k+β1)²+4kα2, before dividing by k².')
(out/spec).write_text(c)
manifest='SHA256SUMS'
files=[r.split()[1] for r in (base/manifest).read_text().splitlines()]
(out/manifest).write_text(''.join(hashlib.sha256((out/name).read_bytes()).hexdigest()+'  '+name+'\n' for name in files))
with (here/'candidate_hardening.patch').open('w') as fp:
    for name in files+[manifest]:
        fp.writelines(difflib.unified_diff((base/name).read_text().splitlines(True),
                           (out/name).read_text().splitlines(True),'a/'+name,'b/'+name))
