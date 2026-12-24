# Double-bridge CFRP and continuous Bloch stability

[PR 12](https://github.com/aska-physical/fibral-rigidity/pull/12) · `feat/double-bridge-upper-endpoint-fibral` → `main`
Head `ca2e2795abb4215347c4cff1f798ac366fbc4cf5` · base `95908460d17eac0d81bc9c0b877593303971fe70`.
Foundation-0 redirects to aska-physical. Reviewed PRs 5, 10 and 11. Zero edits or deletions.
15 study files plus the sole CI hook, a path-filtered workflow. Main had no workflows.

## PROVEN / MODEL · Matched volume

$\bar\rho=1/20$, $E_1=562400$ MPa, $V_f=3/5$. Report $(K,G_H)/(\bar\rho E_1)$ and $P/\bar\rho$ in MPa.
At $t=2-\sqrt2$ the equal-area controls give these exact triples for $\eta=19/21$.
- Single $((6+4\sqrt2)/135,(3+2\sqrt2)/450,350(1+\sqrt2)/15)$.
- Six ties $((1208+428\sqrt2)/18081,(74687+24821\sqrt2)/2057790,350(20+6\sqrt2)/123)$.
- Double alone forces $\min((C_{11}-C_{12})/2,C_{44})/(\bar\rho E_1)<1/21$ at every positive orbit grading.
- Within the chord and spoke choices, neither alone suffices at equal area. Both winners have rank six and $C_{14}=0$.
- 57 bars, equal areas, isotropic root $67711060/10^8<t<67711061/10^8$. Lower bounds $(0.10877375,0.06134918,93.21709)$.
- 51 bars, two tiers, $t=10/17$, $53942444/10^8<\alpha=\beta<53942445/10^8$. Lower bounds $(0.11079504,0.05407413,106.82170)$.
- Gains over six ties exceed (8.4%, 14.9%, 15.0%) and (10.4%, 1.3%, 31.7%), respectively.
- The roots are algebraic. Rational enclosures certify the comparisons. The two-site reference attains $(1/9,1/15,350/3)$ exactly.
- Specific isotropic HS references $(400/1221,110/533)$. At $\eta=99/100$ shell stress lies in $(226.67,226.68)$ MPa.
Pressure is the first hydrostatic member limit. Pins, clearance and load-dependent collective failure limit physical interpretation.

## PROVEN / CHECKER · Whole-zone bounds

- $C=(mM-T)/(MS-m)$ from the inverse secant improves the double-bridge fourth eigenvalue floor from $1/100$ to $199/17400$, then $149/12400$ on coupled levels.
- Spoke and two-tier floors exceed or equal $37/1000$ and $47285/538096$ in internal spring units. Pore chords alone give zero at Γ.
- The two-site floor $8/3$ is sharp at X where branches three and four meet. No frequency separation follows.
- Reflected control $e=-1/1024$ gives $D\succeq(10059/40960)|k|^2I$ where all cosines exceed $1-2^{-22}$ and $D\succeq 2^{-31} I$ in seven exterior boxes.
- At $e=1/1024$, $k_*=(2\arctan(7/10),0,0)$, phase $(51/149,140/149)$, $D_{zz}=-8987825/7621514496$, inertia $(2,1,0)$ in two equilibrated trusses.
- VERIFIED grid minima excluding translations, 8³, 16³, 32³ respectively, are 0.08126617, 0.00180117, 0.00180117. Exact grid floor $7/589824$.
- C bisection found a box with exact $D_{zz}\in[-43/32768,-43273/805306368]$.

## VERIFIED · Execution

- Three Python modes passed 19/19 each, including 45 designs and four nondominated rows. Local matrix 40.66 s, peak process RSS 94,836 KiB, CPU only.
- Strict C11 O3 ran 45,000 designs in 0.233877 CPU s (192,409/s). O1 ASan + UBSan passed all commands without diagnostics.
- Existing verifier passed 60 cases and 8 controls. Repository tests 9/9. Prestress certificate and 4/4 tests passed in all three modes.
- [GitHub Actions verify](https://github.com/aska-physical/fibral-rigidity/actions/runs/49040601092/job/150845820860) passed in 1m15s on this head. No failed checks.
