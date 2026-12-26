# Strike 2B: continuum certificates and diffusion instability

## Scope and theorem statements

**FB-01.** The exact interval replay certifies the printed Krawczyk inclusions and contraction bounds, including the seven-dimensional interior pockets. For the two tested closed TORAX domains, the original full-domain safety claim fails; the repaired step h=64/231 gives rho<31/32. The fold loads are 16/3 and 7*sqrt(7/3)/2; a singular fixed-load profile persists. The complete rational enclosures and norms are reproduced below. These are certificates for the specified models and boxes in the verifier, not an unrestricted global theorem.

**FB-03.** For a real 2×2 reaction matrix J with trace(J)<0 and det(J)>0, and diffusion D with trace(D)>0 and det(D)>0, write det(J-qD)=Aq²−Bq+C, with A=det(D), C=det(J), B=J11 D22+J22 D11−J12 D21−J21 D12. Since trace(J−qD)<0 for q≥0, a strictly growing real mode exists for some q>0 exactly when B>0 and B²>4AC; its band is ((B−sqrt(B²−4AC))/(2A),(B+sqrt(B²−4AC))/(2A)). Equality is marginal, not strict growth. For diagonal D=diag(d1,d2), J11=a>0, J22<0 and the stated Hurwitz conditions, the sharp threshold for d2/d1 is (sqrt(det(J))+sqrt(-J12 J21))²/a². The particular tested threshold is 2+sqrt(7)/2; the separate rational equality case is rho*=9. Spatial boundary conditions restrict which q values are actually available.

## SOP-25/27 four-test false-bedrock sieve

| Test | FB-01: fold and safety | FB-03: diffusion and instability |
|---|---|---|
| T1 prototype/bug | Exact rational replay rejects the original full-domain safety claim; changing the step to 64/231 repairs the tested domains. | Exact determinant and mode controls reject blanket scalar/trace-based conclusions; strict and marginal cases are distinguished. |
| T2 basis/metric/representation | Interval Krawczyk bounds replace point estimates and include interior and augmented systems. | Full matrix pencil includes symmetric and skew cross-diffusion; matched equal-diagonal cases exhibit instability. |
| T3 dual/quotient/continuation or inversion | Augmented fold and join systems resolve the singular fixed-load representation; the singularity itself remains. | Invert the question to the exact dispersion polynomial and ratio inequality; n=3,4 Hurwitz checks expose trace/determinant false-safe. |
| T4 explicit certificate | Printed rational inclusions, contraction norms and fold loads provide the scoped certificate; no claim that a fixed-load inverse exists at the fold. | Positive discriminant and B>0 certify a band; equality and failed inequalities are negative controls, with mode availability still required. |

## Reproducibility

Both files contain zero AST Assert nodes. Each was run with python3 -I -B, python3 -I -O -B, and python3 -I -B -W error; exit codes were 0/0/0 for each and stdout matched byte for byte. SHA-256:

- verify_fb01_krawczyk_cert.py: 518608ee968de625f9f777990bc11f67984fe5dcd300f6eb46c1a5800f959889
- verify_fb03_matrix_diffusion.py: 0693c87867cf86f7ce1506c0c343a354d569483cf1fbde4cf9e76ce00c72de9e

The output line `rational equality rho*=9` is reproduced verbatim and refers to a separate tested equality case; it does not equate 9 with 2+sqrt(7)/2.

## Exact FB-01 output

```text
PT circle section K = [15/16384, 17/16384] norm = 1/4
PT circle section K = [15/16384, 17/16384] norm = 1/4
PT augmented EP2 K = [0, 0], [4129/4160, 4193/4160] norm = 8/65
TORAX multiplier K = [-63252532143137/56914651267072, -63252444410001/56914651267072] norm = 10966642/3473794633
TORAX A grid 16 max boost/beta 225/32993
TORAX A grid 32 max boost/beta 961/33729
TORAX A grid 64 max boost/beta 3969/36737
TORAX A seven-dimensional interior pocket certified
TORAX A flip boundary r K = [19640760393389904144024892903012507400466637/54085544592449676136090851101281538864578560, 3928383051074169780650173641087371961053225/10817108918489935227218170220256307772915712] norm = 212454130058075032479840742282/19433290370108219153958787807195
TORAX A boundary x [6942590468226948449563653833867049482066522317/27691798831334234181678515763856147898664222720, 1388518324617785878864575961833894766894264361/5538359766266846836335703152771229579732844544]
TORAX B grid 16 max boost/beta 25/2387
TORAX B grid 32 max boost/beta 961/51595
TORAX B grid 64 max boost/beta 441/4147
TORAX B seven-dimensional interior pocket certified
TORAX B flip boundary r K = [19640760393389904144024892903012507400466637/54085544592449676136090851101281538864578560, 3928383051074169780650173641087371961053225/10817108918489935227218170220256307772915712] norm = 212454130058075032479840742282/19433290370108219153958787807195
TORAX B boundary x [3751543337272417557534293618891438689056387277/20768849123500675636258886822892110923998167040, 750308898426879700458703918838772608292237353/4153769824700135127251777364578422184799633408]
TORAX both entire closed domains repaired: h=64/231, rho<31/32
TORAX low root at join K = [405647820690625165349201326848863249/304235865518379775282365201911906304, 405647820691720902070439211582886895/304235865518379775282365201911906304] norm = 182622786872980789003941/48356988512417439664580854084
TORAX lower augmented fold K = [44601439354696776813557493888221333269285699585/22300719677365881985642182040046808146634604544, 44601439354766751129011234271965899317252718591/22300719677365881985642182040046808146634604544], [16225915303524595939885600093503485/3042359119410896326417393819582464, 16225915303524964875233267315376131/3042359119410896326417393819582464] norm = 34987157726870191872283023983509503/10633811796839657776661959667228130410497
TORAX upper augmented fold K = [338947231387379362183298542081684129860742286081812940756602686783207/221893052642828092547967466439042973361123779202844631382358986588160, 677894498109818212903420571323640256724833088116060981612381840122951/443786105285656185095934932878085946722247558405689262764717973176320], [1655934549610431059823180596860199962485636887/309732466101331715668742559803639945156886528, 1655934549610521771702434060303866796919232097/309732466101331715668742559803639945156886528] norm = 164410120100641380279757230891791273/1969230288896967676020939508455764905
TORAX clipped augmented join K = [48357023305003953286836679/24178516392292583494123520, 48357042264166380689657401/24178516392292583494123520], [36893488147414908925/6917529027641081856, 12297829382474432513/2305843009213693952] norm = 9479581213701410361/11529215046068469760
TORAX full three-cell low equilibrium K = [1149371655647863674206477308816418772241205219718079375982979/95780971304082929973709027221421477589181925319236265181184, 1149371655650126645162539344497696689899160987943590988365437/95780971304082929973709027221421477589181925319236265181184], [730750818664867662166093392520109793321801501317716256/68507889249860951881677408615175350372206157674243163, 730750818665499311309691324603631014618596529066137888/68507889249860951881677408615175350372206157674243163], [365375409332433831083046696260054896660900750658858128/68507889249860951881677408615175350372206157674243163, 365375409332749655654845662301815507309298264533068944/68507889249860951881677408615175350372206157674243163] norm = 1131485478031017840638958828977884112755806191229/45671926166573967921118272410116900248137438449495442
TORAX near-join low -1 K = [-1057922644435838806363/1586438004737531444736, -1057344072621210052943/1586438004737531444736] norm = 240670471975355/5155593557409303
TORAX clipped root count by monotonicity -1 1
TORAX near-join low 1 K = [-1057922644435837015729/1586438004737530397184, -1057344072621208262309/1586438004737530397184] norm = 144642953657188355/3098511728002989057
TORAX near-join middle K = [-35413748341464198906237/1735591869574561471878840451072, -35413171880658896257357/1735591869574561471878840451072] norm = 72057600662831110/25256185757091755977
TORAX near-join high K = [13498188945063411/2092008372140445714612224, 13498738700887955/2092008372140445714612224] norm = 274877912272/60885456976843
TORAX clipped root count by monotonicity 1 3
TORAX fold loads 16/3 and 7*sqrt(7/3)/2; singular fixed-load profile persists
FB-01 PASS: 180 exact checks; original full-domain safety FALSE; repaired safety TRUE
```

## Exact FB-03 output

```text
LPI-160 diagonal det coeff A,B,C = (Fraction(4, 1), Fraction(5, 1), Fraction(1, 1)) band 1/4 1 q* = 5/8 minimum = -9/16
Natural Portal 2 det coeff A,B,C = (Fraction(10, 1), Fraction(60, 1), Fraction(175, 2)) band 5/2 7/2 q* = 3 minimum = -5/2
sharp ratio rho*=2+sqrt(7)/2 in (33/10,10/3); rational equality rho*=9; 2595 exact ratio cases
equal diagonals symmetric cross det coeff A,B,C = (Fraction(3, 4), Fraction(2, 1), Fraction(1, 1)) band 2/3 2 q* = 4/3 minimum = -1/3
equal diagonals skew cross det coeff A,B,C = (Fraction(5, 4), Fraction(3, 1), Fraction(1, 1)) band 2/5 2 q* = 6/5 minimum = -4/5
n=3 and n=4 exact Hurwitz band replay; oscillatory trace/det false-safe killed
FB-03 PASS: 5647 exact checks; strict growth including marginal controls
```

These results are ready for a Foundation-0/continuum PR as scoped computational certificates, subject to review and integration. No PR or independent proof-assistant verification is implied.
