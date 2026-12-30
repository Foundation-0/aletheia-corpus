VERDICT: PASS_WITH_FIXES

# Independent audit of Hagihara Conjecture 3.3, v2

**Theorem A passes.** Under the stated hypotheses, failure of the threshold confines all ultimately positive solutions to a single real subspace of dimension at most one. The argument rules out an open set of such initial values. With [Hagihara v2, Theorem 3.1(II), pp. 5–6](https://arxiv.org/pdf/2611.10920v2#page=5), this settles the stated equivalence. I found no counterexample to the theorem, the DPL, Lemma P or Lemma Q∞. The finite searches below supplement the hand audit.

**Blockers to the mathematical conclusion — none.** The snapshot needs corrections before an unqualified release. Three defects affect the accuracy of the manuscript and one affects the verifier's advertised input contract. The supplied data themselves pass. I distinguish these required fixes B1–B4 from optional clarifications P1–P8 below. I retain `N1_provisional` for the full necessity result relative to the cited paper. I do not certify priority.

## Provenance and independence

- Read-only source was `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hagihara_conj33_complete_blinded_r1`. The manuscript SHA-256 is `7384d457db1bdec5299ab0979c92ff84669f4ea1a67deb8088bafe98c73030a1`. The audit date is 2026-12-30.
- H denotes `HAGIHARA_CONJ33_COMPLETE_REPORT.md`, S denotes `CLAIMS_SPEC.md`, V denotes `verify_conj33_complete.py`, I denotes `independent_recheck.py`, M denotes `mutation_test.py`, C denotes `cert/conj33_certificate.json`, and Bld denotes `build_cert.py`. All cited line numbers refer to the original snapshot. The eight manifest lines are in `SHA256SUMS`.
- I preserved the pre-existing verdict as `BLINDED_AUDIT_VERDICT.preexisting.md.bak` without reading it. I did not consult the other pre-existing audits, patches, scripts, results or logs. This audit's artifacts are under [review/](review/). The older top-level archive, checksums and patch belong to the earlier work.
- I used the paper, H, S and certificate data as specifications and comparison targets. I wrote [algebra.py](review/algebra.py), [witnesses.py](review/witnesses.py) and [euler_prefix.py](review/euler_prefix.py) from scratch. They import no project code. All calculations use standard-library integers, integer square roots and fractions. The tests of the original programs are separate subprocesses. I inspected the snapshot source to check coverage, additional test inputs and implementation claims. This is a zero-shared-code referee audit with the submitted proof visible. It cannot establish the historical authorship, blinding or model-family provenance of the two submitted programs.
- [release.py](review/release.py) checks syntax trees, rebuilds in a temporary copy, exercises the validator and compares the raw R4 outputs. [rerun.sh](review/rerun.sh) reproduces the original-snapshot checks. Run `bash review/rerun.sh` from the audit directory. The runner writes only in the audit workspace or temporary directories. The candidate changes are separate. The archive contains this verdict, the new scripts, logs, the source copy and the candidate revisions. From the extracted root, run `sha256sum -c review/AUDIT_SHA256SUMS` to check the bundle.

## Required corrections

**B1 — FAIL for the unrestricted cubic description, H343–346, H365–371, H524–525.** The decisive threshold is the *lower* discriminant boundary. There are three real roots counted with multiplicity precisely when $-2t^3\le C\le2t^3$. W1c already disproves interpreting the holding side as all-real. It has $s=2,C=4$ and discriminant $32-432=-400$. The nonreal pair on this side is subordinate in real part. The proof uses only the lower side, correctly.

At $C=-2t^3$ the repeated root is exactly double only if $t>0$. A one-term change to W2 gives the missing endpoint. Write $y=x+1$ and take
$$P=-1/3-1/(9y^2),\qquad Q=1/27+1/(27y^2)+1/(27y^3).$$
Here $Q>0$, $p_2=-1/9$, $p_3=2/9$, $q_3=-1/27$, $\alpha_3=1$ and $s=t=C=0$. Thus $\Phi=(\gamma-1)^3$. Equality holds. The strict failure argument and W14 are unaffected. See [algebra log](review/logs/algebra.txt) and [extra witnesses](review/logs/witnesses.txt).

**B2 — FAIL for the universal coupling estimates, H415–418.** Use the slow scaling of each subsequent section, with no fast power scaling yet. Let $D_s$ be the multiplier on the second slow coordinate. The raw off-diagonal blocks are the column $(0,D_s'\zeta)^T$ and row $(\alpha,(\beta-\alpha/k)/D_s)$. The following are bounds on their norms, in that order.

| Regime | Raw | Refined | Refined product |
|---|---|---|---|
| Euler | $O(1),O(n^{-2})$ | $O(n^{-1}),O(n^{-2})$ | $O(n^{-3})$ |
| Square root | $O(n^{-1/2}),O(n^{-1})$ | $O(n^{-1}),O(n^{-3/2})$ | $O(n^{-5/2})$ |

W7 has $\beta\equiv0$ and $\alpha_2\ne0$, giving raw Euler product $\asymp n^{-3}$. W8 has $k=3/2,b_1=9/4,a_1=-9/8$, giving raw square-root product $\asymp n^{-3/2}$ and refined product $\asymp n^{-5/2}$. In the latter, $N_{02}$ has coefficient $8/9$ and $N_{21}$ has coefficient $15/4$ at $n^{-1}$. Even without slow scaling W7 has raw product $\asymp n^{-4}$. Rescaling the fast coordinate by $n^m$ changes the norm product by $(1+1/n)^m$, preserving its order. The later individual estimates H425–427 and H464–468 suffice independently. Replace the motivation with the table's bounds.

**B3 — FAIL for the Boolean exclusion, H544–547, V109–124, V256–267, V309–311, V1248–1251.** A single JSON value suffices. Change C1329 (W6) from `0` to `false`, leaving all other bytes intact. The verifier emits the same `ACCEPT (14 checks)` in all three modes. The same happens at C1714 (W13) and with `1` changed to `true` at C1662 (W12). Numeric equality in Python allows each substitution. The existing Boolean tests at M172–173 and M333–334 do not cover this field. Use `jint(w["order"], where + ".order") == order` in the failure branch. The zero and one in the original certificate are actual integers. [Original results](review/logs/probes.txt) and [patched results](review/logs/patched.txt) reproduce the difference.

**B4 — FAIL for four printed release digests, H661–672.** The external manifest passes. H665, H667, H669 and H672 disagree with `SHA256SUMS` lines 2, 4, 6 and 8 respectively. The correct original values are below. H666, H668, H670 and H671 match, with the last checked after generating `R4.json`. The latter file is absent from the distributed snapshot and outside the eight-entry manifest. Refer to the manifest as the single source for versioned digests.

| H | File | Actual SHA-256 |
|---|---|---|
| 665 | S | `6f317a0c52f7e05e606b635005633cdf869d5b5bde9681be46ed5ef95431782a` |
| 667 | V | `712b0581dd4dd275f5a0b74533bc0931577e1894dae1838a3732fff091e475b4` |
| 669 | M | `c30c68357ebcddb9cee3bbf0bcbb36f324fd1d220e0c4fa537e27f91c3c914cf` |
| 672 | C | `dd89826a4f27e02af7e315702e06a0dea3f8b42f48ee5ddb0ac5ba2083dfd90d` |

## Non-blocking clarifications and hardening

**P1 — Source precision.** H3–15, H49–50, H71–77, H514 and H518–533. Use the full title, singular author, v2 and the specific Lemma 5.6 for perturbations of basis coefficients. Refer to the preprint as stated in v2. Specify the third edition of Elaydi. See the literature assessment below.

**P2 — Domains and quantifiers.** H93–114 uses the bounded expansion of $P$. State first that the two bounds together force boundedness, since either inequality alone allows some unbounded functions. At H139–151 explicitly make the coordinate maps and bounds common to all solutions. At H164–170 exclude the zero solution from the oscillation assertion. It is in the cone but has no argument or sign changes. H263's local minimum requires $s>0$. S10 uses the rational-coefficient setting of the witnesses, while the theorem is over $\mathbb R(x)$. S37 requires $k\ne0$. Escape or replace the inner vertical bars in S174 to preserve the table.

**P3 — Regime language.** At H308 use a separate zero case for $B\equiv0$. At H320–321 insert “eventually, when $h<1$”. For example $h=2$ gives $\sqrt7-1<3$. W11 itself can have large $h$ initially. H327 should explicitly leave $p_2$ unrestricted in II-2. H291 and H309 already do. H440–441 and H475 give sufficient ranges of scaling exponents. Cancellations can permit others. H497's positive $v$ denotes an imaginary part, whereas the coordinate $v$ in H384 has either sign.

**P4 — Square-root notation and necessity of averaging.** H459–481 should define $\widehat S=(I+K)(Y_0,Y_1/h)^T$, state the fast multiplier, pair the two eigenvectors with conjugate eigenvalues and distinguish $\varepsilon=n^{-1/2}$ from the DPL error $\varepsilon_n$. With the former symbol read literally, H469 and H474 give incorrect ratios. The surrounding text specifies the correct error. At H477–478 the transform is generally useful at $a=1$. For $P=1-3/(x+1)$ and $Q=-1-1/(x+1)$ one has $\kappa=4$, $\eta^2=2$ and $c=0$, so $K=0$ works. H465–466 give upper bounds before the bounded change. Include the $O(n^{-1/4})|r|$ term in H481.

**P5 — Sharpness and numerical scope.** H509–510 does not derive an asymptotic basis or prove existence of the suggested power solution in general. A line also contains negatives and zero. Use W2, for which $A\equiv0$ gives $g=1$ exactly and hence the positive ray through $f(n)=3^{-n}$. W3 has the same ray. They also rule out universal sign changes over all initial triples in H594–596. Give the initial data and range for numerical observations, or retain only V13. H251–252 and H590 should tie minimal $N=4$ to $L=5$. For $L=3$ the minimum is 2.

**P6 — Machine coverage.** H17–24, H515–516 and H537–571 should restrict the two-checker claim to the specified identities and supplied examples. V1003–1023 checks finite coefficients, I1587 onward checks the exact first entries, and the DPL estimates remain hand proofs. H549's historical 20,000-value test has no replay artifact here. H553–554 should describe the enumerated exceptions at V1465–1474. H600–605 has an unmatched backtick. I1837–1842 and I2067–2072 concern the *formal template* for $R_P$. At $P=-1/[6(x+1)^2]$, $b=0$, $R_P=-4/27$ and $d=3$ stays fixed even though the lowest surviving power is zero. S169,171 use `disc` for the numerator, as does V1337–1341. Divide by $k^2$ to obtain the monic discriminant.

**P7 — Certificate semantics.** C865–873, V23–51, V1175–1184, V1273–1286, V1353–1365 and V1421–1435. Pinned statement strings summarize the manuscript with inherited assumptions. For example C871 needs $p_0\in[-1/3,1]$. Without it $p_0=2,q_0=-3$ gives $q_0<r_0$ but $\chi(-2)=-5$. C866 needs $\kappa>0$, C867 the real-linear bijection and sign-preserving observable, and C870 the outer hypotheses throughout. V00 tests text equality. V12 pins IDs and validates supplied data, with only II-3 controls supported. Replacing all W14 fields except its ID by W1c's data passes all modes. Editing only W14's $C$ fails. The original W14 is correct and I298, I342–346, I2014–2048 check its special properties separately. The candidate adds an explicit W14 contact and next-coefficient check. Use the manifest for byte identity. Scaling O1's initial values by 2 is a valid alternative record.

**P8 — Casoratian count.** H571, C321–408 and V1401–1414. The original loop checks 300 determinants per orbit, comprising $W(0)=1$ and 299 transitions. If `casoratian_checked` counts transitions, use `range(0,nmax+1)`. The candidate does this. The independent check verifies all 300 transitions per orbit and all sign indices strictly below 300.

## Hand audit of the argument

### H28–132 and H501–516 — statement, quantifiers and exhaustion, PASS

The convention on [pp. 1–2 of v2](https://arxiv.org/pdf/2611.10920v2#page=2) fixes all $n\ge0$, no poles, a nonvanishing trailing coefficient, strict eventual positivity and perturbations of initial values. The source allows real rational functions. Its algebraic-input restrictions concern decision procedures. [Section 2.1 and Theorem 3.1](https://arxiv.org/pdf/2611.10920v2#page=4) give exactly H35–65. [Conjecture 3.3](https://arxiv.org/pdf/2611.10920v2#page=6) is the equivalence in H67–69. “Every nearby triple is eventually positive” allows a different tail for each triple. Empty interior excludes even this weak interpretation. A fixed finite change of basis preserves interior.

Multiplying $F$ by $x^d$ gives either zero, a finite limit or signed infinity. The weak lower order excludes exactly $-\infty$ and the strict upper order requires it. Thus a negative coefficient at exponent exactly $-d$ is allowed for the weak lower bound. Simultaneous bounds exclude either divergent sign of $P$. At $p_0=1$ the entire face $p_1=-2$ is excluded, including negative $p_2$. At the lower face $p_2=-1/9$ every $p_3$ is allowed. The table at H104–108 is disjoint and exhaustive. The tail inequalities H110–114 follow with any fixed permissible slack.

The limits and first disagreements in H116–132 give all twelve cells below. Each entry is the applicable result. A dash excludes failure, including exact equality.

| Leading exponent in $Q-R_P$ with negative coefficient | II-1, $d=3$ | II-2, $d=2$ | II-3, $d=4$ |
|---|---|---|---|
| $\ge1$ | Q∞ | Q∞ | Q∞ |
| $0$ | P | P | P |
| $-1$ | square root | cube root | cube root |
| $-2$ | Euler, order two | — | cube root |
| $-3$ | — | — | Euler, order three |
| $\le-4$ | — | — | — |

A polynomial part of any positive degree is handled by its leading sign. Earlier agreements are mandatory before a later failure. The complementary sufficient condition (I) can overlap the allowed $P$ window only at $p_0=1$. There $-P-R_P=(2+p_1)^2/(8x^2)+O(x^{-3})>0$ eventually, so $Q\ge-P$ forces (II). No contradictory sufficient branch survives. H81–91 then follows from the initial-value bijection. Nothing requires positivity of an initial prefix. Companion determinant $Q(n)$ ensures that an arbitrary tail triple pulls back uniquely, even when an early coefficient changes sign or the limiting matrix is singular.

### H134–231 — Dominant-Pair Lemma, PASS

- **H139–170.** Fix one common set of maps. The companion is invertible at each finite time. For a nonzero vector in the closed cone, $w\ne0$. Normalize by $|\lambda|$ and put $d=\delta/|\lambda|\in(0,1]$, $b=\varepsilon/|\lambda|\le d/8$. The bounds are $1-d/4$ below for the complex factor and $1-3d/4$ above for the real coordinate in units of the old $|w|$. Strict separation includes the rim, $\rho=0$ and either sign of $\rho$.
- **H172–178.** The coefficient comparison has slack $(1-d/2)(1-2b)-(1-d+b)=d/2-3b+db\ge d/8$. Also $b/(1-2b)\le2b=o(d)$. For each fixed positive tolerance the positive excess contracts by at most $1-d/2$ eventually. The tail product tends to zero by divergence of $\sum d$. This works for arbitrarily small gaps and for decaying absolute amplitudes.
- **H180–195.** The disk about 1 of radius $|\xi|<1$ subtends half-angle $\arcsin|\xi|$. The phase error is $o(\psi)$ by the separate phase hypothesis. On a sufficiently late tail the lift increases by at least $\psi/2$ and by less than $2\pi/3$. For each sufficiently late target arc take the first index reaching its left endpoint. The step bound prevents overshooting its right endpoint, including exact endpoint hits. Each arc therefore recurs. The strict eventual observable bound below $|t||w|$ preserves both signs. This uses neither equidistribution nor a uniform positive lower bound on a step.
- **H197–224.** Fix $N$ once. If two independent solutions stay strictly outside, their real-coordinate functional at $N$ has a nonzero real kernel vector $Y$ in their span. Normalize its two coefficients once. Invertibility gives $w_Y(N)\ne0$. Its cone lower product and the sum of the two outside upper products bound $|w_Y(N)|$ by $G(N)$ times the product of $(1-3d/4)/(1-d/4)$. Each quotient is at most $1-d/2$ with cross-multiplied slack $d^2/8$. Hence $w_Y(N)=0$, a contradiction. There is no assumption that the outside set is linear, no choice of coefficients depending on the terminal index and no division by $\rho$. If the outside set is empty its span has dimension zero.
- **H226–231.** One matrix row contributes at most $\|E\|_{\max}(|r|+2|w|)$. The paired bases respect conjugation. All asymptotic changes are invertible for each sufficiently late index. A uniformly bounded inverse for the entire time-dependent change is unnecessary once the transformed error and observable are estimated.

Removing hypotheses can really break the reasoning. With $\lambda=1$, $\rho=1/2$ and zero errors, phase winding fails and a positive real $w$ stays positive. With a summable normalized gap even a diagonal example can keep an open set outside the cone. For example take $\lambda_n=(3+4i)/5$, $\rho_n=1-1/(n+2)^2$ and zero error. The product of real moduli tends to $1/2$, so $|r_0|>2|w_0|$ stays outside. These are tests of the abstract mechanism with a hypothesis removed.

### H233–282 — the two coarse regimes, PASS

**Q∞, H235–253.** Set $s_j=f_{j+2}+f_{j+1}-Lf_j-f_{j+3}\ge0$ on a purported positive tail. Direct substitution gives $F_5-f_5=2s_0+s_1+s_2$. The negative coefficients multiply only original positive terms, so no reversed majorization enters. Even at $L=3$, $F_5=-f_1-6f_0<0$. The argument uses no lower bound on $P$ and applies to every negative divergence. At $P=1,Q=-3$ one can have five consecutive positives, for example $1,1,4,2,3$, followed by $-7$. The sixth-term contradiction is substantive. The $P\le1$ constraint matters, as $P=3,Q=-3$ has the constant solution.

**Lemma P, H257–282.** For $s>0$ the extrema are ordered and the lower level is $r_0$ at $a$. For $s=0$ the graph is a translated cubic. In either case a strictly lower level intersects only the increasing left branch, before $(1-s)/3$. Alternatively the discriminant equals $-27(q_0-r_0)(q_0-r_{\max})<0$. The root is simple and $u=(1-z)/2>0$. Since $r_0+p_0^3\le0$ including both endpoints, $\chi(-p_0)>0$ puts $-p_0$ strictly to the right of $z$. Vieta gives $|\lambda|^2-z^2=-p_0-z>0$. The Vandermonde determinant is nonzero. The limiting constant gap and angle dominate any $o(1)$ matrix error. Neither $q_0=0$ nor $r_0=0$ requires inversion of the limit. Relaxing $q_0<r_0$ at $p_0=-1/3$ gives a triple root, showing exactly why strictness matters.

### H284–371 — triple-root reductions, PASS subject to B1 wording

**H286–315.** In II-2 the cancellation leaves $A=27D+O(n^{-2})$. In II-3 it leaves $27D+(9p_3-27c)n^{-3}+O(n^{-4})$. For the three cube cells $A/h^3=-1+O(n^{-1})$. Each $\sigma-1=O(n^{-1})$ and $(\sigma-1)/h$ has power $-2/3$ or $-1/3$. The three bounds for $B/h^2$ have powers $-1/3,-4/3,-2/3$ in table order H309–311. They survive vanishing $B$, either sign and any II-2 $p_2$. A naive extension to $e=-3$ would generally keep a nonzero scale correction, justifying the different Euler treatment.

**H317–327.** The rescaled error in the fixed eigenbasis is $o(h)$. The positive-angle root gives modulus squared $1+h+h^2$. Eventually $|1-h|=1-h$ and $|1+h\omega|\le1+h$, so the asserted gap lower bound follows. Angle and gap are both comparable to the nonsummable $h$. The first row of the basis gives exactly the required observable. No statement at $n=0$ about these scales is needed.

**H331–363.** The full Euler transfer and its $1/n$ term agree. The eigenvectors form a Vandermonde basis after an elementary row operation. With $s=3t^2$ the sign comparison requires $C<0$ before squaring. On strict failure the cubic is positive on $[-2t,\infty)$, while its derivative is strictly positive to the left of $-2t$. There is one simple real root $\tau_r<-2t$ and a nonreal pair with real part $-\tau_r/2$. Its advantage $-3\tau_r/2$ is strictly positive. The factors $1+\gamma/n$ have modulus $1+\operatorname{Re}\gamma/n+O(n^{-2})$ and argument $\operatorname{Im}\gamma/n+O(n^{-2})$ on the late right half-plane. Both required sums diverge, and the transformed error is $O(n^{-2})$. At $t=0,C<0$ the same strict argument works. H365–371's W2, W3 and W14 pass. The triple endpoint in B1 lies on the holding side.

### H373–497 — double-root reductions and degeneracies, PASS subject to B2 wording

**H375–395.** Factoring the limiting polynomial at equality gives $(Z-a)^2(Z-(1-2s)/3)$. Division by $a$ sends the last mode to $1-k$. The two difference identities and inversion of $(u,v,\varphi)$ are exact. First failure at $-1$ gives $a_1=c_D/a^3<0$. At $-2$ the $-1$ coefficient cancels and $q_2+b<0$. In fact $a^3\alpha_2=q_2+b-(a+p_0+p_1)^2/(4s)<0$.

**H396–414.** Multiplying the raw difference evolution by the coordinate changes gives S99. The determinant of $R$ is one. The shifted inverse contains the term $-\mu'\nu'$ with the displayed sign. All 18 entries check with independent formal coefficients and shifted arguments. Rationality in $n$ gives convergent expansions near $1/n=0$ after removing any removable singularity. Constants can depend on the fixed recurrence. No uniformity as $k\downarrow0$ is needed.

**H420–448.** The next-time scale belongs on the left of the matrix. In the stated order the four cross terms have bounds $O(n^{-3/2}),O(n^{-3/2}),O(n^{-5/2}),O(n^{-3/2})$. The slow discriminant is $4s(q_2+b)/(a^4k^2)<0$. A purely imaginary first-order slow pair is allowed. At $a<1$ the limiting fast modulus is below one, including $k=1$. At $a=1$ the negative fast factor must be negated before expansion. For general exponent $m$ the gap coefficient is $(2-p_1)/4-m$, giving $-p_1/4>1/2$ at $m=1/2$. The phase is asymptotic to $v/n$. The error is smaller than both scales and the inverse observable has the required bounded fast term.

**H450–481.** Set $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ and let $H_0$ exchange the two coordinates. The unaveraged quadratic term is $\operatorname{diag}(0,c)$. The commutator contribution $-(c/4)[H_0,J]=\operatorname{diag}(c/2,-c/2)$ averages it. The shift of $K$ is $O(\varepsilon^3)$ and $\det(I+K)=1-c^2\varepsilon^2/(16\eta^2)\to1$. The principal matrix has eigenvector $(1,i)$ for the positive imaginary part. The four cross terms in H465–466 have bounds with powers $5/2,5/2,7/2,7/2$ in $\varepsilon$. Bounded averaging preserves the overall estimate. The DPL error is $O(n^{-5/4})$. The phase is asymptotic to $\eta n^{-1/2}$.

For $a=1$ the slow modulus coefficient is $1/4+p_1/4+3\kappa/8$ and the fast one is $m+p_1/2+\kappa/4$. At $m=1/4$ their difference is $-p_1/4+\kappa/8>1/2$. For $0<m<1/2$ cross terms are $O(n^{-1-m})$ and $O(n^{-3/2+m})$ and the gap remains positive. For $a<1$ the constant gap suffices. In both cases $Y_0=2\operatorname{Re}w+O(\varepsilon)|w|$, $Y_1=O(\varepsilon)|w|$, $Y_2=n^{-1/4}r$. This verifies the last DPL hypothesis.

**H483–497.** The enumerated limits are safe under their local meanings. Neither $1-k$ nor $k+\beta_1$ is a divisor. The strict square-root failure makes $\eta>0$. When that coefficient is zero the first disagreement selects another cell. Coalescence at $s=0$ in II-1 is assigned to the triple-root cases. Threshold equality at the final compared coefficient always belongs to sufficiency. All required tail indices can be increased for a fixed recurrence. There is no exchange of a parameter limit with a tail estimate.

## Exact results of the independent verifier

[Algebra results](review/logs/algebra.txt) report 310 internal comparisons including matrix components, structural checks and counterexample confirmations. The two ancillary FAIL lines are B1 and B2. Optimized replays of the independent algebra and witness scripts also produced identical output. [Witness results](review/logs/witnesses.txt) include the case, leading coefficient, complete certificate data and first tail index used for the numerator test. The following summarizes the mathematical claims at H556–571.

| Claim | Snapshot | Result | Independent computation |
|---|---|---|---|
| V00 | C2, C279–320, C409–414, C865–873 | PASS for supplied data | Canonical bytes, format, inventory, protocol and reading of statements under H. See P7 |
| R1/V01 | S17–22 | PASS | Substitute the recurrence in $\Delta^3g$ and expand the triple factor |
| R2/V02 | S24–33 | PASS | Parameterize by $a$, substitute $s=3a-1$, check all side relations, rescaling, both limiting factors and extrema |
| R3/V03 | S35–46 | PASS | Conjugate the forward-difference transfer to recover $G$, both inverse identities and all three updates |
| R4/V04 | S48–67 | PASS | Exact transfer, leading matrix, determinant, eigenvectors, depressed cubic, both factorizations, radical coefficient and resultant |
| R5/V05 | S69–77 | PASS | General two-scale transfer, remainder matrix, characteristic polynomial, eigenvectors, modulus identities and all three exponents |
| R6/V06 | S79–86 | PASS | Clear $4s$ and $a^4$ in the threshold relation, then check the monic slow pencil and eigenvectors |
| R7/V07 | S88–91 | PASS | Vieta reduction, cubic at $-p_0$, companion determinant and Vandermonde determinant |
| R8/V08 | S93–110, C415–864 | PASS 18/18 | Multiply with independent primed variables before substituting $1/(n+1)$. Check both first entries exactly, both shifts, all leading terms and generic first omitted powers |
| R9/V09 | S112–122, C114–278 | PASS | Compute with the adjugate and determinant of $I+K$, include the prime shift, verify four averaged entries |
| R10/V10 | S124–128, C3–113 | PASS 6/6 | Extract coefficients from transformed blocks and squared moduli, including the negative fast sign |
| R11/V11 | S130–137 | PASS | Polynomial identity, value at three and three independent residuals |
| R12/V12 | S139–180, C874 onward | PASS 16/16 for the supplied file | Direct comparison with the source thresholds, all Laurent coefficients through $x^{-4}$, denominators, nonvanishing, regimes and data |
| V13 | C321–408 | PASS 4/4 | Propagate three fundamental rows and project on each specified initial triple. Check all 1,200 determinant transitions |

### Individual witnesses

I transcribed the displayed functions into shifted powers, including the half shift in W11. Equality with the certificate functions is checked at more points than the degree of the cross-multiplied polynomial. The Laurent coefficients come from the negative binomial expansion. For every denominator and $Q$ numerator, translation beyond the last uncertain integer gives coefficients of a common weak sign and a nonzero constant, with each preceding integer checked directly. This proves the infinite-domain condition. The threshold code compares rational expressions $u+v\sqrt d$ by signs and, only with opposite signs, by comparing squares. It handles irrational thresholds without numerical approximations. A PASS in this table means the manuscript's classification and data were reproduced.

| ID | S / H / C ID line | Audit | Case | Threshold and decisive result |
|---|---|---|---|---|
| W1 | 161 / 577 / 915 | PASS | II-3 | Fails $-3$, $s=2,C=-2$, discriminant $-76$, $\Phi=\gamma^3-3\gamma^2+\gamma+3$ |
| W1c | 162 / 578 / 973 | PASS | II-3 | Holds, $q_3=5/27,\alpha_3=3,C=4$ |
| W2 | 163 / 579 / 1037 | PASS | II-3 | Fails $-3$, $s=0,C=-1$, $\Phi=(\gamma-1)^3+1$ |
| W2c | 164 / 580 / 1095 | PASS | II-3 | Holds, $s=0,C=1,\alpha_3=2$ |
| W3 | 165 / 581 / 1159 | PASS | II-3 | Fails $-3$, $s=1/2,C=-1/2$, discriminant $-25/4$, roots $0,3/2\pm i/2$ |
| W4 | 166 / 582 / 1218 | PASS | II-3 | Fails $-2$, $D,A,B$ coefficients $-1/27,-1,-1/2$ at that order |
| W5 | 167 / 583 / 1275 | PASS | II-3 | Fails $-1$, $D,A$ coefficients $-1/54,-1/2$, $B$ has order $-2$ |
| W6 | 168 / 584 / 1328 | PASS | II-3 | Fails $0$, $q_0=1/54$, $\chi(1/3)=1/54$ |
| W7 | 169 / 585 / 1386 | PASS | II-1 | Fails $-2$, $k=3/5,q_2+b=-11/2304,\alpha_2=-27/125$, numerator $-99/625$, monic discriminant $-11/25$ |
| W8 | 170 / 586 / 1440 | PASS | II-1 | Fails $-1$, $a=2/3,k=3/2,c_D=-1/3,\alpha_1=-9/8$ |
| W9 | 171 / 587 / 1501 | PASS | II-1 | Fails $-2$, $b=25/8,q_2+b=-7/8$, numerator $-7$, monic discriminant $-7/4$, gap $3/4$ |
| W10 | 172 / 588 / 1557 | PASS | II-1 | Fails $-1$, $q_1=5/2,\kappa=1/2$, gap $13/16$ |
| W11 | 173 / 589 / 1612 | PASS | II-2 | Fails $-1$, coefficients $-2/3,-18,9$ for $D,A,B$. Zero at $53/2$ lies between 26 and 27 |
| W12 | 174 / 590 / 1661 | PASS | II-3 | Fails $+1$, $Q=-x-1$, $P=-1/3$, least $N=L-1$ for integer $L\ge3$ |
| W13 | 175 / 591 / 1713 | PASS | II-1 | Fails $0$, $q_0=-2<r_0=-1$, $\chi(-1)=1$ |
| W14 | 176 / 592 / 1771 | PASS | II-3 | Holds at equality, first actual difference $-(2/3)x^{-4}$ |

For W14 the independently expanded tuples $(p_0,\ldots,p_4)$ and $(q_0,\ldots,q_4)$ are $(-1/3,0,2/9,-4/3,6)$ and $(1/27,0,-2/27,8/27,-2/3)$. Thus $s=3,t=1,\alpha_3=-4,C=-2,c=-8/27$ and $q_3+c=0$. The cubic is $\gamma^3-3\gamma^2+4=(\gamma+1)(\gamma-2)^2$. Multiplying $D$ by $x^4$ gives limit $-2/3$, so a sufficiently large fixed slack works. This exercises the distinction between exact leading contact and identical functions.

### Finite checks and attempts to falsify the result

| Orbit | C lines | Result | Sign-change indices for $0\le n<300$ |
|---|---|---|---|
| O1, W4, $(1,1,1)$ | 322–339 | PASS | 11, 45, 111, 220 |
| O2, W8, $(1,1,1)$ | 340–361 | PASS | 10, 28, 53, 84, 122, 166, 217, 275 |
| O3, W10, $(1,1,1)$ | 362–380 | PASS | 6, 28, 70, 131, 212 |
| O4, W5, $(1,2,3)$ | 381–408 | PASS | 10, 23, 40, 58, 79, 101, 125, 150, 177, 206, 235, 266, 298 |

All four zero lists are empty. There are 30 changes. The following independent attempts are recorded in [witnesses.py](review/witnesses.py), lines 220–402.

- **V1347–1355, PASS.** The nine threshold signs in source order are $0,-1,+1,-1,0,+1,0,-1,+1$. This includes equality at $t=0,1/3,1$.
- **I390–393 and I1826–1842, PASS.** The original 1,890 bounded coefficient tuples yield 630 II-1, 42 II-2, 15 II-3 and 1,203 excluded cases. Adding signed linear leading terms rejects 3,780 further cases. These are tests of expansions at infinity.
- **H93–132, PASS.** 13,896 comparisons include agreement, either sign at every compared position, cutoff equality, a much larger later term of opposite sign, and perturbations of size $10^{-25}$. All twelve failure cells occur. Additional functions exercise $D\equiv0$, $B\equiv0$, $q_0=0$, both $r_0=0$ regimes, zero trace, $c=0$ in §8.4, a nonsquare radicand, an II-2 $p_2<-1/9$ and the missing triple endpoint. In II-2 an adverse $x^{-2}$ term alone still holds.
- **H134–282, PASS.** 4,896 extreme-error cone comparisons, 854 strict Lemma P tests with $s$ from zero to two and 91,125 six-term attempts under time-dependent majorant bounds yielded no violations. The sampled cone comparisons use worst possible scalar errors. The phase and subspace conclusions follow from the hand proof.
- **H81–85, PASS within the search.** I chose two independent positive solutions first. With $y=n+m$ let their ratios be two distinct functions $R,S$ of the form $a+u/y+v/y^2$, where $a\in\{1/4,1/3,1/2,2/3,1\}$ and $u,v\in\{-1,0,1\}$. For $T(R)=R(n)R(n+1)(R(n+2)-1)$ solve $P=(T(R)-T(S))/(R-S)$ and $Q=T(R)-PR$. Translation gives constant-sign polynomial certificates for both ratios, the denominator and the $Q$ numerator. Among 990 unordered pairs, one had $Q\equiv0$ and 21 missed the $P$ window. All 932 admissible II-1 and 36 admissible II-3 pairs satisfied the required threshold. These are pair counts and may include the same recurrence more than once.
- **II-2 supplement, PASS.** Take $B=1/(x+8)+j/(x+8)^2$ for $j=7,8,9$, $P=-1/3+B/9$ and $Q=(1-B)/27$. Then $0<B<1$, $A=0$ and $g=1$ is one solution. Take a second with $g(0)=1$ and $d(0)=d(1)=1$ for $d=\Delta g$. The equation $\Delta^2 d=Bd$ keeps $d$ positive and nondecreasing. These three recurrences have two independent positive solutions and $x^{-2}$ differences of all three signs. All pass the order-two test.
- **H594–596, finite corroboration only.** My additional [interval experiment](review/logs/euler_prefix.txt) starts with $f=(1,1,1)$, tracks $(g,\Delta g,\Delta^2g)$ with outward rounding in integer units of $2^{-320}$, and certifies each sign for $0\le n<2,000,000$. W1 changes at 275 and 57029, W2 at 19, 709, 26683 and 1003870, W3 at 189 and 101065. W1c, W2c and W14 remain positive on that prefix. Bounds for $1000e^{\pi/v}$ are $(205831,205832)$, $(37622,37623)$ and $(535491,535492)$ respectively. The final observed ratios are consistent with the suggested scale. No limiting spacing theorem is assumed.

## Dependency and novelty assessment

**External sufficiency, PASS.** I used the [23 December 2026 revision by Fugen Hagihara](https://arxiv.org/abs/2611.10920v2), *Positivity Proofs for Third-Order Holonomic Sequences via Differences Scaled by Rational Functions*. The PDF I inspected has SHA-256 `a4d574a70212cd64e84bbc6e545536a548efeddfea44a8cd119a736064979222`. Earlier formulations are inappropriate for this audit. The acknowledgement on p. 1 credits Yucong Jiang with refining the conjecture. The normalized recurrence here is (5).

I followed the [sufficiency proof, pp. 9–14](https://arxiv.org/pdf/2611.10920v2#page=9), beyond checking the statement. The triangular map to $(f,\Delta_S f,\Delta_L\Delta_S f)$ has diagonal one. Choosing its three entries positive at a late index gives an open set, and equation (12) preserves it with the indicated coefficient signs. The inequality for $L$ follows from the rational barrier (16). After normalization the product in that argument is
$$1/4+1/(16x^2)+(1/16-\kappa_3)x^{-3}+O(x^{-4}).$$
At exact second-order contact, addition of $\kappa(x)$ leaves positive $1/16$ at order $-3$. Earlier positive differences also suffice.

For the three choices of $S$ in Lemma 5.4, the freely adjustable coefficients in the next remainder term are respectively $a(3a-1)>0$, $p_1>0$ and $-(t+1/3)^2<0$. The last stays strictly negative even at $t=0$. The associated second-order comparison in II-1 has strict limiting excess for $a<1$ and an eventually positive quotient at $a=1$ because the selected first coefficient is $(2+p_1)/4<0$. II-2 has positive first correction $9p_1/4$. II-3 attains the second-order boundary. [algebra.py, lines 325–359](review/algebra.py) independently checks these expansions and the difference identities. This covers the imported implication used here. I did not audit the paper's unrelated decision procedure.

**Scope accounting, H10–15, H71–77, H499–533.** No definition of “Law 4” is supplied. The following is a relative assessment, without assuming an external grading rubric.

| Label | Assessment |
|---|---|
| N0 | The stated thresholds, sufficiency, the strict finite-level conjugate dominance observation on p. 6, and the prior partial results are already present in v2. Elementary linear algebra, asymptotic expansions and cone arguments alone carry no separate priority claim. |
| N1_provisional | The uniform necessity proof, including both triple-root cases and the remaining double-root regimes, and the common one-dimensional upper bound go beyond what I found proved in v2. This is the appropriate provisional description. |
| N2 | No basis here for a stronger priority or independent-discovery claim. Neither an exhaustive literature exclusion nor cross-family provenance follows from a passing audit. |

[Theorems 3.4 and 3.5, p. 6](https://arxiv.org/pdf/2611.10920v2#page=6) distinguish an ordinary ultimate-positivity equivalence on part of II-1 from existence of sharpness examples. In the former range the prior negative result actually excludes *every* ultimately positive solution on failure. Theorem A's dimension bound alone does not recover that stronger local conclusion. [Lemma 5.6, pp. 15–16](https://arxiv.org/pdf/2611.10920v2#page=15) already uses phase winding and an exceptional real direction for specially constructed solutions. [Page 18](https://arxiv.org/pdf/2611.10920v2#page=18) discusses incomplete II-3 sharpness and the II-2 obstruction. [Section 7](https://arxiv.org/pdf/2611.10920v2#page=20) still lists the conjecture. The earlier internal note at H529–531 is absent, so its date, method and exact scope remain unverified.

I searched the web and arXiv full-text index using the paper ID, title, author, Jiang, conjecture number, “robustly ultimately positive”, third-order holonomic necessity and later-result queries. I found no subsequent public proof or additional partial theorem settling these remaining cases in the results checked. [Ibrahim's work on several dominant eigenvalues](https://arxiv.org/abs/2503.14264) addresses simple dominant eigenvalues. [Benzaid and Lutz (1987)](https://doi.org/10.1002/sapm1987773195) treats asymptotic representation under dichotomy and perturbation conditions. [Elaydi, third edition, Chapter 8](https://link.springer.com/book/10.1007/0-387-27602-5) is relevant background. A general asymptotic theorem may shorten individual steps. The snapshot supplies its own estimates for nonsummable errors as well as summable ones. None of the located references establishes global novelty of the individual transformations.

## Reproduction, integrity and corrective patch

The original `run_r4.sh` changes to its own directory and writes there (lines 6, 12, 19–21, 33). I ran it in a checked byte copy at [review/suite/](review/suite/), keeping the source read-only. The clone and original passed `sha256sum -c SHA256SUMS` before and after execution, 8/8 each time. The manifest itself hashes to `535076998a8089ec1b2a60a79beac9d184bc242bdcc502f55a32012176f9ff88`. [Source before](review/logs/checksums.before), [source after](review/logs/checksums.after), [copy before](review/logs/copy.before) and [copy after](review/logs/copy.after) agree.

**Original R4, PASS 9/9.** Python 3.14.8. Each cell below means exit 0, empty stderr and identical stdout bytes per script, checked against the saved bytes as well as the hashes. [Runner log](review/logs/r4.log), [R4.json](review/suite/R4.json), [raw streams](review/suite/R4_logs/) and [independent comparisons](review/logs/probes.txt) are included.

| Program | `-I -B` | `-I -O -B` | `-I -B -W error` | stdout SHA-256 |
|---|---|---|---|---|
| V | PASS | PASS | PASS | `7f24944915bc61b7d34bd27cb705b76abdfbd188279f81978e0e17e8169f1a93` |
| I | PASS | PASS | PASS | `b43a7510c515606fe008122f780ebe969919c913d12f662e813a3a47961a7e61` |
| M | PASS | PASS | PASS | `90c50c214afddfa9702a4e08d91aa489da44e6e1a44e2ce94fb57f66fad79eaf` |

The generated R4 JSON hashes to `bc08559d619f53f7e0436493bd3ebff5a3dff4abc4725d83bf793b76463de231`. V ended with `ACCEPT (14 checks)`. I reported 11 identity groups and 16 witnesses. H609–612, H625–644 and H648–659 reproduce in substance. Each M run killed 1,287 input, 89 verifier-source and 414 rechecker-source mutants, with 32 separate configuration equivalences, zero survivors and zero crashes. The ID-list digest is `6fe4686a9a708259c5f795a3229b94b21b6153c76de456079d3c6c8c34a779ee`. M517–524, M541–554, M567–584 and M590–602 implement those categories. The count concerns the enumerated set. Configuration equality means observed agreement on those runs. B3 is an additional test outside that set.

**Zero bare assertions, PASS.** All four original Python files had zero `ast.Assert` nodes with optimization disabled and zero `assert` name tokens. Mutation strings are data. Bld separately regenerated the byte-identical certificate under all three modes. Bld9–17 uses V, so regeneration only tests reproducibility. Independent orbit and Laurent checks are above.

**Remedy.** [review/candidate_hardening.patch](review/candidate_hardening.patch) targets this exact snapshot. It updates H, S, V and their manifest entries. Apply with `patch -p1` in a separate writable copy. I applied it to a fresh copy, compared the result to [review/patched/](review/patched/) and checked all eight revised hashes. See [application log](review/logs/patch-apply.txt). The patched verifier passed the original file and all targeted regression expectations in each mode, including rejection of the three Boolean variants and the W14 substitution. The patched builder reproduced C in each mode. The patched mutation harness also passed once under `python3 -I -B`, with [identical output](review/logs/patched-mutation.txt) and empty stderr. The full 9/9 result above is for the original snapshot. To replay the additional patch probes, run `python3 -I -B -W error review/release.py review/patched --patched`.

**Bottom line.** The strict-failure proof uses correct individual bounds and a valid dimension argument. The failed auxiliary assertions, validator type check and release metadata have local repairs. None changes the theorem's hypotheses, threshold or conclusion.
