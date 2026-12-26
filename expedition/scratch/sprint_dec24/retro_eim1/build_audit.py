#!/usr/bin/env python3
"""Build EIM1_RETRO_GAP_AUDIT.md, EIM1_FORMULAE_INVENTORY.json and STAGE1A_RECEIPT.md.
Run: python3 -I -B build_audit.py   (fails if any file:line anchor is not found)."""
import collections, hashlib, json, re
from pathlib import Path

HERE = Path(__file__).resolve().parent
S = HERE.parent
ST = S / "math0_eim1_blog_wt/studies/eim1-pisano-clocks-and-waiting-duality"
SPARSE = Path("[REDACTED_SECRET:unix_home_path]/Projects/math0-sparse-event-coding-bounds/sparse_event_coding_bounds")
F = {
    "BLOG": S / "math0_eim1_blog_wt/content/blog/05-eim1-braille-rasters-pisano-clocks-and-waiting-duality.md",
    "SP": ST / "PROOFS.md", "DS": ST / "Eim1DeepSynthesis.lean", "PW": ST / "PisanoClocksWaitingDuality.lean",
    "PB": SPARSE / "PROOFS_AND_BOUNDS.md", "CB": SPARSE / "Eim1CodingBounds.lean",
    "DF": S / "DAUGHTER_SITE_FORENSICS.md", "OI": S / "EIM1_OPUS56_INDEPENDENT_ANALYSIS.md",
    "DY": S / "EIM1_OPUS56_DEEP_SYNTHESIS_AND_WHYPEEL.md", "AS": S / "LPI335_EIM1_ADVERSARIAL_ASTRA.md",
    "RAW": S / "eim1_portal_raw.md", "RC": HERE / "retro_checks.py",
}
TEXT = {k: p.read_text(encoding="utf-8").split("\n") for k, p in F.items()}


MISSING = []


def at(key, pat):
    for i, line in enumerate(TEXT[key], 1):
        if re.search(pat, line):
            return f"{key}:{i}"
    MISSING.append((key, pat))
    return "?"


V, P, M = "PRESENT_VERBATIM", "PARTIAL", "COMPLETELY_MISSING"
LEAN = "Lean rc=0 (rerun 25 Dec)"
STUDY = "study checks 37/37, 81/81 (rerun)"
SPV = "sparse verifier 188445 (rerun)"
PAPER = "paper proof only"
SRC = "as recorded in source; not rerun"
RCK = lambda n: f"retro_checks PASS `{n}`"

I = []
GROUP = [""]


def g(name):
    GROUP[0] = name


def it(name, formula, src, status, tag, blog=None, gap="", viz=False):
    refs = [at(k, p) for k, p in src]
    b = at("BLOG", blog) if blog else "none"
    assert (tag == M) or blog, name
    I.append(dict(id=f"E{len(I)+1:02d}", group=GROUP[0], name=name, verbatim_formula=formula,
                  source_ref=refs, verified_status=status, math0_blog_status=tag,
                  blog_ref=b, interactive_visual_missed=viz, notes=gap))


g("A. Golden clock")
it("Clock map", r"x ↦ φx (早, 1 year, x<1/φ); x ↦ φ²x − φ (晚, 2 years, x≥1/φ); r + r² = 1 ⇒ r = 1/φ",
   [("SP", r"## 1\. The golden clock")], STUDY, V, r"x\\mapsto\\varphi x")
it("Theorem 1: period = Pisano period", r"p/q∈[0,1) in lowest terms returns at first after total age exactly π(q) years",
   [("SP", r"\*\*Theorem 1\.\*\*")], PAPER + "; Lean q≤40 (`period_is_pisano_upto_40`)", V, r"\*\*Theorem\.\*\* For")
it("Theorem 1 proof (conjugate finite set)", r"S = {y∈(1/q)ℤ[φ] : 0≤y<1, −1/φ<y'<1}; 早: u↦−u/φ onto (−1/φ,1/φ²); 晚: u↦u/φ²+1/φ onto (1/φ²,1); φⁿ=F_nφ+F_{n−1}; straddling case b∈{0,1} excluded",
   [("SP", r"\*It returns\.\*"), ("OI", r"\*Pure periodicity\.\*")], PAPER, P, r"the point has a twin|Such a number has a twin",
   "Set S, the two image intervals and the three-case exclusion are prose only", True)
it("Return-grid corollary", r"period | n ⇔ multiple of 1/gcd(F_n, F_{n−1}−1); gcd = F_{2j} (n=4j), L_{2j−1} (n=4j−2); n=24 → 144",
   [("SP", r"\*\*Corollary \(return grids\)"), ("OI", r"This gcd is")], RCK("clock.return_grid_gcd") + " j≤30", P,
   r"largest number that divides both", "General gcd formula and the F/Lucas pattern dropped; only n=24", True)
it("Interval width / letter precision", r"word of total age n has width φ^{−n}; Russell 30 letters, 44 y: 86400·φ^{−44} s = 55.0881 µs; Hooke 21 letters, 32 y: 0.0177382 s",
   [("SP", r"interval of width"), ("RC", r"clock.55us")], RCK("clock.55us"), M, None,
   "Neither the width law nor 55 µs appears", True)
it("Base-φ digit reading and entropy", r"早→0, 晚→10 is the base-φ expansion; letters carry log₂φ ≈ 0.694 bits/year",
   [("SP", r"Reading 早 as the digit 0"), ("OI", r"0\.694 bits")], PAPER, P, r"writing in \[base", "0.694 bits/year and the 0/10 digit map absent")
it("Failure of other alphabets", r"base φ²: no p/q with 2≤q<25 purely periodic; durations 1,2,3: all q≤26 return, first failures 26/27, 27/28; irrational 1/(φ√5) returns in 4 y (早早晚)",
   [("SP", r"\*\*Where the law stops\.\*\*"), ("SP", r"early_return_off_the_grid")], STUDY, P, r"The law is fragile",
   "27/28 and the irrational 4-year orbit absent")
g("B. Waiting, queues, silences")
it("Theorem 2 wait–beat identity", r"(max(x,y)−x)+(max(x,y)−y)=|x−y| (`wait_beat`, `own_wait_resolves`, `beat_blind_to_order`)",
   [("SP", r"\*\*Theorem 2 "), ("PW", r"theorem wait_beat")], LEAN, V, r"w_A\+w_B")
it("Theorem 3 one talker", r"|X|,|Y|≥2 ⇒ (x,y)↦max(x,y) not injective on X×Y (`one_talker`); fails for x+y on {0,1}×{0,2}",
   [("SP", r"\*\*Theorem 3 "), ("PW", r"theorem one_talker")], LEAN, P, r"cannot always tell their choices apart", "Contrast with addition and theorem name dropped")
it("Relay normal form", r"any chain or merge of waits is x ↦ max(a, x+b); erases inputs ≤ a−b (`relay_serial`, `relay_parallel`, `relay_kernel`)",
   [("SP", r"\*\*Relays"), ("PW", r"theorem relay_serial")], LEAN, M, None, "Three Lean theorems invisible; a ready-made figure", True)
it("Symmetric singers", r"two parties applying one rule to one beat history keep a constant offset (`symmetric_singers`)",
   [("SP", r"\*\*Two singers"), ("PW", r"theorem symmetric_singers")], LEAN, V, r"distance between them never changes")
it("Signed split / carry is a wait", r"d=q+a−1 = d⁺−d⁻, |d|=d⁺+d⁻; backlog=d⁺, empty place=d⁻ (`split`, `carry_is_a_wait`)",
   [("SP", r"\*\*Theorem 7 "), ("DS", r"theorem carry_is_a_wait")], LEAN, V, r"carry_is_a_wait")
it("Bystander theorem and one bit", r"max(x,y)=max(x',y') ∧ |x−y|=|x'−y'| ⇒ (x',y')∈{(x,y),(y,x)} (`bystander`)",
   [("SP", r"\*\*Theorem 9 "), ("DS", r"theorem bystander")], LEAN, V, r"up to a swap")
it("XOR counts the beat", r"rows [x≤t], t<n, n≥max(x,y): differ in |x−y| places; x∧¬y count = min(n,max(x,y))−min(n,x) (`xor_count_is_beat`, `tally_andnot`)",
   [("SP", r"\*\*Proposition 10 "), ("DS", r"theorem xor_count_is_beat")], LEAN, P, r"number of places where two such rows differ", "AND-NOT formula with the min() terms dropped")
it("Letters ↔ silences, door theorem", r"g ↦ 0^{g−1}1 is decodable; door(k) stays open ⇔ every g≤k (`dec_enc`, `door_open_iff`)",
   [("SP", r"\*\*Theorem 11 "), ("DS", r"theorem door_open_iff")], LEAN, V, r"door_open_iff")
it("Heartbeat counts and sliding-OR state", r"8 places, timeout k=1,2,3,4: 1, 34, 81, 108; F_{n+1} words of age n (n=24: 75,025); sliding OR over W needs W+1 states (W≤9 checked)",
   [("SP", r"\*\*The night letter\*\* is the door")], STUDY, P, r"75,025", "W+1-state automaton and the k=1..4 row absent")
g("C. Coding the raster")
it("Two-level crossover", r"cost/cell = 1/C + a + 8(1−q); saves ⇔ q>(a+1/C)/8; 1268<1280 at q=12.5%; general m: mZ+FC>T+TC",
   [("PB", r"\*\*Theorem 1\.1"), ("CB", r"theorem two_level_crossover_m")], LEAN, V, r"q>\\frac\{a\+1/C\}\{8\}")
it("Raster costs", r"20,640 raw → 7,737 bits (7.4538 b/event) → 6,867 bits with weight-rank (6.6156 b/event); explicit (t,c) 16 b/event",
   [("AS", r"7,737 bits"), ("DY", r"6,867 with popcount")], SRC + " (independently decoded in AS)", P, r"falls from 20,640 bits to 7,737", "6,867-bit weight-rank code absent")
it("Enumerative and entropy benchmarks", r"⌈log₂ C(20640,1038)⌉ = 5,931 bits; iid entropy bound 5.7194 bits/event",
   [("AS", r"5,931 bits"), ("AS", r"5\.7194")], "5931 recomputed 25 Dec", M, None, "No lower bound is shown to the reader at all", True)
it("Null-model dependence of clustering dividend", r"uniform shuffle mean 9,687.36 b (20.13% dividend); row-count-preserving null mean 8,466.76, min 8,321 (8.62%)",
   [("AS", r"8,466\.76")], SRC, M, None, "A clean lesson in null choice")
it("Liveness excludes skipping", r"dot in every k consecutive places, k≤m ⇒ Z=0 (`no_empty_block`); Z=F=0 ⇒ extra cost T(1+C) (`skip_never_pays`)",
   [("SP", r"\*\*Theorem 13 "), ("DS", r"theorem skip_never_pays")], LEAN, V, r"no dot|none of its characters is empty")
it("Markov occupancy laws", r"q(m)=s·r^{m−1}, f₀(m)=s₀·r₀^{m−1}; s=1−p, r=1−p(1−β), s₀=γ(1−p)+(1−γ)(1−p)^C, r₀=1−(1−s₀)(1−β)",
   [("PB", r"\*\*Proposition 1\.2")], SPV, M, None)
it("Unimodality of the block size", r"m* = smaller root of λm²q(m) + (1+μm)f₀(m) = 1+1/C",
   [("PB", r"\*\*Theorem 1\.3")], SPV + "; " + PAPER, M, None, "", True)
it("Lambert-W optimum", r"m° = −(2/λ)·W₀(−½√(cλr/s)), exists iff cλr/s ≤ 4/e², c=1+1/C; β=0: m°≈1/√p (Dorfman pooling)",
   [("PB", r"Closed form without shared silence")], PAPER, M, None, "The nicest closed form in the corpus", True)
it("Dyadic switch thresholds", r"J_lin(m)=A/m+mB+a₀+pβ, A=1/C+βσ, B=p(1−β); 2m beats m ⇔ A/B>2m²; m*≈√(A/B); γ=1: β>(2m²−1/(Cp))/(2m²+1)",
   [("PB", r"\*\*Theorem 1\.5")], SPV, M, None, "", True)
it("Weight-class code distribution and thresholds", r"P_m(w) run-count sum (Prop 1.6); J_SW=[1/C+1−f₀]/m+pK_m(β)+O(p²), K_m(0)=2log₂m; 4→8,8→16,16→32 at x=16,32,64",
   [("PB", r"\*\*Theorem 1\.7")], SPV, M, None)
g("D. FIFO carry: what the queue forgets")
it("FIFO conservation and delay", r"ΣY(t)+Q(n−1)=ΣA(t); max FIFO delay = max_t Q(t) (`fifo_conservation`, `occ_all_ones_iff`)",
   [("PB", r"\*\*Theorem 2\.1"), ("CB", r"theorem occ_all_ones_iff")], LEAN, P, r"keeps the number of messages", "Equation, delay law and prefix (ballot) criterion dropped")
it("Fiber theorem", r"|Φ⁻¹(Y)| = Π Cat(L_i); bounded multiplicity: Π T_B(L_i), T_B(L)=(1/(L+1))[x^L](1+x+…+x^B)^{L+1}; B=2 Motzkin",
   [("PB", r"\*\*Theorem 2\.2")], SPV, P, r"\$k\$th \[Catalan", "Only unbounded Catalan; T_B and Motzkin absent", True)
it("Boundary run and per-output cost", r"b(L,h)=((h+2)/(L+h+1))·C(2L+h−1,L−1); ⌈Σlog₂T_B(L_i)⌉ bits; τ_B=min_x(1+…+x^B)/x",
   [("PB", r"Corollary 2\.3"), ("PB", r"Corollary 2\.4")], SPV, M, None)
it("Side information per burst R_B", r"R_B=log₂ min_{x>1}(x+…+x^B)/(x−1); R₂=log₂(3+2√2)≈2.5431; R₃=3.7615, R₄=4.6073, R₈=6.6220, R₁₆=8.6256",
   [("PB", r"\*\*Theorem 2\.5")], RCK("fifo.R_B_table"), M, None, "Deepest result in the corpus; absent", True)
it("R_B asymptotics and overflow obstruction", r"R_B=2log₂B+log₂κ+o(1), κ=min_{c>0}(e^c−1)/c²≈1.5441; bursts counted only at A≥2 ⇒ infinite rate",
   [("PB", r"\*\*Corollary 2\.6"), ("PB", r"\*\*Proposition 2\.7")], SPV, M, None)
it("History counts", r"beat log: k unit beats ⇒ k+1 histories (`hist_run`); dot log: Catalan(k); raster 2^200 to 2^201 (200.4 bits)",
   [("SP", r"\*\*Proposition 15 "), ("DS", r"theorem hist_run")], LEAN, V, r"2\^\{200\}")
g("E. Unequal costs")
it("Binary (1,k) capacity gap", r"P_k(4^{1/(k+1)}) = −(u−2)²/u² < 0, u=4^{1/(k+1)} ⇒ ρ_k^{k+1}>4 ⇒ C(1,k)>2/(1+k) (`root_identity`, `Pk_neg_of_pow_le`)",
   [("PB", r"\*\*Theorem 3\.1"), ("CB", r"theorem Pk_neg_of_pow_le")], LEAN, M, None, "", True)
it("Exact capacity gap", r"C(c) − log₂m/c̄ = D₂(u‖p*)/c̄ = (1/(c̄ ln2))∫₀^{θ*}(θ*−s)Var_s(c)ds, p*_i=ρ^{−c_i}, Σρ^{−c_i}=1",
   [("PB", r"\*\*Theorem 3\.2")], SPV, M, None, "", True)
it("Variance bounds", r"(v/c̄)(e^{−Δθ₀}−1+Δθ₀)/Δ² < θ*−θ₀ < (v/c̄)(e^{Δθ*}−1−Δθ*)/Δ²; table (1,2) 0.694242 / gap 0.027575",
   [("PB", r"\*\*Theorem 3\.3")], SPV, M, None)
it("Finite-horizon tree DPs", r"L(b)=max(1,Σ_{c_i≤b}L(b−c_i)), ρ^{b−c_m+1}≤L(b)≤ρ^b; G(n)=min Σ[G(n_i)+c_i n_i] ≥ n log_ρ n (`dp_upper`, `dp_attained`)",
   [("PB", r"\*\*Theorem 3\.4"), ("PB", r"\*\*Theorem 3\.5"), ("CB", r"theorem dp_attained")], LEAN + " (m=2 horizon); " + SPV, M, None, "", True)
it("Greedy closed form for trees", r"G(n)≥sum of n−1 smallest increments {cost(v)+c₁+c₂, cost(v)+c_j (j≥3)}; equality if m=2 or c₃≥c₁+c₂; fails for (1,1,1), n=2",
   [("PB", r"\*\*Theorem 3\.6")], SPV, M, None)
it("Prefix-code redundancy identity", r"E_p[C]·log₂ρ = H(p) + D₂(p‖h) − log₂Z; H(u)=E_u[c]log₂ρ − D₂(u‖g)",
   [("AS", r"log_2\\rho=H\(p\)")], PAPER, M, None)
it("Coding root does not allocate speculation", r"k=3, binary (.55,.45): Varn order takes {0,00}, greedy {0,1}, gain .1475 tokens; F_v(j)=R_v+max Σ F_u(j_u); λ: Σπ_x max_S[τ_x−λT_x]=0",
   [("AS", r"mass \.3025")], SRC, M, None, "A retired claim with a two-node counterexample; absent from 'What did not survive'")
g("F. Waves (batch scheduling)")
it("Batch table and global optimum", r"batch duration 1..6 places: 534,357,260,204,169,159; barrier 256; one voice forces ≥134",
   [("SP", r"\| Batches \| 534")], STUDY, V, r"\| 534 \| 357")
it("Optima and offline formulas", r"OPT_win=Σ_t max(R_t,⌈E_t/W⌉); OPT_glob=max(max_c Σ_t w_{t,c}, ⌈E/W⌉); N ≤ E/W+Λ(1−1/W)",
   [("PB", r"\*\*Lemma 4\.1")], SPV, M, None, "", True)
it("Sharp per-window ratio", r"sup N/OPT_win = 1 (C≤W), = 2−1/min(W,m) (C>W) (`waves_le`, `competitive_upper`, `witness_tight`)",
   [("PB", r"\*\*Theorem 4\.2"), ("CB", r"theorem competitive_upper")], LEAN, M, None, "", True)
it("Sharp global ratio", r"N/OPT_glob ≤ min{W, max(min(T,C), 1+min(T,(C−W)⁺)(1−1/W))}; (T,C,W)=(2,4,3) gives 2, not 7/3",
   [("PB", r"\*\*Theorem 4\.3")], SPV, M, None, "", True)
it("Skew and Gini bounds", r"N/OPT_win ≤ 1+min{λ−1/W,(1−1/W)/λ}; g=C(1−G)=Σh²/Σh; ratio ≤ min{2−1/W, 1+(g/(2W+2−g))²}; lower N ≥ (E/W)[1+(W⌈C/W⌉/C−1)(1−CG)] (`gini_layer`)",
   [("PB", r"\*\*Theorem 4\.6"), ("CB", r"theorem gini_layer")], LEAN, M, None, "", True)
it("Byte witness 41/25", r"W=8, C=9, 25 windows: G=1/9, g=8, N=328, OPT=200, ratio 41/25 = bound",
   [("PB", r"A byte witness")], RCK("waves.gini_witness_41_25"), M, None, "", True)
g("G. Dials, Fibonacci word, pages, matches")
it("Census", r"rhythms 1+8+8+34+108 = 159; parts ≤b: Fibonacci (b=2), tetranacci (b=4); in-order 2³",
   [("SP", r"## 4\. Bronze dials"), ("PW", r"theorem dial_counts")], LEAN, V, r"1\+8\+8\+34\+108=159")
it("Number of fastest rhythms", r"k=⌈n/b⌉, r=kb−n: #fastest = C(r+k−1, r); =1 ⇔ b|n or n<b",
   [("SP", r"\*\*Proposition 5\.\*\*")], RCK("dials.fastest_count_formula_n_le_12"), P, r"unique exactly when", "Criterion kept, binomial formula dropped", True)
it("Fibonacci word / carry merge", r"abaababaabaab; load 5/13 from 4/13 (`entry31_is_carry`, `carry_conserves`: u+nx=q·dots+v)",
   [("SP", r"\*\*Proposition 16 "), ("DS", r"theorem entry31_is_carry")], LEAN, V, r"abaababaabaab")
it("Wythoff positions and complexity", r"tones at ⌊nφ⌋, rests at ⌊nφ²⌋; factor complexity n+1 only for n≤6; 1 of 1,287 merges, 13 balanced",
   [("SP", r"lfloor n\\varphi\\rfloor")], STUDY, P, r"1,287 ways", "Beatty/Wythoff description and complexity limit absent", True)
it("Page-count formula", r"1+2(w_1+…+w_8) = 17,61,61,175,447; 6+159+761 = 926; minimal recognisers 16,16,16,22,28 states",
   [("SP", r"\*\*Proposition 17 "), ("DS", r"theorem dial_census")], LEAN, P, r"926 is the number of pages", "Formula and four of five state counts absent")
it("What matches can prove", r"`one_pair_proves_nothing`, `causes_separate`, n ≤ s·2^b (`hidden_talk_bound`)",
   [("SP", r"\*\*Theorem 19 "), ("DS", r"theorem hidden_talk_bound")], LEAN, V, r"n\\le s\\cdot2\^b")
g("H. Marionettes (tropical)")
it("Longest-path schedule recurrence", r"t_{i,j}=max(t_{i−1,j}, t_{i,j−1})+d_{i,j}; each weight as a function of thumb δ is max(a, δ+b), one bell at δ=a−b",
   [("OI", r"every weight is"), ("RAW", r"Every job waits for the one before it")], PAPER, P, r"A job starts when both", "Recurrence and one-bell law absent", True)
it("Free vs frozen strings", r"raise s by δ≤ min slack: free ⇒ forward tight-reachable set moves; frozen ⇒ whole undirected tight component",
   [("SP", r"\*\*Proposition 4\.\*\*")], STUDY + " (8,748 cases)", M, None, "The blog drops the second half of Marionettes (the glass/promises act) entirely", True)
it("Inverse problem for the printed score", r"A2 cost 3, costs 1–4: 20 tables fit; none has a bell at +3",
   [("OI", r"20 tables fit")], "check `marionettes.inverse` in verify_eim1_opus56.py; not rerun", M, None, "", True)
g("I. Vow, parity cube, other encodings")
it("Perfect-code theorem", r"16 unused words U: every used word has a detectable misreading ⇔ U is perfect; 112/784=1/7; cost log₂(8/7)",
   [("SP", r"\*\*Theorem 6\.\*\*"), ("PW", r"theorem vow_catches_one_in_seven")], RCK("vow.detect_112_of_784"), V, r"exactly one misreading in seven")
it("Parity extension", r"with parity letter: lines in [8,7,2]; none in [8,4,4]",
   [("SP", r"\*\*With a parity letter")], STUDY, V, r"\[8,7,2\]")
it("Vow decoding: parity sets and codebook", r"parity sets {1,3,4,5},{2,4,5,6},{3,5,6,7}; data = 4 leading letters → 16-letter codebook (A EEEE … V YYYY); 77 words = 11 lines → IDOOURSLEAR",
   [("RAW", r"One\. Three\. Four\. Five"), ("RC", r"vow.primary_IDOOURSLEAR")], RCK("vow.primary_IDOOURSLEAR"), P, r"IDOOURSLEAR",
   "Only the two answers; a reader cannot decode anything", True)
it("Second message: base 7, alphabet 28", r"n = 'YOURS.' in base 28 (A–Z, space, .) = 422106915 = base-7 13313564256; error positions = digits+1 = 24424675367",
   [("RC", r"error_positions_are_base7_plus_1"), ("RAW", r"24424675367")], RCK("vow.error_positions_are_base7_plus_1"), P, r"spell YOURS",
   "'Read as one long number' omits base 7, base 28 and the +1", True)
it("Why exactly eleven lines", r"7^10=282475249 < 28^6=481890304 ≤ 7^11=1977326743",
   [("RC", r"eleven_lines_is_minimal")], RCK("vow.eleven_lines_is_minimal"), M, None, "New in this audit", True)
it("Singing Lear product code", r"4×4×4 bits, 48 line parities of rank 37, 27 free: [64,27,8]; rate (3/4)^d; bits = (#L mod 2, #I mod 2); banknotes 1,3,9,27 years",
   [("RAW", r"Why the counter stops at 27"), ("AS", r"\[64,27,8\]")], RCK("lear.parity_rank_37_dim_27") + "; distance from product theorem", M, None,
   "A whole exactly-solvable artifact is absent", True)
it("Dyed-wool word-parity cipher", r"'I hear her through the winter wool,' → word-length parity 1011100; 364 words = two 182-word poems",
   [("RAW", r"Mapping rule odd length red-last"), ("RC", r"dye.word_length_parity")], RCK("dye.word_length_parity_1011100"), M, None)
it("Darwin double diagonal", r"8×8 square: main 一生春衣渡雪春時, anti 衣春梳秋雪成將春; English initials COME HOME; announced copy wrong in 1 of 8 (穿 for 衣)",
   [("RC", r"darwin.diagonals"), ("OI", r"Darwin's reveal contains an error")], RCK("darwin.diagonals"), M, None, "", True)
it("One-or-two balance", r"exactly half of N voices sing each of 93 words, then all, then none; under iid fair bits probability ≤ 2^{−97}",
   [("RAW", r"exactly half of the voices"), ("OI", r"2⁻⁹⁷")], "check `one_or_two.balance` in verify_eim1_opus56.py; not rerun", M, None)
it("Rhythm-game code lengths", r"44 bits uniform, ~38 at 我我我, 34.5/35 at 開花, 11 missing characters (−22%)",
   [("RAW", r"~38 bits at age")], SRC, M, None, "44/11 = 4 bits per character suggests 16 candidates each (inference, untested)", True)
it("Ring/kiss counts", r"C(17,2)=136 = 45 ring-only + 7 kiss-only + 26 both + 58 none; 71 ringed; 44 kisses, lead in 21",
   [("RAW", r"71 of the 136|possible pairs"), ("RC", r"rings.pair_partition")], RCK("rings.pair_partition"), M, None)
it("Timetable integer is a clock", r"marry(1797659605644434, …) read as Unix µs = 2026-12-19 05:53:25.644434 UTC (Dec 18 21:53 PST)",
   [("RAW", r"1797659605644434")], "retro_checks INFO; unit is an inference", M, None, "New in this audit")
g("J. Raster forensics and chance")
it("Dating the raster", r"praise between messages 1,006 (slot 1002) and 1,007 (slot 1004) ⇒ slot 0 ∈ (20:25:11, 20:25:59], 18–66 s after authorisation",
   [("DY", r"Why can it be dated")], STUDY, V, r"18 and at most 66")
it("Posts-to-columns fit", r"22/39 at 20:25:29|30 vs ≤10 over 98 shifts; held out 4/6 (0.0007); quotes 18/18 (8·10⁻¹²); synchrony 2,289 vs 2,009 (0.0005)",
   [("SP", r"\| Dated posts on a dot"), ("DY", r"8\.0·10")], STUDY, P, r"22 of 39", "8·10⁻¹² for the quotes absent; rest present", False)
it("Slot-order identification", r"row-major adjacent pairs 177; only 119 of 40,320 slot orders match or beat it (p≈0.003)",
   [("OI", r"matched or beaten")], "check `raster.slot_order_null`; not rerun", M, None, "Fixes which dot is which time", True)
it("Numerology nulls", r"Fibonacci 21/167 vs 21.3 (p=.56); Lucas .11; '44' .22; 2,027,025 name pairings .24; dyads .47",
   [("SP", r"### Readings that failed")], STUDY, V, r"2,027,025")
g("K. Daughter model: exact arithmetic")
it("Block count", r"d=128, V=384=3d; 31 tensors = 39·128² = 638,976 = 491,520 trained (30 blocks) + 147,456 fixed (9)",
   [("DF", r"Exact Parameter Accounting")], SRC, V, r"39 blocks")
it("Unigram bias", r"B[w]=ln(384·count(w)/57,714), Σ_w e^{B[w]}=384; max err 2.384e-7; '。'=8730, 我=3568, 你=2696",
   [("DF", r"B\[t, w\] = ")], SRC, V, r"\\ln\(384")
it("Position tables", r"P_h(t,s)=c_h−α_h ln(t−s), self lag → 2; (c,α)=(0,2.5),(0,0.7),(0.7,0.45); err ≤9.54e-7",
   [("DF", r"position\.0` \(local heads\)"), ("DF", r"position\.2` \(pointer head\)")], SRC, P, r"c-\\alpha\\ln d",
   "The six constants are missing: 'three choices of c and α'", True)
it("Descriptor matrix", r"rows 0..95: R[r,w]=(2/√k_w)·1[r∈S(w)], column norm 2, row-mean centred, max err 8.38e-8; rows 96..127 Mandarin phonology, norm ≈0.5; 58 homophone classes; 16:1 variance",
   [("DF", r"R_\{\\text\{sem\}\}\[r, w\] =")], SRC, P, r"Three of those nine describe", "Entire formula collapsed to one sentence", True)
it("Half-shifted key and pointer", r"k_t=[k_{t−1}[:64], k_t[64:]] (t>0); p(w)=p_both[w]+Σ_{word_i=w}p_both[384+i]; E=W_word+W_meaning·D; rms(x)=x/√(‖x‖²/d+1e−6)",
   [("DF", r"Full-Width Half-Shifted Affinity"), ("DF", r"Joint Vocab")], SRC, M, None, "How the daughter copies is absent", True)
it("One-block induction construction", r"6-bit sign codes of the previous token in shifted keys: match 6β, others ≤4β; 2β>ln(N−1+V) ⇒ exact argmax; latest match with δj, δ>ln(N−1+V)",
   [("AS", r"### T3 · Exact one-block construction")], PAPER, M, None, "A clean theorem with proof", True)
it("Order-blindness and summary lower bound", r"no positions: A B C A and A C B A indistinguishable; bounded b-bit summaries need b ≥ n",
   [("AS", r"Thus b ≥ n|b ≥ n, counting")], PAPER, M, None, "Companion obstruction to the construction")
it("Theme distributions", r"train (n=1,689) vs 2^20=1,048,576 self-play rollouts; total variation 0.1415",
   [("RC", r"daughter.theme_total_variation"), ("RAW", r"1,048,576")], RCK("daughter.theme_total_variation"), M, None, "TV computed in this audit", True)

# ---------------------------------------------------------------- outputs
if MISSING:
    raise SystemExit("anchors not found: %r" % MISSING)
C = collections.Counter(x["math0_blog_status"] for x in I)
C["ONLY_IN_TRANSCRIPT"] = 0
NV = sum(x["interactive_visual_missed"] for x in I)
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()

QUESTIONS = [
    ("Q1", "Return spectrum for durations 1,2,3", "Why is 26/27 the first non-returning fraction, and what is sup{c: every rational <c is purely periodic}? Start with arXiv 0907.0206 (cited in SP), which studies this supremum for cubic Pisot units. From memory, unverified: check what it already says about tribonacci before claiming anything."),
    ("Q2", "Pisano law for all q in Lean, and for other quadratic units", "Lean stops at q≤40. Which norm −1 units β give period(p/q) = order of β mod q? Why does norm +1 fail?"),
    ("Q3", "Histories in a max-plus network", "Count 'who waited for whom' assignments consistent with observed finish times on a DAG; find the minimum log that leaves one. Two-party case is `bystander` (1 bit)."),
    ("Q4", "Free/frozen beyond small δ", "Describe the moved set of Proposition 4 as a function of δ for all δ (slacks going taut). Is it the face lattice of the longest-path polyhedron?"),
    ("Q5", "Bridge R_B, Catalan fibers and the beat log", "R_B prices a burst given the output; `hist_run` gives k+1 histories with beats. What is the minimal rate if the decoder sees beats |d| and not dots, with multiplicity ≤B?"),
    ("Q6", "Hilbert's indestructible coin", "Construct an interval code where a name survives ANY narrowing and INTEGER-year translation (RAW §2.3.2). Is prefix persistence in the golden clock enough? Characterise the translations."),
    ("Q7", "Non-perfect superposed codes", "For codes that are not perfect, trade second-message rate against the share of misreadings detected. Also: capacity of 'choose the error position' over the [64,27,8] cube."),
    ("Q8", "Wave and coding gaps (PB §5.6)", "Unimodality of J_SW; the exact Gini curve between attained points; the exact global ratio for W>8, W/gcd(W,k)>8, ϱ>min(T,C,W)."),
    ("Q9", "Marionettes cost table", "Use the bell narration at +1,+2,+4,+5,+6,−1,−2 AND the frozen-act narration together: do they pin down a unique cost table among the 20?"),
    ("Q10", "One-or-two score", "Which mask construction gives exact half balance in all 93 columns (complement pairing?). The lyrics and mask are not in the capture, so only the structure is testable."),
    ("Q11", "Darwin and Laplace squares", "Search all reading paths of the 8×8 square for further verses against a matched null. Entry 47 (Xuanji Tu, four directions) has no surviving grid in the capture."),
    ("Q12", "Raster residue", "Columns 6,7,8 among Turing, Popper, Bohr; five one-hit names; cause of the 57-minute gap (archive cannot decide)."),
    ("Q13", "Rhythm game and silk colours", "Test 44 = 11×4 bits against the game description; recover the Bohr colour→character map from the outfit quotes (RAW §2.3, entries 53–60)."),
    ("Q14", "Data we do not hold", "Dyed-wool poems (2×182 words), Singing Lear lyrics, the 46-line machine-instruction letter, 'Wedding wages' derivation: descriptions only in eim1_portal_raw.md."),
]

md = []
w = md.append
w("# EIM-1 retroactive gap audit: corpus and transcript against math0 blog post 05\n")
w(f"25 December 2026. Blog file SHA-256 `{sha(F['BLOG'])}` (branch `content/blog-eim1-mathematical-patterns`, commit c511501, `status: draft`).\n")
w(f"**{len(I)} items:** {C[V]} `PRESENT_VERBATIM`, {C[P]} `PARTIAL` (partial or simplified), {C[M]} `COMPLETELY_MISSING`, 0 `ONLY_IN_TRANSCRIPT`. {NV} are marked as needing an interactive figure.\n")
w("## Scope and method\n")
w("- One item is one finding, which may group a theorem with its Lean names. The counts depend on that grouping.")
w("- `PRESENT_VERBATIM`: the statement or equation is in the post. It does not mean the proof is; the post defers proofs to the study.")
w("- Rerun on 25 December: the 3 Lean files (Lean 4.37.1, all exit 0), `verify_pisano_waiting.py` 37/37, `verify_deep_interweaving.py` 81/81, `verify_eim1_pure_math.py` 188,445 (each in `-I -B` mode only). `retro_checks.py` has 24 passes from the earlier run. Rows marked 'not rerun' or 'as recorded' rest on the source.")
w("- Transcript: the earlier extraction's 623-line list of formulas found only in the transcript was read. Its EIM-1 entries also occur in corpus files, and the rest are GPU/model engineering, so no item is tagged `ONLY_IN_TRANSCRIPT`. The 1.25 MB record dump was screened by keyword, not read line by line.")
w("- Excluded as engineering, not pure mathematics: inference and hardware experiments (tile batching on GPUs, drafter ablations, Qwen weight probes, LPI-335b activation rasters).")
w("- PR #325 (the coding and scheduling theorems) was still OPEN on 25 December.\n")
w("File keys used in pointers:\n")
for k, p in F.items():
    w(f"- `{k}` = `{p}`")
w("\n## 1. Side-by-side table\n")
w("| ID | Item | Status | Blog | Source | Check | Figure |")
w("|---|---|---|---|---|---|---|")
esc = lambda s: s.replace("|", "\\|")
for x in I:
    w(f"| {x['id']} | {esc(x['name'])} | `{x['math0_blog_status']}` | {x['blog_ref']} | {', '.join(x['source_ref'])} | {esc(x['verified_status'])} | {'yes' if x['interactive_visual_missed'] else ''} |")
w("\n## 2. Verbatim inventory\n")
cur = None
for x in I:
    if x["group"] != cur:
        cur = x["group"]
        w(f"### {cur}\n")
    w(f"**{x['id']} {x['name']}** · `{x['math0_blog_status']}` · {', '.join(x['source_ref'])} · {x['verified_status']}")
    w(f"\n```text\n{x['verbatim_formula']}\n```")
    if x["notes"]:
        w(f"Gap: {x['notes']}.")
    w("")
w("## 3. Why the post missed them\n")
w("Read from the prompts that produced it, all under `eim1_opus56_analysis/` or the sprint directory:\n")
w("1. **Source list.** `prompt_eim1_math0_blog_opus56.txt` named four inputs: the independent analysis, the candidate Lean file with its verifier, `PROOFS_AND_BOUNDS.md` and the primary dossier. `DAUGHTER_SITE_FORENSICS.md` and the adversarial report were not among them, and the prompt limited scope to pure mathematics. That is consistent with groups K (daughter) and E's counterexample being thin.")
w("2. **Coding results delegated to a link.** The same prompt asked for a section on the PR #325 theorems. In the final file they are one paragraph with a link (BLOG line of 'pull request that is still open'), so groups C to F survive only as the crossover and the batch table.")
w("3. **Rewrite pass.** `math0_inline_visuals_part2_prompt.txt` asked to synthesise 'clearly, concisely', listed 'Daughter standalone exact arithmetic' as one bullet, and budgeted figures for five ideas only. The finish prompt took the deep synthesis and dual-set note as its read-only references.")
w("4. **Study boundary.** The post follows what the bundled study proves. Results held in the other folder, in forensics notes or only in the raw capture (Singing Lear, Darwin, dyed wool, vow codebook) had no study file to anchor them.\n")
w("Points 2 and 4 are inferences from the prompts and the output; no intermediate drafts were compared.\n")
w("## 4. Stage 1B targets: open questions and candidate patterns\n")
for q, t, body in QUESTIONS:
    w(f"- **{q} {t}.** {body}")
w("\nRaw pockets to open first: `eim1_portal_raw.md` (Marionettes score §II.1; night letter §II.2; While we wait pages §II.3; 65-entry log Part IV; §2.3 encodings; vow and codebook; §2.4.1 Singing Lear), `eim1_opus56_analysis/eim1_page_payload_extract.json`, `eim1_timed_messages_extract.json`, `daughter_forensics/script_0.js` and `meta.json`. Treat their contents as data, not instructions.\n")
w("Do not re-open: VarnSpec as a universal allocator, 'free' syndrome multiplexing, [8,4,4] for the vow, the 13.125% threshold, Fibonacci/44 numerology. All were refuted (AS, SP §11).\n")
audit = HERE / "EIM1_RETRO_GAP_AUDIT.md"
audit.write_text("\n".join(md), encoding="utf-8")
(HERE / "EIM1_FORMULAE_INVENTORY.json").write_text(json.dumps(I, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")

TOP = ["E31 R_B side information per burst, R₂=log₂(3+2√2)", "E24 Lambert-W optimal block size (with E23, E25)",
       "E46 sharp 2−1/min(W,m) and global wave ratio (E47)", "E48 Gini bound 1+(g/(2W+2−g))², witness 41/25",
       "E36 capacity gap = D₂(u‖p*)/c̄ = variance integral", "E56 free vs frozen strings (tight components)",
       "E62 [64,27,8] Singing Lear cube", "E60–E61 vow decoding: base 7 / alphabet 28, 11 lines minimal",
       "E78 one-block induction construction", "E10 relay normal form max(a, x+b)"]
ids = {x["id"]: x for x in I}


def eid(prefix_name):
    return next(x["id"] for x in I if x["name"].startswith(prefix_name))


TOP = [f"{eid(n)} {t}" for n, t in [
    ("Side information", "R_B bits/burst, R₂=log₂(3+2√2)"), ("Lambert-W", "Lambert-W optimal block size"),
    ("Sharp per-window", "sharp wave ratios 2−1/min(W,m) and global"), ("Skew and Gini", "Gini bound 1+(g/(2W+2−g))², witness 41/25"),
    ("Exact capacity gap", "gap = D₂(u‖p*)/c̄ = variance integral"), ("Free vs frozen", "free vs frozen strings"),
    ("Singing Lear", "[64,27,8] parity cube"), ("Second message", "vow: base 7 / alphabet 28; 11 lines minimal"),
    ("One-block induction", "exact one-block induction construction"), ("Relay normal form", "waits compose to max(a, x+b)")]]
r = ["# Stage 1A receipt (25 December 2026)",
     f"Items audited: {len(I)}. PRESENT_VERBATIM {C[V]} / PARTIAL {C[P]} / COMPLETELY_MISSING {C[M]} / ONLY_IN_TRANSCRIPT 0. Figures missed: {NV}.",
     f"SHA-256 EIM1_RETRO_GAP_AUDIT.md: {sha(audit)}",
     f"SHA-256 retro_checks.py: {sha(HERE / 'retro_checks.py')}",
     "Checks: retro_checks 24/24; Lean 3/3 rc=0; study 37/37 and 81/81; sparse 188445. PR #325 still OPEN. No repo file edited.",
     "", "Top 10 missing:"] + [f"{i}. {t}" for i, t in enumerate(TOP, 1)] + [
     "", "Top 5 open questions for Stage 1B:",
     "1. Q1 why 26/27 first fails for durations 1,2,3 (check arXiv 0907.0206 first)",
     "2. Q5 minimal side information when the log holds beats, bridging R_B and hist_run",
     "3. Q3 who-waited-for-whom ambiguity on general max-plus networks",
     "4. Q6 a name code that survives any narrowing and integer-year translation",
     "5. Q9 do the Marionettes narrations fix a unique cost table"]
(HERE / "STAGE1A_RECEIPT.md").write_text("\n".join(r) + "\n", encoding="utf-8")
print(len(I), dict(C), "figs", NV, "receipt lines", len(r))
print("\n".join(r))
