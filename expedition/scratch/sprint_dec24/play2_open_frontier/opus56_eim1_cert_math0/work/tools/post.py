import sys
base, out, n = sys.argv[1], sys.argv[2], sys.argv[3]
s = open(base).read()
def rep(old, new):
    global s
    assert s.count(old) == 1, (s.count(old), old[:70])
    s = s.replace(old, new)
def after(old, new): rep(old, old + new)

after("and that forces $g_n$ to divide 2.\n", r"""
Lean proves the formula for every whole $m$ and every $n\ge1$, as `return_grid`. When $m$ is negative the sizes $|V_r|$ and $|U_r|$ take the place of $V_r$ and $U_r$.
""")

after("and their examples agree with our formula.\n", r"""
### The law without real numbers

Our paper proof of this law speaks of $\beta$ as a real number. It has to say that one time of day is later than another, or that a gap is shorter than a day. The core of Lean has no real numbers, and none turn out to be needed.

Keep a time as $(a+b\beta)/q$ with whole $a$ and $b$. To find the sign of $a+b\beta$, read the whole numbers

$$aU_k+bU_{k+1},\qquad k=1,2,3,\dots$$

Divided by $U_k$ they tend to $a+b\beta$, so from some $k$ on they all have its sign. We take that as what the sign means. A year is now easy to follow, because $\beta(a+b\beta)=b+(a+mb)\beta$ and

$$bU_k+(a+mb)U_{k+1}=aU_{k+1}+bU_{k+2}.$$

The new row is the old row read one place further on. Its sign in the end is the same.

Does every pair settle on a sign? If $a$ and $b$ agree in sign, the answer is plain. If they do not, multiply by $\beta$. Either the signs now agree or the numbers have become smaller, and that cannot go on for ever (`trichotomy`).

The twin of a time is $(a+mb-b\beta)/q$. It stays between $-\beta$ and 1 for as long as the clock runs (`run_twin`).

Now suppose the clock stands at a place that differs from its start by $A+B\beta$ with whole $A$ and $B$. The bounds on the place and on its twin, for this year and the year before, leave only $A=B=0$ (`home_of_whole`). What remains is a question about remainders, and the answer is the theorem `period_law`:

> Let $m\ge1$ and $n\ge1$ be whole numbers and let $p/q$ be a fraction in lowest terms with $0\le p<q$. The clock that starts at $p/q$ stands there again after $n$ years exactly when $q$ divides $g_n$.

Lean also has that every fraction does come home (`every_fraction_returns`) and that it comes home at the end of a letter, never in the middle of one (`home_ends_letter`). For 19:30 it confirms 24 years and nothing sooner (`half_past_seven`).
""")

after("| 4 | up to 31 | $30/31$ | 61,568 | 13 | 6 | 34,991 |\n", r"""
The first two rows are Lean theorems, `fails_26_27` and `fails_27_28`, and `first_failure` adds that every fraction with a denominator up to 26 comes home. Lean decides each digit from two fractions, $2^{-64}$ apart, with $\beta$ between them. The last row and the digits of $\gamma_3$ come from a program that works in whole numbers.
""")

after("without it the cost still rises from 4 places to 8 and falls again after that.\n", r"""
Moving in step does not cure this. Let the twenty voices always move together, with no clumping and $p=6/25$. The cost of 1, 2, 4, 8, 16 and 32 places is then

$$0.290000,\quad0.629800,\quad0.893718,\quad0.982012,\quad0.958426,\quad0.891707.$$

Here eight places, the size of a Braille character, is the worst of the six. Lean checks the first row as `separate` and the second as `in_step_short` and `in_step`. For the simple code it proves that the cost, once it has begun to rise and then stopped rising, never rises again, as long as no whole line is empty (`single_dip`).
""")

after("| $R_B$ | 0 | $\\log_2(3+2\\sqrt2)\\approx2.5431$ | 3.7615 | 4.6073 | 6.6220 | 8.6256 |\n", r"""
Lean fixes this minimum to fifteen places by comparing powers of whole numbers. Rounded down, the values are

| $B$ | $R_B$ | Lean theorem |
|---:|---:|---|
| 2 | 2.543106606327223 | `rate_2` |
| 3 | 3.761461235540771 | `rate_3` |
| 4 | 4.607306164344508 | `rate_4` |
| 5 | 5.258278165954617 | `rate_5` |
| 6 | 5.788165855995968 | `rate_6` |
| 8 | 6.622006369264837 | `rate_8` |
| 16 | 8.625608052955048 | `rate_16` |
""")

after("| 6 | $3125z^6-178542z^5+328125z^4-257040z^3+98280z^2-18144z+1296$ |\n", r"""
Lean works out all five determinants from the matrix (`char_2` to `char_6`). It also shows, to six decimal places, where each polynomial has its largest root, since the polynomial is negative at one fraction and positive from the next one on (`largest_root_2` to `largest_root_6`).
""")

after("and all of them would have to be paid for by one burst.", "\n\nIn Lean, `late_story` says that all these stories leave the same dots and `late_injective` that no two of them are equal.")

rep(r"The period law is proved on paper for every $q$. Lean confirms it for $q\le40$, and the first program for $q\le60$ and for all 1,440 minutes of the day. The rule",
    r"In that study the period law is proved on paper for every $q$. Its Lean files confirm the law for $q\le40$, and its first program for $q\le60$ and for all 1,440 minutes of the day. The rule")

rep("""which was still open when we wrote this. The other newer results are proved on paper and tested by a separate program in ten groups, which gives the same output on every run.

That program and its proofs are not published yet, and here we give reasons and not full proofs.

They include the returns of the longer clocks, names that survive, stories of who waited for whom, the price of a second message, the counts for *Singing Lear*, the smallest machine for a dial, and the daughter's memory.
""", r"""which was still open when we wrote this.

Most of the other newer results are now in [a second study](https://github.com/Foundation-0/math0/tree/main/studies/eim1-exact-certificates), which has two parts that share nothing.

- Its 29 Lean files hold @N@ theorems, helpers included. They use the core of Lean and no library, and they have no gaps. No theorem uses the axiom of choice, so of Lean's three standard axioms at most two are left.

- Its Python program makes 24 checks in whole numbers and fractions. We damaged its claims in 50 ways, and all 50 were refuted.

The table says where to look.

| Part of this post | Theorems in Lean |
|---|---|
| Two-character clock | `return_grid`, `period_law`, `every_fraction_returns`, `golden_period` |
| Three-letter clock | `first_failure`, `fails_26_27`, `fails_27_28` |
| Letters that cost different amounts | `below_root`, `gap_identity`, `most_upper`, `redundancy`, `price_rule_misses`, `cheap_pair_loses` |
| The bits of the picture | `picture_bits`, `picture_entropy`, `shuffle_mean` |
| How long a character should be | `silence`, `doubling`, `clump_switch`, `single_dip`, `rare_switch`, `in_step`, `separate` |
| Waiting for a full line | `robin_channel`, `robin_wave`, `plan_lower`, `window_bound`, `global_bound`, `capped`, `uncapped`, `both_met` |
| The skew of the load | `byte_bound`, `byte_met` |
| A wait after a wait | `serial`, `parallel`, `normal_form`, `kernel`, `meeting` |
| How much a queue forgets | `runs_closed` |
| The price of a burst | `price_lower`, `price_two`, `rate_2` and its fellows, `char_2` and its fellows |
| What to write in the log | `joint_injective`, `wrap`, `fibre`, `fibre_bursts`, `beat_threshold`, `beat_rate` |
| What holds the dancer | `acts_iff`, `count_four`, `count_both`, `same_motion`, `move_least`, `tight_iff`, `release_iff` |
| Who waited for whom | `tree_count`, `tree_count_acyclic`, `two_way_street`, `order_cube` |
| Codes that are not perfect | `silent_lower`, `silent_met`, `message_optimum` |
| *Singing Lear* | `code_iff_free`, `dual_iff`, `code_distance`, `minimum_words`, `dual_distance`, `tag_unique` |
| The daughter | `match_wins`, `looks_back`, `pointer_total`, `order_blind`, `summary_bound` |
| Small counts from the archive | `winter_wool`, `darwin_diagonal`, `one_or_two`, `rhythm_game`, `ring_pairs`, `themes` |

What is still on paper, or rests on a program alone?

- For the longer clocks, the wall $\gamma_3$, that it is irrational, the test for every length of letter, and the bands for letters of one, three and four years. The program checks the twenty digits.

- For the length of a character, the Lambert formula and the full chance $P_m(w)$.

- For bursts, the step from the minimum to the length of a note, which uses Kraft's inequality, and the growth of $R_B$ with its constant $\kappa$.

- For *Singing Lear*, the table of how many versions have each number of ones. The program counts all $2^{27}$ of them.

- For the load, the closed curve for columns of any height. For the rhythms, the smallest machine for a dial.

- Everything that needs the daughter's weights or a test against chance.

For these we give reasons here and not full proofs.
""".replace("@N@", n))

rep("""Three questions from the first version of this post now have answers. Which fractions""",
    """Four questions from earlier versions of this post now have answers. The period law is a Lean theorem for every $q$, in [the law without real numbers](#the-law-without-real-numbers).

Which fractions""")
rep(r"1. Can the period law be proved in Lean for every $q$? The paper proof is short, but it needs the conjugate and a finite permutation.",
    r"1. Can Lean also find the wall $\gamma_3$? So far it knows only that the twenty digits lie between $25/26$ and $26/27$. A proof would have to carry the search to depth 161 and show that every fraction below the wall lies on a circle.")
open(out, "w").write(s)
