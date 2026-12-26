from fractions import Fraction

# EXACT CHECK: For E1 cap E2 = empty (alpha = 0), what is the EXACT minimax cost c
# achievable by:
#   Move 3: choose F3 = (f1 in E1, f2 in E2) with f1 + f2 = c.
#           Adversary picks a <= 1 - f1, b <= 1 - f2, a + b <= 1 (wlog a <= b if f1 == f2).
#   Move 4: choose F4 = (p1 in A3, p2 in A3bar, q1 in B3, q2 in B3bar) with sum = c.
#           Adversary picks x1 <= a-p1, x2 <= 1-a-p2, y1 <= b-q1, y2 <= 1-b-q2, x1+x2+y1+y2 <= 1.
#   Moves 5, 6, 7: cover the surviving 4x4 region in E1 x E2 using 3 static rectangles of cost <= c!
#   (PLUS check if 4 static rectangles after Move 3 ALREADY kill (a, b)!)
#   (PLUS check Fano Static Killing Lemma on any triple {Ei, Ej, El} with empty triple intersection!)

# First: exact minimum cost of covering an L-shape L(a, b) = ([0,a]x[0,1]) cup ([0,1]x[0,b])
# with 4 static rectangles!
# Any 4-rectangle cover of L(a, b) (with a <= b) can be tested against ALL structural tilings:
def static4_L_cost(a, b):
    if a > b:
        a, b = b, a
    if a == 0:
        # Just [0, 1] x [0, b]: 2x2 grid gives 1/2 + b/2; 4 vertical strips gives 1/4 + b!
        return min(Fraction(1, 2) + b / 2, Fraction(1, 4) + b)
    # Tiling 1: 2 on [0,a]x[0,1] (cost a + 1/2), 2 on [a,1]x[0,b] (cost b + (1-a)/2)
    c1 = max(a + Fraction(1, 2), b + (1 - a) / 2)
    # Tiling 2: 1 on [0,a]x[b,1] (cost a + 1 - b), 3 vertical strips on [0,1]x[0,b] (cost b + 1/3)
    c2 = max(a + 1 - b, b + Fraction(1, 3))
    # Tiling 3: 2 on [0,a]x[b,1] (cost a + (1-b)/2), 2 on [0,1]x[0,b] (cost b + 1/2)
    c3 = max(a + (1 - b) / 2, b + Fraction(1, 2))
    # Tiling 4: split [0,1]x[0,h] into 2x1 (cost 1/2 + h), [0,a]x[h,1] (cost a + 1 - h), [a,1]x[h,b] (cost 1 - a + b - h)
    # Optimal h: equalize 1/2 + h with max(a + 1 - h, 1 - a + b - h):
    #   1/2 + h = M - h => h = (M - 1/2)/2, cost = (M + 1/2)/2, valid if h in [0, b]!
    M = max(a + 1, 1 - a + b)
    h = (M - Fraction(1, 2)) / 2
    if 0 <= h <= b:
        c4 = Fraction(1, 2) + h
    elif h > b:
        c4 = max(Fraction(1, 2) + b, M - b)
    else:
        c4 = max(Fraction(1, 2), M)
    # Tiling 5: 3 on [0,a]x[0,1]? (since a <= b, worse than Tiling 2)
    # Tiling 6: 1 on [0,a]x[b,1] (cost a+1-b), 1 on [0,x]x[0,b] (cost x+b), 2 on [x,1]x[0,b] split horizontally (cost 1-x + b/2)!
    # Optimal x: x + b = 1 - x + b/2 => 2x = 1 - b/2 => x = 1/2 - b/4 => cost = 1/2 + 3b/4!
    c6 = max(a + 1 - b, Fraction(1, 2) + Fraction(3, 4) * b)
    # Tiling 7: symmetric Tiling 6 on [a,1]x[0,b]:
    #   [a, 1] x [0, b] gets 1 rect (cost 1-a+b), [0, a] x [0, 1] gets 3? worse.
    # Tiling 8: split [0, a] x [h, 1] (a+1-h), [a, x] x [0, b] (x-a+b), [x, 1] x [0, b] (1-x+b), [0, a] x [0, h] (a+h)?
    #   Better: 2 horizontal on [0, a] x [0, 1] is already Tiling 1!
    return min(c1, c2, c3, c4, c6)

# Check static4_L_cost on grid of (a, b) with a <= b, a + b <= 1:
print("=== Static 4-rectangle cover of L(a, b) ===")
for c_test in [Fraction(3, 4), Fraction(4, 5), Fraction(5, 6), Fraction(7, 8)]:
    lim = 1 - c_test / 2
    worst = Fraction(0)
    worst_ab = None
    for ai in range(0, 25):
        a = Fraction(ai, 48)
        if a > lim:
            continue
        for bi in range(ai, 49 - ai):
            b = Fraction(bi, 48)
            if b > lim:
                continue
            val = static4_L_cost(a, b)
            if val > worst:
                worst = val
                worst_ab = (a, b)
    print(f"  At c={c_test} ({float(c_test):.4f}), lim={lim}: worst static4 = {worst} ({float(worst):.4f}) at {worst_ab}")

# NOW TEST ADAPTIVE MOVE 4 WITH 3 STATIC FINISHING RECTANGLES!
# Given (a, b) with a <= b, a + b <= 1, and budget c:
# Strategy for Move 4: put p1 = a (ALL of A3!) in F4, plus q2 = min(1 - b, c - a) in B3bar,
# plus remaining rem = c - a - q2 split between p2 (in A3bar) and q1 (in B3)!
# Wait: let's also allow p1 < a? No, first test p1 = a (which kills x1 = 0!) and optimize (p2, q1, q2)!
# With x1 = 0, the surviving set in E1 x E2 consists of:
#   - Block 1: A3 x (B_{3,4} cup Bbar_{3,4})   -> size a x (y1 + y2)
#   - Block 2: Abar_{3,4} x B3                 -> size x2 x b
#   - Block 3: Abar_{3,4bar} x B_{3,4}         -> size (1 - a - x2) x y1
# Wait: combine Block 1, Block 2, Block 3 nicely by ordering coordinates!
#   E1 = [0, a] (A3)  |  [a, a + x2] (Abar_{3,4})  |  [a + x2, 1] (Abar_{3,4bar})
#   E2 = [0, y1] (B_{3,4})  |  [y1, b] (B_{3,4bar})  |  [b, b + y2] (Bbar_{3,4})  |  [b + y2, 1] (dead!)
# LOOK AT THE SURVIVING REGION IN THAT 3x3 GRID (widths w0=a, w1=x2, w2=1-a-x2; heights h0=y1, h1=b-y1, h2=y2):
#   Row 2 (height y2):      [X, ., .]   (only col 0: a x y2)
#   Row 1 (height b - y1):  [., X, .]   (only col 1: x2 x (b - y1))  <-- WAIT! CHECK THIS!!
#     Does A3 x B_{3,4bar} survive E4? NO! A3 is outside E4 (x1=0) and B_{3,4bar} is outside E4!
#     So (col 0, row 1) is DEAD!!
#   Row 0 (height y1):      [X, X, X]   (ALL 3 cols: 1 x y1)!!
# OH!! MY!! GOD!! LOOK AT THAT SURVIVING SHAPE!!
#   - Row 0: ALL of E1 x B_{3,4}               (width 1, height y1)
#   - Row 1: ONLY Abar_{3,4} x B_{3,4bar}      (width x2, height b - y1)
#   - Row 2: ONLY A3 x Bbar_{3,4}              (width a, height y2)
# IT IS THREE COMPLETELY DISJOINT-IN-Y RECTANGLES (or 1 wide bottom strip + 2 upper rectangles)!!
# WAIT A SECOND!! CHECK IF (col 0, row 0) AND (col 0, row 2) CAN BE COMBINED INTO ONE RECTANGLE A3 x (y1 + y2)!!
# YES!! Because rectangle = (subset of E1) x (subset of E2) — DOES NOT HAVE TO BE CONTIGUOUS!!
# SO THE 3 RECTANGLES ARE:
#   - Bottom strip:  [0, 1] x [0, y1]        (size 1 x y1)
#   - Middle block:  [a, a+x2] x [y1, b]     (size x2 x (b - y1))
#   - Top block:     [0, a] x [b, b+y2]      (size a x y2)
# AND WE CAN COVER THOSE WITH 3 STATIC RECTANGLES IN SEVERAL WAYS!

def static3_after_move4(a, b, x2, y1, y2):
    # Surviving set = (E1 x Y1) union (X2 x Y1bar) union (A3 x Y2),
    # where |E1|=1, |A3|=a, |X2|=x2, |X2bar|=1-a-x2; |Y1|=y1, |Y1bar|=b-y1, |Y2|=y2.
    # Remember: any subset of E1 x any subset of E2 is a valid rectangle!
    best = Fraction(99)
    # Option A: 1 rect on X2 x Y1bar (x2 + b - y1), 1 rect on A3 x (Y1 cup Y2) (a + y1 + y2),
    #           1 rect on A3bar x Y1 (1 - a + y1)!
    best = min(best, max(x2 + b - y1, a + y1 + y2, 1 - a + y1))
    # Option B: 1 rect on (A3 cup X2) x (Y1bar cup Y2)? No, that's a + x2 + b - y1 + y2.
    #           Actually, split E1 x Y1 into 2 parts, and combine the 2 upper blocks into 1 rect!
    #           Upper rect = (A3 cup X2) x (Y1bar cup Y2): cost a + x2 + (b - y1) + y2!
    #           Wait: what if y2 == 0?! Then upper rect is JUST X2 x Y1bar (cost x2 + b - y1),
    #           and bottom strip E1 x Y1 gets TWO rects: [0,1/2] x Y1 and [1/2,1] x Y1 (cost 1/2 + y1)!!
    if y2 == 0:
        best = min(best, max(x2 + b - y1, Fraction(1, 2) + y1))
        # Or combine X2 x (Y1 cup Y1bar) = X2 x B3 (cost x2 + b) + 2 rects on (E1\X2) x Y1 (cost (1-x2)/2 + y1)!
        best = min(best, max(x2 + b, (1 - x2) / 2 + y1))
        # Or 3 rects on E1 x B3? If y1 == b, Y1bar is empty, so 3 vertical strips on E1 x Y1: cost 1/3 + y1!
        if y1 == b:
            best = min(best, Fraction(1, 3) + y1)
        # Or split Y1 into [0, h] and [h, y1]:
        #   Rect 1: E1 x [0, h]? No, cost 1 + h.
        #   Rect 1: X2 x (B3 \ [0, h]) (cost x2 + b - h), Rect 2: [0, 1/2] x [0, h] + ...
        #   Better: Rect 1 = X2 x B3 (cost x2 + b) already checked!
        #   Rect 1 = [0, 1/3] x Y1? No, leaves X2 x Y1bar.
        #   What if we cover X2 x Y1bar + part of E1 x Y1 with 2 rects:
        #     Rect 1 = (X2 cup U) x Y1bar? No, Y1bar only needs X2!
        #     Rect 1 = X2 x [h, b] (cost x2 + b - h),
        #     Rect 2 = (E1 \ X2) x [h, y1] (cost 1 - x2 + y1 - h),
        #     Rect 3 = E1 x [0, h]? No, 1 + h is too big!
        #     Instead, split X2 into X2a (u) and X2b (x2 - u) and split Y1bar into nothing:
        #     Rect 1 = X2 x [0, b/2]? Doesn't cover (E1\X2) x Y1.
        #     Split E1\X2 into two halves of size (1-x2)/2:
        #       Wait: Rect 1 = X2 x (Y1bar cup [0, h]) (cost x2 + b - y1 + h)
        #       Rect 2 = [0, (1-x2)/2] x Y1 + X2 x [h, y1]? No, cost (1+x2)/2 + y1 - h...
        #     Let's check: Rect 1 = X2 x Y1bar (x2 + b - y1), Rect 2 = (1/2) x Y1, Rect 3 = (1/2) x Y1 (1/2 + y1) — ALREADY IN!
        #     What if X2 x Y1bar is split into 2 rects, and E1 x Y1 gets 1 rect (1 + y1)? Too big!
        #     What if X2 is small and y1 is large:
        #       Rect 1 = (E1 \ X2)_left x Y1  (cost (1-x2)/2 + y1) -- WAIT, we can shift part of X2 into Rect 2/3!
        #       Put ALL of X2 in Rect 1 covering X2 x Y1bar AND X2 x [0, y1] = X2 x B3 (cost x2 + b),
        #       and 2 rects on (E1\X2) x Y1 (cost (1-x2)/2 + y1) — ALREADY IN!
        #       OR: Rect 1 covers X2 x (Y1bar cup Y1_top) where |Y1_top| = u in [0, y1]: cost x2 + b - y1 + u.
        #           Rect 2 & 3 cover (E1\X2) x Y1 AND X2 x Y1_bot? No, they can cover:
        #           Rect 2 = ((E1\X2)_1 cup X2_1) x Y1? No, Y1_bot is smaller!
        #           Split E1 into 3 pieces of size s1, s2, s3 with s1 + s2 + s3 = 1, where X2 subset piece 1 (s1 >= x2):
        #             Rect 1 = piece1 x B3 (cost s1 + b)
        #             Rect 2 = piece2 x Y1 (cost s2 + y1)
        #             Rect 3 = piece3 x Y1 (cost s3 + y1)!
        #           Equalize s1 + b = s2 + y1 = s3 + y1 with s1 + s2 + s3 = 1, s1 >= x2!
        #           s2 = s3 = s1 + (b - y1), so 3*s1 + 2*(b - y1) = 1 => s1 = (1 - 2*(b - y1))/3!
        #           If s1 >= x2: cost = s1 + b = (1 + b + 2*y1)/3!!
        #           If s1 < x2: set s1 = x2, s2 = s3 = (1 - x2)/2 -> ALREADY IN!
        s1_opt = (1 - 2 * (b - y1)) / 3
        if s1_opt >= x2:
            best = min(best, s1_opt + b)
    else:
        # y2 > 0:
        # Option C: 1 rect = A3 x (Y1 cup Y2) (cost a + y1 + y2),
        #           plus 2 rects covering (A3bar x Y1) cup (X2 x Y1bar):
        #   SubC1: X2 x B3 (x2 + b) + (A3bar \ X2) x Y1 (1 - a - x2 + y1)
        best = min(best, max(a + y1 + y2, x2 + b, 1 - a - x2 + y1))
        #   SubC2: split A3bar into piece1 (supset X2, size s1 >= x2) x B3 and piece2 (size 1 - a - s1) x Y1:
        #     Equalize s1 + b = (1 - a - s1) + y1 => 2*s1 = 1 - a + y1 - b => s1 = (1 - a + y1 - b)/2
        s1c = (1 - a + y1 - b) / 2
        if x2 <= s1c <= 1 - a:
            best = min(best, max(a + y1 + y2, s1c + b))
        # Option D: 1 rect = (A3 cup X2) x (Y1bar cup Y2) (cost a + x2 + b - y1 + y2),
        #           2 rects on E1 x Y1 (cost 1/2 + y1)!
        best = min(best, max(a + x2 + b - y1 + y2, Fraction(1, 2) + y1))
        # Option E: 1 rect = A3 x Y2 (cost a + y2), 1 rect = X2 x Y1bar (cost x2 + b - y1), 1 rect = E1 x Y1 (1 + y1 - too big)
        # Option F: 1 rect = X2 x Y1bar (cost x2 + b - y1),
        #           2 rects covering (E1 x Y1) cup (A3 x Y2):
        #   Put A3 subset piece1 (size s1 >= a): piece1 x (Y1 cup Y2) (cost s1 + y1 + y2),
        #   piece2 (size 1 - s1) x Y1 (cost 1 - s1 + y1)!
        #   Equalize s1 + y1 + y2 = 1 - s1 + y1 => s1 = (1 - y2)/2!
        s1f = (1 - y2) / 2
        if a <= s1f <= 1:
            best = min(best, max(x2 + b - y1, s1f + y1 + y2))
        else:
            best = min(best, max(x2 + b - y1, a + y1 + y2, 1 - a + y1))
        # Option G: split E1 into 3 pieces: P1 supset A3 (covers Y1 cup Y2), P2 supset X2 (covers B3), P3 (covers Y1)!
        #   Sizes s1 >= a, s2 >= x2, s3 >= 0, s1 + s2 + s3 = 1!
        #   Costs: s1 + y1 + y2, s2 + b, s3 + y1!
        #   Minimum max of (s1 + c1, s2 + c2, s3 + c3) over s1 >= a, s2 >= x2, s3 >= 0, sum = 1:
        #   Water-filling / exact closed form!
        c1, c2, c3 = y1 + y2, b, y1
        # Check unconstrained equal point: T = (1 + c1 + c2 + c3)/3
        T = (1 + c1 + c2 + c3) / 3
        if T - c1 >= a and T - c2 >= x2 and T - c3 >= 0:
            best = min(best, T)
        else:
            # One or two lower bounds tight:
            # s1 = a: equalize s2+c2 and s3+c3 with s2+s3 = 1-a, s2 >= x2
            T1 = max(a + c1, max(x2 + c2, (1 - a + c2 + c3) / 2))
            if (1 - a + c2 + c3) / 2 - c3 < 0:
                T1 = max(a + c1, 1 - a + c2)
            # s2 = x2: equalize s1+c1 and s3+c3 with s1+s3 = 1-x2, s1 >= a
            T2 = max(x2 + c2, max(a + c1, (1 - x2 + c1 + c3) / 2))
            if (1 - x2 + c1 + c3) / 2 - c3 < 0:
                T2 = max(x2 + c2, 1 - x2 + c1)
            # s3 = 0: equalize s1+c1 and s2+c2 with s1+s2 = 1, s1>=a, s2>=x2
            T3 = max(c3, a + c1, x2 + c2, (1 + c1 + c2) / 2)
            best = min(best, T1, T2, T3)
    return best

# NOW TEST IF c = 5/6 (OR 7/8 OR 4/5 OR 3/4) WINS FOR ALL (a, b) ON E1 cap E2 = empty!!
print("\n=== Testing Move 4 (p1 = a) + 3 static rectangles ===")
for c_test in [Fraction(7, 8), Fraction(17, 20), Fraction(5, 6), Fraction(4, 5), Fraction(3, 4)]:
    lim = 1 - c_test / 2
    worst_overall = Fraction(0)
    worst_case = None
    # Grid over (a, b) with denom 24
    for ai in range(0, 13):
        a = Fraction(ai, 24)
        if a > lim:
            continue
        for bi in range(ai, 25 - ai):
            b = Fraction(bi, 24)
            if b > lim:
                continue
            # Check static 4 first!
            s4 = static4_L_cost(a, b)
            if s4 <= c_test:
                continue
            # Try several Move 4 allocations (p1 = a, q2, q1, p2) with a + q2 + q1 + p2 = c_test!
            best_for_ab = s4
            rem = c_test - a
            # Try q2 = min(1 - b, rem) (kills y2 as much as possible!) AND also varying q2, q1!
            for q2_i in range(0, 25):
                q2 = Fraction(q2_i, 24)
                if q2 > 1 - b or q2 > rem:
                    continue
                rem2 = rem - q2
                # Only try q2 == min(1-b, rem) or endpoints to keep fast
                if q2 != min(1 - b, rem) and q2 != 0:
                    continue
                for q1_i in range(0, 25):
                    q1 = Fraction(q1_i, 24)
                    if q1 > b or q1 > rem2:
                        continue
                    p2 = min(1 - a, rem2 - q1)
                    # Adversary maximizes static3_after_move4 over:
                    #   0 <= x2 <= 1 - a - p2
                    #   0 <= y1 <= b - q1
                    #   0 <= y2 <= 1 - b - q2
                    #   x2 + y1 + y2 <= 1!
                    # Notice static3_after_move4 is non-decreasing in (x2, y1, y2)!!
                    # So adversary only picks maximal (x2, y1, y2) on the boundary!
                    Xmax = 1 - a - p2
                    Y1max = b - q1
                    Y2max = 1 - b - q2
                    adv_worst = Fraction(0)
                    # Grid over adversary's (x2, y1, y2) with denom 24 (step 1/24)
                    for y2_i in range(0, int(Y2max * 24) + 1):
                        y2 = Fraction(y2_i, 24)
                        for y1_i in range(0, min(int(Y1max * 24), 24 - y2_i) + 1):
                            y1 = Fraction(y1_i, 24)
                            x2 = min(Xmax, 1 - y1 - y2)
                            if x2 < 0:
                                continue
                            val = static3_after_move4(a, b, x2, y1, y2)
                            if val > adv_worst:
                                adv_worst = val
                                if adv_worst >= best_for_ab:
                                    break
                        if adv_worst >= best_for_ab:
                            break
                    if adv_worst < best_for_ab:
                        best_for_ab = adv_worst
            if best_for_ab > worst_overall:
                worst_overall = best_for_ab
                worst_case = (a, b, s4)
    print(f"c_test={c_test} ({float(c_test):.4f}): worst minimax cost = {worst_overall} ({float(worst_overall):.4f}) at {worst_case}")
