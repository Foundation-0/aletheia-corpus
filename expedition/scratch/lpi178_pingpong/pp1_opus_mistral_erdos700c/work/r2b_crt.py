"""
Round 2 (Model B) — Orthogonal unlock: CRT digit-budget criterion.

THEORY:
For squarefree n, S ⊆ primes(n), P = prod(S). A witness k = P*t (t ≥ 1, P*t < n)
is in all digit boxes iff for each p ∈ S:  ((P/p)*t) ≼_p (n/p).

Since P/p is invertible mod p^m, as t varies mod p^{m_p} the value X = (P/p)*t
ranges uniformly over Z/p^{m_p}. The condition X ≼_p (n/p) restricts X to the
digit box Σ_p(n/p), which has size T_p(n/p) = ∏(d_i+1).

By CRT across distinct primes, the number of good t mod M = ∏ p^{m_p} is
∏ T_p(n/p). The density of good t is ∏ T_p(n/p) / ∏ p^{m_p}.

For m_p = ceil(log_p(n/p)) (enough digits to cover n/p), p^{m_p} ≈ p*(n/p).
So density ≈ ∏ T_p(n/p) / ∏ (p*n/p) = ∏ T_p(n/p) / (P * n^|S| / P) = ∏ T_p(n/p) / n^|S|.

Expected number of good t in [1, n/P):
  E = (n/P) * ∏ T_p(n/p) / n^|S|

log E = log n - log P + ∑ log T_p(n/p) - |S|*log n
      = ∑ log T_p(n/p) - log P - (|S|-1)*log n

Define DIGIT BUDGET: B(S) = ∑_{p∈S} log T_p(n/p) - log P - (|S|-1)*log n

Criterion: B(S) > 0 ⇒ co-dominable (heuristically).
n/f(n) ≈ max{ P : B(S) > 0 }.

We test this against exact computation.
"""
import sys, os, math, random
from math import prod, log

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from r2_engine import primes_upto, factorint, digits_of, nf_dfs, codominable_mine

def T_val(m, p):
    """T_p(m) = prod(d_i+1) for base-p digits of m."""
    return prod(d + 1 for d in digits_of(m, p))

def digit_budget(n, S):
    """B(S) = sum log T_p(n/p) - log P - (|S|-1)*log n."""
    P = prod(S)
    L = log(n)
    s = sum(log(T_val(n // p, p)) for p in S)
    return s - log(P) - (len(S) - 1) * L

def test_criterion():
    rnd = random.Random(31337)
    print("=== CRT digit-budget criterion vs exact co-dominability ===", flush=True)
    for y in [23, 29, 31]:
        ps = primes_upto(y)
        print(f"\n  y={y} (primes: {ps})", flush=True)
        # Test all pairs and triples from random subsets
        tp = fp = tn = fn = 0  # true pos, false pos, true neg, false neg
        examples_fp = []
        examples_fn = []
        for _ in range(200):
            S_sub = [p for p in ps if rnd.random() < 0.6]
            if len(S_sub) < 3:
                continue
            n = prod(S_sub)
            Ss = sorted(S_sub)
            # test all pairs
            for i in range(len(Ss)):
                for j in range(i + 1, len(Ss)):
                    S2 = (Ss[i], Ss[j])
                    ok, k = codominable_mine(n, S2)
                    B = digit_budget(n, S2)
                    pred = B > 0
                    if ok and pred:
                        tp += 1
                    elif ok and not pred:
                        fn += 1
                        if len(examples_fn) < 5:
                            examples_fn.append((n, S2, B, k))
                    elif not ok and pred:
                        fp += 1
                        if len(examples_fp) < 5:
                            examples_fp.append((n, S2, B))
                    else:
                        tn += 1
        total = tp + fp + tn + fn
        print(f"    pairs: TP={tp} FP={fp} TN={tn} FN={fn}  accuracy={100*(tp+tn)/max(total,1):.1f}%", flush=True)
        if examples_fp:
            print(f"    FP examples (B>0 but not co-dominable): {examples_fp[:3]}", flush=True)
        if examples_fn:
            print(f"    FN examples (B<=0 but co-dominable): {[(n,S2,round(B,2)) for n,S2,B,k in examples_fn[:3]]}", flush=True)

    # Now test: does B(S) predict the MAXIMUM co-dominable set?
    print("\n=== B(S) as predictor of max saving ===", flush=True)
    for y in [13, 17, 19, 23, 29]:
        ps = primes_upto(y)
        n = prod(ps)
        # exact
        best_exact, S_exact, steps = nf_dfs(n, ps)
        # predicted: find max P such that B(S) > 0 via branch and bound
        best_pred = max(ps)
        best_S_pred = (max(ps),)
        # search over subsets ordered by product descending
        from itertools import combinations
        for r in range(2, len(ps) + 1):
            for S in combinations(ps, r):
                P = prod(S)
                if P <= best_pred:
                    continue
                B = digit_budget(n, list(S))
                if B > 0:
                    # verify
                    ok, k = codominable_mine(n, list(S))
                    if ok:
                        best_pred = P
                        best_S_pred = S
        L = log(n)
        print(f"  y={y:3d} exact n/f={best_exact:>9d} S={S_exact}", flush=True)
        print(f"         pred  n/f={best_pred:>9d} S={best_S_pred}  match={best_exact==best_pred}", flush=True)
        print(f"         logR/loglog^2: exact={log(best_exact)/log(L)**2:.3f} pred={log(best_pred)/log(L)**2:.3f}", flush=True)

def reconciliate():
    """Reconcile attack C (80-95%) with witness analysis (44%)."""
    print("\n=== Reconciling co-dominability rates ===", flush=True)
    rnd = random.Random(999)
    y = 29
    ps = primes_upto(y)
    agree = disagree = 0
    for _ in range(200):
        S = [p for p in ps if rnd.random() < 0.5]
        if len(S) < 4:
            continue
        n = prod(S)
        Ss = sorted(S)
        for i in range(len(Ss)):
            for j in range(i + 1, len(Ss)):
                p, q = Ss[i], Ss[j]
                ok1, k1 = codominable_mine(n, (p, q))
                # brute force: check ALL k that are multiples of pq
                P = p * q
                ok2 = False
                k2 = None
                for t in range(1, (n - 1) // P + 1):
                    k = P * t
                    if k >= n:
                        break
                    from r2_engine import leq_digits
                    if leq_digits(k, n, p) and leq_digits(k, n, q):
                        ok2 = True
                        k2 = k
                        break
                if ok1 == ok2:
                    agree += 1
                else:
                    disagree += 1
                    if disagree <= 5:
                        print(f"  DISAGREE n={n} ({p},{q}): leapfrog={ok1},{k1} brute={ok2},{k2}", flush=True)
    print(f"  leapfrog vs brute-force: agree={agree} disagree={disagree}", flush=True)

if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("all", "recon"):
        reconciliate()
    if which in ("all", "crit"):
        test_criterion()
