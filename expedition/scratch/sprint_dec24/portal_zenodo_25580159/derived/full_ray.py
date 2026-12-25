def full_ray():
    """Directed lower bounds for p*C-U_p via integer log(r)/r and sliding tents."""
    from array import array
    from itertools import compress
    cap = 150_000_000
    odd = bytearray([1]) * (cap // 2)
    odd[0] = 0
    for i in range(3, isqrt(cap) + 1, 2):
        if odd[i // 2]:
            k = i*i // 2
            odd[k::i] = bytes((len(odd)-1-k)//i + 1)
    P = array("I", [2])
    P.extend(compress(range(1, cap, 2), odd))
    del odd
    S, B = 1 << 80, 4096

    def base_log(t):
        # 30 downward-rounded terms of 2 atanh(t/(2B+t)), t<=B.
        return sum((2*S*t**j)//(j*(2*B+t)**j) for j in range(1,60,2))

    table = [base_log(t) for t in range(B+1)]
    check(9*S < 4*61*3**61 and 4*S < 7*(2*B)**7, "log remainders")
    def weight(p):
        k = p.bit_length()-1
        m = (B*p) >> k
        num, den = B*p-(m << k), B*p+(m << k)
        # residual z=num/den < 1/(2B). 2(z + z^3/3 + z^5/5).
        z = S*num//den
        zz = z*z >> 80
        rem = 2*z + (2*z*zz//3 >> 80) + (2*z*zz*zz//5 >> 160)
        return (k*table[B]+table[m-B]+rem)//p

    # k<=27. Each log table entry misses by <31, residual by <16.
    # Thus S log(p)/p is in [weight(p), weight(p)+1024].
    weights = [weight(p) for p in P]
    C = 9*weights[1]-8*(weights[0]+1024)
    a = b = l_sum = l_moment = r_sum = r_moment = 0
    counts = [0]*10
    best = [None, None]
    for i,p in enumerate(P):
        if p > 100_000_000:
            break
        counts[p//10_000_000] += 1
        while b < len(P) and 2*P[b] < 3*p:
            w = weights[b]+1024
            r_sum += w
            r_moment += P[b]*w
            b += 1
        w = weights[i]+1024
        l_sum += w
        l_moment += p*w
        r_sum -= w
        r_moment -= p*w
        while 2*P[a] <= p:
            w = weights[a]+1024
            l_sum -= w
            l_moment -= P[a]*w
            a += 1
        lower = p*(C+l_sum-3*r_sum) - 2*(l_moment-r_moment)
        if lower <= 0:
            raise ArithmeticError(f"unresolved tent at {p}")
        idx = int(p >= 5)
        if best[idx] is None or lower*lower*best[idx][1] < best[idx][0]*p:
            best[idx] = (lower*lower,p)
    check(sum(counts)==5_761_455 and P[sum(counts)-1]==99_999_989, "prime coverage")
    print("RH all 10^8 centers PASS, deciles", *counts)
    for num,p in best:
        floor = isqrt(num*10**24//(2*p*S*S))
        print("  min certified lower margin in group at p =",p,"scaled >= ",floor,"/ 10^12")
    check(best[0][1]==3 and best[1][1]==17,"tent minimizers of lower bounds")
