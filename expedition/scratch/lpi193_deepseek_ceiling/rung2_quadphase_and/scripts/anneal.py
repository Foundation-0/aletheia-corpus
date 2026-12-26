import random, sys, time

def make_monos(n):
    # monomial truth masks over 2^n points, as 64-bit-ish python ints
    N = 1 << n
    monos = []
    # constant
    m = 0
    for x in range(N):
        m |= 1 << x
    monos.append(('1', m))
    for i in range(n):
        m = 0
        for x in range(N):
            if (x>>i)&1: m |= 1<<x
        monos.append((f'x{i+1}', m))
    for i in range(n):
        for j in range(i+1,n):
            m = 0
            for x in range(N):
                if ((x>>i)&1) and ((x>>j)&1): m |= 1<<x
            monos.append((f'x{i+1}x{j+1}', m))
    return monos

def anneal(n, r, iters=200000, restarts=20, seed=1):
    random.seed(seed)
    N = 1 << n
    monos = make_monos(n)
    M = len(monos)
    masks = [m for _,m in monos]
    target_point = N-1
    desired = bytearray(N)
    for x in range(N):
        desired[x] = ((1 if x==target_point else 0) - r) % 3

    def random_form():
        # random subset of monomials
        return random.getrandbits(M)

    def form_truth(f):
        t = 0
        for i in range(M):
            if (f>>i)&1:
                t ^= masks[i]
        return t

    def objective(counts):
        bad = 0
        for x in range(N):
            if counts[x] % 3 != desired[x]:
                bad += 1
        return bad

    for restart in range(restarts):
        forms = [random_form() for _ in range(r)]
        truths = [form_truth(f) for f in forms]
        counts = [0]*N
        for t in truths:
            for x in range(N):
                if (t>>x)&1: counts[x]+=1
        obj = objective(counts)
        best = obj
        T0 = 2.0
        for it in range(iters):
            if obj == 0:
                return forms, obj
            T = T0 * (1 - it/iters) + 0.01
            k = random.randrange(r)
            b = random.randrange(M)
            # flip coeff b of form k
            old_t = truths[k]
            new_f = forms[k] ^ (1<<b)
            new_t = old_t ^ masks[b]
            changed = old_t ^ new_t  # exactly masks[b]
            # delta obj: flip counts on changed points; old val at those points was old_t
            delta = 0
            old_bad=0; new_bad=0
            bits = changed
            # iterate set bits
            while bits:
                lsb = bits & -bits
                x = lsb.bit_length()-1
                bits ^= lsb
                oldc = counts[x]
                if oldc % 3 != desired[x]: old_bad += 1
                if (old_t>>x)&1:
                    newc = oldc - 1
                else:
                    newc = oldc + 1
                if newc % 3 != desired[x]: new_bad += 1
            d = new_bad - old_bad
            if d <= 0 or random.random() < pow(2.718281828, -d/T):
                # accept
                forms[k] = new_f
                truths[k] = new_t
                bits = changed
                while bits:
                    lsb = bits & -bits
                    x = lsb.bit_length()-1
                    bits ^= lsb
                    if (old_t>>x)&1: counts[x]-=1
                    else: counts[x]+=1
                obj += d
                if obj < best:
                    best = obj
        # print progress occasionally
        if restart % 5 == 0:
            print(f'  r={r} restart {restart} best={best}', flush=True)
    return None, best

if __name__ == '__main__':
    n = int(sys.argv[1]); r = int(sys.argv[2]); iters=int(sys.argv[3]) if len(sys.argv)>3 else 50000
    t0=time.time()
    res, best = anneal(n, r, iters=iters, restarts=8, seed=42)
    print('done', time.time()-t0, 'best', best, 'found', res is not None)
    if res:
        print('forms', res)
