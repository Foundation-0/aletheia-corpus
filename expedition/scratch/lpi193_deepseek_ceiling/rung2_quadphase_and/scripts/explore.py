import itertools, sys

def quad_forms(n):
    # each form: bits: constant (bit n), linear (bits 0..n-1), quadratic pairs lexicographic
    pairs = [(i,j) for i in range(n) for j in range(i+1,n)]
    forms = []
    for mask in range(1 << (1 + n + len(pairs))):
        forms.append(mask)
    return pairs, forms

def eval_form(n, pairs, mask, x):
    # x int bits 0..n-1
    val = (mask >> n) & 1  # constant at bit n
    for i in range(n):
        if (mask >> i) & 1 and (x >> i) & 1:
            val ^= 1
    base = n + 1
    for idx,(i,j) in enumerate(pairs):
        if (mask >> (base+idx)) & 1:
            if ((x>>i)&1) and ((x>>j)&1):
                val ^= 1
    return val

def phase_vec(n, pairs, mask):
    out = bytearray()
    for x in range(1 << n):
        q = eval_form(n, pairs, mask, x)
        out.append(2 if q==0 else 1)  # 2^q mod 3: q=0 -> 1, q=1 -> 2
    # wait 2^0=1, 2^1=2. So q=0 -> 1, q=1 -> 2.
    return bytes([1 if eval_form(n,pairs,mask,x)==0 else 2 for x in range(1<<n)])

def and_target(n):
    a = bytearray(1 << n)
    a[(1<<n)-1] = 1
    return bytes(a)

def subset_sums(vecs):
    # returns dict: sum_bytes -> (size, subset_mask)
    m = len(vecs)
    L = len(vecs[0]) if m else 0
    res = {}
    def rec(i, cur, size, sel):
        if i == m:
            key = bytes(cur)
            if key not in res or size < res[key][0]:
                res[key] = (size, sel)
            return
        # skip
        rec(i+1, cur, size, sel)
        # include
        v = vecs[i]
        new = bytearray(L)
        for k in range(L):
            new[k] = (cur[k] + v[k]) % 3
        rec(i+1, new, size+1, sel | (1<<i))
    rec(0, bytearray(L), 0, 0)
    return res

def find_min_subset_sum(n, max_check=None):
    pairs, forms = quad_forms(n)
    vecs = [phase_vec(n, pairs, f) for f in forms]
    b = and_target(n)
    half = len(vecs)//2
    A = vecs[:half]; B = vecs[half:]
    sA = subset_sums(A)
    sB = subset_sums(B)
    best = None
    # for each sA compute needed = b - sA mod 3 and look up sB
    for key,(sz, sel) in sA.items():
        need = bytes(( (b[k] - key[k]) % 3 for k in range(len(b)) ))
        if need in sB:
            sz2, sel2 = sB[need]
            tot = sz+sz2
            if best is None or tot < best[0]:
                best = (tot, sel, sel2)
                print('  found size', tot, flush=True)
    return best, forms, pairs

if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv)>1 else 6
    best, forms, pairs = find_min_subset_sum(n)
    print('n=6 min 2-weight (F3):', best[0] if best else None)
    if best:
        tot, sel, sel2 = best
        half = len(forms)//2
        chosen = [forms[i] for i in range(half) if (sel>>i)&1] + [forms[half+i] for i in range(len(forms)-half) if (sel2>>i)&1]
        print('chosen forms:', chosen)
        # verify
        for x in range(1<<n):
            s = sum(2 if eval_form(n,pairs,f,x)==0 else 1 for f in chosen) % 3
            t = 1 if x==(1<<n)-1 else 0
            assert s == t, (x,s,t)
        print('verified on all', 1<<n, 'inputs')
        # print forms readable
        for f in chosen:
            terms=[]
            if (f>>n)&1: terms.append('1')
            for i in range(n):
                if (f>>i)&1: terms.append(f'x{i+1}')
            base=n+1
            for idx,(i,j) in enumerate(pairs):
                if (f>>(base+idx))&1: terms.append(f'x{i+1}x{j+1}')
            print(' + '.join(terms) if terms else '0')
