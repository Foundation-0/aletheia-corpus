import math, random, statistics

def sylvester(n):
    H = [[1]]
    while len(H) < n:
        m = len(H)
        H = [row + row for row in H] + [row + [-x for x in row] for row in H]
    return H

def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(row, col)) for col in Bt] for row in A]

def transpose(A):
    return [list(r) for r in zip(*A)]

def D_g(M, g):
    n = len(M)
    return [[M[i][j] if (i // g) == (j // g) else 0.0 for j in range(n)] for i in range(n)]

def trace(A):
    return sum(A[i][i] for i in range(len(A)))

S128 = sylvester(128)

def run_sim(name, sig_list, rho, w_outlier_list, seed):
    """sig_list: list of per-channel scales. w_outlier_list: list of (channel, multiplier)."""
    rng = random.Random(seed)
    k, out, N = 128, 8, 96
    sig = sig_list
    X = []
    for _ in range(N):
        u = rng.gauss(0, 1)
        X.append([sig[c] * (math.sqrt(1-rho)*rng.gauss(0,1) + math.sqrt(rho)*u) for c in range(k)])
    W = []
    for r in range(out):
        row = [rng.gauss(0,1) for _ in range(k)]
        for ch, mult in w_outlier_list:
            row[ch] *= mult
        W.append(row)
    G = matmul(transpose(X), X)
    G = [[x/N for x in row] for row in G]
    Hf = [[S128[i][j]/math.sqrt(128) for j in range(k)] for i in range(k)]

    def rtn_errors(Wm):
        errs = []
        for r in range(out):
            e = [0.0]*k
            for g in range(k//32):
                seg = Wm[r][g*32:(g+1)*32]
                s = max(max(abs(x) for x in seg)/7.0, 1e-7)
                for j in range(32):
                    c = min(7, max(-8, round(seg[j]/s)))
                    e[g*32+j] = seg[j] - c*s
            errs.append(e)
        return errs

    e_id = rtn_errors(W)
    Wrot = matmul(W, Hf)
    e_rot_raw = rtn_errors(Wrot)
    e_rot = matmul(e_rot_raw, Hf)

    def mse(errs):
        tot = 0.0
        for x in X:
            for e in errs:
                d = sum(ei*xi for ei,xi in zip(e,x))
                tot += d*d
        return tot/N

    E_id, E_rot = mse(e_id), mse(e_rot)

    C = [[sum(e[i]*e[j] for e in e_id) for j in range(k)] for i in range(k)]
    Cp = [[sum(e[i]*e[j] for e in e_rot_raw) for j in range(k)] for i in range(k)]
    HCpH = matmul(matmul(Hf, Cp), Hf)

    DgC = D_g(C, 32)
    DgHCpH = D_g(HCpH, 32)
    DgG = D_g(G, 32)
    T1 = trace(matmul([[DgHCpH[i][j]-DgC[i][j] for j in range(k)] for i in range(k)], DgG))
    offH = [[HCpH[i][j]-DgHCpH[i][j]-(C[i][j]-DgC[i][j]) for j in range(k)] for i in range(k)]
    offG = [[G[i][j]-DgG[i][j] for j in range(k)] for i in range(k)]
    T2 = trace(matmul(offH, offG))

    direct = trace(matmul([[HCpH[i][j]-C[i][j] for j in range(k)] for i in range(k)], G))
    ident_err = abs((E_rot-E_id)-(T1+T2))/max(1e-30,abs(E_rot-E_id))
    direct_err = abs(direct-(T1+T2))/max(1e-30,abs(direct))

    def group_scales(Wm):
        ss = []
        for r in range(out):
            for g in range(k//32):
                seg = Wm[r][g*32:(g+1)*32]
                ss.append(max(abs(x) for x in seg)/7.0)
        return ss
    s_id = group_scales(W)
    s_rot = group_scales(Wrot)
    spread_id = statistics.pstdev(s_id)/statistics.fmean(s_id)
    spread_rot = statistics.pstdev(s_rot)/statistics.fmean(s_rot)

    print(f'{name}: ratio={E_rot/E_id:.4f} T1={T1:.4f} T2={T2:.4f} '
          f'ident={ident_err:.2e} direct={direct_err:.2e} spread={spread_id:.3f}->{spread_rot:.3f}')
    return E_rot/E_id, ident_err

print('=== Regime A (want ratio > 1, H128 hurts like Wave 2A) ===')
rng = random.Random(101)
run_sim('A1: homog,rho=0.95,no-out', [1.0]*128, 0.95, [], 101)
run_sim('A2: homog,rho=0.9,no-out', [1.0]*128, 0.9, [], 102)
rng = random.Random(103)
sig_mild = [math.exp(rng.gauss(0,0.3)) for _ in range(128)]
run_sim('A3: mild-sig,rho=0.9,no-out', sig_mild, 0.9, [], 103)
run_sim('A4: homog,rho=0.95,2ch@2x', [1.0]*128, 0.95, [(5,2.0),(70,2.0)], 104)
run_sim('A5: homog,rho=0.85,no-out', [1.0]*128, 0.85, [], 105)

print()
print('=== Regime B (want ratio < 1, H128 helps like Wave 2B) ===')
rng = random.Random(202)
sig_b = [1.0]*128
for c in rng.sample(range(128), 4):
    sig_b[c] = 30.0
run_sim('B1: extreme-sig(4ch@30x),rho=0.05,w@50x', sig_b, 0.05, [(10,50.0)], 202)
run_sim('B2: extreme-sig(4ch@30x),rho=0.05,w@20x', sig_b, 0.05, [(10,20.0)], 203)
rng = random.Random(204)
sig_b2 = [1.0]*128
for c in rng.sample(range(128), 8):
    sig_b2[c] = 30.0
run_sim('B3: extreme-sig(8ch@30x),rho=0.1,w@50x', sig_b2, 0.1, [(10,50.0)], 204)
run_sim('B4: extreme-sig(4ch@30x),rho=0.2,w@30x', sig_b, 0.2, [(10,30.0)], 205)
run_sim('B5: extreme-sig(4ch@30x),rho=0.05,w@10x', sig_b, 0.05, [(10,10.0)], 206)
