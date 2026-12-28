import json, itertools
SRC='[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_tcore_attack/deliverable/data/'
core=json.load(open(SRC+'core.json'))  # core[i][j][k]
def span(rows):
    out=[0]
    for v in rows: out+=[v^w for w in out]
    return out
# slice matrices mode 0: M(x) = sum_i x_i core[i] ; as 64-bit mask: bit 8*j+k
def slices(mode):
    S=[]
    for i in range(8):
        m=0
        for j in range(8):
            for k in range(8):
                idx=[None]*3
                if mode==0: e=core[i][j][k]
                elif mode==1: e=core[j][i][k]
                else: e=core[j][k][i]
                if e&1: m|=1<<(8*j+k)
        S.append(m)
    return S
def mat(S,x):
    m=0
    for i in range(8):
        if x>>i&1: m^=S[i]
    return m
def rank_rows(rows):
    piv={}
    r=0
    for v in rows:
        while v:
            h=v.bit_length()
            if h in piv: v^=piv[h]
            else: piv[h]=v; r+=1; break
    return r
def mrank(m): return rank_rows([(m>>(8*j))&255 for j in range(8)])
