import sys,collections,multiprocessing as mp,hashlib
sys.path.insert(0,'deliverable'); import mutation_tests as M
def tag(i):
    b=M.MUT[i][2](); return M.MUT[i][0],hashlib.sha256(b"".join(k.encode()+b[k] for k in sorted(b))).hexdigest()
if __name__=='__main__':
    M.register_forgeries(); M.register_tampering()
    d=collections.defaultdict(list)
    with mp.get_context('fork').Pool(8) as p:
        for n,t in p.map(tag,range(len(M.MUT)),1): d[t].append(n)
    print([v for v in d.values() if len(v)>1]); c=collections.Counter(m[0] for m in M.MUT); print([k for k in c if c[k]>1])
