import sys
sys.path.insert(0, ".")
import test_v2_claims as T
mode = sys.argv[1] if len(sys.argv)>1 else "struct"
if mode == "struct":
    T.test_hessenberg_structure()
    print("RESULTS", sum(1 for r in T.RESULTS if r[0]), "PASS", sum(1 for r in T.RESULTS if not r[0]), "FAIL")
elif mode == "rig":
    m0 = int(sys.argv[2]) if len(sys.argv)>2 else 2
    m1 = int(sys.argv[3]) if len(sys.argv)>3 else 4
    # limit test one m at a time
    for m in range(m0, m1+1):
        T.test_rigidity_R2(m)
        print("DONE m", m, flush=True)
elif mode == "rigone":
    m = int(sys.argv[2])
    # hack: call loop only m
    import test_v2_claims as TT
    print("running rigidity m=", m, flush=True)
