"""certificates for small cells (used by the verifier's explicit-code suite)"""
import sys, os, json, math
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import certify, lp_r1, lp_gx
cells = [(1,2,1),(2,1,1),(2,2,1),(1,3,1),(3,1,1),(2,3,1),(3,2,1),(4,0,1),(1,4,1),
         (2,2,2),(2,3,2),(3,2,2),(1,4,2),(3,3,2),(4,2,2),(5,0,2),(2,4,3),(3,3,3),(4,3,3)]
os.makedirs(os.path.join(ROOT, "certificates", "small"), exist_ok=True)
for (t,b,R) in cells:
    X = 3**t * 2**b
    try:
        if R == 1:
            mu, y, cols = lp_r1.solve(t, b)
            c = certify.certify("R1LINE", t, b, 1, y, target=math.ceil(mu*X-1e-9))
        else:
            obj, y, cols, m = lp_gx.solve(t, b, R, Fcap=5)
            c = certify.certify_rgx(t, b, R, y, target=math.ceil(obj*X-1e-9))
    except Exception as e:
        print(t,b,R,"error",e); continue
    if c is None:
        print(t,b,R,"no certificate"); continue
    out = {"t":t,"b":b,"R":R,"X":X,"certificates":[c],"M_lower":c["M_lower"]}
    with open(os.path.join(ROOT,"certificates","small","S_%d_%d_%d.json"%(t,b,R)),"w") as f:
        json.dump(out, f, indent=1, sort_keys=True)
    print(t,b,R,c["model"],c["M_lower"])
