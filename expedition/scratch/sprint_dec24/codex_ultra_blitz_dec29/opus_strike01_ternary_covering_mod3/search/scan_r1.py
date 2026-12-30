import sys, math
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from keri_parse import parse_mixed
from classical import sphere, vlvw
import lp_r1, lp_r1_del

rows = parse_mixed(sys.argv[1])
use_del = len(sys.argv) > 2 and sys.argv[2] == "del"
maxn = int(sys.argv[3]) if len(sys.argv) > 3 else 14
for (t, b, R), e in sorted(rows.items(), key=lambda kv: (kv[0][0] + kv[0][1], kv[0])):
    if R != 1 or e["kind"] != "range" or t + b > maxn or t == 0:
        continue
    X = 3 ** t * 2 ** b
    mu, y, cols = lp_r1.solve(t, b)
    lp = mu * X
    M = math.ceil(lp - 1e-9)
    if use_del:
        while True:
            obj, _, _ = lp_r1_del.check(t, b, M)
            if obj <= 1e-7:
                break
            M += 1
    tag = "IMPROVES" if M > e["lo"] else ("ties" if M == e["lo"] else "")
    print(t, b, R, "table", e["lower_key"], e["lo"], e["hi"], "sphere", sphere(t, b, R),
          "vlvw", vlvw(t, b, R), "cfgLP", round(lp, 3), "->", M, tag, flush=True)
