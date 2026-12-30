import sys, os, math, csv
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lp_gen
from baseline import load


def run(cell):
    t, b, R, Fcap = cell
    try:
        obj, y, cols, m = lp_gen.solve(t, b, R, Fcap=Fcap)
        X = 3 ** t * 2 ** b
        return (t, b, R, obj * X, len(cols))
    except Exception as e:
        return (t, b, R, None, str(e))


if __name__ == "__main__":
    Rs = [int(x) for x in sys.argv[1].split(",")]
    minn, maxn = int(sys.argv[2]), int(sys.argv[3])
    Fcap = int(sys.argv[4]) if len(sys.argv) > 4 else 5
    base = load()
    cells = [(t, b, R, Fcap) for (t, b, R) in base if R in Rs and minn <= t + b <= maxn]
    cells.sort(key=lambda c: -(c[0] + c[1]))
    with Pool(14) as p:
        for t, b, R, lp, info in p.imap_unordered(run, cells):
            e = base[(t, b, R)]
            if lp is None:
                print(t, b, R, "ERROR", info, flush=True); continue
            M = math.ceil(lp - 1e-9)
            tag = "N1?" if M > e["best"] else ("tie" if M == e["best"] else "")
            print(f"{t},{b},{R},lp={lp:.4f},M={M},best={e['best']}({e['best_src']}),keri={e['keri_lo']},vlvw={e['vlvw']},{tag}", flush=True)
