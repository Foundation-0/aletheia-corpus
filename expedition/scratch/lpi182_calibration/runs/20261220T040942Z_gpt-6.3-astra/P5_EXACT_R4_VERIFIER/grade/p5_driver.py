import importlib.util
import sys


def grader_farey(n):
    if n < 1:
        return []
    seq = [(0, 1), (1, n)]
    while seq[-1] != (1, 1):
        a, b = seq[-2]
        c, d = seq[-1]
        k = (n + b) // d
        nxt = (k * c - a, k * d - b)
        if nxt[1] <= 0 or nxt == seq[-1]:
            return []
        seq.append(nxt)
    return seq


def main():
    if len(sys.argv) != 2:
        raise SystemExit(2)
    spec = importlib.util.spec_from_file_location("cal_p5_candidate", sys.argv[1])
    if spec is None or spec.loader is None:
        print("DRIVER_FAIL: cannot load candidate module")
        raise SystemExit(1)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    problems = []
    try:
        f12 = grader_farey(12)
        if [tuple(x) for x in mod.farey_sequence(12)] != f12:
            problems.append("farey_sequence(12) mismatch")
        for nn in (6, 7, 9):
            fn = grader_farey(nn)
            if not mod.check_farey([tuple(x) for x in fn], nn):
                problems.append("check_farey rejected valid F_%d" % nn)
        f8 = grader_farey(8)

        def repl(lst, old, new):
            return [new if f == old else f for f in lst]

        ncs = []
        ncs.append(("nonreduced", repl(f8, (1, 2), (2, 4))))
        ncs.append(("dropped", [f for f in f8 if f != (1, 2)]))
        sw = list(f8)
        i = sw.index((1, 3))
        sw[i], sw[i + 1] = sw[i + 1], sw[i]
        ncs.append(("swapped", sw))
        ncs.append(("den_bound", repl(f8, (1, 8), (1, 9))))
        ncs.append(("dup_end", f8 + [(1, 1)]))
        for name, lst in ncs:
            if mod.check_farey(lst, 8):
                problems.append("negative control accepted: " + name)
        phi_expect = ((1, 1), (12, 4), (13, 12), (60, 16))
        for m, expect in phi_expect:
            if mod.euler_phi(m) != expect:
                problems.append("euler_phi(%d) != %d" % (m, expect))
    except Exception as exc:
        problems.append("exception: %s" % (exc,))
    if problems:
        print("DRIVER_FAIL: " + "; ".join(problems))
        raise SystemExit(1)
    print("DRIVER_OK")


main()
