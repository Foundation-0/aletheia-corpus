"""Negative controls for verify_cert.py (exact integers only).

Usage: python3 -I controls.py VERIFY LIST COUNTS X REF REF_BOUND ASSEMBLE HITS
Runs the verifier on the genuine certificate (must ACCEPT) and on mutated
copies (each must REJECT).  The last group corrupts the raw oracle-A hit file,
re-assembles it, and checks that the verifier catches the change.
Prints one line per control and a final tally; exit 0 iff all behave.
"""
import os
import subprocess
import sys
import tempfile


def run_verify(verify, list_rows, count_rows, X, ref, B, tmp):
    lp = os.path.join(tmp, "l.txt")
    cp = os.path.join(tmp, "c.txt")
    with open(lp, "w") as fh:
        fh.write("".join(list_rows))
    with open(cp, "w") as fh:
        fh.write("".join(count_rows))
    p = subprocess.run([sys.executable, "-I", verify, lp, cp, str(X), "4", ref, str(B)],
                       capture_output=True, text=True, timeout=1200)
    return p.returncode, p.stdout.strip()


def main():
    verify, lst, cnt, X, ref, B, assemble, hits = sys.argv[1:9]
    X = int(X)
    B = int(B)
    rows = open(lst).read().splitlines(keepends=True)
    counts = open(cnt).read().splitlines(keepends=True)
    pairs = [tuple(int(t) for t in r.split()) for r in rows]
    idx = {u: i for i, (u, _) in enumerate(pairs)}

    def fmt(ps):
        return ["%d %d\n" % p for p in ps]

    def replace(u, newpair):
        ps = list(pairs)
        ps[idx[u]] = newpair
        return fmt(ps)

    def insert(p):
        return fmt(sorted(pairs + [p]))

    def drop(u):
        return fmt([p for p in pairs if p[0] != u])

    def bump_count(k, d):
        cs = list(counts)
        x, c = cs[k].split()
        cs[k] = "%s %d\n" % (x, int(c) + d)
        return cs

    big = [p for p in pairs if p[0] >= B]
    mutations = [
        ("insert prime 23 (23 | 22!+1)", insert((23, 22)), None),
        ("insert prime 5 (5 | 4!+1)", insert((5, 4)), None),
        ("insert composite non-member 26", insert((26, 1)), None),
        ("insert 49 (7 | 6!+1 but 49 does not)", insert((49, 6)), None),
        ("insert 7*103*... fake 723", insert((723, 6)), None),
        ("insert 4 with n=1", insert((4, 1)), None),
        ("insert u=1", ["1 1\n"] + rows, None),
        ("insert u=0", ["0 1\n"] + rows, None),
        ("insert u >= X", rows + ["%d 1\n" % (X + 1)], None),
        ("insert u = X exactly", rows + ["%d 1\n" % X], None),
        ("drop 25 (below ref bound)", drop(25), None),
        ("drop 721", drop(721), None),
        ("drop last row below ref bound", drop(max(u for u, _ in pairs if u < B)), None),
        ("drop a row above ref bound", drop(big[len(big) // 2][0]), None),
        ("witness 25: n=4 -> 5", replace(25, (25, 5)), None),
        ("witness 721: n=6 -> 7", replace(721, (721, 7)), None),
        ("witness above ref bound n+1", replace(big[0][0], (big[0][0], big[0][1] + 1)), None),
        ("witness zero", replace(121, (121, 0)), None),
        ("u 721 -> 723 keep n", replace(721, (723, 6)), None),
        ("u above bound +2", replace(big[-1][0], (big[-1][0] + 2, big[-1][1])), None),
        ("duplicate row 169", insert((169, pairs[idx[169]][1])), None),
        ("swap two rows", rows[:1] + [rows[2], rows[1]] + rows[3:], None),
        ("negative token", ["-25 4\n"] + rows[1:], None),
        ("extra field", [rows[0].rstrip("\n") + " 9\n"] + rows[1:], None),
        ("blank line", rows[:3] + ["\n"] + rows[3:], None),
        ("hex token", ["0x19 4\n"] + rows[1:], None),
        ("A(first) + 1", rows, bump_count(0, 1)),
        ("A(last) - 1", rows, bump_count(len(counts) - 1, -1)),
        ("A(10^6) + 1", rows, bump_count([i for i, c in enumerate(counts) if c.split()[0] == "1000000"][0], 1)),
        ("count point beyond X", rows, counts + ["%d %d\n" % (10 * X, len(pairs))]),
        ("empty counts", rows, []),
    ]
    bad = 0
    total = 0
    with tempfile.TemporaryDirectory() as tmp:
        rc, out = run_verify(verify, rows, counts, X, ref, B, tmp)
        ok = rc == 0 and out.startswith("ACCEPT")
        print("%s positive genuine certificate -> %s" % ("PASS" if ok else "FAIL", out))
        bad += 0 if ok else 1
        for name, lr, cr in mutations:
            total += 1
            rc, out = run_verify(verify, lr, counts if cr is None else cr, X, ref, B, tmp)
            ok = rc != 0 and out.startswith("REJECT")
            bad += 0 if ok else 1
            print("%s neg %02d %s -> %s" % ("PASS" if ok else "FAIL", total, name, out[:100]))
        # corrupt oracle-A hits and re-assemble
        hit_lines = open(hits).read().splitlines(keepends=True)
        hp = [tuple(int(t) for t in h.split()) for h in hit_lines]
        target = [i for i, h in enumerate(hp) if h[1] == 103 and h[0] == 6][0]
        wil = [i for i, h in enumerate(hp) if h[0] == 4 and h[1] == 5][0]
        hit_mut = [
            ("hits: delete (6,103)", hit_lines[:target] + hit_lines[target + 1:]),
            ("hits: delete Wilson-square (4,5)", hit_lines[:wil] + hit_lines[wil + 1:]),
            ("hits: forge (6,11,1)", hit_lines + ["6 11 1\n"]),
            ("hits: forge (10,13,1)", hit_lines + ["10 13 1\n"]),
            ("hits: raise v of (4,5) to 3", hit_lines[:wil] + ["4 5 3\n"] + hit_lines[wil + 1:]),
        ]
        for name, hl in hit_mut:
            total += 1
            hpth = os.path.join(tmp, "h.txt")
            with open(hpth, "w") as fh:
                fh.write("".join(hl))
            pre = os.path.join(tmp, "re")
            subprocess.run([sys.executable, "-I", assemble, str(X), hpth, pre],
                           capture_output=True, text=True, timeout=1200)
            lr = open(pre + ".list").read().splitlines(keepends=True)
            cr = open(pre + ".counts").read().splitlines(keepends=True)
            rc, out = run_verify(verify, lr, cr, X, ref, B, tmp)
            ok = rc != 0 and out.startswith("REJECT")
            bad += 0 if ok else 1
            print("%s neg %02d %s -> %s" % ("PASS" if ok else "FAIL", total, name, out[:100]))
    print("NEGATIVE_CONTROLS %d/%d" % (total - bad, total) if bad == 0 else "CONTROLS_FAILED bad=%d of %d" % (bad, total + 1))
    raise SystemExit(0 if bad == 0 else 1)


if __name__ == "__main__":
    main()
