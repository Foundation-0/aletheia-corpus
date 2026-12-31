import sys
sys.argv = ["x", "none"]
exec(open("verify_v3_independent.py").read().split("# ------------------------------------------------------------ main")[0])
import random
rng = random.Random(4242)
def rnd27():
    return tuple(F(rng.randint(-2, 2)) for _ in range(27))
names = ["CHfull", "CHvsDir", "TjeqTd", "cup3_6N", "cup3sym", "sharp3N", "crossym", "sharpPol"]
counts = {n: 0 for n in names}
for trial in range(30):
    X = rnd27(); Y = rnd27(); Z = rnd27()
    nch, R = norm_ch(X)
    if R != jscale(nch, ONE27): counts["CHfull"] += 1
    if nch != norm_dir(X): counts["CHvsDir"] += 1
    if T_j(X, Y) != T_direct(X, Y): counts["TjeqTd"] += 1
    if cup3(X, X, X) != 6 * norm_dir(X): counts["cup3_6N"] += 1
    if cup3(X, Y, Z) != cup3(Y, X, Z) or cup3(X, Y, Z) != cup3(X, Z, Y): counts["cup3sym"] += 1
    if T_j(sharp27(X), X) != 3 * norm_dir(X): counts["sharp3N"] += 1
    if cross27(X, Y) != cross27(Y, X): counts["crossym"] += 1
    lin = (norm_dir(jadd(X, Y)) - norm_dir(jsub(X, Y))) * F(1, 2) - norm_dir(Y)
    if T_j(sharp27(X), Y) != lin: counts["sharpPol"] += 1
print(counts)
# inspect one failing case in detail
X = rnd27(); Y = rnd27()
nch, R = norm_ch(X)
print("nch =", nch, " norm_dir =", norm_dir(X))
print("R[0:3] =", R[0:3], " nch*ONE[0:3] =", jscale(nch, ONE27)[0:3])
print("T_j(sharp,X) =", T_j(sharp27(X), X), " 3N =", 3*norm_dir(X))
lin = (norm_dir(jadd(X, Y)) - norm_dir(jsub(X, Y))) * F(1, 2) - norm_dir(Y)
print("T_j(sharp,Y) =", T_j(sharp27(X), Y), " lin =", lin)
print("cup3(X,X,X) =", cup3(X,X,X), " 6N =", 6*norm_dir(X))
