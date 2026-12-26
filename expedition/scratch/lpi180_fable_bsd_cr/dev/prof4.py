import sys, time
sys.path.insert(0, '.')
import verify_strong_bsd_cr as v
acc = {}
def wrap(obj, name):
    f = getattr(obj, name)
    def g(*a, **k):
        t = time.time()
        try:
            return f(*a, **k)
        finally:
            acc[name] = acc.get(name, 0) + time.time() - t
    setattr(obj, name, g)
for n in ["analyse", "velu", "saturated_at", "express", "velu_x", "nearest_fraction"]:
    wrap(v, n)
for n in ["ap", "torsion_points", "omega", "pairing_matrix", "lam", "fe_test", "an_list", "torsion_upper", "conductor", "is_semistable_minimal", "tamagawa", "height"]:
    wrap(v.EC, n)
F = v.FP(256)
t = time.time()
v.sec_isogeny(F)
sys.stderr.write("total %.1f\n" % (time.time() - t))
for k, val in sorted(acc.items(), key=lambda kv: -kv[1]):
    sys.stderr.write("%-24s %.1f\n" % (k, val))
