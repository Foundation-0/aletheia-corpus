import sys, cProfile, pstats, io
sys.path.insert(0, '.')
import verify_strong_bsd_cr as v
pr = cProfile.Profile(); pr.enable()
rc = v.main()
pr.disable()
st = io.StringIO(); pstats.Stats(pr, stream=st).sort_stats('cumulative').print_stats(45)
sys.stderr.write(st.getvalue())
