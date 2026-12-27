from pathlib import Path
import os
s=Path('v6a.py').read_text()
i=s.index('            # A finite anchor'); j=s.index('            better_lo',i)
s=s[:i]+'''            # Mark invalid lower bounds too. Compaction checks every live
            # upper bound, so a different cluster cannot hide overflow.
            lo_ok = tl.abs(lo_min) < float("inf")
            hi = tl.where(live & ~lo_ok, float("nan"), hi)
            best_lo, at_lo = tl.max(tl.where(lo_ok, lo_min, -float("inf")), 0, return_indices=True)
'''+s[j:]
s=s.replace("live & finite, mid","live & lo_ok, mid")
s=s.replace("    is_pois = is_pois_i32 != 0\n","").replace("    not_pois = is_pois_i32 == 0\n","")
s=s.replace('        keep = tl.where(not_pois, c_ok & (c * BC < lg) & (hi >= tau), False)','''        live = c_ok & (c * BC < lg)
        finite = tl.abs(hi) < float("inf")
        is_pois_i32 = is_pois_i32 | (tl.sum((live & ~finite).to(tl.int32), 0) > 0).to(tl.int32)
        keep = (is_pois_i32 == 0) & live & (hi >= tau)''')
s=s.replace("tl.where(is_pois, -1, total)","tl.where(is_pois_i32 != 0, -1, total)")
Path(os.environ['K'],'wd_csd_v6_triton.py').write_text(s)
