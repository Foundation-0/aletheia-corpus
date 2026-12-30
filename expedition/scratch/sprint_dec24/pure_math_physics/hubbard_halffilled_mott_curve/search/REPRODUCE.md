# How the certificates were found (floating-point search, not trusted)

`./mk.sh` builds the binaries. `./go.sh TAG U x EXPR` solves, `./rd.sh TAG U 40` rounds to an exact certificate. The `.sol` files used by
`keep(...)` were deleted, so rerun the parent tag first. Rerunning may give slightly different fractions.

| certificate | tag | U | EXPR |
|---|---|---|---|
| cert_u2 | u2b | 2 | `dict(m=S2('Q_130_30','m')+s1(100)+son(50),t=S2('Q_130_30','t'))` |
| (parent) | u4b | 4 | `dict(m=S2('F_150_34','m')+s1(64)+son(36),t=S2('F_150_34','t'))` |
| (parent) | u4c | 4 | `fam_(keep('u4b',1.2e-4),'F_185_44',s1(80),son(41))` |
| cert_u4 | u4e | 4 | `fam_(keep('u4c',2e-5),three(4))` |
| (parent) | u6a | 6 | `fam_('F_170_40',s1(41),son(29))` |
| cert_u6 | u6b | 6 | `fam_(keep('u6a',6e-5),three(4),'F_185_44')` |
| cert_u8 | fF150 | 8 | copied from the earlier U = 8 study |
| cert_u12 | u12a | 12 | `fam_('F_170_40')` |

Double-occupancy certificates: environment `UOBJ=V` and `COMM=2` or `COMM=3` (rows [H_U, E(D)] for up to 2 or 3 pairs), for both scripts.

| certificate | tag | COMM | EXPR |
|---|---|---|---|
| u2_v5 | s25 | 2 | `fam_('g_110_40',s1(50))` |
| u4_v2, u4_v8, u6_v4, u6_v12 | s42c, s48c, s64c, s612c | 3 | `fam_('g_110_40',s1(20))` |
| u8_v6, u8_v16, u12_v9, u12_v24 | s86, s816, s129, s1224 | 2 | `fam_('g_110_40')` |

`claims.py` collects fractions and hashes, `mkcurve.py` writes `verify_mott_curve.py`, `mkreport.py` writes the report.
