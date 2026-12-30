# case n pace cfl
RSD=.001 RS=work/ck_$1_$2 PACE2=$3 CFL2=$4 timeout 50 work/${5:-f_d} work/i_$1_$2.txt $2 $4 .001 .02 0 0 .9 > work/m_$1_$2_$3_$4_$5.txt
.venv/bin/python - work/m_$1_$2_$3_$4_$5.txt $* <<'P'
import json,sys
b=[r for r in map(json.loads,open(sys.argv[1])) if 'ric' in r]
m=max(b,key=lambda r:r['top_ric']); print(sys.argv[2:],'max ric %.6g at %.3f th %.3g steps %d'%(m['top_ric'],m['top_ric_at'],m['top_ric_th'],b[-1]['steps']))
P
