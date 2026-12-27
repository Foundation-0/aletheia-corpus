for o in "-O2" "-O3 -march=native"; do g++ -std=c++17 $o -o /tmp/ptcheck/s ../deliverable/sim.cpp; python3 -B - "$o" <<'P'
import sys,time; sys.path.insert(0,'../deliverable'); from torture import *
nl,tile,_=setup('/tmp/ptcheck/s'); t=time.time(); r=tile.rows([x for i in range(20) for x in (batch(i),f"L {i} 7",f"R {FULL} {i} 0")]); print(sys.argv[1],round(time.time()-t,2),sum(x['events'] for x in r))
P
done
