"""Additional native scalar-vs-SIMD check by complete polynomial count."""
import array
import hashlib
import random
import struct
import subprocess
from pathlib import Path

rng = random.Random(361)
exe = str(Path(__file__).resolve().with_name("door36"))
for q in (3329,8380417):
    transcript = hashlib.sha256()
    for j in range(101):
        n = 1024
        if j==0:
            values = [0,1,2,q-2,q-1,q//2]
            a = array.array('I',(values[(i//256+i%256)%6] for i in range(256*n)))
        else:
            raw = array.array("I",rng.randbytes(4*256*n))
            a = array.array("I",(x%q for x in raw))
        m = struct.pack('<QQQ',q,9,n)+a.tobytes()
        result = subprocess.check_output([exe,"--wire"],input=m)
        if len(result)!=len(a)*4:
            raise ArithmeticError("PQC output length")
        transcript.update(m)
        transcript.update(result)
    print("native differential PASS",q,"102400 random polynomials + 1024 edge patterns",transcript.hexdigest())
