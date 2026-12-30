#!/bin/bash
set -eu
export CUDA_VISIBLE_DEVICES=""
export TMPDIR="$PWD"
dir=$(mktemp -d "$PWD"/san.XXXXXXXX)
trap 'rm -rf -- "$dir"' EXIT
g++ -O2 -std=c++20 -mavx512f -mavx512bw -mavx512dq -mavx512ifma -mavx512vl -mavx2 -fsanitize=undefined -fno-sanitize-recover=all driver.cpp -o "$dir/check"
python3 -I -B -W error - "$dir/check" <<'PY'
from array import array
import random
import subprocess
import struct
import sys

rng = random.Random(363636)
for p, ops in [(2013265921,[2,4,5,6,7,8,10]),(2130706433,[2,4,5,6,7,8,10]),
               (2147483647,[1,2,4,8]),(18446744069414584321,[1,2,3,4]),(3329,[9]),(8380417,[9])]:
    for op in ops:
        kind = 'Q' if op<5 and p>=2147483647 else 'I'
        n = 416 if op==9 else 65536 if op in (7,10) else 262144 if op==8 else 100032
        length = (op*2 if op<=4 else {5:8,6:1,7:4,8:1+(p==2147483647),9:256,10:4}[op])*n
        points = [0,1,p//2,p//2+1,p-1,p-2,2,p-1]
        a = array(kind,(rng.randrange(p) if i%32>=8 else points[i%8] for i in range(length)))
        data = struct.pack('<QQQ',p,op,n)+a.tobytes()
        outputs = [subprocess.check_output([exe,'--wire'],input=data) for exe in (sys.argv[1],'./door36')]
        if not outputs[0] or outputs[0]!=outputs[1]:
            raise ArithmeticError((p,op))
    print("UBSan and release agree",p,ops)
PY
