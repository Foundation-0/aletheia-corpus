# Rescued Wave-2B Analytic Proof Notes

I’ll read the anomaly report and reproducers first, then work on the proofs and build an independent exact oracle in `analytic_proof/`.

---

I confirmed that the carry word includes overflow. The bit scan reduces to a three-state walk, and it gives a promising explanation for the logarithm. Each time the last 1 fails to advance, the next such delay needs at least twice the width. I’ll check the truncation and odd-seed cases carefully.

---

The carry proof now covers every seed, including the finite-width boundary. For the tensor problem, the crossed flattening gives a proof of the binary matching rule and a classification over \(\mathbb Z/9\). I also found that three alternating factors can have identical marks and different ranks. I’ll check those results against the lift spaces directly.

---

I found a stronger three-factor result. For lifts built from two four-way blocks, rank eight is possible exactly when both blocks have rank four. That gives a pair with the same 25 marks and exact ranks eight and nine. I’ll verify it against all minimum binary decompositions and check the odd-prime classification separately.

---

The oracle passed the carry census through 16 bits and seed checkpoints through 4,099 bits. It also recovered all 4,352 binary failures and found exactly 48 failing diagonal patterns out of 19,683 over \(\mathbb Z/9\). I’m adding a check of the three-factor block theorem across entire linear spaces of lifts.

# Last 8 Commands
## [cmd] `/usr/bin/bash -lc 'date -u; git status --short -- .; ls -la'`
```
Fri Jan  1 07:10:03 UTC 2027
fatal: not a git repository (or any parent up to mount point /)
Stopping at filesystem boundary (GIT_DISCOVERY_ACROSS_FILESYSTEM not set).
total 836
drwxr-xr-x 1 shahid shahid    110 Jan  1 01:03 .
drwxr-xr-x 1 shahid shahid    508 Jan  1 01:03 ..
-rw-r--r-- 1 shahid shahid   4405 Jan  1 01:03 PROMPT_PROVE_WAVE2B_A_AND_B.md
-rw-r--r-- 1 shahid shahid 846508 Jan  1 01:10 astra_prove_wave2b_ab.log

```

## [cmd] `/usr/bin/bash -lc pwd`
```
[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_arith_tensor/analytic_proof

```

## [cmd] `/usr/bin/bash -lc "cat > verify_wave2b_proofs.py <<'PY'
\"\"\"Run with python3 -I -B. All failures raise, even under optimization.\"\"\"
from collections import Counter
from iterto`
```
A  all words n=3..16, checkpoints at 144 widths through 4099
B1  45 frames, 18 maximal spaces, failures by matching size [(0, 128), (1, 1152), (2, 2304), (3, 768)]
B2  396 frames over F3, 84 maximal spaces, 48/19683 fail, line counts q=3,5,7,11
1143261521

```

## [cmd] `/usr/bin/bash -lc 'date -u; ls -lah'`
```
Fri Jan  1 07:11:33 UTC 2027
total 884K
drwxr-xr-x 1 shahid shahid  156 Jan  1 01:11 .
drwxr-xr-x 1 shahid shahid  508 Jan  1 01:03 ..
-rw-r--r-- 1 shahid shahid 4.4K Jan  1 01:03 PROMPT_PROVE_WAVE2B_A_AND_B.md
-rw-r--r-- 1 shahid shahid 864K Jan  1 01:11 astra_prove_wave2b_ab.log
-rw-r--r-- 1 shahid shahid 8.7K Jan  1 01:11 verify_wave2b_proofs.py

```

## [cmd] `/usr/bin/bash -lc "cat >> verify_wave2b_proofs.py <<'PY'


# Six-way binary tensors. Bit indices are lexicographic with slot 1 most significant.
def pack(v):
    return sum((a & 1)`
```
A  all words n=3..16, checkpoints at 144 widths through 4099
B1  45 frames, 18 maximal spaces, failures by matching size [(0, 128), (1, 1152), (2, 2304), (3, 768)]
B2  396 frames over F3, 84 maximal spaces, 48/19683 fail, line counts q=3,5,7,11
Traceback (most recent call last):
  File "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_arith_tensor/analytic_proof/verify_wave2b_proofs.py", line 355, in <module>
    six_way()
    ~~~~~~~^^
  File "[REDACTED_SECRET:unix_home_path]/Projects/expediti
...[clipped]...
lot, x)
            ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
  File "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_arith_tensor/analytic_proof/verify_wave2b_proofs.py", line 9, in require
    raise ArithmeticError(context)
ArithmeticError: ('block projection', (((0, 1), (0, 1), (0, 1)), ((0, 1), (0, 1), (1, 0)), ((0, 1), (1, 0), (0, 1)), ((0, 1), (1, 0), (1, 0)), ((1, 0), (0, 1), (0, 2)), ((1, 0), (0, 2), (2, 0)), ((1, 0), (1, 0), (0, 2)), ((1, 0), (2, 0), (2, 0))), 1, 65601)

```

## [cmd] `/usr/bin/bash -lc "sed -i 's/enumerate(((2, 0), (0, 2)))/enumerate(((0, 2), (2, 0)))/' verify_wave2b_proofs.py
python3 -I -B verify_wave2b_proofs.py"`
```
A  all words n=3..16, checkpoints at 144 widths through 4099
B1  45 frames, 18 maximal spaces, failures by matching size [(0, 128), (1, 1152), (2, 2304), (3, 768)]
B2  396 frames over F3, 84 maximal spaces, 48/19683 fail, line counts q=3,5,7,11
B3  17793 frames, 5832 attain support 17, full block test passed
    equal 25 marks, rank-8 frame counts for the two examples [3977, 0]
PASS   CPU ns 2861763497

```

## [cmd] `/usr/bin/bash -lc 'date -u; sha256sum verify_wave2b_proofs.py; wc -l verify_wave2b_proofs.py'`
```
Fri Jan  1 07:12:37 UTC 2027
e8f939828f53241c5998c4e0d159eb3e5bbae74e95c3ed56ed8bc36481c5c22c  verify_wave2b_proofs.py
356 verify_wave2b_proofs.py

```

## [cmd] `/usr/bin/bash -lc 'python3 -I -B verify_wave2b_proofs.py && sha256sum verify_wave2b_proofs.py; date -u'`
```
A  all words n=3..16, checkpoints at 144 widths through 4099
B1  45 frames, 18 maximal spaces, failures by matching size [(0, 128), (1, 1152), (2, 2304), (3, 768)]
B2  396 frames over F3, 84 maximal spaces, 48/19683 fail, line counts q=3,5,7,11
B3  17793 frames, 5832 attain support 17, full block test passed
    equal 25 marks, rank-8 frame counts for the two examples [3977, 0]
PASS   CPU ns 2943426406
6d99d8abf931d4b2b8add5e451157ccae25fcd2af45b17a1caa90e9d43cbb658  verify_wave2b_proofs.py
Fri Jan  1 07:13:24 UTC 2027

```
