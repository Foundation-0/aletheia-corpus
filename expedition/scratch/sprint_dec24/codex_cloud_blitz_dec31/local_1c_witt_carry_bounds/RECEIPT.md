# Exact verifier receipt

Invocation | Elapsed ms | Exit | Stderr
---|---:|---:|---:
`python3 -I -B verify_local1c_witt_carry.py` | 23548 | 0 | 0 B
`python3 -I -O -B verify_local1c_witt_carry.py` | 22845 | 0 | 0 B
`python3 -I -B -W error verify_local1c_witt_carry.py` | 23306 | 0 | 0 B

All stdout files matched byte for byte. SHA-256 `6801c65bc7d160c231a8b4c24135cc494c7e5a56e4b5ccccfda7bffc3131f0e6`  
Verifier SHA-256 `7658ff8bc2f5f204a40577f9e0fee8a9d5400034d8f7ed3a4cf1b7ea7d7094d6`
