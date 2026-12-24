# Wave 1B verification receipt
Paths relative to this receipt, SHA-256 first
~~~
e0129fb09810bbe467c600d040b2720fb583097a60af270dbea5fede04528d73  wave1b_madhava_cpp/madhava_resolvent_bench.cpp
e2ec8018f0869b3b305961e42653a6e3cc5e4b24679ed8097db6adfee8f2bc79  wave1b_madhava_cpp/verify_madhava_bench.py
cad21a4cfef61b9a950ccf46f2ba64148c252c0841f56815e2e45806c124b542  wave1b_madhava_cpp/bench_results.json
eb07c04c95d9923a56425c793d384c3dae5c33968f087875d73b73aadfb5b105  wave1b_madhava_cpp/WAVE1B_MADHAVA_BENCH_REPORT.md
~~~
GCC 16.2.1 C++20 -Wall -Wextra -Werror -pedantic, zero warnings.
-O3 -march=native and -O0 -g -fsanitize=address,undefined builds exit 0 each.
Both self-tests PASS exit 0 with identical stdout and clean sanitizer run.
R4 normal, -O and -W error exit 0, stdout SHA-256 12b35b8bd1e1ee63f154407d72e191ec84ab9051355ad3d415a71007b2006fb7
Tamper 5/5 rejected. 216 spectral cases, 204 solver rows. Report audit_hygiene.py ok=True.
At d=256 K=64 tol=1e-10, CG 4616 µs, direct 5181 µs and Cayley 61037 µs including setup.
Cayley converged on all 12 damped cases vs 6 for Neumann. No dense batch speed win.
Peak 2.5 prefix plus four terms 0.207 vs restart 0.443. Peak 6 rescue failed at 805.
At ε=1e-6 FP32 direct residual 0.0354 vs cached Cayley 0.585 at 4096 steps.
