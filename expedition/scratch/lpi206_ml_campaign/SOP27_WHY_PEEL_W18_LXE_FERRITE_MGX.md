# W18 recursive why-peel — provisional, not complete

T1 = observed representation/behavior; T2 = mechanism and assumptions; T3 = alternative or experiment; T4 = scoped verdict. Source claims are not measurements by this audit.

## mgx: packed arithmetic and batch-dependent kernel
T1: 4-bit codes, group metadata, M-specific GEMV/GEMM and a group-major metadata mirror. T2 why: reducing stored bytes makes additional unpack arithmetic potentially worthwhile when reads dominate; multiple input rows can reuse a weight tile. Assumptions: adequate coalescing, supported tile shapes, bounded numerical error, and no overriding instruction or synchronization bottleneck. T3 compare strong existing implementations with identical weights, output tolerance, shape, warmup and clocks; record bytes, occupancy, throughput and end-to-end tokens. Test offsets and tails independently. T4: 4 bits per code before metadata is arithmetic accounting, not a universal speed lower bound; actual bandwidth saturation and winning tile are OPEN_BOUNDARY.

## mgx: asymmetric topology and speculation
T1: source describes PP prefill, TP decode and draft verification with different transfer precisions. T2: batch shape changes reuse and latency sensitivity; transfer quantization saves bytes but perturbs logits and potentially draft acceptance. T3 grid transfer precision × prompt/context × batch × acceptance; compare exact sampler distribution, non-spec baseline and accuracy. T4: reported Q4 faster kernel but lower throughput is source-reported, NOT independently certified. MZE distributional exactness is expressly disclaimed upstream; ZE exactness remains OPEN_BOUNDARY pending proof and implementation validation.

## Ferrite: ABI without legacy OS internals
T1: no_std standalone kernel implements Linux x86-64 userspace ABI and avoids historical hardware support. T2: preserving the ABI lowers software porting cost, dropping compatibility surfaces reduces engineering work but leaves hardware, concurrency, driver and semantic obligations. T3: Linux differential tests and cross-hardware stress with matched kernel settings and security posture; check features before hard assumptions. T4: ABI compatibility is not complete Linux equivalence; source-reported microbenchmark is not a hardware lower bound. Multi-user isolation and mitigation parity are absent by design. Real-world reliability, correctness and transfer to inference performance remain OPEN_BOUNDARY.

## Cache identity and file-format guards
T1: 31-bit image tag, checked only by equality in prefix token sequence; unchecked metadata arithmetic. T2: compact tags speed comparisons but finite tag space cannot uniquely represent arbitrary byte strings. T3: retain equality-verifiable identity, regression with valid colliding images; checked arithmetic and malformed fixtures. T4: non-injectivity is CERTIFIED by distinct byte witness, but these witness bytes are not valid-image execution; actual wrong-image cache reuse is OPEN_BOUNDARY. Arithmetic guards are static concerns, not a demonstrated failure.

## Meta: author census
T1: 200-row requested command truncates 301 public repos; active portal tool defaults to 30 and one API page. T2: limit interpreted as completeness lets a valid-looking receipt omit evidence. T3: paginate, verify count/uniqueness, propagate snapshot errors, wire coverage and per-repo disposition into closure. T4: 200 vs 301 and standalone preflight rejection VERIFIED in this snapshot; comprehensive workflow enforcement OPEN_BOUNDARY.
