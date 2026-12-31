# Krawtchouk 2-adic package receipt

- For $n=A+B$, $r=v_2(n)\ge1$, $1\le A\le k\le n$, $A<2^r$, and at least one of $A,k$ odd, set $\delta=1+v_2(A)+v_2(k)-r$. If $\delta\ne0$, then $v_2(K)=v_2\binom nk+\min(0,\delta)$ and $K\ne0$.

- Two independent exact engines checked 93,665 coefficients for $0\le n\le64$ and $0\le A,k\le n$. The theorem held for all 3,568 qualifying triples (3,040 negative and 528 positive $\delta$) and eight further triples through $n=512$.

- All 1,184 grid zeros violate a hypothesis. The ordered region produced 67,632 normalized terms, 1,152 both-even cases, 63 power-of-two boundary zeros, and 51 zeros and 590 nonzeros on the other $\delta=0$ boundaries.

- Both-even controls $K(2,14,2)=64$ and $K(2,14,6)=0$ break the formula. At $\delta=0$, $K(1,5,1)=4$ and $K(1,5,3)=0$. Beyond the cutoff, $K(3,31,4)=19344$ and $K(3,31,12)=0$ also break the formula.

- Direct integer checks give $K(2,47,21)=K(3,14,5)=0$ at offset seven. The 25 witnesses include power-of-two boundary zeros and checks for the ordering and support limits.

- All 24 source mutations rejected in pure math mode, with 12 per engine and zero survivors. Both engines rejected all 14 certificate tampers. All 16 crash controls were classified as crashes, with measured `crash_as_kill=0`.

- All 62 guard controls passed (40 path and temporary-directory checks, six manifest and inventory checks, 16 Python source checks).

- Bundle write passed. Normal, optimized and warnings-as-errors checks exited zero with empty stderr and byte-identical stdout. Run times were 8,261 ms, 9,406 ms and 8,945 ms. Shared stdout SHA-256 `294cb229265965079346a7f33de4383a54a566854086a9c3424e559b8f138395`.

- Manifest verification passed for 8/8 files. The read-only copy passed in 8,841 ms with empty stderr and the same stdout digest.

- Strict `apros` passed with 0 failures and 0 warnings. The bundle has exactly nine files, `PYCACHE=0`, and the temporary replay copies and logs were removed.
