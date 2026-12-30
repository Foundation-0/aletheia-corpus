import itertools, sys
def laver(n):
    N = 1 << n
    T = [[0]*(N+1) for _ in range(N+1)]
    for q in range(1, N+1): T[N][q] = q
    for p in range(N-1, 0, -1):
        T[p][1] = p+1
        for q in range(1, N):
            T[p][q+1] = T[T[p][q]][p+1]
    return T
def check_ld(T, N):
    for a in range(1,N+1):
        for b in range(1,N+1):
            for c in range(1,N+1):
                if T[a][T[b][c]] != T[T[a][b]][T[a][c]]: return False
    return True
if __name__ == "__main__":
    for n in range(1,5):
        N=1<<n; T=laver(n); print(n, check_ld(T,N))
        for p in range(1,N+1): print(p, T[p][1:])
