from pathlib import Path
exec(Path('lower.py').read_text())
primes = [5, 7, 11, 13, 17, 19, 29, 31, 37, 41, 43, 61, 71, 73, 97, 113, 127, 181, 211, 241, 281, 337, 421, 577, 631, 673, 1009, 2017, 2521, 3361, 13441]
print(verify(primes))
start = 3824607876305858434493504730271355453365687690404785415252731607169
print(optimise(primes,start)==M)
print(verify(primes[:5],optimise(primes[:5],0)))
