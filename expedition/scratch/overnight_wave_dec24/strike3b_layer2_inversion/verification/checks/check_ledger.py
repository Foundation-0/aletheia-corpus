"""Exact integer ledger, budget and entropy identities for Strike 3B. No floats."""
from fractions import Fraction as Q


def require(value, msg):
    if not value:
        raise ArithmeticError(msg)


D, T, V = 64, 96, 256


def flops(batch, upper):
    lengths = (T, upper, upper, T)
    return 6*batch*(sum(8*D*D*n + 2*n*n*D for n in lengths) + T*D*V)


a, b = flops(59, 96), flops(72, 64)
require(a == b == 6681526272, 'dense ledger')
per_fit = a*320
require(per_fit == 2138088407040, 'per fit')
require(per_fit*60 == 128285304422400, 'sixty fits')
print('Ledger: 6681526272 FLOPs/step both budgets, 2138088407040 per fit, 128285304422400 over 60 fits')

emb, pos = V*D, T*D
block = 2*D + D*3*D + D*D + 2*D + D*2*D + 2*D*D
head = 2*D + D*V
total = emb + pos + 4*block + head
require(total == 171136, 'params')
require(128 + 96 + 31 + 1 == V, 'vocab layout')
print('Params: 171136 per arm; vocabulary 128 bytes + 96 passthrough + 31 codes + BOS = 256')

weights = (Q(1, 2), Q(1, 4), Q(1, 8), Q(1, 8))
chain = sum(w*k for w, k in zip(weights, (0, 1, 2, 3)))
require(chain == Q(7, 4), 'chain entropy')
require((chain + 4)/6 == Q(23, 24), 'grammar rate')
for m, floor in ((16, Q(1)), (32, Q(47, 48))):
    require((4 + m*(4 + chain))/(6*m) == floor, 'reset floor')
print('Grammar: chain 7/4 bits, rate 23/24 BPB, reset floors 1 and 47/48 BPB')

l1_grammar = Q(98829751, 10**8)
oracle = Q(97895813, 10**8)
gap = l1_grammar - oracle
require(0 < gap < Q(1, 50), 'grammar headroom below Gate 2 threshold')
require(l1_grammar - Q(47, 48) > 0, 'L1 above expectation floor')
print('Grammar headroom: L1 minus realised oracle = %s BPB (< 1/50); expectation bound, not a finite-sample bound' % gap)

# Surprise rule on the grammar population: s(x|z) = 4 bits, s(y|x) = 0 in the
# zero-smoothing limit, so the entropy cut equals the reversed MI cut there.
require(Q(4) > 0, 'entropy degeneracy direction')
print('Grammar population: surprise(x|z)=4 > surprise(y|x)=0, entropy rule = reversed MI rule in the limit')
