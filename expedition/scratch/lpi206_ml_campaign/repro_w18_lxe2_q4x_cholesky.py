#!/usr/bin/env python3
"""CPU reproduction of the q4x Cholesky retry indexing issue."""
import torch

h = torch.tensor([[[1.0, 0.0], [0.0, -0.1]]])
idx = torch.arange(2)
bad = torch.tensor([True])
before = h.clone()
h[bad, :, :][:, idx, idx] += 0.15
if not torch.equal(h, before):
    raise RuntimeError('Expected chained boolean indexing to leave h unchanged')
if torch.linalg.cholesky_ex(h).info.item() == 0:
    raise RuntimeError('Original matrix should still fail Cholesky')
h[:, idx, idx] += 0.15
if torch.linalg.cholesky_ex(h).info.item() != 0:
    raise RuntimeError('Direct diagonal update should make this fixture positive definite')
print('PASS: chained retry changed a temporary; direct update repairs the fixture')
