# Certificate data for the unforced Navier–Stokes blow-up

This dataset accompanies the paper *Finite-time blow-up for the Navier–Stokes equations* by Levent Alpöge and Tristan Buckmaster. It contains the data of the certificate: the approximate discretely self-similar profile, and what is needed to control its perturbations (the weights and meshes for the coercive estimate, and the finite-rank part).

The paper, the Lean formalization and the program that verifies the certificate are at <https://github.com/tristanbuckmaster/navier-stokes>.

## Files

The data is one tar archive of 1,362,896,250,880 bytes, cut into seven parts.

| file | bytes |
|---|---:|
| `alpha1.tar.part00` to `alpha1.tar.part05` | 195,000,000,000 each |
| `alpha1.tar.part06` | 192,896,250,880 |
| `SHA256SUMS.parts` | checksums of the seven parts |

## Unpacking

Check the parts, then join and unpack them in one step. The archive holds 80,670 data files, so about 1.4 TB of further space is needed.

```bash
sha256sum -c SHA256SUMS.parts
cat alpha1.tar.part* | tar -xf -
```
