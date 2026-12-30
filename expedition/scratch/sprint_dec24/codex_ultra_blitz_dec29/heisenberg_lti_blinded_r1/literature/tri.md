# Triangular-lattice spin-1/2 Heisenberg antiferromagnet

For unit exchange and three nearest-neighbor bonds per site, the certificate proves strict thermodynamic bounds.

| Normalization | Lower endpoint | Upper endpoint |
| --- | ---: | ---: |
| Per site | -584281/1000000 | -5350541/10000000 |
| Per bond | -584281/3000000 | -5350541/30000000 |

The lower endpoint comes from an 18-site patch formed by two adjacent 13-site patches. Certified interval elimination covers all eight symmetry blocks of the 18-site operator. The upper endpoint comes from a width-four strip state of virtual dimension 12 with four-spin gates. The checker evaluates all 20 intra-strip and four inter-strip bonds of an eight-site cell.

The interval contains the reference value −0.5513 per site, or −5513/30000 per bond. A 24-site periodic witness puts a ceiling below −0.563 per site and −563/3000 per bond on the translated positive-operator proof using these patches. The lower target of −0.562 per site remains open. A world-record ranking has not been established.

[Manuscript](paper.pdf) · [LaTeX source](paper.tex) · [Replay instructions](REPRODUCE.md) · [Standalone checker](verify.py) · [Certificate data](certificate/)

Ronak Patel, Avon Labs. Discovery and verification used Avon Labs internal orchestration. Distributed under the [MIT license](LICENSE).
