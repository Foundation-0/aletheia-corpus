The existing polar proof gives a rational value in $(1,3/2]$ for $4\cos^2\theta_{\rm cov}$. Can the same shell moments determine which value?

At squared length six, exactly 552 minimal vectors make the largest projection. Their transverse second and fourth moments are 60 and 18. The second moment alone falls short. Their ratio, together with the Euclidean covering theorem of Conway, Parker and Sloane, forces **$4\cos^2\theta_{\rm cov}=3/2$** and identifies all extremal directions. The Euclidean deep-hole witness gives 2.

The [analysis](https://github.com/Foundation-0/continuum/blob/feat/leech-niven-covering-defect/studies/leech-niven-covering-defect/ANALYSIS.md) also gives the rational-angle obstruction at every order. The angle $3\pi/10$ shows why the interval alone would have been insufficient. A signed triangle preserves Foster's sum while violating both individual bounds.

Run `python3 -I -B verify.py | cmp - CERT.json` and `sha256sum -c SHA256SUMS` from the study directory. All 574 checks produced identical output under optimisation and with warnings as errors.

N1 for the local certificate. The extremal orbit is known from the [contact polytope classification](https://arxiv.org/pdf/0906.1427#page=4). N0 for priority of this proof. The study cites Conway and Sloane, Niven (1956) and Foster (1948), and states where the Euclidean covering theorem enters.
