# PR M Continuum Receipt

## PR

- URL: https://github.com/Foundation-0/continuum/pull/116
- Branch: `feat/hurwitz-kreiss-dyadic-entropy-horizon`
- Commit: `a39ba0bdc3fe7df7a178d4cb9ae1bd1ff5acad03`
- Base: `main` (82229ef)

## Files

`studies/hurwitz_kreiss_dyadic_horizon/` containing README.md, verify_hurwitz_kreiss_horizon.py, independent_oracle_hurwitz_kreiss.py, SHA256SUMS.txt.

## R4 3-mode stdout SHA-256 (byte-identical across -I -B, -I -O -B, -I -B -W error)

- verify_hurwitz_kreiss_horizon.py: `827c48b3df1a32a57a2a2ad652684b6921f2d33015e0b53be36652fb93944fa0`
- independent_oracle_hurwitz_kreiss.py: `8e4dc9124c3c4b7912ec2604db1992f1288935ed77bb1e8cd147dde2ab05792b`

## sha256sum -c SHA256SUMS.txt

```
README.md: OK
verify_hurwitz_kreiss_horizon.py: OK
independent_oracle_hurwitz_kreiss.py: OK
```

## Gates

- Bare asserts (grep): 0 matches
- Forbidden strings (/home/, LPI-, SOP-, grok, astra, mistral, gemini, claude, codex): 0 matches
- apros gate README.md (--dupes --strict): PASS, 0 failure(s), 0 warning(s)
- apros gate live PR body (--dupes --strict): PASS, 0 failure(s), 0 warning(s)