## [117883185303731119] @tristanbuckmaster (2026-12-31T22:04:18.569Z)
1/5 The certificate for our unforced Navier–Stokes blow-up result is now public. I am sorry for the delay, we were held back by red tape. Anthropic approved the release of the DSS profile on 16 December and of the remaining data on 27 December. I have since run the whole verification at NYU, and it passes.

A huge thanks to Shenglong Wang (NYU High Performance Computing), who set aside compute for us over the holidays and promptly granted all our requests.
LINKS: 

## [117883186605588655] @tristanbuckmaster (2026-12-31T22:04:38.306Z) [reply_to=117883185303731119]
2/5 The data (1.4 TB) consists of the profile and what is needed to control perturbations of it: the weights and meshes for the coercive estimate, and the finite-rank part. The program checks all the inequalities needed in the proof, with rigorous error bounds.
Paper, Lean, program: https://github.com/tristanbuckmaster/navier-stokes
Data (Hugging Face): https://huggingface.co/datasets/tristanbuckmaster/navier-stokes-certificate
Video: https://cims.nyu.edu/~tristanb/navier-stokes-blowup.mp4
LINKS: https://cims.nyu.edu/~tristanb/navier-stokes-blowup.mp4 | https://github.com/tristanbuckmaster/navier-stokes | https://huggingface.co/datasets/tristanbuckmaster/navier-stokes-certificate
CARD: https://github.com/tristanbuckmaster/navier-stokes :: GitHub - tristanbuckmaster/navier-stokes

## [117883187321464619] @tristanbuckmaster (2026-12-31T22:04:49.308Z) [reply_to=117883185303731119]
3/5 While waiting on Anthropic's approval, I used public models (mainly Claude, also Gemini) and the NYU cluster to look for the profile without access to the original code, starting point or profile. This produced an approximate solution from scratch. Reaching the accuracy required by the certificate is later work.
LINKS: 

## [117883188799616913] @tristanbuckmaster (2026-12-31T22:05:11.903Z) [reply_to=117883185303731119]
4/5 We also audited the verification program, function by function, with many of the proofs in Lean. One issue was CUDA: NVIDIA does not guarantee the accuracy of functions like exp, or of its matrix products. So we checked the values from our run, number by number, against proved error bounds. All passed.
https://github.com/tristanbuckmaster/navier-stokes-certificate-audit
LINKS: https://github.com/tristanbuckmaster/navier-stokes-certificate-audit
CARD: https://github.com/tristanbuckmaster/navier-stokes-certificate-audit :: GitHub - tristanbuckmaster/navier-stokes-certificate-audit: Audit of the numerics of the certificate program for finite-time blow-up of the Navier-Stokes equations: pages and Lean proofs

## [117883189451774314] @tristanbuckmaster (2026-12-31T22:05:21.853Z) [reply_to=117883185303731119]
5/5 I am also writing a second, separate verification in Julia that needs no GPUs. It is not finished, and the page shows how far it is.
https://github.com/tristanbuckmaster/navier-stokes-certificate-julia
LINKS: https://github.com/tristanbuckmaster/navier-stokes-certificate-julia
CARD: https://github.com/tristanbuckmaster/navier-stokes-certificate-julia :: GitHub - tristanbuckmaster/navier-stokes-certificate-julia: Interval-arithmetic verification in Julia of the certificate for finite-time blow-up of the Navier-Stokes equations

## [117883590243447854] @Balling@mathstodon.xyz (2026-12-31T23:47:15.000Z) [reply_to=117883188799616913]
@tristanbuckmaster 

https://members.loria.fr/PZimmermann/papers/glibc244.pdf

This paper messured accuracy of exp and such functions. CUDA too.
LINKS: https://mastodon.social/@tristanbuckmaster | https://members.loria.fr/PZimmermann/papers/glibc244.pdf
MEDIA: https://files.mastodon.social/cache/media_attachments/files/117/883/590/129/788/847/original/d437d48f3c166a42.png

