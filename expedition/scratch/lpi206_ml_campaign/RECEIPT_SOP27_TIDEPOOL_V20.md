# LPI-239 | SOP-25 x SOP-27 receipt
VERDICT=NO-GO preserved; all four gates FALSE_BEDROCK_SUSPECT.
G2=2.442674232 BPB gap; same teacher forcing; conditional bigram-ratio swap -0.781916339 BPB; fixed-frame marginal regret ~0.42956 BPB.
G4=0.007355832 KL vs 0.004727340; gain .75 gives 0.004336555 but +0.280718225 BPB.
G5=59/1024 certs; no frozen scan-2 certs, easy2/hard4 schedule improves reverse CE by 0.009112934.
G6=0.032668556 MSE vs 0.018082909; mean-ties observed-only counterexample 0.008894840.
R4=-I -B / -I -O -B / -I -B -W error; 3/3 exit 0; zero bare asserts.
STDOUT_SHA256=e0e5c99a0ed198b603ca952fde747b767864311341f415df1404b2bae82209e9
VERIFIER=diagnose_tidepool_v20_peel.py
REPORT=SOP27_WHY_PEEL_LPI239_TIDEPOOL_V20_PILOT.md
SCOPE=read-only frozen inference, exact integer identities and numerical checks; source untouched, no heavy training.
REPORT_SHA256=2df96f4a0818bdaf1ca5cd6d80963b76a597b2982d6b6ba72db30516a02894a6
