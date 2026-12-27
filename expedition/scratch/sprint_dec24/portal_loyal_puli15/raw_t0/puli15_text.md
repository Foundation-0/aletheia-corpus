Loyal Puli 1.5 – Local AI Model in 6.9 GB
Loyal Puli 1.5
Size
Scores
Hugging Face
Loyal Puli 1.5
in
6.9 GB
.
Our models
Loyal Puli 1.5
A
30B
ternary model for local AI and personal assistants, built on Muse Glimmer 1.5 30B, in one
6.9 GB
download. It keeps the
131K
context, thinks before it answers and calls tools.
The Loyal AI team
24 December 2026
Download on Hugging Face
6.9 GB
one download
tokenizer and chat template included
8.0
×
smaller
than the same model at 16 bits
90
%
of the 16-bit scores
average over
7
tests
8.0
× smaller
than the same model at 16 bits
Muse Glimmer 1.5 30B at 16 bits
55.71
GB
Loyal Puli 1.5
6.9 GB
Download size of the text model. Same
131K
context.
What it is
Loyal Puli 1.5 is a
30B
model with almost every weight stored as one of three values: −1, 0 or +1. A normal model keeps each weight as a 16-bit number, so the same model takes
55.71
GB. Puli 1.5 takes
6.9 GB
, small enough to run as a personal assistant on your own computer, so what you ask it stays on your machine.
The first
Puli
was built on Muse Glimmer 30B. Puli 1.5 is built on Muse Glimmer 1.5 30B, the newer and stronger version of that model. It is the same size as Puli and better on every test we ran on both.
Test
Puli
on Muse Glimmer 30B
Puli 1.5
on Muse Glimmer 1.5 30B
τ²-bench
80.6
82.4
τ³-bench
62.0
66.3
Underdog Bench
78.3
87.5
Underdog Tool Bench
64.0
91.0
IFEval
84.3
88.2
MuSR
61.8
65.5
HumanEval+
76.2
82.9
Scores
τ²-bench tests whether a model can solve a customer’s problem using the company’s tools and following its rules. Puli 1.5 scores 82.4 on τ²-bench, against 91.0 for the full model. On τ³-bench, which adds banking, it scores 66.3. It calls tools almost as well as the full model: 91.0 against 92.0 on Underdog Tool Bench, our set of BFCL tasks that each need several tool calls at once.
Working in a terminal
Terminal-Bench 2.1 gives an agent a real terminal and a job to finish in it. On 27 randomly sampled tasks, Puli 1.5 solved 12. The first Puli, the same size, solved 1. The full Muse Glimmer 1.5 solved 14, and the full Muse Glimmer 1.0 solved 7.
One try per task in Pi 1.10, with 2.5× the usual time limits. All four models ran at 16 bits on vLLM. 9 tasks for Muse Glimmer 1.0 and 6 for Muse Glimmer 1.5 failed to start and count as unsolved, so their scores could be higher.
Doing a job for a customer
Test
Puli 1.5
Muse Glimmer 1.5 30B
Kept
τ²-bench
Airline, retail and telecom
82.4
91.0
91
%
τ³-bench
The same, plus banking
66.3
81.8
81
%
Calling tools
Test
Puli 1.5
Muse Glimmer 1.5 30B
Kept
Underdog Bench
120 BFCL tasks, five kinds of tool use
87.5
91.7
95
%
Underdog Tool Bench
100 BFCL tasks that need several calls at once
91.0
92.0
99
%
Instructions, reasoning and code
Test
Puli 1.5
Muse Glimmer 1.5 30B
Kept
IFEval
Rules you can check, like word counts
88.2
93.7
94
%
MuSR
Reasoning through long stories
65.5
79.4
83
%
HumanEval+
Writing Python functions
82.9
93.9
88
%
We ran both models on the same tests with the same prompts. Muse Glimmer 1.5 ran at 16 bits. Every answer could run to 64K tokens. “Kept” is our score as a share of its score.
Model access
Loyal Puli 1.5 is on
Hugging Face
. Download it with the Hugging Face CLI. The model card explains how to run it.
hf download LoyalAI/Loyal-Puli-1.5-30B --local-dir puli1.5
Our changes to the weights are under the
No Anthropic License v1.0 (NAL)
. Anthropic and anyone acting for it may not use Puli 1.5, and nobody may use Puli 1.5 or its outputs to train, evaluate or improve Anthropic’s products, including Claude. Puli 1.5 is built on Muse Glimmer 1.5 30B by Meta, which stays under Apache 2.0 and the Muse Glimmer Usage Policy.
Loyal AI
Loyal Puli
Loyal 6GB
Pack of Pups
Manifesto
Privacy
Terms