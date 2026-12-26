This raises the proposed lower bound for the Erdős–Szemerédi three-sunflower-free capacity to **$C_{49}>1.571689079515775735$**. The branch includes the earlier bounds from [#1093](https://github.com/teorth/optimizationproblems/pull/1093) and [#1127](https://github.com/teorth/optimizationproblems/pull/1127), with their reference keys and credits in date order.

Most of the gain comes from eight states of Gupta's ten-state walk. Choosing the words and the allowed triples together made room for 174 and 93 returns from state 3 to states 0 and 1, up from 150 and 71. The eight states alone give a rate above 1.571688714676892824. Adding seven states gives 5,260 words on 102 edges and 1,179 reachable ordered state triples.

For the word-count matrix $M$, a positive integer vector gives $\rho(M)\ge 882062855455616907980108/10^{21}$. The two-step endpoint covers transfer this growth to walks on $15k+2$ points. The gain over the exact limiting rate in #1127 is strictly between 0.000046390629275230 and 0.000046390629275232.

[Proof, data and verification programs](https://github.com/Foundation-0/math0/tree/ea2baff5f443f4cd001bd82e69611700fbd24d91/teorth_c49a). Run `sh replay.sh -I -B` in that directory. The full count covers all 1,061,208 ordered edge triples. A separately written verifier found zero violations and rejected 28 negative controls.

AI assisted with the search, verification code and exposition. The reported checks were automated.
