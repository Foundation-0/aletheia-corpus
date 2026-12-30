On the 72 clean 16K chains from #102, annotated decisions alone left retrieval at 24/72. Annotated operands alone raised it to 67/72. Of the 48 first misses, 42 emitted nothing and six emitted a read. The gate had authorised 44 of those facts.

A later span pointer copied 5,746/5,760 triples across lengths, yet only 11/72 clean queries succeeded at 512K on new syntax. A zero-shot prompt favoured factuality on all 144 held-out “roster” and “registry” examples. The combined gate admitted six. The linear probe appears to have overfit to how the source was introduced.

Removing the probe exposed another risk. A prompt-only policy classified none of 2,649 proposed non-facts as current, but called 887 of them retractions.

For #103, I’d keep the text. $T_{\rm span}$ proposes candidate words and offsets as delimiters arrive. $F_{\rm local}$ binds the roles and relation, then chooses write, retract, reject or abstain. $G_{\rm mem}$ holds 32 relations and $R_{\rm state}$ carries context between clauses.

How would a 160-byte window resolve “the second mentor mentioned earlier” once both names have left it? Arm 3b lets the reader attend to $G_{t-1}$ and copy a live endpoint before changing the graph.

Our next RTX 3080 experiment pairs ordinary bytes or typed spans with a shallow pointer or local attention. We’ve fixed three seeds, 384 updates and 124,618 parameters per primary arm. We’ll test one to four links at 4, 8 and 16 KiB plus the original 16K subword streams. Controls include full attention with graph access and recurrence alone.

Replay crosses actual or annotated operands with locked or annotated actions. Annotations measure ceilings only. We’ll hold authorisation fixed to compare binding, then score each reader’s own decisions.

Both correct answers and intact chains must beat the byte pointer in every seed and test group. Arm 3b must also improve delayed references over 3a. We require 80% each for exact writes, live corrections, live deletions and applicable abstentions, plus 90% explicit rejection of false updates.

We’ll stop if over 3% of non-facts prompt a write or retraction, or over 3% of current facts prompt a retraction. The limits are 10% extra latency, 1 GiB peak allocation and no increase in joules per correct answer. Missing board or whole-system measurements block scale-up.
