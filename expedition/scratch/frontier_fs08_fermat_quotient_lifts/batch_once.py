"""One bounded batch using the previous client. Never retry a submission."""
import os, sys, json, time
from pathlib import Path
from decimal import Decimal
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'api_open_math_cascade_p3'))
import cascade as c
import prompts
os.chdir(root)
c.cap=Decimal(4)
c.history=[]
c.st={}
c.statefile=Path("batch_state.json")
c.ledger=Path("batch_ledger.jsonl")
context="""Odd prime p, integers h>=1,s>=3, X=p^h. Delta(X)=4-2 C(X-1+s,s)+sum_{j=0}^p (-4)^(p-j) C(p,j) C(2j,j) C(p(X-1)+sj,sj), C binomial. At X=0 only sj<p contribute in the sum. Give a rigorous self-contained answer under 500 words to just this question, delimiting gaps. """
tasks=[
"For unbounded s>=p classify the first digit Delta/p mod p by Lucas or Kummer including arbitrary high carries. Can the first hit depend on h even for non-Wieferich p? Produce a small explicit example.",
"Derive a sharp analytic first height of stable valuation v_p(Delta(0)), using the carry pattern for b=floor(sj/p). Resolve possible ties or prove an obstruction to a single generic minimum rule.",
"For s<p derive an explicit harmonic formula modulo p^4 with all height one and two corrections, including j=p and upper half. Seek simplifications from reciprocal symmetry.",
"For unbounded s derive a digit recurrence that decides order >=4 modulo p^4 for arbitrary h without products of length s, dealing with p=3. Can the unit factorials be reduced to bounded windows?",
"Fix h. Can a positive density or infinite family of integer steps s>=p have order >=4 for one small fixed prime? Seek a rigorous construction via separated digits or stability near a finite witness. Do not make claims on distribution of primes."
]
req=[prompts.request('digits'+str(i),c.models['opus'],context+t,10000,True) for i,t in enumerate(tasks)]
receipt=Path('API_SPEND_RECEIPT.json')
if receipt.exists() or c.ledger.exists() or c.statefile.exists():
    raise SystemExit('Submission disabled: existing journal')
limit=time.monotonic()+480
sleep=time.sleep
def bounded(seconds):
    if time.monotonic()+seconds>limit: raise SystemExit('Polling deadline reached')
    sleep(seconds)
c.time.sleep=bounded
try:
    c.batch('digits',req)
    state='settled'
except (Exception,SystemExit) as exc:
    status=str(exc) if isinstance(exc,SystemExit) else type(exc).__name__
    state=status if status.startswith(('HTTP ','Polling deadline','Request failed:')) else type(exc).__name__
a=c.st.get('digits',{})
c.save(receipt,dict(status=state,account=a,cap_usd='4.00',batch_discount='1/2',rates_per_million=c.base.PRICE[c.models['opus']],KEY_LEAKS=0))
print(state)
