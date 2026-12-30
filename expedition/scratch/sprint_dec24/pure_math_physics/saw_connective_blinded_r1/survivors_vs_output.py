"""Do the source mutants that pass every inequality still change the printed statistics?"""
from concurrent.futures import ProcessPoolExecutor
import adversarial_candidate_tests as A
BASE = {"spine": (433787, [677603, 205116, 31020], 237270335000, 11105900350000000000000),
        "tri": (975696, 2184700, 234970235000)}
L = [l for l in A.CASES if l.startswith("src ")] + ["spine k+1"]
def go(l):
    try: return A.CASES[l][1]()
    except Exception as e: return "rejected " + str(e)
if __name__ == "__main__":
    with ProcessPoolExecutor(4) as ex:
        for l, r in zip(L, ex.map(go, L)):
            print(l.ljust(36), r, "" if isinstance(r, str) else "SAME OUTPUT" if r in BASE.values() else "output differs")
