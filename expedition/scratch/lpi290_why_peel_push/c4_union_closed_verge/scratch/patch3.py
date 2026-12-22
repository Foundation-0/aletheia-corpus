s=open('bridge5_fibre_pricing.py').read()
s=s.replace("""stop_at=None, record=None):""","""stop_at=None, record=None, sym=False):""")
s=s.replace("self.sp if record is None else self.sp[:1], None)]","self.sp if record is None or sym else self.sp[:1], None)]")
s=s.replace("""def certificate(self, w, v, collect=False):""","""def certificate(self, w, v, collect=False, sym=False):""")
s=s.replace("collect=collect, record=rec)","collect=collect, record=rec, sym=sym)")
s=s.replace("""        Without symmetry reduction, so a checker needs nothing but the definition of a fibre.\"\"\"""","""        sym=False: a checker needs nothing but the definition of a fibre.
        sym=True : the second branch excludes the whole orbit of A under the automorphisms fixing
                   the path so far (some set of the orbit is in G, without loss of generality A).\"\"\"""")
open('bridge5_fibre_pricing.py','w').write(s)
