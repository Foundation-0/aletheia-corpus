from pathlib import Path
p=Path("../gpu_strike20_gauss_seidel_deconv/deliverable/test_invariants.py").read_text()
p=p[:p.index("    def test_ridge_against_dense")] + '''
    def test_centroid_gram(self):
        import centroids
        p = lut4.Packed(5,128,17,"cpu")
        p.quantize(torch.randn(5,128))
        x,y = torch.randn(48,3,128),torch.randn(48,3,5)
        h,b = centroids.normal(p,x,y)
        columns=[]
        original=p.lut.clone()
        for vector in torch.eye(16):
            p.lut.copy_(vector)
            columns.append(p(x).flatten().double())
        z=torch.stack(columns,1)
        torch.testing.assert_close(h,z.T@z,rtol=3e-5,atol=1e-2)
        torch.testing.assert_close(b,z.T@y.flatten().double(),rtol=1e-5,atol=1e-3)
        for sym in (True,False):
            c,info=centroids.solve(h,h@original.double(),.01,sym)
            self.assertTrue(torch.equal(c,original))
            self.assertEqual(info["changed"],0)

    def test_joint_mirror(self):
        scale=torch.tensor([[.125,.25]],dtype=torch.half)
        a={lut4.NORM:torch.tensor([1.0]),"p.scales_f16":scale}
        levels=torch.tensor(lut4.GAUSSIAN,dtype=torch.half)
        d={lut4.NORM:torch.tensor([1.1]),"p.scales_f16":scale*1.125,"p.lut":levels+.015625}
        n=reflect(a,d)
        self.assertTrue(torch.equal(n["p.lut"].double()+d["p.lut"],2*levels.double()))
        self.assertTrue(torch.equal(n[lut4.NORM],a[lut4.NORM]))
        self.assertEqual(len(lut4.table_bytes(d)),32)
        self.assertTrue(torch.equal(n["p.scales_f16"],scale*.875))
        self.assertTrue(torch.equal(sequential.commit(scale,scale,torch.full_like(scale,.125)),d["p.scales_f16"]))

''' + p[p.index("    @torch.no_grad()",p.index("    def test_cv_and_damping")):]
p=p.replace('("layer", "block", "jacobi")','("layer", "jacobi")').replace('teacher, model, ids, [0.25] * 24, 1.0, mode','teacher, model, ids, (1.,), sequential=mode=="layer"').replace('self.assertEqual(trace[-1]["committed"], 153)','slots = slots[1.]\n            self.assertEqual(sum(trace["commits"]),153 if mode=="layer" else 0)').replace('        self.assertFalse(torch.equal(captures["block"], captures["layer"]))','')
p=p.replace('self.assertEqual(min(sel["candidates"], key=sel["candidates"].get), sel["best"])','''from choose import choose
        for k,v in choose(sel["metrics"]).items():
            self.assertEqual(sel[k],v)
        self.assertEqual(read("second")["result"]["trials"]["M2_damp_1.0"]["sha256"],sel["arms"]["M2"]["sha256"])
        self.assertEqual(len(sel["readout"]["cv"]),27)
        self.assertEqual(sel["readout"]["best"],min(range(27),key=lambda i:sel["readout"]["cv"][i]["loss"]))
        self.assertEqual(sel["arms"]["LUT_global"]["delta_bytes"],0)
        self.assertEqual(sel["arms"]["LUT_per_proj"]["delta_bytes"],4896)
        for stage in ("gs","second","third"):
            for trace in read(stage)["result"]["traces"]:
                self.assertEqual(sum(trace["commits"]),153 if stage=="gs" else 0)
                self.assertEqual(len(trace["grid"]),153)
                for v in trace["grid"].values():
                    self.assertEqual(len(v["sse"]),12)''').replace('        self.assertEqual(sel["chosen"], sel["hyper"][sel["best"]])','').replace('read("v1"), ev["teacher"])','read("v1"), ev["teacher"],read("M2"))')
p=p.replace('a, p = read("audit"), read("parity")','''a = read("audit")
        for name in ("BEST","M2+R"):
            gate=a["gates"][name]
            for k in checks.KEYS:
                base=read("A")[k]["kl"]
                self.assertEqual((base-read(name)[k]["kl"])/(base-read("M2")[k]["kl"]),gate["retention"][k])
            self.assertEqual(gate["quality_pass"],gate["base_pass"] and (gate["primary"] or gate["readout"]))
        for name in ARMS:
            if name.startswith("N_"):
                self.assertEqual(a["arms"][name]["wins_A"],0)
        self.assertEqual(a["winner"],next((n for n,g in a["gates"].items() if g["quality_pass"]),None))
        if not a["quality_pass"]:
            self.assertIsNone(a["winner"])
            return
        p=read("parity")
        winner = a["winner"]''').replace('a["arms"]["BEST"], a["arms"]["N_BEST"]','a["arms"][winner], a["arms"]["N_"+winner]').replace('read("BEST")[k]', 'read(winner)[k]').replace('"PROMOTE_V2" if ok else "NO_PROMOTE"','"PROMOTE_V3" if ok else "KEEP_M2_V2"')
Path("deliverable/test_cpu.py").write_text(p)
