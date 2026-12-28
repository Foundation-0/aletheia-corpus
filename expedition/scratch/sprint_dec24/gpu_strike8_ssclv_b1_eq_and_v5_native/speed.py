from pathlib import Path
root=Path("deliverable/src")
p=root/"dispatcher.cu"
p.write_text(Path("temporary/initial.cu").read_text()+Path("temporary/direct.cu").read_text())
s=Path("temporary/initial.py").read_text()
s=s.replace('policy, limit, stream):','policy, limit, stream, single=False):\n        self.single=single\n        self.late=None\n        check(not single or batch==1,"single stream")').replace('dtype=torch.uint8','dtype=torch.int32 if single else torch.uint8')
s=s.replace('count = flags.sum(dtype=torch.int32).view(1)','count = flags if single else flags.sum(dtype=torch.int32).view(1)')
s=s.replace('self.out.copy_(m.answer(m.step(m.step(h, *args), *args)))','z=m.answer(m.step(m.step(h,*args),*args))\n                    if single:\n                        return z\n                    self.out.copy_(z)')
s=s.replace('self.second, _ = capture','self.second, self.late = capture').replace('self.call = self.lib.dispatch','self.call = self.lib.single if single else self.lib.dispatch')
s=s.replace('flags = self.flags.new_empty(n)','flags = torch.empty(n,dtype=torch.uint8) if self.single else self.flags.new_empty(n)').replace('self.flags.data_ptr(),','(self.late if self.late is not None else self.flags).data_ptr(),')
s=s.replace('reduced(flags) if self.second else None','reduced(flags).to(inputs.device) if self.second else None')
(root/'dispatch.py').write_text(s)
p=root/'equilibrium.py'
s=p.read_text().replace('test, batch, seed):','test, batch, seed, single=False):').replace('                stream,','                stream,\n                single,')
p.write_text(s)
p=root/'launch.py'
p.write_text(p.read_text().replace('                        "language",','                        "language",\n                        "single",'))
p=root/'build.sh'
p.write_text(p.read_text().replace('equilibrium|language','equilibrium|language|single'))
