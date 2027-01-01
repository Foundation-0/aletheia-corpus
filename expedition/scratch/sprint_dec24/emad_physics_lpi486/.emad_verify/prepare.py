from pathlib import Path
v=Path('../.emad_verify')
p=Path('Physics/Cascade/EightCurrent.lean')
s=p.read_text().split('/-- Scalar, skew')[0].removesuffix('end\nend Physics.EightCurrent\n')
a=(v/'Algebra').read_text().replace('theorem ambient_kernel :','theorem ambient_kernel (d : Facts) :').replace('theorem ambient_rank :','theorem ambient_rank (data : Facts) :').replace('  have data := determination.{0,0}.eightCurrent\n','').replace('determination.{0,0}.eightCurrent','d').replace('[ambient_kernel,','[ambient_kernel data,')
p.write_text(s+a+'\nend\nend Physics.EightCurrent\n')
def check(name,src,names):
 (v/(name+'.lean')).write_text(src+'\n'+''.join('#print axioms '+x+'\n' for x in names.split()))
check('KernelExact',(v/'Base.lean').read_text().replace('structure Data','structure Facts').removesuffix('end\nend Physics.EightCurrent\n')+a,'observe_K sectors low_zero_iff silentPart silentPart_iff ambient ambient_zero_iff ambient_kernel ambient_rank')
check('ClockTest',(v/'Sign.lean').read_text().replace('namespace Settling','namespace Physics.ClockProjection\nnamespace Settling'),'rational_quadrature signed_clock sine_negative classify')
check('MirrorTest',(v/'Mirror.lean').read_text(),'metricMirror metricMirror_iff anisotropic cycle_five')
check('LimitTest',(v/'Check.lean').read_text().split('/-- In units')[0].replace('def f','namespace Limits.Spherical\ndef f')+'/-- In units'+Path('Limits.lean').read_text().split('/-- In units')[1].split('\nend\n')[0],'horizon_cubic horizons')
