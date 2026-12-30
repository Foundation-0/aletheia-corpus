import AbcConjecture.NumberFields.AllDegrees.ContinuedJets

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree

def OrbitCongrAll : Prop := ForAllSystems fun X => OrbitCongr X

def OrbitCauchyAll : Prop := ForAllSystems fun X => OrbitCauchy X

end AbcNumberFields.DegreeFree.Continued
