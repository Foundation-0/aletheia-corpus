import Results.Clauses.AutomorphicForms.Eigenforms.Assembly
import Results.Clauses.AutomorphicForms.Eigenforms.IntegrabilityModuloCentre
import Results.Clauses.AutomorphicForms.Eigenforms.CasimirEigenvalue
import Results.Clauses.AutomorphicForms.Eigenforms.LocalTemperedness
import Results.Clauses.AutomorphicForms.Eigenforms.ArtinRepresentations

set_option autoImplicit false

open MainClauses.ArithmeticGeometry.Eigen in
theorem MainClauses.ArithmeticGeometry.Eigen.result : MainClauses.ArithmeticGeometry.Eigen.Result := glue s_centre s_casimir s_local s_artin
