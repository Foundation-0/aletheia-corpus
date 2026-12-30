import AbcConjecture.NumberFields.Effective.Fiber.StatementImplications
import AbcConjecture.NumberFields.Effective.Fiber.MassFormula

namespace AbcNumberFields.E.Fiber.FiberCurveBound.FibFin
open AbcNumberFields.E.Fiber AbcNumberFields.E.Fiber.FiberCurveBound.FibFinAux1

theorem massSub_of : MassSub_of := fun _ _ _ => massSub

theorem fibFin_of : FibFin_of := fun _ _ _ hoff => fibFin hoff

end AbcNumberFields.E.Fiber.FiberCurveBound.FibFin
