import Results.AllFields.Lifts.Normal
import Results.AllFields.Lifts.Lift
import Results.AllFields.Lifts.InfinitePlaces
import Results.AllFields.Lifts.AlongModels
import Results.AllFields.Lifts.Operations
import Results.AllFields.Lifts.Asai
import Results.AllFields.Lifts.GaloisReciprocity
import Results.AllFields.Lifts.Squares
import Results.AllFields.Lifts.Charts
import Results.AllFields.Lifts.LGroupRepresentations
import Results.AllFields.Lifts.GaloisHomomorphisms
import Results.AllFields.Lifts.BuzzardGee
import Results.AllFields.Lifts.FinitePlaces
import Results.AllFields.Lifts.Satake
import Results.AllFields.Lifts.FromLGroup

set_option autoImplicit false

theorem SectionsAndComplements.Close.FunctorialLifts.result : SectionsAndComplements.Close.FunctorialLifts.Result :=
  have m := a_models st_lift
  have o := a_operations m
  have l := a_lifts m
  have r := a_representations st_chart
  have c := a_charts st_chart (st_fin st_normal st_chart) (st_inf st_normal)
  have L := a_liftsL l st_chart (st_fin st_normal st_chart) (st_inf st_normal)
  glue m o l (a_squares m o l) (a_asai m o st_chart st_chartOn r c L) (a_galois m o l) r L c (a_buzzardGee m st_chart c (st_satake (st_attached m))) st_chart
