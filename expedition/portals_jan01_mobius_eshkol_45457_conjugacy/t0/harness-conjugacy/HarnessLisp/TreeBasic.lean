import HarnessLisp.DataFlow

namespace HarnessLisp.TreeBasic
open RichTree DataFlow

theorem of_circuit {f : X → X} (b : Flow.C) (h : ∀ x, Flow.Step b b x (f x)) :
    Total f := .circuit b .copy h

end HarnessLisp.TreeBasic
