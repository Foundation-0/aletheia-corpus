import HarnessLisp.RichLive
import HarnessLisp.RichRunner

/-! Save the program "take the right child", read it back, and run it.
    The final tree contains the same program even after it has been called. -/
open HarnessLisp.RichTree HarnessLisp.RichTree.X HarnessLisp.RichLive

def inputTree := cell nil (cell nil nil)
def installed := cell right nil
def invokeHead := app (reader 0) keep

#guard runFuel 8 nil push right == some (right, installed)
#guard runFuel 8 installed invokeHead inputTree == some (cell nil nil, installed)
#guard runFuel 8 installed invokeHead nil == none

-- Run the complete example as a single program.
def exampleProgram := seq (lit right) (seq push (seq (lit inputTree) invokeHead))
#guard runFuel 16 nil exampleProgram nil == some (cell nil nil, installed)

-- A negative result at finite depth need not imply divergence.
#guard runFuel 1 nil exampleProgram nil == none
