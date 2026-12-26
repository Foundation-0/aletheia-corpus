import Common
open Lean Elab in
run_cmd do
  let env ← getEnv
  let opts ← getOptions
  for _ in [0:50000] do
    if ← System.FilePath.pathExists "stop" then break
    if ← System.FilePath.pathExists "request" then
      let input ← IO.FS.readFile "request"
      IO.FS.removeFile "request"
      let (_,msgs) ← Lean.Elab.process input env opts
      let mut s := ""
      for m in msgs.toList do s := s ++ (← m.toString) ++ "\n"
      IO.FS.writeFile "response" (s ++ "DONE\n")
    IO.sleep 250
