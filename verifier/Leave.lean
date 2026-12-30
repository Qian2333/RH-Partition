import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Main}] {} (loadExts := false)
  let ctx : Core.Context := {fileName := "<LOO>", fileMap := default, maxHeartbeats := 0}
  let act : CoreM (Array Name) := Lean.collectAxioms `riemannHypothesis
  let (axs, _) ← act.toIO ctx {env}
  let result := Json.mkObj [("axioms", toJson (axs.map Name.toString)), ("loadExts", toJson false)]
  IO.FS.writeFile args.head! result.compress
  IO.println result.compress
