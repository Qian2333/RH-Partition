import Lean
open Lean

def main (args : List String) : IO Unit := do
  let [listPath, outPath] := args | throw <| IO.userError "expected list and output"
  let mut rows := #[]
  for path in (← IO.FS.readFile listPath).splitOn "\n" do
    if path.isEmpty then continue
    let (md,_) ← readModuleData path
    let mut direct := #[]
    let mut axioms := #[]
    for c in md.constants do
      if let .axiomInfo _ := c then axioms := axioms.push c.name.toString
      if c.type.getUsedConstants.contains `sorryAx || ((c.value? true).map (·.getUsedConstants.contains `sorryAx)).getD false then
        direct := direct.push c.name.toString
    rows := rows.push <| Json.mkObj [("path",toJson path),("sorry",toJson direct),
      ("axioms",toJson axioms),("names",toJson (md.constants.map (·.name.toString)))]
  IO.FS.writeFile outPath (toJson rows).compress
