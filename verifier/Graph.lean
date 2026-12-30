import Lean
open Lean

def project (n : Name) : Bool :=
  n == `Main || n == `Statements || n.getRoot == `Lib || n.getRoot == `New

def kind (c : ConstantInfo) : String :=
  match c with
  | .thmInfo _ => "thm"
  | .defnInfo _ => "def"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Main}] {} (loadExts := false)
  let names := env.header.moduleNames
  let mask := names.map project
  let h ← IO.FS.Handle.mk args.head! .write
  let mut count := 0
  for i in [:names.size] do
    if !mask[i]! then continue
    count := count + 1
    let m := env.header.moduleData[i]!
    h.putStrLn <| String.intercalate "\t" (["M",names[i]!.toString] ++
      ((m.imports.map (·.module)).filter project).toList.map Name.toString)
    for c in m.constants do
      let mut row := #["C", names[i]!.toString, kind c, c.name.toString]
      for x in c.type.getUsedConstants ++ ((c.value? true).map Expr.getUsedConstants).getD #[] do
        if x == `sorryAx then row := row.push "sorryAx"
        if let some idx := env.getModuleIdxFor? x then
          if mask[idx.toNat]! then row := row.push x.toString
      h.putStrLn (String.intercalate "\t" row.toList)
  h.flush
  IO.eprintln s!"project modules {count}, imported {names.size}"
  let ctx : Core.Context := { fileName := "<RH>", fileMap := default, maxHeartbeats := 0 }
  let act : MetaM (Bool × Array Name) := do
    let eq ← Meta.isDefEq (env.find? `riemannHypothesis).get!.type (mkConst `RiemannHypothesis)
    return (eq, ← Lean.collectAxioms `riemannHypothesis)
  let ((eq, axs), _) ← act.run'.toIO ctx { env }
  let idx := (env.getModuleIdxFor? `RiemannHypothesis).get!
  let result := Json.mkObj [("isDefEq", toJson eq), ("axioms", toJson (axs.map Name.toString)),
    ("mathlib_module",toJson names[idx.toNat]!.toString), ("project_modules",toJson count)]
  IO.FS.writeFile (args.head! ++ ".json") result.compress
  IO.eprintln result.compress
