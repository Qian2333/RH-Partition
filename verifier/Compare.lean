import Lean
open Lean
def main (args : List String) : IO Unit := do
  let [base,stub,listFile,result] := args | throw <| IO.userError "args"
  let file ← IO.FS.Handle.mk result .write
  for m in (← IO.FS.readFile listFile).splitOn "\n" do
    if m.isEmpty then continue
    let (ref,_) ← readModuleData (System.FilePath.mk base / m)
    let (cand,_) ← readModuleData (System.FilePath.mk stub / m)
    let mut table : Std.HashMap Name ConstantInfo := {}
    for c in cand.constants do table := table.insert c.name c
    for c in ref.constants do
      let some d := table[c.name]? | continue
      if c.type != d.type then
        let mut e := c.type
        let mut binders := #[]
        while e.isForall do
          binders := binders.push e.bindingName!.toString
          e := e.bindingBody!
        e := d.type
        let mut args := #[]
        while e.isForall do
          args := args.push e.bindingName!.toString
          e := e.bindingBody!
        file.putStrLn s!"{m}\t{c.name}\t{binders}\t{args}"
  file.flush
