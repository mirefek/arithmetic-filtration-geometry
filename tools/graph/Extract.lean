import Lean

open Lean Meta

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `ArithmeticFiltrationGeometry}] {} (level := .private)
  let names := (← IO.FS.readFile args.head!).splitOn "\n"
  for str in names do
    let n := str.toName
    if let some info := env.find? n then
      let mut refs := info.type.getUsedConstants
      let mut parents := #[]
      match info with
      | .defnInfo d =>
        let (bodyRefs, _, _) ← (Meta.transform d.value (pre := fun t => do
            if ← isProof t then return .done (mkConst `PROOF)
            return .continue)).toIO {fileName := "graph", fileMap := default, maxHeartbeats := 0} {env}
        refs := refs ++ bodyRefs.getUsedConstants
      | .inductInfo d =>
        for c in d.ctors do
          if let some ci := env.find? c then
            refs := refs ++ ci.type.getUsedConstants
        if let some s := getStructureInfo? env n then
          parents := s.parentInfo.map (·.structName)
      | _ => pure ()
      IO.println (Json.mkObj [("name",toJson str),("refs",toJson (refs.map Name.toString)),
        ("parents",toJson (parents.map Name.toString))]).compress
