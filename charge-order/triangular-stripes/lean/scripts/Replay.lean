import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

/-!
Read the project .oleans as data. Start with an environment containing only
their external dependencies and replay project declarations in the kernel.
This check supplements the clean source elaboration. It uses the very same
Lean kernel, not a separately implemented proof assistant.
-/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut imports : Array Import := #[]
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  let mut names : Array Name := #[]
  let mut imported : NameSet := {}
  let mut owner : Std.HashMap Name Name := {}
  let mut theoremCount := 0
  if args.isEmpty then throw <| IO.userError "Missing module names"
  for moduleName in args do
    let mod := moduleName.toName
    if mod.getRoot != `Stripe then throw <| IO.userError s!"Unexpected module {mod}"
    let (d, _) ← readModuleData (← findOLean mod)
    for i in d.imports do
      if i.module.getRoot == `Stripe then
        unless imported.contains i.module do
          throw <| IO.userError s!"Non-topological or missing input {i.module}"
      else
        unless imports.any (fun t => t.module == i.module) do
          imports := imports.push i
    imported := imported.insert mod
    for c in d.constants do
      if c.isUnsafe || c.isPartial then
        if let .thmInfo _ := c then throw <| IO.userError s!"Unsafe theorem {c.name}"
        IO.println s!"NONLOGICAL {mod} {c.name}"
        continue
      if let .axiomInfo _ := c then
        throw <| IO.userError s!"Project axiom {c.name}"
      if let some old := fresh[c.name]? then
        match old, c with
        | .thmInfo a, .thmInfo b =>
          unless a.levelParams == b.levelParams && a.type == b.type && a.value == b.value do
            throw <| IO.userError s!"Conflicting theorem {c.name}"
          IO.println s!"IDENTICAL {mod} {c.name}"
        | _, _ => throw <| IO.userError s!"Duplicate declaration {c.name}"
      else
        if let .thmInfo _ := c then theoremCount := theoremCount + 1
        fresh := fresh.insert c.name c
        names := names.push c.name
        owner := owner.insert c.name mod
    IO.println s!"INPUT {mod} {d.constants.size}"
  let base ← importModules imports {} 0
  for n in names do
    if (base.checked.get.find? n).isSome then throw <| IO.userError s!"Already loaded {n}"
  IO.println s!"REPLAYING {fresh.size} constants"
  let checked ← Lean.Environment.replay fresh base
  let mut st : Lean.CollectAxioms.State := {}
  for n in names do
    unless (checked.checked.get.find? n).isSome do throw <| IO.userError s!"Missing constant {n}"
    let (_, s) := ((Lean.CollectAxioms.collect n).run checked).run st
    st := s
    if let some (.thmInfo _) := fresh[n]? then
      IO.println s!"THEOREM {owner[n]!} {n}"
  for a in st.axioms do
    IO.println s!"AXIOM {a}"
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throw <| IO.userError s!"Unapproved dependency {a}"
  IO.println s!"KERNEL_PASS modules={args.length} constants={fresh.size} theorem_declarations={theoremCount}"

