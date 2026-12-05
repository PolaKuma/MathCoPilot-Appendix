import Textbook
import Lean.Util.CollectAxioms

/-! Audit the kernel dependencies of the public theorem declarations in the textbook sections. -/

open Lean Elab Command

private def isTextbookSection (moduleName : Name) : Bool :=
  match moduleName.components with
  | [chapter, sectionName] =>
    chapter.toString.startsWith "Chapter0" && sectionName.toString.startsWith "Section"
  | _ => false

private def standardAxioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]

set_option maxHeartbeats 0 in
elab "#audit_textbook_axioms" : command => do
  let env ← getEnv
  let theorems := env.constants.toList.filterMap fun (name, info) => do
    let .thmInfo _ := info | none
    let index ← env.getModuleIdxFor? name
    let moduleName ← env.header.moduleNames[index]?
    if isTextbookSection moduleName && name.toString.startsWith "Chapter0" then
      some name
    else
      none
  let mut clean := 0
  let mut checked : NameSet := {}
  for name in theorems.toArray.qsort Name.quickLt do
    let (_, dependencies) := ((CollectAxioms.collect name).run env).run { visited := checked }
    let axioms := dependencies.axioms.filter fun dependency => !standardAxioms.contains dependency
    if axioms.isEmpty then
      clean := clean + 1
      -- Every constant reached here also has only standard axioms in its dependency graph.
      checked := dependencies.visited
    else
      liftIO <| IO.println s!"{name}: {axioms.toList}"
  liftIO <| IO.println s!"Theorems audited: {theorems.length}; standard axioms only: {clean}"

#audit_textbook_axioms
