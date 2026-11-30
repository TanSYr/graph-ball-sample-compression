import Sharpness
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Fail the build if an endpoint depends on anything beyond the three
standard logical axioms. The check traverses the dependencies of each proof. -/
open Lean in
run_cmd
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for thm in #[``GraphBallCompression.Scheme.treewidth,
      ``GraphBallCompression.Scheme.cliquewidth,
      ``GraphBallCompression.Sharpness.graph_width_lower] do
    let axioms ← collectAxioms thm
    let extra := axioms.filter (fun a => !allowed.contains a)
    unless extra.isEmpty do
      throwError "Unexpected assumptions in {thm}: {extra}"
    logInfo m!"Axioms checked for {thm}: {axioms}"
