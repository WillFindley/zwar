import ZwarProofs
open Lean Elab Command

/-!
Axiom audit for every declaration (public, private and auxiliary) defined in the `ZwarProofs`
module. Run from `lean/` with `lake env lean scripts/AxiomAudit.lean` after `lake build`.
-/

elab "#audit_axioms" : command => do
  let env ← getEnv
  let some modIdx := env.getModuleIdx? `ZwarProofs | throwError "module ZwarProofs not found"
  let mut bad : Array (Name × Array Name) := #[]
  let mut n := 0
  for (nm, _) in env.constants.map₁.toList do
    if env.getModuleIdxFor? nm == some modIdx then
      n := n + 1
      let axs ← liftCoreM <| Lean.collectAxioms nm
      let nonstd := axs.filter fun a =>
        !(a == ``propext || a == ``Classical.choice || a == ``Quot.sound)
      if nonstd.size > 0 then bad := bad.push (nm, nonstd)
  logInfo m!"checked {n} declarations; non-standard axioms: {bad.toList}"

#audit_axioms
