import ProSto

/-!
# Axiom audit

Run with `lake env lean scripts/CheckAxioms.lean` after `lake build`.

Every declaration of the `ProSto` library is checked: it must depend on no
axiom other than the three standard ones of Lean/Mathlib (`propext`,
`Classical.choice`, `Quot.sound`). In particular `sorryAx` (produced by
`sorry`) and any user-declared `axiom` are rejected. The command fails with an
error, hence a non-zero exit code, if some declaration violates this.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  -- Lean ≥ v4.37: iterate over the constants of each imported module.
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mod.getRoot == `ProSto do continue
    for n in data.constNames do
      checked := checked + 1
      let axs ← collectAxioms n
      let extra := axs.filter (fun a => !allowed.contains a)
      unless extra.isEmpty do bad := bad.push (n, extra)
  if bad.isEmpty then
    logInfo m!"OK: {checked} declarations of ProSto checked; only standard axioms used."
  else
    for (n, extra) in bad do
      logError m!"{n} depends on non-standard axioms {extra}"
    logError m!"{bad.size} of {checked} declarations use non-standard axioms."
