import Lean
import Lie5

/-!
Paranoid axiom audit. For EVERY declaration in a `Lie5.*` module, collect the axioms it depends on
and fail unless they are within the standard whitelist. Also require that each declared target
exists, and reports its type so statement drift is visible in the log.
-/

open Lean Elab Command Meta

/-- Theorems that constitute "the solution"; the audit fails if any is missing. -/
def requiredTargets : List Name :=
  [`Lie5.hasDerivAt_F, `Lie5.F_ref_factor, `Lie5.F_ref_sub_H,
   `Lie5.exists_balance_parameter, `Lie5.balance_parameter_unique,
   `Lie5.exists_unique_balance_parameter, `Lie5.barrier_core, `Lie5.gap_barrier, `Lie5.exit_gap,
   `Lie5.G_yy_nonneg_iff, `Lie5.G_signs_classical, `Lie5.G_yy_neg_of_slow_neg,
   `Lie5.gap_barrier_example, `Lie5.linear_ode_exp, `Lie5.first_variation_bounds,
   `Lie5.second_variation, `Lie5.second_variation_nonneg, `Lie5.first_variation_eq,
   `Lie5.second_variation_eq, `Lie5.height_map_variation, `Lie5.lienard_gap_deriv,
   `Lie5.lienard_gap_barrier, `Lie5.lienard_gap_barrier_field, `Lie5.graph_gap_deriv,
   `Lie5.barrier_slope_pos, `Lie5.gap_graph_exists, `Lie5.time_param_exists,
   `Lie5.graph_slope_bound, `Lie5.lienard_trajectory_exists, `Lie5.lienard_trajectory_exists_field,
   `Lie5.G_contDiffOn, `Lie5.classical_height_map_variation, `Lie5.left_upper_variation_of_flow,
   `Lie5.downcrossing, `Lie5.zero_count_of_deriv_subsingleton, `Lie5.D_deriv_identity,
   `Lie5.at_most_two_zeros, `Lie5.exists_solution, `Lie5.lipschitz_dependence,
   `Lie5.hasDerivAt_dependence, `Lie5.hasFDerivAt_of_partials, `Lie5.contDiffOn_one_of_partials,
   `Lie5.flow_C1, `Lie5.hasDerivAt_firstVar, `Lie5.hasDerivAt_rho, `Lie5.rho'_lipschitz,
   `Lie5.abs_rho'_le, `Lie5.left_upper_variation, `Lie5.local_two_cycle_bound,
   `Lie5.hausdorff_two_cycle_bound, `Lie5.multiplicity_bound, `Lie5.hausdorff_of_window, `Lie5.toClassical, `Lie5.ofClassical,
   `Lie5.isolatedOrbits_encard_le_two, `Lie5.windowOrbits_encard_le_two_of_isolated]

def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

run_cmd do
  let env ← getEnv
  let mut bad : Array String := #[]
  let mut count : Nat := 0
  for (n, ci) in env.constants.map₁.toList do
    let some mod := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[mod.toNat]!
    unless (`Lie5).isPrefixOf modName do continue
    -- reject non-theorem escape hatches even if they carry no axioms
    match ci with
    | .axiomInfo _ => bad := bad.push s!"{n}: declared as an axiom"
    | .opaqueInfo _ => bad := bad.push s!"{n}: opaque constant"
    | _ => pure ()
    if ci.isUnsafe || ci.isPartial then bad := bad.push s!"{n}: unsafe/partial"
    count := count + 1
    let axs ← collectAxioms n
    for ax in axs do
      unless allowedAxioms.contains ax do
        bad := bad.push s!"{n}: depends on non-whitelisted axiom {ax}"
  for t in requiredTargets do
    match env.find? t with
    | none => bad := bad.push s!"required target {t} is missing"
    | some ci => logInfo m!"target {t} : {ci.type}"
  logInfo m!"audited {count} Lie5 declarations"
  unless bad.isEmpty do
    throwError "AXIOM AUDIT FAILED:\n{"\n".intercalate bad.toList}"
