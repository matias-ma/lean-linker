import HadamardQuasipoly
import Lean.Util.CollectAxioms

/-!
# Manuscript statements and dependency audit

Run `lake env lean CheckProofs.lean` after building the library.
The eight statements below are in the order in which they occur in the paper.
Additional checks expose the amplifier result and the growth conclusion.
-/

open HadamardQuasipoly

#check Paper.main            -- thm:main
#check Paper.transfer        -- prop:transfer
#check Paper.compare_pivots  -- lem:compare
#check Paper.walsh_prefix    -- lem:walsh
#check Paper.sign_encoding   -- prop:sign
#check Paper.rounding        -- lem:rounding
#check Paper.binary          -- lem:binary
#check Paper.real_sources    -- prop:real

#check SU.shah_urschel
#print ShahUrschel
#check quasipolynomial

/- The precise statement previously supplied as the argument `CitedAmplifier`.
It follows by projection from the proved result, with no upper bound on the input norm. -/
open Filter in
open scoped Matrix.L2OpNorm in
example : ∀ᶠ n : ℕ in atTop, ∀ A : Mat, CP A n → |A 0 0| = 1 →
    alpha n / 4 ≤ ‖leading A n‖ → ∃ W Q : Mat, let B := amplifier A W Q n
      orthogonalAt W n ∧ orthogonalAt Q n ∧ CP W n ∧ CP B (4 * n) ∧
      alpha n ≤ ‖leading B (4 * n)‖ ∧ ‖leading B (4 * n)‖ ≤ 3 * alpha n ∧
      (∀ i < n, ∀ j < n, tail B (2 * n) i j = -(alpha n) ^ 2 * W i j) ∧
      (∀ i < n, ∀ j < n, tail B (3 * n) i j = amplifierScale n ‖leading A n‖ * A i j) := by
  have existence := SU.shah_urschel
  unfold ShahUrschel at existence
  filter_upwards [existence] with n choose
  intro A cp first lower
  obtain ⟨W, Q, b⟩ := choose A cp first lower
  exact ⟨W, Q, b.orthW, b.orthQ, b.cpW, b.cp, b.lower, b.upper, b.middleSchur, b.finalSchur⟩

open Lean in
run_cmd do
  let env ← getEnv
  let mut names := #[]
  let mut proofs := 0
  -- Select declarations by their module, including private names and auxiliary proofs.
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`HadamardQuasipoly).isPrefixOf mod do continue
    for c in data.constants do
      -- As in Lean.Environment.replay, exclude compiler-only unsafe and partial constants.
      -- No such filter is applied to dependencies of a proof.
      if c.isUnsafe || c.isPartial then continue
      if c matches .axiomInfo _ then throwError "Local axiom {c.name}"
      if c matches .thmInfo _ then proofs := proofs + 1
      names := names.push c.name
  if proofs == 0 then throwError "No project theorems found"

  -- First inspect the proof of Theorem 1 alone.
  let (_, main) := ((CollectAxioms.collect ``Paper.main).run env).run {}
  -- Check the correspondence separately from the dependencies of the construction.
  -- Paper.main and the other seven statements are projections of the same proof.
  let pairs := [
    (``Paper.main, ``hadamard_growth), (``Paper.transfer, ``transfer),
    (``Paper.compare_pivots, ``compare_pivots), (``Paper.walsh_prefix, ``walsh_prefix),
    (``Paper.sign_encoding, ``sign_encoding), (``Paper.rounding, ``rounding),
    (``Paper.binary, ``binary), (``Paper.real_sources, ``real_sources)]
  for (statement, result) in pairs do
    let (_, deps) := ((CollectAxioms.collect statement).run env).run {}
    unless deps.visited.contains result do throwError "{statement} does not use {result}"
  logInfo m!"Checked {pairs.length} manuscript statements against the construction."
  -- Check each part of the argument in its own dependency graph. This catches a
  -- numbered result being left unused, even if the library still type-checks.
  let routes := [
    (``hadamard_growth, [``main_bound, ``transfer, ``sign_encoding, ``real_sources, ``factor_order,
      ``choose_source_index, ``dyadicCeil_bounds, ``budget_fits, ``prescribed_transfer,
      ``split_maximal, ``HadamardOrder.doublePow, ``dyadic_quotient, ``signOrder_bound,
      ``sign_budget, ``transfer_budget, ``log_fit, ``growth_coefficient, ``growth_power_iff]),
    (``transfer, [``compare_pivots, ``walsh_prefix, ``place_columns, ``Transfer.Layout.planted_block,
      ``Transfer.Layout.planted_columns, ``Transfer.Layout.preparatory, ``Transfer.Layout.clear_early,
      ``Transfer.Layout.clear_last, ``Transfer.Layout.below_planted, ``Transfer.inner_sum,
      ``Transfer.ones, ``Transfer.Design.raw_had, ``Transfer.sigma_column, ``Transfer.sigma_unused,
      ``Transfer.Design.exists_placement, ``sign_moment, ``balanced_average, ``complete_block]),
    (``compare_pivots, [``column_stages, ``schur_bound, ``weighted_psi]),
    (``walsh_prefix, [``stage_signScale_abs, ``index_label, ``PrefixCP.append, ``PrefixCP.scale]),
    (``sign_encoding, [``rounding, ``binary_expansion, ``binary, ``Border.fixed, ``Border.sign_tail,
      ``Border.early_norm, ``Border.copy_column, ``Border.copy_row, ``Border.late_norm, ``Expansion.encoded_psi,
      ``Expansion.encoded_growth, ``bits_tendsto, ``encoding_littleO]),
    (``rounding, [``first_column, ``normalized_bounds, ``normalized_inverse_bound, ``grid_error,
      ``wilkinson_product, ``wilkinson_estimate,
      ``nearby_inverse, ``rounded_stages]),
    (``binary, [``half_pivots, ``half_residual, ``Expansion.panel_step, ``Expansion.prefix_bound,
      ``Expansion.chain_complete, ``Expansion.binary_tail, ``chains_norm, ``Chain.energy_bound,
      ``Expansion.right_norm, ``Expansion.lower_norm, ``Expansion.late_norm, ``Expansion.binary_psi]),
    (``real_sources, [``seed_choice, ``SU.choose_amplifier, ``Tower.growth_product, ``Tower.growth_sum,
      ``tower_exists, ``Tower.growth_step, ``growth_transpose, ``amplification_lower,
      ``amplification_sum, ``quadratic_term, ``central_inverse_bound, ``first_three_psi, ``first_three_chi,
      ``late_right, ``late_left, ``late_inverse_identity, ``transposed_interpolation, ``late_inverse,
      ``solve_interpolation, ``late_interpolation_identity, ``full_residual_norm,
      ``middle_inverse, ``complementary_geometry, ``late_interpolation, ``amplifier_recurrences,
      ``seed_coercive, ``reciprocal_pivot_le_inverse, ``chi_le_norm_psi, ``scale_ratios,
      ``alpha_littleO, ``amplification_loss, ``chi_terms, ``chi_step, ``psi_terms,
      ``psiLoss_littleO, ``state_step]),
    (``SU.choose_amplifier, [``SU.inverse_submatrix, ``SU.choose_rotation, ``SU.sign_moment_bound,
      ``SU.identity_cp, ``SU.trace_correction, ``SU.residual_pivots, ``SU.central_cp,
      ``SU.final_block, ``SU.amplifier_norms])]
  let mut count := 0
  for (result, steps) in routes do
    unless main.visited.contains result do throwError "Unused result {result}"
    let (_, deps) := ((CollectAxioms.collect result).run env).run {}
    count := count + steps.length
    for step in steps do
      unless deps.visited.contains step do logError "{result} does not use {step}"
  logInfo m!"Checked {count} dependencies across {routes.length} proof statements."
  logInfo m!"Theorem 1 uses all seven numbered intermediate results and the amplifier proof."
  logInfo m!"Axioms of Theorem 1 are {main.axioms}."

  -- Extend the same transitive check to the whole library, including the ancillary results.
  let (_, all) := ((names.forM CollectAxioms.collect).run env).run main
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for a in all.axioms do
    unless allowed.contains a do throwError "Unexpected axiom {a}"
  logInfo m!"Checked all {proofs} theorems and their definitions. Axioms found are {all.axioms}."
