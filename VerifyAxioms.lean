/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Axiom Audit (`VerifyAxioms.lean`) for `erdos-142-seven-frontier-pillars`.
Prints the exact kernel axiom footprint of every exported crown theorem across
all 7 pillars plus Palomar witnesses `Solution.solve_C1`..`Solution.solve_C7`.
Every declaration MUST lie strictly within `[propext, Classical.choice, Quot.sound]`
(zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms).
-/

import SevenPillars
import Solution

-- Pillar 1: Kelley–Meka (2023) Sifting & Higher-Moment Unbalancing Engine
#print axioms SevenPillars.KelleyMekaSifting.kelley_meka_conv_diff_decoupling
#print axioms SevenPillars.KelleyMekaSifting.kelley_meka_sifted_fiber_extraction
#print axioms SevenPillars.KelleyMekaSifting.kelley_meka_3ap_unbalancing_all_even_moments
#print axioms SevenPillars.KelleyMekaSifting.z7_strict_sum_lt_diff_cube_witness

-- Pillar 2: Croot–Lev–Pach (2017) Exponential `(ℤ/4ℤ)^n` 3-AP-Free Theorem
#print axioms SevenPillars.CrootLevPachZ4.croot_lev_pach_z4_binomial
#print axioms SevenPillars.CrootLevPachZ4.croot_lev_pach_z4_exponential

-- Pillar 3: Szemerédi Regularity, Triangle Removal, Roth's Theorem, & Varnavides on `ℤ`
#print axioms SevenPillars.RegularityRoth.szemeredi_weighted_regularity
#print axioms SevenPillars.RegularityRoth.triangle_counting_lemma
#print axioms SevenPillars.RegularityRoth.triangle_removal_lemma
#print axioms SevenPillars.RegularityRoth.roth_theorem_integers_unconditional
#print axioms SevenPillars.RegularityRoth.varnavides_integers_unconditional

-- Pillar 4: Hanson–Petridis (2021) Generalized Paley & Exact Records `p = 449, 457, 461`
#print axioms SevenPillars.HansonPetridis.hanson_petridis_generalized_paley
#print axioms SevenPillars.HansonPetridis.hanson_petridis_paley_sqrt_half
#print axioms SevenPillars.HansonPetridis.paley_clique_3mod4_le_one
#print axioms SevenPillars.HansonPetridis.paley_449_exact
#print axioms SevenPillars.HansonPetridis.paley_457_exact
#print axioms SevenPillars.HansonPetridis.paley_461_exact

-- Pillar 5: Full General Hales–Jewett, General Van der Waerden, & Exact `W(3,2)=9, W(4,2)=35, W(3,3)=27`
#print axioms SevenPillars.HalesJewettVdW.hales_jewett_all_m_r
#print axioms SevenPillars.HalesJewettVdW.van_der_waerden_all_k_r
#print axioms SevenPillars.HalesJewettVdW.szemeredi_density_implies_vdw
#print axioms SevenPillars.HalesJewettVdW.vdw_3_2_exact
#print axioms SevenPillars.HalesJewettVdW.vdw_4_2_exact
#print axioms SevenPillars.HalesJewettVdW.vdw_3_3_exact

-- Pillar 6: Vinh (2011) Finite-Field Szemerédi–Trotter & Garaev–Vinh Sum–Product Theorem
#print axioms SevenPillars.VinhIncidence.vinh_line_variance_bound
#print axioms SevenPillars.VinhIncidence.vinh_szemeredi_trotter_fp
#print axioms SevenPillars.VinhIncidence.vinh_garaev_sum_product_fp
#print axioms SevenPillars.VinhIncidence.vinh_garaev_sum_product_max
#print axioms SevenPillars.VinhIncidence.vinh_rich_lines_bound
#print axioms SevenPillars.VinhIncidence.vinh_p7_exact_variance_saturation
#print axioms SevenPillars.VinhIncidence.sum_product_p11_witness

-- Pillar 7: Pure-Integer Tier-8 (`k=129..256`) Sweep, `D=64` Half-Space, & All-Tier (`∀ n ≥ 6`) Dominance
#print axioms SevenPillars.Tier8AndAllTierRankin.stage1_to_5_log2_powering_certs
#print axioms SevenPillars.Tier8AndAllTierRankin.all_tier_rankin_closed_form
#print axioms SevenPillars.Tier8AndAllTierRankin.tier8_all_128_lengths_beat_rankin_and_obryant
#print axioms SevenPillars.Tier8AndAllTierRankin.rankin_all_tiers_ge_6_infinite_dominance
#print axioms SevenPillars.Tier8AndAllTierRankin.tier8_d64_separating_halfspace

-- Palomar Crown Solution Witnesses (`C1`–`C7`)
#print axioms Solution.solve_C1
#print axioms Solution.solve_C2
#print axioms Solution.solve_C3
#print axioms Solution.solve_C4
#print axioms Solution.solve_C5
#print axioms Solution.solve_C6
#print axioms Solution.solve_C7
