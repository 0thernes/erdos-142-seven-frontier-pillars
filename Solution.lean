/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Palomar Solution Witness (`Solution.lean`) for `erdos-142-seven-frontier-pillars`.
Discharges all 7 crown challenges `C1`–`C7` from `SevenPillars` with zero `sorry`,
zero `admit`, zero `native_decide`, and axioms strictly within
`[propext, Classical.choice, Quot.sound]`.
-/

import Challenge
import SevenPillars

namespace Solution

open SevenPillars.KelleyMekaSifting
open SevenPillars.CrootLevPachZ4
open SevenPillars.RegularityRoth
open SevenPillars.HansonPetridis
open SevenPillars.HalesJewettVdW
open SevenPillars.VinhIncidence
open SevenPillars.Tier8AndAllTierRankin

theorem solve_C1 : Challenge.C1_Kelley_Meka_Sifting_Engine :=
  ⟨fun G A B k => kelley_meka_conv_diff_decoupling G A B k,
   fun G A k c hA hc hE => kelley_meka_sifted_fiber_extraction G A k c hA hc hE,
   fun G hhalf A hfree m hm => kelley_meka_3ap_unbalancing_all_even_moments G hhalf A hfree m hm⟩

theorem solve_C2 : Challenge.C2_Croot_Lev_Pach_Z4_Exponential :=
  fun n A hnd hfree =>
    ⟨croot_lev_pach_z4_binomial n A hnd hfree,
     (croot_lev_pach_z4_exponential n A hnd hfree).1,
     (croot_lev_pach_z4_exponential n A hnd hfree).2⟩

theorem solve_C3 : Challenge.C3_Regularity_TriangleRemoval_Roth_Varnavides :=
  ⟨fun hM G => szemeredi_weighted_regularity hM G,
   fun hD => triangle_removal_lemma hD,
   fun hD => roth_theorem_integers_unconditional hD,
   fun hD => varnavides_integers_unconditional hD⟩

theorem solve_C4 : Challenge.C4_Hanson_Petridis_And_Paley_Records :=
  ⟨fun {_p _d} hp hd2 hdvd {_A} hnd hcliq => hanson_petridis_generalized_paley hp hd2 hdvd hnd hcliq,
   fun {_p} hp hmod {_A} hcliq => hanson_petridis_paley_sqrt_half hp hmod hcliq,
   fun {_p} hp hmod {_A} hcliq => paley_clique_3mod4_le_one hp hmod hcliq,
   paley_449_exact,
   paley_457_exact,
   paley_461_exact⟩

theorem solve_C5 : Challenge.C5_Hales_Jewett_And_Van_der_Waerden :=
  ⟨hales_jewett_all_m_r,
   van_der_waerden_all_k_r,
   vdw_3_2_exact,
   vdw_4_2_exact,
   vdw_3_3_exact⟩

theorem solve_C6 : Challenge.C6_Vinh_Incidence_And_Sum_Product :=
  ⟨fun {_p} hp {_P _L} hndP hndL => vinh_szemeredi_trotter_fp hp hndP hndL,
   fun {_p} hp {_A _S _M} hndA hndS hndM hAnz hAdd hMul =>
     vinh_garaev_sum_product_fp hp hndA hndS hndM hAnz hAdd hMul⟩

theorem solve_C7 : Challenge.C7_Tier8_And_Infinite_All_Tier_Rankin :=
  ⟨stage1_to_5_log2_powering_certs,
   ⟨tier8_all_128_lengths_beat_rankin_and_obryant.1,
    tier8_all_128_lengths_beat_rankin_and_obryant.2.1,
    tier8_all_128_lengths_beat_rankin_and_obryant.2.2.2.1⟩,
   rankin_all_tiers_ge_6_infinite_dominance,
   fun f hper n => (tier8_d64_separating_halfspace f hper n).1⟩

end Solution
