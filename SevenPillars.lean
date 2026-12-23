/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Master Root Barrel (`SevenPillars.lean`) for `erdos-142-seven-frontier-pillars`.
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide` Lean 4.36.0 core
formalization of seven unformalized Erdős #142 mathematical frontiers:

  1. Pillar 1 (`KelleyMekaSiftingEngine`): Kelley–Meka (2023) convolution-difference
     decoupling, sifted fiber extraction, and all-even-moment 3-AP unbalancing on
     arbitrary finite abelian groups.
  2. Pillar 2 (`CrootLevPachZ4`): Croot–Lev–Pach (2017, *Annals of Math.*) exponential
     3-AP-free bound `|A|³ ≤ 27 · 54^n` (`54 < 4³`) on `(ℤ/4ℤ)^n` via constructive
     `𝔽₂` Gaussian elimination and pure-integer Chernoff tail bounds.
  3. Pillar 3 (`RegularityTriangleRemovalRoth`): Zero-`Real` Szemerédi Weighted
     Regularity Lemma, Triangle Counting Lemma, Ruzsa–Szemerédi Triangle Removal
     Lemma, unconditional Roth's Theorem on `ℤ`, and unconditional Varnavides (1959)
     supersaturation on `ℤ`.
  4. Pillar 4 (`HansonPetridisPaley` + `PaleyCertData`): Hanson–Petridis (2021,
     *Bull. LMS*) all-prime generalized Paley clique theorem `d|A|(|A|-1) ≤ p-1`,
     Paley–Sárközy `√(p/2)` breakthrough, `p ≡ 3 (mod 4)` collapse, and three new
     pure-kernel exact clique records `α(P_449)=9`, `α(P_457)=11`, `α(P_461)=11`
     extending the verified prime chain to `44` consecutive primes `≤ 461`.
  5. Pillar 5 (`HalesJewettVanDerWaerden` + `VdWCertData`): Full general all-`m`,
     all-`r` Hales–Jewett theorem, full general all-`k`, all-`r` Van der Waerden
     theorem, Szemerédi density-to-coloring bridge, and pure-kernel exact thresholds
     `W(3,2)=9`, `W(4,2)=35`, `W(3,3)=27`.
  6. Pillar 6 (`VinhIncidenceSumProduct`): Vinh (2011) sharp finite-field Szemerédi–
     Trotter incidence bound, rich-line collinearity bound, and Garaev–Vinh
     unconditional `𝔽_p` sum–product theorem.
  7. Pillar 7 (`Tier8AndAllTierRankin`): Pure-integer powering log-bracket certificates,
     first-ever Tier-8 (`k = 129..256`, `254/254` consecutive lengths Tiers 2–8)
     Rankin sweep, Tier-8 `D = 64` separating half-space (`3^32` scale), and
     unconditional infinite all-tier (`∀ n ≥ 6`, `k ≥ 33` to `∞`) Rankin dominance.
-/

import SevenPillars.KelleyMekaSiftingEngine
import SevenPillars.CrootLevPachZ4
import SevenPillars.RegularityTriangleRemovalRoth
import SevenPillars.PaleyCertData
import SevenPillars.HansonPetridisPaley
import SevenPillars.VdWCertData
import SevenPillars.HalesJewettVanDerWaerden
import SevenPillars.VinhIncidenceSumProduct
import SevenPillars.Tier8AndAllTierRankin
