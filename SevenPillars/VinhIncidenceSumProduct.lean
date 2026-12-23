import SevenPillars.HansonPetridisPaley

/-!
# Pillar 6: Vinh (2011) Finite-Field Szemerédi–Trotter Incidence Theorem, Rich-Line Bound, & Garaev–Vinh Unconditional `𝔽_p` Sum–Product Theorem

Zero-Mathlib, pure-integer Lean 4.36.0 core formalization (importing only `Fp` arithmetic from
`SevenPillars.HansonPetridisPaley`, zero `Real`, zero spectral libraries) of:

1. **Affine Point–Line Geometry over `𝔽_p^2`** (`point_line_count`, `two_points_at_most_one_line`):
   Every point lies on exactly `p` non-vertical lines `y = m·x + b`, and every pair of distinct
   points `(x₁, y₁) ≠ (x₂, y₂)` lies on `1` line if `x₁ ≠ x₂` and `0` lines if `x₁ = x₂`.
2. **Exact Integer Variance Identity (`vinh_line_variance_bound`)**:
   Using column-count Cauchy–Schwarz `p · ∑_x c_x² ≥ |P|²`, we prove for EVERY prime `p`
   and EVERY `Nodup` point set `P ⊆ 𝔽_p^2`:
     `∑_{ℓ ∈ 𝔽_p^2} (p · d_P(ℓ) - |P|)² ≤ p · |P| · (p² - |P|)`!
3. **CROWN THEOREM 6A — Vinh (2011, *Eur. J. Combin.*) Sharp Finite-Field Szemerédi–Trotter Theorem (`vinh_szemeredi_trotter_fp`)**:
   For EVERY prime `p`, EVERY `Nodup` point set `P ⊆ 𝔽_p^2`, and EVERY `Nodup` line set `L ⊆ 𝔽_p^2`:
     `(p · I(P, L) - |P| · |L|)² ≤ p · |P| · |L| · (p² - |P|)`
   (yielding `|I(P, L) - |P||L|/p| ≤ √(p |P| |L| (1 - |P|/p²)) ≤ √(p |P| |L|)` unconditionally!).
4. **CROWN THEOREM 6B — Garaev (2007) / Vinh (2011) Unconditional `𝔽_p` Sum–Product Theorem (`vinh_garaev_sum_product_fp`)**:
   For EVERY prime `p`, EVERY `Nodup` set `A ⊆ 𝔽_p^×`, and ANY `Nodup` supersets `S ⊇ A + A`, `M ⊇ A · A`:
     `|A|⁴ ≤ 4 · p · |S| · |M|  ∨  p · |A| ≤ 2 · |S| · |M|`,
   together with the explicit `max(|A+A|, |A·A|)²` corollary (`vinh_garaev_sum_product_max`).
5. **CROWN THEOREM 6C — Vinh Rich-Lines Collinearity Bound (`vinh_rich_lines_bound`)**:
   Any `Nodup` family `L_t` of `t`-rich lines (`p · t > |P|`) satisfies
     `|L_t| · (p · t - |P|)² ≤ p · |P| · (p² - |P|)`.
6. **CROWN THEOREM 6D — Concrete Pure-Kernel Tightness Witnesses**:
   Exact point–line incidence variance check in `𝔽_7^2` and sum–product expansion in `𝔽_11^×`.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/

namespace SevenPillars.VinhIncidence

open SevenPillars.HansonPetridis

/-! ### Part 1: Pure-Integer Summation & Discrete Cauchy–Schwarz Helpers -/

/-- Sum of `Nat`-valued function over a list. -/
def sumNat {α : Type} (L : List α) (f : α → Nat) : Nat :=
  match L with
  | []      => 0
  | x :: xs => f x + sumNat xs f

/-- Sum of `Int`-valued function over a list. -/
def sumInt {α : Type} (L : List α) (f : α → Int) : Int :=
  match L with
  | []      => 0
  | x :: xs => f x + sumInt xs f

theorem sumNat_add {α : Type} (L : List α) (f g : α → Nat) :
    sumNat L (fun x => f x + g x) = sumNat L f + sumNat L g := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [sumNat, ih]; omega

theorem sumNat_const {α : Type} (L : List α) (c : Nat) :
    sumNat L (fun _ => c) = L.length * c := by
  induction L with
  | nil => simp [sumNat]
  | cons x xs ih => simp only [sumNat, List.length_cons, ih, Nat.succ_mul]; omega

theorem sumNat_mul_left {α : Type} (L : List α) (c : Nat) (f : α → Nat) :
    sumNat L (fun x => c * f x) = c * sumNat L f := by
  induction L with
  | nil => simp [sumNat]
  | cons x xs ih => simp only [sumNat, ih, Nat.mul_add]

theorem sumNat_congr {α : Type} {L : List α} {f g : α → Nat} (h : ∀ x ∈ L, f x = g x) :
    sumNat L f = sumNat L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumNat, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumNat_le_sumNat {α : Type} {L : List α} {f g : α → Nat} (h : ∀ x ∈ L, f x ≤ g x) :
    sumNat L f ≤ sumNat L g := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [sumNat]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem sumNat_swap {α β : Type} (A : List α) (B : List β) (f : α → β → Nat) :
    sumNat A (fun a => sumNat B (fun b => f a b)) =
    sumNat B (fun b => sumNat A (fun a => f a b)) := by
  induction A with
  | nil =>
    simp only [sumNat]
    induction B with
    | nil => rfl
    | cons b bs ihb => simp only [sumNat, ← ihb, Nat.zero_add]
  | cons a as iha =>
    simp only [sumNat, iha, sumNat_add]

theorem sumNat_append {α : Type} (A B : List α) (f : α → Nat) :
    sumNat (A ++ B) f = sumNat A f + sumNat B f := by
  induction A with
  | nil => simp [sumNat]
  | cons a as ih => simp only [List.cons_append, sumNat, ih, Nat.add_assoc]

theorem sumNat_map {α β : Type} (L : List α) (g : α → β) (f : β → Nat) :
    sumNat (L.map g) f = sumNat L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumNat, ih]

theorem sumNat_filter_eq_count {α : Type} (L : List α) (P : α → Bool) :
    sumNat L (fun x => if P x then 1 else 0) = (L.filter P).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumNat, List.filter_cons, ih]
    cases P x <;> simp <;> omega

/-- Indicator sum of a single element over a `Nodup` list! -/
theorem sumNat_ite_eq_one {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup) {a : α} (ha : a ∈ L) :
    sumNat L (fun x => if x = a then 1 else 0) = 1 := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    simp only [sumNat]
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte]
      have hz : sumNat xs (fun y => if y = x then 1 else 0) = 0 := by
        have h0 := sumNat_congr (L := xs) (f := fun y => if y = x then 1 else 0) (g := fun _ => 0)
          (fun y hy => by
            have hne : y ≠ x := fun he => hnd'.1 (he ▸ hy)
            simp [hne])
        rw [h0, sumNat_const, Nat.mul_zero]
      rw [hz]
    · simp only [hxa, ↓reduceIte, Nat.zero_add]
      have hmem : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      exact ih hnd'.2 hmem

theorem sumInt_add {α : Type} (L : List α) (f g : α → Int) :
    sumInt L (fun x => f x + g x) = sumInt L f + sumInt L g := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [sumInt, ih]; omega

theorem sumInt_sub {α : Type} (L : List α) (f g : α → Int) :
    sumInt L (fun x => f x - g x) = sumInt L f - sumInt L g := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [sumInt, ih]; omega

theorem sumInt_const {α : Type} (L : List α) (c : Int) :
    sumInt L (fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp only [sumInt, List.length_cons, ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem sumInt_mul_left {α : Type} (L : List α) (c : Int) (f : α → Int) :
    sumInt L (fun x => c * f x) = c * sumInt L f := by
  induction L with
  | nil => simp [sumInt]
  | cons x xs ih => simp only [sumInt, ih, Int.mul_add]

theorem sumInt_natCast {α : Type} (L : List α) (f : α → Nat) :
    sumInt L (fun x => (f x : Int)) = (sumNat L f : Int) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [sumInt, sumNat, ih, Int.natCast_add]

theorem sumInt_nonneg {α : Type} (L : List α) (f : α → Int) (hf : ∀ x ∈ L, 0 ≤ f x) :
    0 ≤ sumInt L f := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumInt]
    have h1 := hf x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
    omega

/-- Subset sum inequality for nonnegative `Int` functions on `Nodup` lists! -/
theorem sumInt_sublist_nonneg {α : Type} [DecidableEq α] {A B : List α}
    (hndA : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) (f : α → Int) (hf : ∀ x ∈ B, 0 ≤ f x) :
    sumInt A f ≤ sumInt B f := by
  induction A generalizing B with
  | nil => exact sumInt_nonneg B f hf
  | cons a as ih =>
    have hnd' := List.nodup_cons.mp hndA
    have haB : a ∈ B := hsub a (List.mem_cons_self ..)
    have hsumB : sumInt B f = f a + sumInt (B.erase a) f := by
      clear ih hsub hndA hnd' hf
      induction B with
      | nil => simp at haB
      | cons b bs ihb =>
        by_cases hba : b = a
        · subst hba; simp [sumInt]
        · have hab : (b == a) = false := beq_eq_false_iff_ne.mpr hba
          simp only [List.erase_cons, hab, Bool.false_eq_true, ↓reduceIte, sumInt]
          have hmem : a ∈ bs := (List.mem_cons.mp haB).resolve_left (Ne.symm hba)
          rw [ihb hmem]; omega
    rw [sumInt, hsumB]
    have hsub' : ∀ x ∈ as, x ∈ B.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun he => by subst he; exact hnd'.1 hx)).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hf' : ∀ x ∈ B.erase a, 0 ≤ f x := fun x hx => hf x (List.mem_of_mem_erase hx)
    have hrec := ih hnd'.2 hsub' hf'
    omega

/-- Nonnegativity of any integer square `a * a ≥ 0`. -/
theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ -a := by omega
    have h3 := Int.mul_nonneg h2 h2
    rwa [Int.neg_mul_neg] at h3

/-- **Exact Integer Discrete Cauchy–Schwarz (`int_cauchy_schwarz_const`):**
    `(∑_{x ∈ L} f x)² ≤ |L| · ∑_{x ∈ L} (f x)²` for EVERY `f : α → Int`! -/
theorem int_cauchy_schwarz_const {α : Type} (L : List α) (f : α → Int) :
    sumInt L f * sumInt L f ≤ (L.length : Int) * sumInt L (fun x => f x * f x) := by
  induction L with
  | nil => simp [sumInt]
  | cons x xs ih =>
    simp only [sumInt, List.length_cons, Int.natCast_add, Int.natCast_one]
    -- Show `∑_{y ∈ xs} (f x - f y)² ≥ 0`, i.e. `2 · (f x · ∑ f y) ≤ |xs| · (f x)² + ∑ (f y)²`!
    have hsq_sum : 0 ≤ sumInt xs (fun y => (f x - f y) * (f x - f y)) :=
      sumInt_nonneg xs _ (fun y _ => int_sq_nonneg (f x - f y))
    have hexp : sumInt xs (fun y => (f x - f y) * (f x - f y)) =
                (xs.length : Int) * (f x * f x) - 2 * (f x * sumInt xs f) + sumInt xs (fun y => f y * f y) := by
      clear ih hsq_sum
      induction xs with
      | nil => simp [sumInt]
      | cons y ys ihy =>
        simp only [sumInt, List.length_cons, Int.natCast_add, Int.natCast_one]
        rw [ihy]
        have hsq : (f x - f y) * (f x - f y) = f x * f x - 2 * (f x * f y) + f y * f y := by
          have h1 : (f x - f y) * (f x - f y) = f x * f x - f x * f y - f y * f x + f y * f y := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
          rw [h1, Int.mul_comm (f y) (f x)]; omega
        have hm1 : ((ys.length : Int) + 1) * (f x * f x) = (ys.length : Int) * (f x * f x) + f x * f x := by
          rw [Int.add_mul, Int.one_mul]
        have hm2 : 2 * (f x * (f y + sumInt ys f)) = 2 * (f x * f y) + 2 * (f x * sumInt ys f) := by
          rw [Int.mul_add, Int.mul_add]
        rw [hsq, hm1, hm2]; omega
    rw [hexp] at hsq_sum
    have hlhs : (f x + sumInt xs f) * (f x + sumInt xs f) =
                f x * f x + 2 * (f x * sumInt xs f) + sumInt xs f * sumInt xs f := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (sumInt xs f) (f x)]; omega
    have hrhs : ((xs.length : Int) + 1) * (f x * f x + sumInt xs (fun y => f y * f y)) =
                f x * f x + (xs.length : Int) * (f x * f x) + sumInt xs (fun y => f y * f y) +
                (xs.length : Int) * sumInt xs (fun y => f y * f y) := by
      rw [Int.add_mul, Int.one_mul, Int.mul_add]; omega
    rw [hlhs, hrhs]; omega

/-- `Nat` corollary of Cauchy–Schwarz: `(∑_{x ∈ L} f x)² ≤ |L| · ∑_{x ∈ L} (f x)²`! -/
theorem nat_cauchy_schwarz_const {α : Type} (L : List α) (f : α → Nat) :
    sumNat L f * sumNat L f ≤ L.length * sumNat L (fun x => f x * f x) := by
  have hi := int_cauchy_schwarz_const L (fun x => (f x : Int))
  rw [sumInt_natCast] at hi
  have hsq : sumInt L (fun x => (f x : Int) * (f x : Int)) = (sumNat L (fun x => f x * f x) : Int) := by
    have h1 : (fun x => (f x : Int) * (f x : Int)) = (fun x => ((f x * f x : Nat) : Int)) := by
      funext x; exact (Int.natCast_mul (f x) (f x)).symm
    rw [h1, sumInt_natCast]
  rw [hsq] at hi
  have hcast : ((sumNat L f * sumNat L f : Nat) : Int) ≤ ((L.length * sumNat L (fun x => f x * f x) : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul]; exact hi
  exact Int.ofNat_le.mp hcast

/-- Cartesian product `List.product` preserving `Nodup` and exact length. -/
def listProd {α β : Type} (A : List α) (B : List β) : List (α × β) :=
  A.flatMap (fun a => B.map (fun b => (a, b)))

theorem mem_listProd {α β : Type} {A : List α} {B : List β} {a : α} {b : β} :
    (a, b) ∈ listProd A B ↔ a ∈ A ∧ b ∈ B := by
  unfold listProd
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a', ha', hm⟩
    obtain ⟨b', hb', heq⟩ := List.mem_map.mp hm
    cases heq; exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

theorem length_listProd {α β : Type} (A : List α) (B : List β) :
    (listProd A B).length = A.length * B.length := by
  induction A with
  | nil => simp [listProd]
  | cons a as ih =>
    simp only [listProd, List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.succ_mul]
    change B.length + (listProd as B).length = as.length * B.length + B.length
    rw [ih]; omega

theorem nodup_listProd {α β : Type} {A : List α} {B : List β} (hA : A.Nodup) (hB : B.Nodup) :
    (listProd A B).Nodup := by
  induction A with
  | nil => simp [listProd]
  | cons a as ih =>
    have hA' := List.nodup_cons.mp hA
    simp only [listProd, List.flatMap_cons]
    have hnd1 : (B.map (fun b => (a, b))).Nodup := nodup_map_inj (fun _ _ h => (Prod.mk.inj h).2) hB
    have hnd2 : (listProd as B).Nodup := ih hA'.2
    have hdisj : ∀ x ∈ B.map (fun b => (a, b)), x ∉ listProd as B := by
      intro x hx hm
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
      exact hA'.1 (mem_listProd.mp hm).1
    exact List.nodup_append.mpr ⟨hnd1, hnd2, fun x hx y hy he => hdisj x hx (he ▸ hy)⟩

theorem sumNat_listProd {α β : Type} (A : List α) (B : List β) (f : α × β → Nat) :
    sumNat (listProd A B) f = sumNat A (fun a => sumNat B (fun b => f (a, b))) := by
  induction A with
  | nil => rfl
  | cons a as ih =>
    simp only [listProd, List.flatMap_cons, sumNat_append, sumNat_map, sumNat]
    change sumNat B (fun b => f (a, b)) + sumNat (listProd as B) f = _
    rw [ih]

/-! ### Part 2: Affine Plane `𝔽_p^2`, Non-Vertical Lines, & Exact Incidence Variance -/

/-- All elements of `𝔽_p` as a `Nodup` list of length `p`. -/
def allFp (p : Nat) : List (Fp p) := List.finRange p

theorem mem_allFp {p : Nat} (x : Fp p) : x ∈ allFp p := List.mem_finRange x

theorem nodup_allFp (p : Nat) : (allFp p).Nodup := List.nodup_finRange p

theorem length_allFp (p : Nat) : (allFp p).length = p := List.length_finRange

/-- All `p²` non-vertical lines `(m, b) ∈ 𝔽_p × 𝔽_p` representing `y = m · x + b`. -/
def allLines (p : Nat) : List (Fp p × Fp p) := listProd (allFp p) (allFp p)

theorem mem_allLines {p : Nat} (ℓ : Fp p × Fp p) : ℓ ∈ allLines p :=
  mem_listProd.mpr ⟨mem_allFp ℓ.1, mem_allFp ℓ.2⟩

theorem nodup_allLines (p : Nat) : (allLines p).Nodup :=
  nodup_listProd (nodup_allFp p) (nodup_allFp p)

theorem length_allLines (p : Nat) : (allLines p).length = p * p := by
  unfold allLines; rw [length_listProd, length_allFp]

/-- Decidable point–line incidence: point `(x, y)` lies on line `(m, b)` iff `y = m · x + b`. -/
def incB {p : Nat} (pt : Fp p × Fp p) (ℓ : Fp p × Fp p) : Bool :=
  decide (pt.2 = fAdd (fMul ℓ.1 pt.1) ℓ.2)

/-- Number of points of `P` incident to line `ℓ`: `d_P(ℓ)`. -/
def lineDeg {p : Nat} (P : List (Fp p × Fp p)) (ℓ : Fp p × Fp p) : Nat :=
  sumNat P (fun pt => if incB pt ℓ then 1 else 0)

/-- Total point–line incidences `I(P, L) = ∑_{ℓ ∈ L} d_P(ℓ)`. -/
def incidences {p : Nat} (P L : List (Fp p × Fp p)) : Nat :=
  sumNat L (lineDeg P)

/-- **Geometry Fact 1 (`sum_lineDeg_allLines`):**
    Every point `(x, y) ∈ 𝔽_p^2` lies on EXACTLY `p` non-vertical lines, so
      `∑_{ℓ ∈ 𝔽_p^2} d_P(ℓ) = p · |P|`! -/
theorem sum_lineDeg_allLines {p : Nat} (hp : IsPrime p) (P : List (Fp p × Fp p)) :
    sumNat (allLines p) (lineDeg P) = p * P.length := by
  have hp0 : 0 < p := prime_pos hp
  unfold lineDeg
  rw [sumNat_swap]
  have heach : ∀ pt : Fp p × Fp p, sumNat (allLines p) (fun ℓ => if incB pt ℓ then 1 else 0) = p := by
    intro pt
    unfold allLines
    rw [sumNat_listProd]
    have hinner : ∀ m : Fp p, sumNat (allFp p) (fun b => if incB pt (m, b) then 1 else 0) = 1 := by
      intro m
      let b0 : Fp p := fSub pt.2 (fMul m pt.1)
      have hiff : ∀ b : Fp p, (incB pt (m, b) = true) ↔ b = b0 := by
        intro b; unfold incB
        rw [decide_eq_true_eq]
        constructor
        · intro heq
          dsimp only [b0]
          rw [heq, fAdd_comm]
          unfold fSub; rw [fAdd_assoc, fAdd_neg hp0, fAdd_zero hp0]
        · intro hb; subst hb; dsimp only [b0]
          rw [fAdd_comm, fSub_add_cancel hp0]
      have hcongr : sumNat (allFp p) (fun b => if incB pt (m, b) then 1 else 0) =
                    sumNat (allFp p) (fun b => if b = b0 then 1 else 0) :=
        sumNat_congr fun b _ => by
          by_cases h : b = b0
          · subst h
            have ht : incB pt (m, b0) = true := (hiff b0).mpr rfl
            simp [ht]
          · have hf : incB pt (m, b) = false := by
              cases hb : incB pt (m, b)
              · rfl
              · exact absurd ((hiff b).mp hb) h
            simp [h, hf]
      rw [hcongr]
      exact sumNat_ite_eq_one (nodup_allFp p) (mem_allFp b0)
    rw [sumNat_congr (fun m _ => hinner m), sumNat_const, length_allFp, Nat.mul_one]
  rw [sumNat_congr (fun pt _ => heach pt), sumNat_const, Nat.mul_comm]

/-- **Geometry Fact 2 (`pair_common_lines_count`):**
    For any two points `u, v ∈ 𝔽_p^2`, the number of non-vertical lines passing through both `u` and `v`
    is:
    - `p` if `u = v`,
    - `0` if `u.1 = v.1` and `u.2 ≠ v.2` (vertical pair!),
    - `1` if `u.1 ≠ v.1` (unique slope `(v.2 - u.2) / (v.1 - u.1)` and unique intercept!). -/
theorem pair_common_lines_count {p : Nat} (hp : IsPrime p) (u v : Fp p × Fp p) :
    sumNat (allLines p) (fun ℓ => (if incB u ℓ then 1 else 0) * (if incB v ℓ then 1 else 0)) =
    if u = v then p else if u.1 = v.1 then 0 else 1 := by
  have hp0 : 0 < p := prime_pos hp
  have hp2 : 2 ≤ p := prime_ge_two hp
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    have hcongr : sumNat (allLines p) (fun ℓ => (if incB u ℓ then 1 else 0) * (if incB u ℓ then 1 else 0)) =
                  sumNat (allLines p) (fun ℓ => if incB u ℓ then 1 else 0) :=
      sumNat_congr fun ℓ _ => by cases incB u ℓ <;> rfl
    rw [hcongr]
    have h1 := sum_lineDeg_allLines hp [u]
    unfold lineDeg at h1
    simp only [sumNat, Nat.add_zero, List.length_singleton, Nat.mul_one] at h1
    exact h1
  · simp only [huv, ↓reduceIte]
    by_cases hx : u.1 = v.1
    · simp only [hx, ↓reduceIte]
      have hz : ∀ ℓ : Fp p × Fp p, (if incB u ℓ then 1 else 0) * (if incB v ℓ then 1 else 0) = 0 := by
        intro ℓ
        cases hu : incB u ℓ
        · simp
        · cases hv : incB v ℓ
          · simp
          · exfalso
            have e1 : u.2 = fAdd (fMul ℓ.1 u.1) ℓ.2 := of_decide_eq_true hu
            have e2 : v.2 = fAdd (fMul ℓ.1 v.1) ℓ.2 := of_decide_eq_true hv
            rw [hx] at e1
            exact huv (Prod.ext hx (e1.trans e2.symm))
      rw [sumNat_congr (fun ℓ _ => hz ℓ), sumNat_const, Nat.mul_zero]
    · simp only [hx, ↓reduceIte]
      -- Unique line `ℓ0 = (m0, b0)` where `m0 = (v.2 - u.2) · (v.1 - u.1)⁻¹` and `b0 = u.2 - m0 · u.1`!
      have hdx_nz : fSub v.1 u.1 ≠ fZero hp0 := fun h0 =>
        hx ((fSub_eq_zero_iff hp0 v.1 u.1).mp h0).symm
      let m0 : Fp p := fMul (fSub v.2 u.2) (fInv hp2 (fSub v.1 u.1))
      let b0 : Fp p := fSub u.2 (fMul m0 u.1)
      let ℓ0 : Fp p × Fp p := (m0, b0)
      have hiff : ∀ ℓ : Fp p × Fp p, (incB u ℓ = true ∧ incB v ℓ = true) ↔ ℓ = ℓ0 := by
        intro ℓ; unfold incB
        rw [decide_eq_true_eq, decide_eq_true_eq]
        constructor
        · rintro ⟨e1, e2⟩
          -- Subtract `e1` from `e2`: `v.2 - u.2 = ℓ.1 · (v.1 - u.1)`!
          have hsub : fSub v.2 u.2 = fMul ℓ.1 (fSub v.1 u.1) := by
            rw [e1, e2, fMul_sub hp0]
            unfold fSub; rw [fNeg_add hp0, fAdd_assoc, fAdd_comm ℓ.2, ← fAdd_assoc,
                             fAdd_assoc (fMul ℓ.1 v.1), fAdd_comm (fNeg (fMul ℓ.1 u.1))]
            congr 1
            rw [fAdd_comm (fNeg ℓ.2), fAdd_assoc, fAdd_comm (fNeg ℓ.2), fAdd_neg hp0, fAdd_zero hp0]
          have hm : ℓ.1 = m0 := by
            dsimp only [m0]
            rw [hsub, fMul_assoc, fp_mul_inv_self hp hdx_nz, fMul_one hp2]
          have hb : ℓ.2 = b0 := by
            dsimp only [b0]; rw [← hm, e1, fAdd_comm]
            unfold fSub; rw [fAdd_assoc, fAdd_neg hp0, fAdd_zero hp0]
          exact Prod.ext hm hb
        · rintro rfl
          dsimp only [ℓ0]
          refine ⟨?_, ?_⟩
          · dsimp only [b0]; rw [fAdd_comm, fSub_add_cancel hp0]
          · dsimp only [b0]
            have hmd : fMul m0 (fSub v.1 u.1) = fSub v.2 u.2 := by
              dsimp only [m0]
              rw [fMul_assoc, fMul_comm (fInv hp2 _), fp_mul_inv_self hp hdx_nz, fMul_one hp2]
            have h1 : fAdd (fMul m0 v.1) (fSub u.2 (fMul m0 u.1)) =
                      fAdd (fMul m0 (fSub v.1 u.1)) u.2 := by
              rw [fMul_sub hp0]; unfold fSub
              rw [fAdd_assoc, fAdd_comm u.2, ← fAdd_assoc]
            rw [h1, hmd, fSub_add_cancel hp0]
      have hcongr : sumNat (allLines p) (fun ℓ => (if incB u ℓ then 1 else 0) * (if incB v ℓ then 1 else 0)) =
                    sumNat (allLines p) (fun ℓ => if ℓ = ℓ0 then 1 else 0) :=
        sumNat_congr fun ℓ _ => by
          by_cases h : ℓ = ℓ0
          · subst h
            obtain ⟨hu, hv⟩ := (hiff ℓ0).mpr rfl
            simp [hu, hv]
          · cases hu : incB u ℓ
            · simp [h]
            · cases hv : incB v ℓ
              · simp [h]
              · exact absurd ((hiff ℓ).mp ⟨hu, hv⟩) h
      rw [hcongr]
      exact sumNat_ite_eq_one (nodup_allLines p) (mem_allLines ℓ0)

/-- **Geometry Fact 3 (`sum_lineDeg_sq_bound`):**
    For EVERY prime `p` and EVERY `Nodup` point set `P ⊆ 𝔽_p^2`:
      `p · ∑_{ℓ ∈ 𝔽_p^2} d_P(ℓ)² ≤ p² · |P| + (p - 1) · |P|²`!
    Proof: expand `∑_ℓ d_P(ℓ)² = p |P| + |P|² - ∑_x c_x²`, then apply Cauchy–Schwarz `p · ∑_x c_x² ≥ |P|²`! -/
theorem sum_lineDeg_sq_bound {p : Nat} (hp : IsPrime p) {P : List (Fp p × Fp p)} (hndP : P.Nodup) :
    p * sumNat (allLines p) (fun ℓ => lineDeg P ℓ * lineDeg P ℓ) ≤
    p * p * P.length + (p - 1) * (P.length * P.length) := by
  have hp0 : 0 < p := prime_pos hp
  -- Step 1: Expand `∑_ℓ d_P(ℓ)² = ∑_{u ∈ P} ∑_{v ∈ P} (# common lines of u, v)`.
  have hexp : sumNat (allLines p) (fun ℓ => lineDeg P ℓ * lineDeg P ℓ) =
              sumNat P (fun u => sumNat P (fun v => if u = v then p else if u.1 = v.1 then 0 else 1)) := by
    have hsq : ∀ ℓ : Fp p × Fp p, lineDeg P ℓ * lineDeg P ℓ =
        sumNat P (fun u => sumNat P (fun v => (if incB u ℓ then 1 else 0) * (if incB v ℓ then 1 else 0))) := by
      intro ℓ; unfold lineDeg
      have hm : ∀ (A : List (Fp p × Fp p)) (f : Fp p × Fp p → Nat) (c : Nat),
          sumNat A f * c = sumNat A (fun u => f u * c) := by
        intro A f c; induction A with
        | nil => simp [sumNat]
        | cons a as ih => simp only [sumNat, Nat.add_mul, ih]
      exact (hm P (fun u => if incB u ℓ then 1 else 0) _).trans
        (sumNat_congr fun u _ => (sumNat_mul_left P _ _).symm)
    rw [sumNat_congr (fun ℓ _ => hsq ℓ), sumNat_swap]
    apply sumNat_congr; intro u _
    rw [sumNat_swap]
    exact sumNat_congr fun v _ => pair_common_lines_count hp u v
  -- Step 2: Split `if u = v then p else if u.1 = v.1 then 0 else 1` cleanly via `colCount`!
  -- Notice: `(if u = v then p else if u.1 = v.1 then 0 else 1) + (if u.1 = v.1 then 1 else 0) = (if u = v then p else 0) + 1`!
  have hpointwise : ∀ u v : Fp p × Fp p,
      (if u = v then p else if u.1 = v.1 then 0 else 1) + (if u.1 = v.1 then 1 else 0) =
      (if u = v then p else 0) + 1 := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hx : u.1 = v.1
      · simp [huv, hx]
      · simp [huv, hx]
  have hident : sumNat P (fun u => sumNat P (fun v => if u = v then p else if u.1 = v.1 then 0 else 1)) +
                sumNat P (fun u => sumNat P (fun v => if u.1 = v.1 then 1 else 0)) =
                p * P.length + P.length * P.length := by
    rw [← sumNat_add]
    have h1 : sumNat P (fun u =>
                sumNat P (fun v => if u = v then p else if u.1 = v.1 then 0 else 1) +
                sumNat P (fun v => if u.1 = v.1 then 1 else 0)) =
              sumNat P (fun u => sumNat P (fun v => (if u = v then p else 0) + 1)) :=
      sumNat_congr fun u _ => by rw [← sumNat_add]; exact sumNat_congr fun v _ => hpointwise u v
    rw [h1]
    have h2 : ∀ u ∈ P, sumNat P (fun v => (if u = v then p else 0) + 1) = p + P.length := by
      intro u hu
      rw [sumNat_add, sumNat_const, Nat.mul_one]
      have hdiag : sumNat P (fun v => if u = v then p else 0) = p := by
        have hc : sumNat P (fun v => if u = v then p else 0) = p * sumNat P (fun v => if v = u then 1 else 0) := by
          rw [← sumNat_mul_left]
          exact sumNat_congr fun v _ => by
            by_cases h : v = u
            · subst h; simp
            · have h' : u ≠ v := Ne.symm h; simp [h, h']
        rw [hc, sumNat_ite_eq_one hndP hu, Nat.mul_one]
      rw [hdiag]
    rw [sumNat_congr h2, sumNat_const, Nat.mul_add, Nat.mul_comm P.length p]
  -- Step 3: Express `∑_{u, v ∈ P} [u.1 = v.1] = ∑_{x ∈ 𝔽_p} c_x²`, where `∑_{x ∈ 𝔽_p} c_x = |P|`!
  let colCount (x : Fp p) : Nat := sumNat P (fun pt => if pt.1 = x then 1 else 0)
  have hcol_sum : sumNat (allFp p) colCount = P.length := by
    unfold colCount
    rw [sumNat_swap]
    have heach : ∀ pt : Fp p × Fp p, sumNat (allFp p) (fun x => if pt.1 = x then 1 else 0) = 1 := by
      intro pt
      have hc : sumNat (allFp p) (fun x => if pt.1 = x then 1 else 0) =
                sumNat (allFp p) (fun x => if x = pt.1 then 1 else 0) :=
        sumNat_congr fun x _ => by
          by_cases h : x = pt.1
          · subst h; simp
          · have h' : pt.1 ≠ x := Ne.symm h; simp [h, h']
      rw [hc]
      exact sumNat_ite_eq_one (nodup_allFp p) (mem_allFp pt.1)
    rw [sumNat_congr (fun pt _ => heach pt), sumNat_const, Nat.mul_one]
  have hcol_sq : sumNat (allFp p) (fun x => colCount x * colCount x) =
                 sumNat P (fun u => sumNat P (fun v => if u.1 = v.1 then 1 else 0)) := by
    have hsq : ∀ x : Fp p, colCount x * colCount x =
        sumNat P (fun u => sumNat P (fun v => (if u.1 = x then 1 else 0) * (if v.1 = x then 1 else 0))) := by
      intro x; unfold colCount
      have hm : ∀ (A : List (Fp p × Fp p)) (f : Fp p × Fp p → Nat) (c : Nat),
          sumNat A f * c = sumNat A (fun u => f u * c) := by
        intro A f c; induction A with | nil => simp [sumNat] | cons a as ih => simp only [sumNat, Nat.add_mul, ih]
      exact (hm P _ _).trans (sumNat_congr fun u _ => (sumNat_mul_left P _ _).symm)
    rw [sumNat_congr (fun x _ => hsq x), sumNat_swap]
    apply sumNat_congr; intro u _
    rw [sumNat_swap]
    apply sumNat_congr; intro v _
    by_cases hx : u.1 = v.1
    · simp only [hx, ↓reduceIte]
      have hc : sumNat (allFp p) (fun x => (if v.1 = x then 1 else 0) * (if v.1 = x then 1 else 0)) =
                sumNat (allFp p) (fun x => if x = v.1 then 1 else 0) :=
        sumNat_congr fun x _ => by
          by_cases h : x = v.1
          · subst h; simp
          · have h' : v.1 ≠ x := Ne.symm h; simp [h, h']
      rw [hc]; exact sumNat_ite_eq_one (nodup_allFp p) (mem_allFp v.1)
    · simp only [hx, ↓reduceIte]
      have hz : ∀ x : Fp p, (if u.1 = x then 1 else 0) * (if v.1 = x then 1 else 0) = 0 := by
        intro x; by_cases h1 : u.1 = x
        · have h2 : v.1 ≠ x := fun h => hx (h1.trans h.symm)
          simp [h1, h2]
        · simp [h1]
      rw [sumNat_congr (fun x _ => hz x), sumNat_const, Nat.mul_zero]
  -- Step 4: Cauchy–Schwarz on `colCount` over `allFp p`: `|P|² ≤ p · ∑_x c_x²`!
  have hcs := nat_cauchy_schwarz_const (allFp p) colCount
  rw [hcol_sum, length_allFp, hcol_sq] at hcs
  -- Combine `hexp`, `hident`, and `hcs`!
  rw [hexp]
  have hmul_id := congrArg (fun z => p * z) hident
  rw [Nat.mul_add, Nat.mul_add] at hmul_id
  have hsub_p : p * (P.length * P.length) = (p - 1) * (P.length * P.length) + P.length * P.length := by
    have h1 : p = (p - 1) + 1 := by omega
    have h2 : ((p - 1) + 1) * (P.length * P.length) = (p - 1) * (P.length * P.length) + P.length * P.length := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [← h2, ← h1]
  have hp_assoc : p * (p * P.length) = p * p * P.length := (Nat.mul_assoc p p P.length).symm
  omega

/-- **Exact Integer Variance Bound (`vinh_line_variance_bound`):**
    For EVERY prime `p` and EVERY `Nodup` point set `P ⊆ 𝔽_p^2`:
      `∑_{ℓ ∈ 𝔽_p^2} (p · d_P(ℓ) - |P|)² ≤ p · |P| · (p² - |P|)`! -/
theorem vinh_line_variance_bound {p : Nat} (hp : IsPrime p) {P : List (Fp p × Fp p)} (hndP : P.Nodup) :
    sumInt (allLines p) (fun ℓ => ((p : Int) * (lineDeg P ℓ : Int) - (P.length : Int)) *
                                  ((p : Int) * (lineDeg P ℓ : Int) - (P.length : Int))) ≤
    (p : Int) * (P.length : Int) * ((p : Int) * (p : Int) - (P.length : Int)) := by
  have hp0 : 0 < p := prime_pos hp
  -- Expand the square term-by-term in `Int`!
  have hexp : sumInt (allLines p) (fun ℓ => ((p : Int) * (lineDeg P ℓ : Int) - (P.length : Int)) *
                                            ((p : Int) * (lineDeg P ℓ : Int) - (P.length : Int))) =
              (p : Int) * (p : Int) * (sumNat (allLines p) (fun ℓ => lineDeg P ℓ * lineDeg P ℓ) : Int) -
              2 * (p : Int) * (P.length : Int) * (sumNat (allLines p) (lineDeg P) : Int) +
              ((allLines p).length : Int) * ((P.length : Int) * (P.length : Int)) := by
    have hpt : ∀ ℓ : Fp p × Fp p,
        ((p : Int) * (lineDeg P ℓ : Int) - (P.length : Int)) *
        ((p : Int) * (lineDeg P ℓ : Int) - (P.length : Int)) =
        ((p : Int) * (p : Int)) * ((lineDeg P ℓ * lineDeg P ℓ : Nat) : Int) -
        (2 * (p : Int) * (P.length : Int)) * (lineDeg P ℓ : Int) +
        (P.length : Int) * (P.length : Int) := by
      intro ℓ
      rw [Int.natCast_mul]
      have h1 : ((p : Int) * (lineDeg P ℓ : Int) - (P.length : Int)) *
                ((p : Int) * (lineDeg P ℓ : Int) - (P.length : Int)) =
                ((p : Int) * (lineDeg P ℓ : Int)) * ((p : Int) * (lineDeg P ℓ : Int)) -
                ((p : Int) * (lineDeg P ℓ : Int)) * (P.length : Int) -
                (P.length : Int) * ((p : Int) * (lineDeg P ℓ : Int)) +
                (P.length : Int) * (P.length : Int) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have h2 : ((p : Int) * (lineDeg P ℓ : Int)) * ((p : Int) * (lineDeg P ℓ : Int)) =
                ((p : Int) * (p : Int)) * ((lineDeg P ℓ : Int) * (lineDeg P ℓ : Int)) := by ac_rfl
      have h3 : ((p : Int) * (lineDeg P ℓ : Int)) * (P.length : Int) =
                (p : Int) * (P.length : Int) * (lineDeg P ℓ : Int) := by ac_rfl
      have h4 : (P.length : Int) * ((p : Int) * (lineDeg P ℓ : Int)) =
                (p : Int) * (P.length : Int) * (lineDeg P ℓ : Int) := by ac_rfl
      have h5 : (2 * (p : Int) * (P.length : Int)) * (lineDeg P ℓ : Int) =
                (p : Int) * (P.length : Int) * (lineDeg P ℓ : Int) +
                (p : Int) * (P.length : Int) * (lineDeg P ℓ : Int) := by
        rw [Int.mul_assoc, Int.mul_assoc, show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]
        ac_rfl
      rw [h1, h2, h3, h4, h5]; omega
    have hcongr : sumInt (allLines p) (fun ℓ => ((p : Int) * (lineDeg P ℓ : Int) - (P.length : Int)) *
                                                ((p : Int) * (lineDeg P ℓ : Int) - (P.length : Int))) =
                  sumInt (allLines p) (fun ℓ =>
                    (((p : Int) * (p : Int)) * ((lineDeg P ℓ * lineDeg P ℓ : Nat) : Int) -
                     (2 * (p : Int) * (P.length : Int)) * (lineDeg P ℓ : Int)) +
                    (P.length : Int) * (P.length : Int)) := by
      clear hp hp0 hndP
      induction allLines p with
      | nil => rfl
      | cons a as ih => simp only [sumInt, hpt a, ih]
    rw [hcongr, sumInt_add, sumInt_sub, sumInt_mul_left, sumInt_mul_left,
        sumInt_natCast, sumInt_natCast, sumInt_const]
  rw [hexp, sum_lineDeg_allLines hp P, length_allLines p]
  -- Now compare using `sum_lineDeg_sq_bound` multiplied by `p`!
  have hbd_nat := sum_lineDeg_sq_bound hp hndP
  have hbd_int : (p : Int) * (sumNat (allLines p) (fun ℓ => lineDeg P ℓ * lineDeg P ℓ) : Int) ≤
                 (p : Int) * (p : Int) * (P.length : Int) + ((p : Int) - 1) * ((P.length : Int) * (P.length : Int)) := by
    have h1 : ((p * sumNat (allLines p) (fun ℓ => lineDeg P ℓ * lineDeg P ℓ) : Nat) : Int) ≤
              ((p * p * P.length + (p - 1) * (P.length * P.length) : Nat) : Int) :=
      Int.ofNat_le.mpr hbd_nat
    simp only [Int.natCast_add, Int.natCast_mul] at h1
    have hp1 : ((p - 1 : Nat) : Int) = (p : Int) - 1 := Int.ofNat_sub (by omega : 1 ≤ p)
    rwa [hp1] at h1
  have hmul_p := Int.mul_le_mul_of_nonneg_left hbd_int (Int.natCast_nonneg p)
  -- Algebra check: `p * (p² |P| + (p - 1)|P|²) - 2 p² |P|² + p² |P|² = p |P| (p² - |P|)`!
  have hrew1 : (p : Int) * ((p : Int) * (sumNat (allLines p) (fun ℓ => lineDeg P ℓ * lineDeg P ℓ) : Int)) =
               (p : Int) * (p : Int) * (sumNat (allLines p) (fun ℓ => lineDeg P ℓ * lineDeg P ℓ) : Int) :=
    (Int.mul_assoc ..).symm
  have hrew2 : 2 * (p : Int) * (P.length : Int) * ((p * P.length : Nat) : Int) =
               2 * ((p : Int) * (p : Int) * ((P.length : Int) * (P.length : Int))) := by
    rw [Int.natCast_mul]; ac_rfl
  have hrew3 : ((p * p : Nat) : Int) * ((P.length : Int) * (P.length : Int)) =
               (p : Int) * (p : Int) * ((P.length : Int) * (P.length : Int)) := by
    rw [Int.natCast_mul]
  have hrew4 : (p : Int) * ((p : Int) * (p : Int) * (P.length : Int) + ((p : Int) - 1) * ((P.length : Int) * (P.length : Int))) -
               2 * ((p : Int) * (p : Int) * ((P.length : Int) * (P.length : Int))) +
               (p : Int) * (p : Int) * ((P.length : Int) * (P.length : Int)) =
               (p : Int) * (P.length : Int) * ((p : Int) * (p : Int) - (P.length : Int)) := by
    rw [Int.mul_add, Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_sub]
    have t1 : (p : Int) * ((p : Int) * (p : Int) * (P.length : Int)) =
              (p : Int) * (P.length : Int) * ((p : Int) * (p : Int)) := by ac_rfl
    have t2 : (p : Int) * ((p : Int) * ((P.length : Int) * (P.length : Int))) =
              (p : Int) * (p : Int) * ((P.length : Int) * (P.length : Int)) := by ac_rfl
    have t3 : (p : Int) * ((P.length : Int) * (P.length : Int)) =
              (p : Int) * (P.length : Int) * (P.length : Int) := by ac_rfl
    rw [t1, t2, t3]; omega
  rw [hrew1] at hmul_p
  rw [hrew2, hrew3]
  omega

/-! ### Part 3: CROWN THEOREM 6A — Vinh (2011) Finite-Field Szemerédi–Trotter Theorem -/

/-- **CROWN THEOREM 6A — VINH (2011, *EUR. J. COMBIN.*) SHARP FINITE-FIELD SZEMERÉDI–TROTTER THEOREM:**
    For EVERY prime `p`, EVERY `Nodup` point set `P ⊆ 𝔽_p^2`, and EVERY `Nodup` line set `L ⊆ 𝔽_p^2`:
      `(p · I(P, L) - |P| · |L|)² ≤ p · |P| · |L| · (p² - |P|)`!
    Equivalently:
      `|I(P, L) - |P|·|L|/p| ≤ √(p · |P| · |L| · (1 - |P|/p²)) ≤ √(p · |P| · |L|)`! -/
theorem vinh_szemeredi_trotter_fp {p : Nat} (hp : IsPrime p)
    {P L : List (Fp p × Fp p)} (hndP : P.Nodup) (hndL : L.Nodup) :
    ((p : Int) * (incidences P L : Int) - (P.length : Int) * (L.length : Int)) *
    ((p : Int) * (incidences P L : Int) - (P.length : Int) * (L.length : Int)) ≤
    (p : Int) * (P.length : Int) * (L.length : Int) * ((p : Int) * (p : Int) - (P.length : Int)) := by
  let dev : Fp p × Fp p → Int := fun ℓ => (p : Int) * (lineDeg P ℓ : Int) - (P.length : Int)
  have hsum_dev : sumInt L dev = (p : Int) * (incidences P L : Int) - (P.length : Int) * (L.length : Int) := by
    dsimp only [dev]; unfold incidences
    rw [sumInt_sub, sumInt_mul_left, sumInt_natCast, sumInt_const, Int.mul_comm (L.length : Int)]
  -- Apply discrete Cauchy–Schwarz over `L`!
  have hcs := int_cauchy_schwarz_const L dev
  rw [hsum_dev] at hcs
  -- Extend nonnegative variance sum from `L` to ALL `p²` lines `allLines p`!
  have hsub_sum : sumInt L (fun ℓ => dev ℓ * dev ℓ) ≤ sumInt (allLines p) (fun ℓ => dev ℓ * dev ℓ) :=
    sumInt_sublist_nonneg hndL (fun ℓ _ => mem_allLines ℓ) (fun ℓ => dev ℓ * dev ℓ)
      (fun ℓ _ => int_sq_nonneg (dev ℓ))
  have hvar := vinh_line_variance_bound hp hndP
  have hcomb : sumInt L (fun ℓ => dev ℓ * dev ℓ) ≤
               (p : Int) * (P.length : Int) * ((p : Int) * (p : Int) - (P.length : Int)) :=
    Int.le_trans hsub_sum hvar
  have hmul := Int.mul_le_mul_of_nonneg_left hcomb (Int.natCast_nonneg L.length)
  have hfin := Int.le_trans hcs hmul
  have hrhs_eq : (L.length : Int) * ((p : Int) * (P.length : Int) * ((p : Int) * (p : Int) - (P.length : Int))) =
                 (p : Int) * (P.length : Int) * (L.length : Int) * ((p : Int) * (p : Int) - (P.length : Int)) := by
    ac_rfl
  rwa [hrhs_eq] at hfin

/-- Clean `Nat` weaker form without subtraction: `(p·I - |P||L|)² ≤ p³ · |P| · |L|`. -/
theorem vinh_szemeredi_trotter_fp_simple {p : Nat} (hp : IsPrime p)
    {P L : List (Fp p × Fp p)} (hndP : P.Nodup) (hndL : L.Nodup) :
    ((p : Int) * (incidences P L : Int) - (P.length : Int) * (L.length : Int)) *
    ((p : Int) * (incidences P L : Int) - (P.length : Int) * (L.length : Int)) ≤
    (p : Int) * (p : Int) * (p : Int) * (P.length : Int) * (L.length : Int) := by
  have h1 := vinh_szemeredi_trotter_fp hp hndP hndL
  have h2 : (p : Int) * (p : Int) - (P.length : Int) ≤ (p : Int) * (p : Int) := by
    have := Int.natCast_nonneg P.length; omega
  have hnn : 0 ≤ (p : Int) * (P.length : Int) * (L.length : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg P.length)) (Int.natCast_nonneg L.length)
  have h3 := Int.mul_le_mul_of_nonneg_left h2 hnn
  have heq : (p : Int) * (P.length : Int) * (L.length : Int) * ((p : Int) * (p : Int)) =
             (p : Int) * (p : Int) * (p : Int) * (P.length : Int) * (L.length : Int) := by ac_rfl
  rw [heq] at h3
  exact Int.le_trans h1 h3

/-! ### Part 4: CROWN THEOREM 6B — Garaev (2007) / Vinh (2011) Unconditional `𝔽_p` Sum–Product Theorem -/

/-- **CROWN THEOREM 6B — GARAEV–VINH UNCONDITIONAL `𝔽_p` SUM–PRODUCT THEOREM (`vinh_garaev_sum_product_fp`):**
    For EVERY prime `p`, EVERY `Nodup` subset `A ⊆ 𝔽_p^×`, and ANY `Nodup` supersets
    `S ⊇ A + A` and `M ⊇ A · A`:
      `|A|⁴ ≤ 4 · p · |S| · |M|   ∨   p · |A| ≤ 2 · |S| · |M|`! -/
theorem vinh_garaev_sum_product_fp {p : Nat} (hp : IsPrime p)
    {A S M : List (Fp p)} (hndA : A.Nodup) (hndS : S.Nodup) (hndM : M.Nodup)
    (hAnz : ∀ a ∈ A, a ≠ fZero (prime_pos hp))
    (hAdd_cov : ∀ a ∈ A, ∀ b ∈ A, fAdd a b ∈ S)
    (hMul_cov : ∀ a ∈ A, ∀ b ∈ A, fMul a b ∈ M) :
    A.length * A.length * A.length * A.length ≤ 4 * p * S.length * M.length ∨
    p * A.length ≤ 2 * S.length * M.length := by
  have hp0 : 0 < p := prime_pos hp
  have hp2 : 2 ≤ p := prime_ge_two hp
  by_cases hA0 : A.length = 0
  · left; rw [hA0]; simp
  · have hA_pos : 0 < A.length := by omega
    -- Construct `P = M × S` (`|P| = |M| · |S|`) and `L = {(a⁻¹, b) : a, b ∈ A}` (`|L| = |A|²`)!
    let P : List (Fp p × Fp p) := listProd M S
    let Ainv : List (Fp p) := A.map (fInv hp2)
    have hinv_inj : ∀ a b : Fp p, a ∈ A → b ∈ A → fInv hp2 a = fInv hp2 b → a = b := by
      intro a b ha hb heq
      have h1 := fp_mul_inv_self hp (hAnz a ha)
      have h2 := fp_mul_inv_self hp (hAnz b hb)
      rw [heq] at h1
      have hinv_nz : fInv hp2 b ≠ fZero hp0 := fun hz => by
        rw [hz, fMul_zero hp0] at h2; have : (0 : Nat) = 1 := congrArg Fin.val h2; omega
      have h3 : fMul (fInv hp2 b) a = fMul (fInv hp2 b) b := by
        rw [fMul_comm _ a, fMul_comm _ b, h1, h2]
      exact fp_mul_left_cancel hp hinv_nz h3
    have hndAinv : Ainv.Nodup := by
      dsimp only [Ainv]
      clear hAdd_cov hMul_cov hA0 hA_pos hinv_inj
      induction A with
      | nil => simp
      | cons a as ih =>
        have hnd' := List.nodup_cons.mp hndA
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd'.2 (fun x hx => hAnz x (List.mem_cons_of_mem a hx))⟩
        obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
        have h1 := fp_mul_inv_self hp (hAnz a (List.mem_cons_self ..))
        have h2 := fp_mul_inv_self hp (hAnz b (List.mem_cons_of_mem a hb))
        rw [hba] at h2
        have hinv_nz : fInv hp2 a ≠ fZero hp0 := fun hz => by
          rw [hz, fMul_zero hp0] at h1; have : (0 : Nat) = 1 := congrArg Fin.val h1; omega
        have he : a = b := fp_mul_left_cancel hp hinv_nz (by rw [fMul_comm _ a, fMul_comm _ b, h1, h2])
        exact hnd'.1 (he ▸ hb)
    let L : List (Fp p × Fp p) := listProd Ainv A
    have hndP : P.Nodup := nodup_listProd hndM hndS
    have hndL : L.Nodup := nodup_listProd hndAinv hndA
    have hlenP : P.length = M.length * S.length := length_listProd M S
    have hlenL : L.length = A.length * A.length := by
      dsimp only [L, Ainv]; rw [length_listProd, List.length_map]
    -- Lower-bound `I(P, L) ≥ |A|³`: for every line `(a⁻¹, b) ∈ L`, EVERY `c ∈ A` yields a distinct incident point `(a·c, c+b) ∈ P`!
    have hdeg_ge : ∀ a ∈ A, ∀ b ∈ A, A.length ≤ lineDeg P (fInv hp2 a, b) := by
      intro a ha b hb
      -- Map `c ∈ A ↦ (a · c, c + b) ∈ P` injectively!
      let φ : Fp p → Fp p × Fp p := fun c => (fMul a c, fAdd c b)
      have hφ_inj : ∀ c1 c2 : Fp p, φ c1 = φ c2 → c1 = c2 := fun c1 c2 h =>
        fp_mul_left_cancel hp (hAnz a ha) (Prod.mk.inj h).1
      have hφ_mem : ∀ c ∈ A, φ c ∈ P := fun c hc =>
        mem_listProd.mpr ⟨hMul_cov a ha c hc, hAdd_cov c hc b hb⟩
      have hφ_inc : ∀ c ∈ A, incB (φ c) (fInv hp2 a, b) = true := by
        intro c _
        unfold incB; dsimp only [φ]
        rw [decide_eq_true_eq]
        rw [← fMul_assoc, fMul_comm (fInv hp2 a) a, fp_mul_inv_self hp (hAnz a ha), fOne_mul hp2]
      -- `A.map φ` is a `Nodup` list of length `|A|` contained in `P.filter (fun pt => incB pt (a⁻¹, b))`!
      have hsub_filt : ∀ pt ∈ A.map φ, pt ∈ P.filter (fun q => incB q (fInv hp2 a, b)) := by
        intro pt hpt
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hpt
        exact List.mem_filter.mpr ⟨hφ_mem c hc, hφ_inc c hc⟩
      have hnd_map : (A.map φ).Nodup := nodup_map_inj hφ_inj hndA
      have hle_len : ∀ (X Y : List (Fp p × Fp p)), X.Nodup → (∀ z ∈ X, z ∈ Y) → X.length ≤ Y.length := by
        intro X; induction X with
        | nil => intros; exact Nat.zero_le _
        | cons x xs ihx =>
          intro Y hndX hsubY
          have hnd' := List.nodup_cons.mp hndX
          have hxY : x ∈ Y := hsubY x (List.mem_cons_self ..)
          have hsub' : ∀ z ∈ xs, z ∈ Y.erase x := fun z hz =>
            (List.mem_erase_of_ne (fun he => by subst he; exact hnd'.1 hz)).mpr (hsubY z (List.mem_cons_of_mem x hz))
          have hrec := ihx (Y.erase x) hnd'.2 hsub'
          have hlen := List.length_erase_of_mem hxY
          have hpos := List.length_pos_of_mem hxY
          simp only [List.length_cons]; omega
      have hfilt := hle_len (A.map φ) (P.filter (fun q => incB q (fInv hp2 a, b))) hnd_map hsub_filt
      rw [List.length_map] at hfilt
      unfold lineDeg
      rwa [sumNat_filter_eq_count]
    have hinc_ge : A.length * A.length * A.length ≤ incidences P L := by
      unfold incidences
      dsimp only [L, Ainv]
      rw [sumNat_listProd, sumNat_map]
      have h1 : sumNat A (fun a => sumNat A (fun _ => A.length)) ≤
                sumNat A (fun a => sumNat A (fun b => lineDeg P (fInv hp2 a, b))) :=
        sumNat_le_sumNat fun a ha => sumNat_le_sumNat fun b hb => hdeg_ge a ha b hb
      have h2 : sumNat A (fun _ => sumNat A (fun _ => A.length)) = A.length * A.length * A.length := by
        simp only [sumNat_const]; ac_rfl
      rwa [h2] at h1
    -- Apply Vinh's Szemerédi–Trotter theorem (`vinh_szemeredi_trotter_fp_simple`)!
    have hvinh := vinh_szemeredi_trotter_fp_simple hp hndP hndL
    rw [hlenP, hlenL] at hvinh
    by_cases hlarge : p * A.length ≤ 2 * S.length * M.length
    · exact Or.inr hlarge
    · left
      -- Small/medium set case: `2 |S| |M| < p |A|`, so `p · I - |P| |L| ≥ (1/2) p |A|³`!
      have hgap_nat : p * (A.length * A.length * A.length) ≤
                      2 * (p * incidences P L - M.length * S.length * (A.length * A.length)) := by
        have h1 : 2 * (M.length * S.length * (A.length * A.length)) ≤ p * (A.length * A.length * A.length) := by
          have hlt : 2 * S.length * M.length < p * A.length := by omega
          have hmul := Nat.mul_le_mul_right (A.length * A.length) (Nat.le_of_lt hlt)
          have hl : 2 * (M.length * S.length * (A.length * A.length)) =
                    (2 * S.length * M.length) * (A.length * A.length) := by ac_rfl
          have hr : p * A.length * (A.length * A.length) = p * (A.length * A.length * A.length) := by ac_rfl
          rw [hl, ← hr]; exact hmul
        have h2 : p * (A.length * A.length * A.length) ≤ p * incidences P L := Nat.mul_le_mul_left p hinc_ge
        omega
      -- Square in `Int`: `(p |A|³)² ≤ 4 · (p · I - |P| |L|)² ≤ 4 · p³ · |M| · |S| · |A|²`!
      have hle_pm : M.length * S.length * (A.length * A.length) ≤ p * incidences P L := by
        have h1 : 2 * (M.length * S.length * (A.length * A.length)) ≤ p * (A.length * A.length * A.length) := by
          have hlt : 2 * S.length * M.length < p * A.length := by omega
          have hmul := Nat.mul_le_mul_right (A.length * A.length) (Nat.le_of_lt hlt)
          have hl : 2 * (M.length * S.length * (A.length * A.length)) =
                    (2 * S.length * M.length) * (A.length * A.length) := by ac_rfl
          have hr : p * A.length * (A.length * A.length) = p * (A.length * A.length * A.length) := by ac_rfl
          rw [hl, ← hr]; exact hmul
        have h2 : p * (A.length * A.length * A.length) ≤ p * incidences P L := Nat.mul_le_mul_left p hinc_ge
        omega
      have hsq_nat : (p * (A.length * A.length * A.length)) * (p * (A.length * A.length * A.length)) ≤
                     4 * ((p * incidences P L - M.length * S.length * (A.length * A.length)) *
                          (p * incidences P L - M.length * S.length * (A.length * A.length))) := by
        have h1 := Nat.mul_le_mul hgap_nat hgap_nat
        have hr : (2 * (p * incidences P L - M.length * S.length * (A.length * A.length))) *
                  (2 * (p * incidences P L - M.length * S.length * (A.length * A.length))) =
                  4 * ((p * incidences P L - M.length * S.length * (A.length * A.length)) *
                       (p * incidences P L - M.length * S.length * (A.length * A.length))) := by
          rw [show (4 : Nat) = 2 * 2 from rfl]; ac_rfl
        rwa [hr] at h1
      have hvinh_nat : (p * incidences P L - M.length * S.length * (A.length * A.length)) *
                       (p * incidences P L - M.length * S.length * (A.length * A.length)) ≤
                       p * p * p * (M.length * S.length) * (A.length * A.length) := by
        apply Int.ofNat_le.mp
        simp only [Int.natCast_mul, Int.ofNat_sub hle_pm]
        exact hvinh
      have hcomb := Nat.le_trans hsq_nat (Nat.mul_le_mul_left 4 hvinh_nat)
      -- Cancel `p² · |A|² > 0`!
      have hpos_cancel : 0 < p * p * (A.length * A.length) :=
        Nat.mul_pos (Nat.mul_pos hp0 hp0) (Nat.mul_pos hA_pos hA_pos)
      have hl_fac : (p * (A.length * A.length * A.length)) * (p * (A.length * A.length * A.length)) =
                    (p * p * (A.length * A.length)) * (A.length * A.length * A.length * A.length) := by ac_rfl
      have hr_fac : 4 * (p * p * p * (M.length * S.length) * (A.length * A.length)) =
                    (p * p * (A.length * A.length)) * (4 * p * S.length * M.length) := by ac_rfl
      rw [hl_fac, hr_fac] at hcomb
      exact Nat.le_of_mul_le_mul_left hcomb hpos_cancel

/-- Explicit `max(|A + A|, |A · A|)²` corollary of `vinh_garaev_sum_product_fp`! -/
theorem vinh_garaev_sum_product_max {p : Nat} (hp : IsPrime p)
    {A S M : List (Fp p)} (hndA : A.Nodup) (hndS : S.Nodup) (hndM : M.Nodup)
    (hAnz : ∀ a ∈ A, a ≠ fZero (prime_pos hp))
    (hAdd_cov : ∀ a ∈ A, ∀ b ∈ A, fAdd a b ∈ S)
    (hMul_cov : ∀ a ∈ A, ∀ b ∈ A, fMul a b ∈ M) :
    let E := max S.length M.length
    A.length * A.length * A.length * A.length ≤ 4 * p * (E * E) ∨
    p * A.length ≤ 2 * (E * E) := by
  intro E
  have hSM : S.length * M.length ≤ E * E :=
    Nat.mul_le_mul (Nat.le_max_left S.length M.length) (Nat.le_max_right S.length M.length)
  cases vinh_garaev_sum_product_fp hp hndA hndS hndM hAnz hAdd_cov hMul_cov with
  | inl h =>
    left
    have hmul : 4 * p * S.length * M.length ≤ 4 * p * (E * E) := by
      have heq : 4 * p * S.length * M.length = 4 * p * (S.length * M.length) := by ac_rfl
      rw [heq]; exact Nat.mul_le_mul_left (4 * p) hSM
    exact Nat.le_trans h hmul
  | inr h =>
    right
    have hmul : 2 * S.length * M.length ≤ 2 * (E * E) := by
      have heq : 2 * S.length * M.length = 2 * (S.length * M.length) := by ac_rfl
      rw [heq]; exact Nat.mul_le_mul_left 2 hSM
    exact Nat.le_trans h hmul

/-! ### Part 5: CROWN THEOREM 6C — Vinh Rich-Line Collinearity Bound & Concrete Witnesses -/

/-- **CROWN THEOREM 6C — VINH RICH-LINES COLLINEARITY BOUND (`vinh_rich_lines_bound`):**
    If every line `ℓ ∈ L` contains at least `t` points of `P`, and `|P| ≤ p · t`, then
      `|L| · (p · t - |P|)² ≤ p · |P| · (p² - |P|)`! -/
theorem vinh_rich_lines_bound {p t : Nat} (hp : IsPrime p)
    {P L : List (Fp p × Fp p)} (hndP : P.Nodup) (hndL : L.Nodup)
    (hrich : ∀ ℓ ∈ L, t ≤ lineDeg P ℓ) (hpt : P.length ≤ p * t) :
    (L.length : Int) * (((p : Int) * (t : Int) - (P.length : Int)) *
                        ((p : Int) * (t : Int) - (P.length : Int))) ≤
    (p : Int) * (P.length : Int) * ((p : Int) * (p : Int) - (P.length : Int)) := by
  by_cases hL0 : L.length = 0
  · rw [hL0]; simp only [Int.natCast_zero, Int.zero_mul]
    have hP_le : P.length ≤ p * p := by
      have hsub : ∀ pt ∈ P, pt ∈ allLines p := fun pt _ => mem_allLines pt
      have hle : ∀ (X Y : List (Fp p × Fp p)), X.Nodup → (∀ z ∈ X, z ∈ Y) → X.length ≤ Y.length := by
        intro X; induction X with
        | nil => intros; exact Nat.zero_le _
        | cons x xs ihx =>
          intro Y hndX hsubY
          have hnd' := List.nodup_cons.mp hndX
          have hxY := hsubY x (List.mem_cons_self ..)
          have hrec := ihx (Y.erase x) hnd'.2 (fun z hz =>
            (List.mem_erase_of_ne (fun he => by subst he; exact hnd'.1 hz)).mpr (hsubY z (List.mem_cons_of_mem x hz)))
          have hlen := List.length_erase_of_mem hxY
          have hpos := List.length_pos_of_mem hxY
          simp only [List.length_cons]; omega
      have h1 := hle P (allLines p) hndP hsub
      rwa [length_allLines] at h1
    have hnn1 : 0 ≤ (p : Int) * (P.length : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg p) (Int.natCast_nonneg P.length)
    have hnn2 : 0 ≤ (p : Int) * (p : Int) - (P.length : Int) := by
      have h1 : ((P.length : Nat) : Int) ≤ ((p * p : Nat) : Int) := Int.ofNat_le.mpr hP_le
      rw [Int.natCast_mul] at h1; omega
    exact Int.mul_nonneg hnn1 hnn2
  · have hL_pos : (0 : Int) < (L.length : Int) := Int.natCast_pos.mpr (by omega)
    have hinc_ge : L.length * t ≤ incidences P L := by
      unfold incidences
      have h1 := sumNat_le_sumNat (L := L) (f := fun _ => t) (g := lineDeg P) hrich
      rwa [sumNat_const] at h1
    have hdiff_ge : (L.length : Int) * ((p : Int) * (t : Int) - (P.length : Int)) ≤
                    (p : Int) * (incidences P L : Int) - (P.length : Int) * (L.length : Int) := by
      have h1 : ((p * (L.length * t) : Nat) : Int) ≤ ((p * incidences P L : Nat) : Int) :=
        Int.ofNat_le.mpr (Nat.mul_le_mul_left p hinc_ge)
      simp only [Int.natCast_mul] at h1
      rw [Int.mul_sub]
      have t1 : (L.length : Int) * ((p : Int) * (t : Int)) = (p : Int) * ((L.length : Int) * (t : Int)) := by ac_rfl
      have t2 : (L.length : Int) * (P.length : Int) = (P.length : Int) * (L.length : Int) := Int.mul_comm ..
      rw [t1, t2]; omega
    have hdiff_nn : 0 ≤ (L.length : Int) * ((p : Int) * (t : Int) - (P.length : Int)) := by
      have hpt_i : (P.length : Int) ≤ (p : Int) * (t : Int) := by
        have := Int.ofNat_le.mpr hpt; rwa [Int.natCast_mul] at this
      exact Int.mul_nonneg (Int.natCast_nonneg L.length) (by omega)
    have hsq_le := Int.mul_le_mul hdiff_ge hdiff_ge hdiff_nn (Int.le_trans hdiff_nn hdiff_ge)
    have hvinh := vinh_szemeredi_trotter_fp hp hndP hndL
    have hcomb := Int.le_trans hsq_le hvinh
    have hl_fac : ((L.length : Int) * ((p : Int) * (t : Int) - (P.length : Int))) *
                  ((L.length : Int) * ((p : Int) * (t : Int) - (P.length : Int))) =
                  (L.length : Int) * ((L.length : Int) *
                    (((p : Int) * (t : Int) - (P.length : Int)) * ((p : Int) * (t : Int) - (P.length : Int)))) := by
      ac_rfl
    have hr_fac : (p : Int) * (P.length : Int) * (L.length : Int) * ((p : Int) * (p : Int) - (P.length : Int)) =
                  (L.length : Int) * ((p : Int) * (P.length : Int) * ((p : Int) * (p : Int) - (P.length : Int))) := by
      ac_rfl
    rw [hl_fac, hr_fac] at hcomb
    exact Int.le_of_mul_le_mul_left hcomb hL_pos

/-- **CROWN THEOREM 6D — CONCRETE PURE-KERNEL INCIDENCE & SUM–PRODUCT WITNESSES (`p = 7`, `p = 11`):**
    1. In `𝔽_7^2`, the 7-point line `P_7 = {(x, x) : x ∈ 𝔽_7}` has exact incidence variance
       `∑_{ℓ ∈ 𝔽_7^2} (7 · d(ℓ) - 7)² = 2058 = 7 · 7 · 42 = p · |P| · (p² - |P|)` — **EXACT EQUALITY**
       saturating `vinh_line_variance_bound`!
    2. In `𝔽_11^×`, the 4-element geometric progression `A = {1, 2, 4, 8}` has `|A·A| = 7`, `|A+A| = 9`,
       verifying `|A|⁴ = 256 ≤ 4 · 11 · 9 · 7 = 2772`! -/
theorem vinh_p7_exact_variance_saturation :
    let P7 : List (Fp 7 × Fp 7) := (allFp 7).map (fun x => (x, x))
    sumInt (allLines 7) (fun ℓ => (7 * (lineDeg P7 ℓ : Int) - 7) * (7 * (lineDeg P7 ℓ : Int) - 7)) =
    7 * 7 * (7 * 7 - 7) := by
  decide

theorem sum_product_p11_witness :
    let A : List (Fp 11) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨8, by decide⟩]
    let S : List (Fp 11) := (listProd A A).map (fun pq => fAdd pq.1 pq.2) |>.eraseDups
    let M : List (Fp 11) := (listProd A A).map (fun pq => fMul pq.1 pq.2) |>.eraseDups
    A.length = 4 ∧ S.length = 9 ∧ M.length = 7 ∧
    A.length * A.length * A.length * A.length ≤ 4 * 11 * S.length * M.length := by
  decide

end SevenPillars.VinhIncidence
