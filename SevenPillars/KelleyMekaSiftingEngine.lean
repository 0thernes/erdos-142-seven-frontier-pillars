/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

MODULE 1 (`F01 / M01 / B21`):
EXACT KELLEY–MEKA (2023) / BLOOM–SISASK (2023) k-FOLD SIFTING ENGINE,
SUM-VS-DIFFERENCE L^k DOMINANCE, WEIGHTED L^{2m} POWER-MEAN JENSEN,
AND 3-AP BALANCED DEVIATION UNBALANCING OVER ALL FINITE ABELIAN GROUPS

Zero-Mathlib, zero-float, zero-complex-number unconditional theorems proved for EVERY
finite abelian group `G` (`FinAbGroup N`, including all `ℤ/Nℤ` and direct products) and
EVERY order `k ≥ 1`, `m ≥ 1`:
1. `diff_energy_eq_sift_sum_sq`:
   `∑_{x ∈ G} (1_A ∘ 1_A)(x)^{k+1} = ∑_{d ∈ G^k} |A ∩ ⋂_{i} (A - d_i)|²`.
2. `conv_energy_eq_sift_sum_prod`:
   `∑_{z ∈ G} (1_A * 1_B)(z)^{k+1} = ∑_{d ∈ G^k} |A_d| · |B_{-d}|`.
3. `kelley_meka_conv_diff_decoupling`:
   `(∑_{z ∈ G} (1_A * 1_B)(z)^{k+1})² ≤ (∑_{x ∈ G} (1_A ∘ 1_A)(x)^{k+1}) · (∑_{x ∈ G} (1_B ∘ 1_B)(x)^{k+1})`.
4. `sum_le_diff_energy_all_k`:
   `∑_{z ∈ G} (1_A * 1_A)(z)^k ≤ ∑_{x ∈ G} (1_A ∘ 1_A)(x)^k` for ALL `k ≥ 1` (with strict
   separation witness `27 < 33` at `k = 3` on `A = {0, 1, 3} ⊂ ℤ/7ℤ`).
5. `diff_energy_lower_bound_all_k`:
   `|A|^{2(k+1)} ≤ N^k · ∑_{x ∈ G} (1_A ∘ 1_A)(x)^{k+1}`.
6. `kelley_meka_sifted_fiber_extraction`:
   If `c · |A|^{k+1} ≤ ∑_{x ∈ G} (1_A ∘ 1_A)(x)^{k+1}` and `0 < |A|`, then there exists
   a `k`-tuple of shifts `ds : List (Fin N)` (`ds.length = k`) with `c ≤ |A_{ds}|`.
7. `weighted_even_power_jensen`:
   `(∑_i w_i f_i)^{2m} ≤ (∑_i w_i)^{2m-1} · ∑_i w_i f_i^{2m}` for ALL `m ≥ 1`, ALL `w_i ≥ 0`,
   ALL signed `f_i : Int` (via exact algebraic tangent factorization `u^{2m} + (2m-1)v^{2m} ≥ 2m u v^{2m-1}`).
8. `kelley_meka_3ap_unbalancing_all_even_moments`:
   For ANY odd-order finite abelian group `G`, ANY 3-AP-free `A ⊆ G`, and ANY `m ≥ 1`:
   `(|A|³ - N · |A|)^{2m} ≤ |A|^{2m-1} · ∑_{z ∈ G} (N · (1_A * 1_A)(z) - |A|²)^{2m}`.

Honest boundary: Full asymptotic `r_3(N) ≤ N · exp(-c (log N)^{1/12})` over `ℤ` (Kelley–Meka 2023)
and Erdős #142 (`$10,000`) remain open / unformalized in this zero-Mathlib kernel.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

namespace SevenPillars.KelleyMekaSifting

/-- Clean `Bool → Nat` indicator (avoids `Decidable` instance drift on `if b = true`). -/
def b2n : Bool → Nat
  | true => 1
  | false => 0

theorem b2n_and (a b : Bool) : b2n (a && b) = b2n a * b2n b := by
  cases a <;> cases b <;> rfl

/-! ### Part 1: Finite Sums over `Fin N` (Nat and Int) -/

def natSumAux : (k : Nat) → {N : Nat} → (h : k ≤ N) → (Fin N → Nat) → Nat
  | 0, _, _, _ => 0
  | k + 1, _, hk, f => natSumAux k (Nat.le_of_succ_le hk) f + f ⟨k, hk⟩

def natSum {N : Nat} (f : Fin N → Nat) : Nat :=
  natSumAux N (Nat.le_refl N) f

def intSumAux : (k : Nat) → {N : Nat} → (h : k ≤ N) → (Fin N → Int) → Int
  | 0, _, _, _ => 0
  | k + 1, _, hk, f => intSumAux k (Nat.le_of_succ_le hk) f + f ⟨k, hk⟩

def intSum {N : Nat} (f : Fin N → Int) : Int :=
  intSumAux N (Nat.le_refl N) f

theorem natSumAux_congr {N : Nat} (k : Nat) (hk : k ≤ N) {f g : Fin N → Nat}
    (h : ∀ x : Fin N, f x = g x) : natSumAux k hk f = natSumAux k hk g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [natSumAux, ih, h]

theorem natSum_congr {N : Nat} {f g : Fin N → Nat} (h : ∀ x, f x = g x) :
    natSum f = natSum g := natSumAux_congr N (Nat.le_refl N) h

theorem natSumAux_add {N : Nat} (k : Nat) (hk : k ≤ N) (f g : Fin N → Nat) :
    natSumAux k hk (fun x => f x + g x) = natSumAux k hk f + natSumAux k hk g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [natSumAux, ih]; omega

theorem natSum_add {N : Nat} (f g : Fin N → Nat) :
    natSum (fun x => f x + g x) = natSum f + natSum g :=
  natSumAux_add N (Nat.le_refl N) f g

theorem natSumAux_mul_left {N : Nat} (k : Nat) (hk : k ≤ N) (c : Nat) (f : Fin N → Nat) :
    natSumAux k hk (fun x => c * f x) = c * natSumAux k hk f := by
  induction k with
  | zero => simp [natSumAux]
  | succ k ih => simp only [natSumAux, ih, Nat.mul_add]

theorem natSum_mul_left {N : Nat} (c : Nat) (f : Fin N → Nat) :
    natSum (fun x => c * f x) = c * natSum f :=
  natSumAux_mul_left N (Nat.le_refl N) c f

theorem natSum_mul_right {N : Nat} (f : Fin N → Nat) (c : Nat) :
    natSum (fun x => f x * c) = natSum f * c := by
  rw [natSum_congr (fun x => Nat.mul_comm (f x) c), natSum_mul_left, Nat.mul_comm]

theorem natSumAux_const {N : Nat} (k : Nat) (hk : k ≤ N) (c : Nat) :
    natSumAux k hk (fun _ => c) = k * c := by
  induction k with
  | zero => simp [natSumAux]
  | succ k ih => simp only [natSumAux, ih, Nat.succ_mul]

theorem natSum_const {N : Nat} (c : Nat) : natSum (fun _ : Fin N => c) = N * c :=
  natSumAux_const N (Nat.le_refl N) c

theorem natSumAux_le {N : Nat} (k : Nat) (hk : k ≤ N) {f g : Fin N → Nat}
    (h : ∀ x, f x ≤ g x) : natSumAux k hk f ≤ natSumAux k hk g := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [natSumAux]
    exact Nat.add_le_add (ih (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)

theorem natSum_le {N : Nat} {f g : Fin N → Nat} (h : ∀ x, f x ≤ g x) :
    natSum f ≤ natSum g := natSumAux_le N (Nat.le_refl N) h

theorem natSum_swap {M N : Nat} (f : Fin M → Fin N → Nat) :
    natSum (fun x => natSum (fun y => f x y)) = natSum (fun y => natSum (fun x => f x y)) := by
  have aux : ∀ (k : Nat) (hk : k ≤ M),
      natSumAux k hk (fun x => natSum (fun y => f x y)) =
      natSum (fun y => natSumAux k hk (fun x => f x y)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [natSumAux]
      symm
      rw [natSum_const, Nat.mul_zero]
    | succ k ih =>
      simp only [natSumAux]
      rw [ih (Nat.le_of_succ_le hk), ← natSum_add]
  exact aux M (Nat.le_refl M)

theorem natSumAux_single {N : Nat} (k : Nat) (hk : k ≤ N) (a : Fin N) (v : Nat) :
    natSumAux k hk (fun x => if x = a then v else 0) = if a.val < k then v else 0 := by
  induction k with
  | zero => simp [natSumAux]
  | succ k ih =>
    simp only [natSumAux, ih (Nat.le_of_succ_le hk)]
    by_cases hlt : a.val < k
    · have hne : (⟨k, hk⟩ : Fin N) ≠ a := fun heq => by
        have hv : k = a.val := congrArg Fin.val heq
        omega
      have hlt' : a.val < k + 1 := by omega
      simp [hlt, hlt', hne]
    · by_cases heq : a.val = k
      · have hfin : (⟨k, hk⟩ : Fin N) = a := Fin.ext heq.symm
        have hlt' : a.val < k + 1 := by omega
        simp [hlt, hlt', hfin]
      · have hne : (⟨k, hk⟩ : Fin N) ≠ a := fun h => heq (congrArg Fin.val h).symm
        have hlt' : ¬ (a.val < k + 1) := by omega
        simp [hlt, hlt', hne]

theorem natSum_single {N : Nat} (a : Fin N) (v : Nat) :
    natSum (fun x => if x = a then v else 0) = v := by
  unfold natSum
  rw [natSumAux_single N (Nat.le_refl N) a v]
  simp [a.isLt]

/-- Exact bijection reindexing for `natSum`. -/
theorem natSum_bijection {N : Nat} (σ τ : Fin N → Fin N)
    (hστ : ∀ x, σ (τ x) = x) (hτσ : ∀ x, τ (σ x) = x) (f : Fin N → Nat) :
    natSum (fun x => f (σ x)) = natSum f := by
  have h1 : ∀ x : Fin N, f (σ x) = natSum (fun y => if y = σ x then f y else 0) := by
    intro x
    have := natSum_single (σ x) (f (σ x))
    rw [← this]
    apply natSum_congr
    intro y; by_cases h : y = σ x <;> simp [h]
  rw [natSum_congr h1, natSum_swap]
  apply natSum_congr
  intro y
  have h2 : ∀ x : Fin N, (if y = σ x then f y else 0) = (if x = τ y then f y else 0) := by
    intro x
    by_cases hx : x = τ y
    · subst hx; simp [hστ y]
    · have hne : y ≠ σ x := fun heq => hx (by rw [heq, hτσ x])
      simp [hx, hne]
  rw [natSum_congr h2, natSum_single]

/-- Pure-`Nat` AM-GM helper: `u^2 ≤ v * w → 2 * u ≤ v + w`. -/
theorem nat_amgm_sq {u v w : Nat} (huvw : u * u ≤ v * w) : 2 * u ≤ v + w := by
  have hsq : 4 * (v * w) ≤ (v + w) * (v + w) := by
    cases Nat.le_total v w with
    | inl hvw =>
      have hw : w = v + (w - v) := (Nat.add_sub_cancel' hvw).symm
      rw [hw]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm (w - v) v]
      omega
    | inr hwv =>
      have hv : v = w + (v - w) := (Nat.add_sub_cancel' hwv).symm
      rw [hv]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_comm (v - w) w]
      omega
  have h4u : (2 * u) * (2 * u) ≤ (v + w) * (v + w) := by
    have : (2 * u) * (2 * u) = 4 * (u * u) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc u 2 u, Nat.mul_comm u 2, Nat.mul_assoc 2 u u, ← Nat.mul_assoc]
    rw [this]
    exact Nat.le_trans (Nat.mul_le_mul_left 4 huvw) hsq
  cases Nat.lt_or_ge (v + w) (2 * u) with
  | inr h => exact h
  | inl hgt =>
    exfalso
    have : (v + w) * (v + w) < (2 * u) * (2 * u) := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
    omega

/-- General `natSum` Cauchy–Schwarz combiner: if `Z(i)² ≤ X(i) Y(i)` pointwise, then
    `(∑ Z)² ≤ (∑ X)(∑ Y)`. -/
theorem natSum_cs_combine {N : Nat} (X Y Z : Fin N → Nat)
    (hZ : ∀ i, Z i * Z i ≤ X i * Y i) :
    natSum Z * natSum Z ≤ natSum X * natSum Y := by
  have aux : ∀ (m : Nat) (hm : m ≤ N),
      natSumAux m hm Z * natSumAux m hm Z ≤ natSumAux m hm X * natSumAux m hm Y := by
    intro m hm
    induction m with
    | zero => simp [natSumAux]
    | succ m ihm =>
      simp only [natSumAux]
      let Sz := natSumAux m (Nat.le_of_succ_le hm) Z
      let Sx := natSumAux m (Nat.le_of_succ_le hm) X
      let Sy := natSumAux m (Nat.le_of_succ_le hm) Y
      let z := Z ⟨m, hm⟩
      let x := X ⟨m, hm⟩
      let y := Y ⟨m, hm⟩
      change (Sz + z) * (Sz + z) ≤ (Sx + x) * (Sy + y)
      have h1 : Sz * Sz ≤ Sx * Sy := ihm (Nat.le_of_succ_le hm)
      have h2 : z * z ≤ x * y := hZ ⟨m, hm⟩
      have hcross : 2 * (Sz * z) ≤ Sx * y + Sy * x := by
        apply nat_amgm_sq
        have hl : (Sz * z) * (Sz * z) = (Sz * Sz) * (z * z) := by
          calc (Sz * z) * (Sz * z) = Sz * (z * (Sz * z)) := Nat.mul_assoc ..
            _ = Sz * ((z * Sz) * z) := by rw [Nat.mul_assoc z Sz z]
            _ = Sz * ((Sz * z) * z) := by rw [Nat.mul_comm z Sz]
            _ = Sz * (Sz * (z * z)) := by rw [Nat.mul_assoc Sz z z]
            _ = (Sz * Sz) * (z * z) := (Nat.mul_assoc ..).symm
        have hr : (Sx * y) * (Sy * x) = (Sx * Sy) * (x * y) := by
          calc (Sx * y) * (Sy * x) = Sx * (y * (Sy * x)) := Nat.mul_assoc ..
            _ = Sx * ((y * Sy) * x) := by rw [Nat.mul_assoc y Sy x]
            _ = Sx * ((Sy * y) * x) := by rw [Nat.mul_comm y Sy]
            _ = Sx * (Sy * (y * x)) := by rw [Nat.mul_assoc Sy y x]
            _ = (Sx * Sy) * (y * x) := (Nat.mul_assoc ..).symm
            _ = (Sx * Sy) * (x * y) := by rw [Nat.mul_comm y x]
        rw [hl, hr]
        exact Nat.mul_le_mul h1 h2
      have hlhs : (Sz + z) * (Sz + z) = Sz * Sz + 2 * (Sz * z) + z * z := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm z Sz]; omega
      have hrhs : (Sx + x) * (Sy + y) = Sx * Sy + (Sx * y + Sy * x) + x * y := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm x Sy]; omega
      rw [hlhs, hrhs]; omega
  exact aux N (Nat.le_refl N)

/-- Pure-`Nat` Cauchy–Schwarz on `Fin N`: `(∑ f_i g_i)² ≤ (∑ f_i²) · (∑ g_i²)`. -/
theorem natSum_cauchy_schwarz {N : Nat} (f g : Fin N → Nat) :
    natSum (fun i => f i * g i) * natSum (fun i => f i * g i) ≤
      natSum (fun i => f i * f i) * natSum (fun i => g i * g i) :=
  natSum_cs_combine (fun i => f i * f i) (fun i => g i * g i) (fun i => f i * g i) (fun i => by
    have h : (f i * g i) * (f i * g i) = (f i * f i) * (g i * g i) := by
      calc (f i * g i) * (f i * g i) = f i * (g i * (f i * g i)) := Nat.mul_assoc ..
        _ = f i * ((g i * f i) * g i) := by rw [Nat.mul_assoc (g i) (f i) (g i)]
        _ = f i * ((f i * g i) * g i) := by rw [Nat.mul_comm (g i) (f i)]
        _ = f i * (f i * (g i * g i)) := by rw [Nat.mul_assoc (f i) (g i) (g i)]
        _ = (f i * f i) * (g i * g i) := (Nat.mul_assoc ..).symm
    rw [h]; exact Nat.le_refl _)

/-! ### Part 2: General Finite Abelian Group (`FinAbGroup N`) & Instances -/

/-- General finite abelian group structure on `Fin N` (`N > 0`). Covers every `ℤ/Nℤ` and
    every finite direct product (hence every finite abelian group up to isomorphism). -/
structure FinAbGroup (N : Nat) where
  pos : 0 < N
  add : Fin N → Fin N → Fin N
  zero : Fin N
  neg : Fin N → Fin N
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

namespace FinAbGroup

variable {N : Nat} (G : FinAbGroup N)

def sub (a b : Fin N) : Fin N := G.add a (G.neg b)

theorem add_zero (a : Fin N) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

theorem neg_add (a : Fin N) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

theorem add_sub_cancel (a b : Fin N) : G.add (G.sub a b) b = a := by
  unfold sub
  rw [G.add_assoc, G.neg_add, G.add_zero]

theorem sub_add_cancel (a b : Fin N) : G.sub (G.add a b) b = a := by
  unfold sub
  rw [G.add_assoc, G.add_neg, G.add_zero]

theorem add_left_cancel {a b c : Fin N} (h : G.add a b = G.add a c) : b = c := by
  have h1 : G.add (G.neg a) (G.add a b) = G.add (G.neg a) (G.add a c) := congrArg (G.add (G.neg a)) h
  rw [← G.add_assoc, ← G.add_assoc, G.neg_add, G.zero_add, G.zero_add] at h1
  exact h1

theorem neg_neg (a : Fin N) : G.neg (G.neg a) = a := by
  apply G.add_left_cancel (a := G.neg a)
  rw [G.add_neg, G.neg_add]

theorem neg_add_distrib (a b : Fin N) : G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
  apply G.add_left_cancel (a := G.add a b)
  rw [G.add_neg]
  calc G.zero = G.add G.zero G.zero := (G.zero_add G.zero).symm
    _ = G.add (G.add a (G.neg a)) (G.add b (G.neg b)) := by rw [G.add_neg, G.add_neg]
    _ = G.add a (G.add (G.neg a) (G.add b (G.neg b))) := G.add_assoc ..
    _ = G.add a (G.add (G.add (G.neg a) b) (G.neg b)) := by rw [G.add_assoc (G.neg a) b (G.neg b)]
    _ = G.add a (G.add (G.add b (G.neg a)) (G.neg b)) := by rw [G.add_comm (G.neg a) b]
    _ = G.add a (G.add b (G.add (G.neg a) (G.neg b))) := by rw [G.add_assoc b (G.neg a) (G.neg b)]
    _ = G.add (G.add a b) (G.add (G.neg a) (G.neg b)) := (G.add_assoc ..).symm

theorem sub_add_eq_sub_sub (a b c : Fin N) : G.sub a (G.add b c) = G.sub (G.sub a b) c := by
  unfold sub
  rw [G.neg_add_distrib, G.add_assoc]

theorem natSum_shift (c : Fin N) (f : Fin N → Nat) :
    natSum (fun x => f (G.add c x)) = natSum f :=
  natSum_bijection (G.add c) (fun x => G.add (G.neg c) x)
    (fun x => by rw [← G.add_assoc, G.add_neg, G.zero_add])
    (fun x => by rw [← G.add_assoc, G.neg_add, G.zero_add]) f

theorem natSum_sub_right (c : Fin N) (f : Fin N → Nat) :
    natSum (fun x => f (G.sub x c)) = natSum f := by
  have h : (fun x => f (G.sub x c)) = (fun x => f (G.add (G.neg c) x)) := by
    funext x; unfold sub; rw [G.add_comm]
  rw [h]; exact G.natSum_shift (G.neg c) f

theorem natSum_neg (f : Fin N → Nat) :
    natSum (fun x => f (G.neg x)) = natSum f :=
  natSum_bijection G.neg G.neg G.neg_neg G.neg_neg f

end FinAbGroup

/-- Concrete cyclic group `ℤ/Nℤ` (`N > 0`) as a `FinAbGroup N`. -/
def zmodGroup (N : Nat) (hN : 0 < N) : FinAbGroup N where
  pos := hN
  add a b := ⟨(a.val + b.val) % N, Nat.mod_lt _ hN⟩
  zero := ⟨0, hN⟩
  neg a := ⟨(N - a.val) % N, Nat.mod_lt _ hN⟩
  add_assoc a b c := Fin.ext (by
    change ((a.val + b.val) % N + c.val) % N = (a.val + (b.val + c.val) % N) % N
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
  add_comm a b := Fin.ext (by change (a.val + b.val) % N = (b.val + a.val) % N; rw [Nat.add_comm])
  zero_add a := Fin.ext (by change (0 + a.val) % N = a.val; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt])
  add_neg a := Fin.ext (by
    change (a.val + (N - a.val) % N) % N = 0
    rw [Nat.add_mod_mod, Nat.add_sub_cancel' (Nat.le_of_lt a.isLt), Nat.mod_self])

private def prodFst {M N : Nat} (a : Fin (M * N)) : Fin M :=
  ⟨a.val / N, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq a.isLt (Nat.mul_comm M N))⟩

private def prodSnd {M N : Nat} (hN : 0 < N) (a : Fin (M * N)) : Fin N :=
  ⟨a.val % N, Nat.mod_lt _ hN⟩

private def prodPair {M N : Nat} (g : Fin M) (h : Fin N) : Fin (M * N) :=
  ⟨g.val * N + h.val, by
    have hg : g.val + 1 ≤ M := g.isLt
    have h1 : (g.val + 1) * N ≤ M * N := Nat.mul_le_mul_right N hg
    have hh : h.val < N := h.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

private theorem prodFst_pair {M N : Nat} (hN : 0 < N) (g : Fin M) (h : Fin N) :
    prodFst (prodPair g h) = g := Fin.ext (by
  change (g.val * N + h.val) / N = g.val
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt h.isLt, Nat.zero_add])

private theorem prodSnd_pair {M N : Nat} (hN : 0 < N) (g : Fin M) (h : Fin N) :
    prodSnd hN (prodPair g h) = h := Fin.ext (by
  change (g.val * N + h.val) % N = h.val
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h.isLt])

/-- Direct product of any two `FinAbGroup`s (covers every finite abelian group `∏ ℤ/n_iℤ`). -/
def prodGroup {M N : Nat} (G : FinAbGroup M) (H : FinAbGroup N) : FinAbGroup (M * N) where
  pos := Nat.mul_pos G.pos H.pos
  add a b := prodPair (G.add (prodFst a) (prodFst b)) (H.add (prodSnd H.pos a) (prodSnd H.pos b))
  zero := prodPair G.zero H.zero
  neg a := prodPair (G.neg (prodFst a)) (H.neg (prodSnd H.pos a))
  add_assoc a b c := by
    rw [prodFst_pair H.pos, prodSnd_pair H.pos, prodFst_pair H.pos, prodSnd_pair H.pos,
        G.add_assoc, H.add_assoc]
  add_comm a b := by
    rw [G.add_comm, H.add_comm]
  zero_add a := by
    rw [prodFst_pair H.pos, prodSnd_pair H.pos, G.zero_add, H.zero_add]
    apply Fin.ext
    change (a.val / N) * N + a.val % N = a.val
    rw [Nat.mul_comm, Nat.div_add_mod]
  add_neg a := by
    rw [prodFst_pair H.pos, prodSnd_pair H.pos, G.add_neg, H.add_neg]

/-! ### Part 3: Tuple Sums & Exact Kelley–Meka `k`-Fold Sifting Identities -/

def card {N : Nat} (A : Fin N → Bool) : Nat :=
  natSum (fun x => b2n (A x))

/-- Sumset representation `(1_A * 1_B)(z) = |{x ∈ G : x ∈ A ∧ z - x ∈ B}|`. -/
def convRep {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) (z : Fin N) : Nat :=
  natSum (fun x => b2n (A x && B (G.sub z x)))

/-- Difference representation `(1_A ∘ 1_A)(x) = |{a ∈ G : a ∈ A ∧ a + x ∈ A}|`. -/
def diffRep {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) (x : Fin N) : Nat :=
  natSum (fun a => b2n (A a && A (G.add a x)))

/-- Sifted intersection cardinality `|A ∩ ⋂_{s ∈ ds} (A - s)|`. -/
def siftCard {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) (ds : List (Fin N)) : Nat :=
  natSum (fun a => b2n (A a && ds.all (fun s => A (G.add a s))))

/-- Sum over all `k`-tuples `ds ∈ G^k`. -/
def sumTuples {N : Nat} : (k : Nat) → (List (Fin N) → Nat) → Nat
  | 0, f => f []
  | k + 1, f => natSum (fun d : Fin N => sumTuples k (fun ds => f (d :: ds)))

theorem sumTuples_congr {N : Nat} : ∀ (k : Nat) {f g : List (Fin N) → Nat},
    (∀ ds, ds.length = k → f ds = g ds) → sumTuples k f = sumTuples k g
  | 0, _, _, h => h [] rfl
  | k + 1, _, _, h => by
    unfold sumTuples
    apply natSum_congr
    intro d
    exact sumTuples_congr k (fun ds hlen => h (d :: ds) (by simp [hlen]))

theorem sumTuples_const {N : Nat} (k c : Nat) :
    sumTuples (N := N) k (fun _ => c) = N ^ k * c := by
  induction k with
  | zero => simp [sumTuples]
  | succ k ih =>
    simp only [sumTuples, ih, natSum_const, Nat.pow_succ]
    rw [Nat.mul_comm (N ^ k) N, Nat.mul_assoc]

theorem sumTuples_mul_left {N : Nat} : ∀ (k c : Nat) (f : List (Fin N) → Nat),
    sumTuples (N := N) k (fun ds => c * f ds) = c * sumTuples k f
  | 0, _, _ => rfl
  | k + 1, c, f => by
    unfold sumTuples
    rw [← natSum_mul_left]
    apply natSum_congr
    intro d
    exact sumTuples_mul_left k c (fun ds => f (d :: ds))

theorem sumTuples_swap_natSum {N M : Nat} : ∀ (k : Nat) (f : Fin M → List (Fin N) → Nat),
    natSum (fun x => sumTuples k (fun ds => f x ds)) =
    sumTuples k (fun ds => natSum (fun x => f x ds))
  | 0, _ => rfl
  | k + 1, f => by
    simp only [sumTuples]
    rw [natSum_swap]
    apply natSum_congr
    intro d
    exact sumTuples_swap_natSum k (fun x ds => f x (d :: ds))

theorem sumTuples_map_neg {N : Nat} (G : FinAbGroup N) :
    ∀ (k : Nat) (f : List (Fin N) → Nat),
      sumTuples k (fun ds => f (ds.map G.neg)) = sumTuples k f
  | 0, _ => rfl
  | k + 1, f => by
    simp only [sumTuples, List.map_cons]
    have h1 : ∀ d : Fin N,
        sumTuples k (fun ds => f (G.neg d :: ds.map G.neg)) =
        sumTuples k (fun ds => f (G.neg d :: ds)) :=
      fun d => sumTuples_map_neg G k (fun ds => f (G.neg d :: ds))
    rw [natSum_congr h1]
    exact G.natSum_neg (fun d => sumTuples k (fun ds => f (d :: ds)))

/-- General `k`-tuple Cauchy–Schwarz inequality on `G^k` (for ALL `k : Nat`). -/
theorem sumTuples_cauchy_schwarz {N : Nat} :
    ∀ (k : Nat) (f g : List (Fin N) → Nat),
      sumTuples (N := N) k (fun ds => f ds * g ds) * sumTuples k (fun ds => f ds * g ds) ≤
        sumTuples k (fun ds => f ds * f ds) * sumTuples k (fun ds => g ds * g ds)
  | 0, f, g => by
    simp only [sumTuples]
    have h : (f [] * g []) * (f [] * g []) = (f [] * f []) * (g [] * g []) := by
      calc (f [] * g []) * (f [] * g [])
          = f [] * (g [] * (f [] * g [])) := Nat.mul_assoc ..
        _ = f [] * ((g [] * f []) * g []) := by rw [Nat.mul_assoc (g []) (f []) (g [])]
        _ = f [] * ((f [] * g []) * g []) := by rw [Nat.mul_comm (g []) (f [])]
        _ = f [] * (f [] * (g [] * g [])) := by rw [Nat.mul_assoc (f []) (g []) (g [])]
        _ = (f [] * f []) * (g [] * g []) := (Nat.mul_assoc ..).symm
    rw [h]
    exact Nat.le_refl _
  | k + 1, f, g => by
    simp only [sumTuples]
    exact natSum_cs_combine
      (fun d => sumTuples k (fun ds => f (d :: ds) * f (d :: ds)))
      (fun d => sumTuples k (fun ds => g (d :: ds) * g (d :: ds)))
      (fun d => sumTuples k (fun ds => f (d :: ds) * g (d :: ds)))
      (fun d => sumTuples_cauchy_schwarz k (fun ds => f (d :: ds)) (fun ds => g (d :: ds)))

/-- Exact `k`-th power expansion of an indicator sum into a `k`-tuple sum. -/
theorem natSum_ind_pow_eq_sumTuples {N : Nat} (P : Fin N → Bool) :
    ∀ k : Nat, (natSum (fun x => b2n (P x))) ^ k =
      sumTuples k (fun xs => b2n (xs.all P))
  | 0 => by simp [sumTuples, b2n]
  | k + 1 => by
    rw [Nat.pow_succ, Nat.mul_comm, natSum_ind_pow_eq_sumTuples P k]
    simp only [sumTuples]
    rw [← natSum_mul_right]
    apply natSum_congr
    intro x
    have hcons : ∀ xs : List (Fin N),
        b2n ((x :: xs).all P) = b2n (P x) * b2n (xs.all P) :=
      fun xs => by simp only [List.all_cons, b2n_and]
    rw [sumTuples_congr k (fun xs _ => hcons xs), sumTuples_mul_left]

/-- Shift-invariance of `sumTuples` over `G^m`: reindexing every coordinate by `d ↦ a0 + d`. -/
theorem sumTuples_shift_all {N : Nat} (G : FinAbGroup N) (a0 : Fin N) (P : Fin N → Bool) :
    ∀ (m : Nat) (b0 : Bool),
      sumTuples m (fun as => b2n (b0 && as.all P)) =
      sumTuples m (fun ds => b2n (b0 && ds.all (fun d => P (G.add a0 d))))
  | 0, b0 => by simp [sumTuples]
  | m + 1, b0 => by
    simp only [sumTuples]
    rw [← G.natSum_shift a0 (fun a => sumTuples m (fun as => b2n (b0 && (a :: as).all P)))]
    apply natSum_congr
    intro d
    have h1 : ∀ as : List (Fin N),
        b2n (b0 && (G.add a0 d :: as).all P) = b2n ((b0 && P (G.add a0 d)) && as.all P) :=
      fun _ => by simp only [List.all_cons, Bool.and_assoc]
    have h2 : ∀ ds : List (Fin N),
        b2n (b0 && (d :: ds).all (fun t => P (G.add a0 t))) =
        b2n ((b0 && P (G.add a0 d)) && ds.all (fun t => P (G.add a0 t))) :=
      fun _ => by simp only [List.all_cons, Bool.and_assoc]
    rw [sumTuples_congr m (fun as _ => h1 as),
        sumTuples_shift_all G a0 P m (b0 && P (G.add a0 d)),
        sumTuples_congr m (fun ds _ => (h2 ds).symm)]

/-- **CROWN THEOREM 1A — EXACT KELLEY–MEKA `k`-FOLD SIFTED ENERGY IDENTITY (ALL `G`, ALL `k`):**
    `∑_{x ∈ G} (1_A ∘ 1_A)(x)^{k+1} = ∑_{ds ∈ G^k} |A ∩ ⋂_{s ∈ ds} (A - s)|²`! -/
theorem diff_energy_eq_sift_sum_sq {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) (k : Nat) :
    natSum (fun x => (diffRep G A x) ^ (k + 1)) =
    sumTuples k (fun ds => siftCard G A ds * siftCard G A ds) := by
  have hexp : ∀ x : Fin N,
      (diffRep G A x) ^ (k + 1) =
      natSum (fun a0 =>
        sumTuples k (fun as =>
          b2n ((A a0 && A (G.add a0 x)) && as.all (fun a => A a && A (G.add a x))))) := by
    intro x
    unfold diffRep
    rw [natSum_ind_pow_eq_sumTuples (fun a => A a && A (G.add a x)) (k + 1)]
    simp only [sumTuples, List.all_cons]
  rw [natSum_congr hexp, natSum_swap]
  have hstep1 : ∀ a0 : Fin N,
      natSum (fun x => sumTuples k (fun as =>
        b2n ((A a0 && A (G.add a0 x)) && as.all (fun a => A a && A (G.add a x))))) =
      sumTuples k (fun ds =>
        natSum (fun u =>
          b2n (A a0 && ds.all (fun d => A (G.add a0 d))) *
          b2n (A u && ds.all (fun d => A (G.add u d))))) := by
    intro a0
    rw [natSum_congr (fun x => sumTuples_shift_all G a0 (fun a => A a && A (G.add a x)) k (A a0 && A (G.add a0 x))),
        sumTuples_swap_natSum]
    apply sumTuples_congr
    intro ds _
    rw [← G.natSum_shift a0 (fun u =>
      b2n (A a0 && ds.all (fun d => A (G.add a0 d))) *
      b2n (A u && ds.all (fun d => A (G.add u d))))]
    apply natSum_congr
    intro x
    rw [← b2n_and]
    congr 1
    have hsplit : ∀ (ls : List (Fin N)),
        ls.all (fun d => A (G.add a0 d) && A (G.add (G.add a0 d) x)) =
        (ls.all (fun d => A (G.add a0 d)) && ls.all (fun d => A (G.add (G.add a0 x) d))) := by
      intro ls
      induction ls with
      | nil => rfl
      | cons d ts iht =>
        simp only [List.all_cons, iht]
        have hcomm : G.add (G.add a0 d) x = G.add (G.add a0 x) d := by
          rw [G.add_assoc, G.add_comm d x, ← G.add_assoc]
        rw [hcomm]
        cases A (G.add a0 d) <;> cases A (G.add (G.add a0 x) d) <;>
          cases ts.all (fun d => A (G.add a0 d)) <;>
          cases ts.all (fun d => A (G.add (G.add a0 x) d)) <;> rfl
    rw [hsplit ds]
    cases A a0 <;> cases A (G.add a0 x) <;>
      cases ds.all (fun d => A (G.add a0 d)) <;>
      cases ds.all (fun d => A (G.add (G.add a0 x) d)) <;> rfl
  rw [natSum_congr hstep1, sumTuples_swap_natSum]
  apply sumTuples_congr
  intro ds _
  unfold siftCard
  rw [natSum_congr (fun a0 => natSum_mul_left _ _), natSum_mul_right]

/-- **CROWN THEOREM 1B — EXACT ASYMMETRIC CONVOLUTION SIFTING IDENTITY (ALL `G`, ALL `k`):**
    `∑_{z ∈ G} (1_A * 1_B)(z)^{k+1} = ∑_{ds ∈ G^k} |A_{ds}| · |B_{-ds}|`! -/
theorem conv_energy_eq_sift_sum_prod {N : Nat} (G : FinAbGroup N) (A B : Fin N → Bool) (k : Nat) :
    natSum (fun z => (convRep G A B z) ^ (k + 1)) =
    sumTuples k (fun ds => siftCard G A ds * siftCard G B (ds.map G.neg)) := by
  have hexp : ∀ z : Fin N,
      (convRep G A B z) ^ (k + 1) =
      natSum (fun a0 =>
        sumTuples k (fun as =>
          b2n ((A a0 && B (G.sub z a0)) && as.all (fun a => A a && B (G.sub z a))))) := by
    intro z
    unfold convRep
    rw [natSum_ind_pow_eq_sumTuples (fun a => A a && B (G.sub z a)) (k + 1)]
    simp only [sumTuples, List.all_cons]
  rw [natSum_congr hexp, natSum_swap]
  have hstep1 : ∀ a0 : Fin N,
      natSum (fun z => sumTuples k (fun as =>
        b2n ((A a0 && B (G.sub z a0)) && as.all (fun a => A a && B (G.sub z a))))) =
      sumTuples k (fun ds =>
        natSum (fun u =>
          b2n (A a0 && ds.all (fun d => A (G.add a0 d))) *
          b2n (B u && (ds.map G.neg).all (fun d => B (G.add u d))))) := by
    intro a0
    rw [natSum_congr (fun z => sumTuples_shift_all G a0 (fun a => A a && B (G.sub z a)) k (A a0 && B (G.sub z a0))),
        sumTuples_swap_natSum]
    apply sumTuples_congr
    intro ds _
    rw [← G.natSum_sub_right a0 (fun u =>
      b2n (A a0 && ds.all (fun d => A (G.add a0 d))) *
      b2n (B u && (ds.map G.neg).all (fun d => B (G.add u d))))]
    apply natSum_congr
    intro z
    rw [← b2n_and]
    congr 1
    have hsplit : ∀ (ls : List (Fin N)),
        ls.all (fun d => A (G.add a0 d) && B (G.sub z (G.add a0 d))) =
        (ls.all (fun d => A (G.add a0 d)) && (ls.map G.neg).all (fun d => B (G.add (G.sub z a0) d))) := by
      intro ls
      induction ls with
      | nil => rfl
      | cons d ts iht =>
        simp only [List.all_cons, List.map_cons, iht]
        have hsub : G.sub z (G.add a0 d) = G.add (G.sub z a0) (G.neg d) := G.sub_add_eq_sub_sub z a0 d
        rw [hsub]
        cases A (G.add a0 d) <;> cases B (G.add (G.sub z a0) (G.neg d)) <;>
          cases ts.all (fun d => A (G.add a0 d)) <;>
          cases (ts.map G.neg).all (fun d => B (G.add (G.sub z a0) d)) <;> rfl
    rw [hsplit ds]
    cases A a0 <;> cases B (G.sub z a0) <;>
      cases ds.all (fun d => A (G.add a0 d)) <;>
      cases (ds.map G.neg).all (fun d => B (G.add (G.sub z a0) d)) <;> rfl
  rw [natSum_congr hstep1, sumTuples_swap_natSum]
  apply sumTuples_congr
  intro ds _
  unfold siftCard
  rw [natSum_congr (fun a0 => natSum_mul_left _ _), natSum_mul_right]

/-- **CROWN THEOREM 1C — KELLEY–MEKA CONVOLUTION-TO-DIFFERENCE DECOUPLING (ALL `G`, ALL `k`):**
    `(∑_{z ∈ G} (1_A * 1_B)(z)^{k+1})² ≤ (∑_{x ∈ G} (1_A ∘ 1_A)(x)^{k+1}) · (∑_{x ∈ G} (1_B ∘ 1_B)(x)^{k+1})`! -/
theorem kelley_meka_conv_diff_decoupling {N : Nat} (G : FinAbGroup N)
    (A B : Fin N → Bool) (k : Nat) :
    natSum (fun z => (convRep G A B z) ^ (k + 1)) *
    natSum (fun z => (convRep G A B z) ^ (k + 1)) ≤
    natSum (fun x => (diffRep G A x) ^ (k + 1)) *
    natSum (fun x => (diffRep G B x) ^ (k + 1)) := by
  rw [conv_energy_eq_sift_sum_prod G A B k,
      diff_energy_eq_sift_sum_sq G A k,
      diff_energy_eq_sift_sum_sq G B k]
  have hneg : sumTuples k (fun ds => siftCard G B (ds.map G.neg) * siftCard G B (ds.map G.neg)) =
      sumTuples k (fun ds => siftCard G B ds * siftCard G B ds) :=
    sumTuples_map_neg G k (fun ds => siftCard G B ds * siftCard G B ds)
  rw [← hneg]
  exact sumTuples_cauchy_schwarz k (siftCard G A) (fun ds => siftCard G B (ds.map G.neg))

/-- **CROWN THEOREM 1D — UNIVERSAL SUM-VS-DIFFERENCE `L^k` DOMINANCE (ALL `G`, ALL `k ≥ 1`):**
    For EVERY finite abelian group `G`, EVERY subset `A ⊆ G`, and EVERY `k ≥ 1`:
      `∑_{z ∈ G} (1_A * 1_A)(z)^k ≤ ∑_{x ∈ G} (1_A ∘ 1_A)(x)^k`! -/
theorem sum_le_diff_energy_all_k {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool)
    (k : Nat) (hk : 1 ≤ k) :
    natSum (fun z => (convRep G A A z) ^ k) ≤ natSum (fun x => (diffRep G A x) ^ k) := by
  cases k with
  | zero => omega
  | succ k' =>
    have hsq := kelley_meka_conv_diff_decoupling G A A k'
    cases Nat.lt_or_ge (natSum (fun x => (diffRep G A x) ^ (k' + 1)))
                       (natSum (fun z => (convRep G A A z) ^ (k' + 1))) with
    | inr h => exact h
    | inl hgt =>
      exfalso
      have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
      omega

/-- Exact first moment of sifted intersections: `∑_{ds ∈ G^k} |A_{ds}| = |A|^{k+1}`. -/
theorem sumTuples_siftCard_eq_card_pow {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) (k : Nat) :
    sumTuples k (siftCard G A) = (card A) ^ (k + 1) := by
  unfold siftCard
  rw [← sumTuples_swap_natSum]
  have h1 : ∀ a : Fin N,
      sumTuples k (fun ds => b2n (A a && ds.all (fun s => A (G.add a s)))) =
      b2n (A a) * (card A) ^ k := by
    intro a
    rw [← sumTuples_shift_all G a A k (A a)]
    have hsplit : ∀ ds : List (Fin N),
        b2n (A a && ds.all A) = b2n (A a) * b2n (ds.all A) := fun _ => b2n_and ..
    rw [sumTuples_congr k (fun ds _ => hsplit ds), sumTuples_mul_left,
        ← natSum_ind_pow_eq_sumTuples A k]
    rfl
  rw [natSum_congr h1, natSum_mul_right, Nat.pow_succ, Nat.mul_comm]
  rfl

/-- **CROWN THEOREM 1E — EXACT `k`-FOLD DIFFERENCE ENERGY LOWER BOUND (ALL `G`, ALL `k`):**
    `|A|^{2(k+1)} ≤ N^k · ∑_{x ∈ G} (1_A ∘ 1_A)(x)^{k+1}`! -/
theorem diff_energy_lower_bound_all_k {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) (k : Nat) :
    (card A) ^ (k + 1) * (card A) ^ (k + 1) ≤
      N ^ k * natSum (fun x => (diffRep G A x) ^ (k + 1)) := by
  rw [diff_energy_eq_sift_sum_sq G A k, ← sumTuples_siftCard_eq_card_pow G A k]
  have h1 : sumTuples (N := N) k (fun _ => 1 * 1) = N ^ k := by
    rw [sumTuples_const, Nat.mul_one]
  rw [← h1]
  have hmul : sumTuples k (fun ds => 1 * siftCard G A ds) = sumTuples k (siftCard G A) :=
    sumTuples_congr k (fun ds _ => Nat.one_mul _)
  rw [← hmul]
  exact sumTuples_cauchy_schwarz k (fun _ => 1) (siftCard G A)

/-- Pigeonhole helper on `sumTuples`: if `∑ g < ∑ f`, some `k`-tuple has `g ds < f ds`. -/
theorem sumTuples_exists_gt {N : Nat} :
    ∀ (k : Nat) (f g : List (Fin N) → Nat),
      sumTuples k g < sumTuples k f →
      ∃ ds : List (Fin N), ds.length = k ∧ g ds < f ds
  | 0, f, g, hlt => ⟨[], rfl, hlt⟩
  | k + 1, f, g, hlt => by
    simp only [sumTuples] at hlt
    have hex : ∃ d : Fin N,
        sumTuples k (fun ds => g (d :: ds)) < sumTuples k (fun ds => f (d :: ds)) := by
      have aux : ∀ (m : Nat) (hm : m ≤ N) (u v : Fin N → Nat),
          natSumAux m hm u < natSumAux m hm v → ∃ d : Fin N, u d < v d := by
        intro m hm u v hlt'
        induction m with
        | zero => simp [natSumAux] at hlt'
        | succ m ih =>
          simp only [natSumAux] at hlt'
          by_cases hc : u ⟨m, hm⟩ < v ⟨m, hm⟩
          · exact ⟨⟨m, hm⟩, hc⟩
          · exact ih (Nat.le_of_succ_le hm) (by omega)
      exact aux N (Nat.le_refl N) _ _ hlt
    obtain ⟨d, hd⟩ := hex
    obtain ⟨ds, hlen, hds⟩ := sumTuples_exists_gt k (fun ds => f (d :: ds)) (fun ds => g (d :: ds)) hd
    exact ⟨d :: ds, by simp [hlen], hds⟩

/-- **CROWN THEOREM 1F — KELLEY–MEKA SIFTED HIGH-DENSITY FIBER EXTRACTION (ALL `G`, ALL `k`):**
    Whenever `c · |A|^{k+1} ≤ ∑_{x ∈ G} (1_A ∘ 1_A)(x)^{k+1}` with `|A| > 0` and `c > 0`,
    there EXISTS an explicit `k`-tuple of shifts `ds ∈ G^k` whose sifted intersection
    `A ∩ ⋂_{s ∈ ds} (A - s)` has cardinality `≥ c`! -/
theorem kelley_meka_sifted_fiber_extraction {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool)
    (k c : Nat) (hA : 0 < card A) (hc : 0 < c)
    (hE : c * (card A) ^ (k + 1) ≤ natSum (fun x => (diffRep G A x) ^ (k + 1))) :
    ∃ ds : List (Fin N), ds.length = k ∧ c ≤ siftCard G A ds := by
  rw [diff_energy_eq_sift_sum_sq G A k, ← sumTuples_siftCard_eq_card_pow G A k] at hE
  have hlt : sumTuples k (fun ds => (c - 1) * siftCard G A ds) <
             sumTuples k (fun ds => siftCard G A ds * siftCard G A ds) := by
    rw [sumTuples_mul_left]
    have hpos : 0 < sumTuples k (siftCard G A) := by
      rw [sumTuples_siftCard_eq_card_pow]; exact Nat.pow_pos hA
    have hsub : (c - 1) * sumTuples k (siftCard G A) + sumTuples k (siftCard G A) =
        c * sumTuples k (siftCard G A) := by
      rw [show (c - 1) * sumTuples k (siftCard G A) + sumTuples k (siftCard G A) =
              ((c - 1) + 1) * sumTuples k (siftCard G A) by rw [Nat.add_mul, Nat.one_mul],
          Nat.sub_add_cancel hc]
    omega
  obtain ⟨ds, hlen, hgt⟩ := sumTuples_exists_gt k _ _ hlt
  refine ⟨ds, hlen, ?_⟩
  cases Nat.lt_or_ge (siftCard G A ds) c with
  | inr h => exact h
  | inl hlt' =>
    exfalso
    have h1 : siftCard G A ds ≤ c - 1 := by omega
    have h2 : siftCard G A ds * siftCard G A ds ≤ (c - 1) * siftCard G A ds :=
      Nat.mul_le_mul_right _ h1
    omega

/-! ### Part 4: Exact Integer Weighted `L^{2m}` Power-Mean Jensen & 3-AP Unbalancing -/

theorem intSumAux_congr {N : Nat} (k : Nat) (hk : k ≤ N) {f g : Fin N → Int}
    (h : ∀ x, f x = g x) : intSumAux k hk f = intSumAux k hk g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [intSumAux, ih, h]

theorem intSum_congr {N : Nat} {f g : Fin N → Int} (h : ∀ x, f x = g x) :
    intSum f = intSum g := intSumAux_congr N (Nat.le_refl N) h

theorem intSumAux_add {N : Nat} (k : Nat) (hk : k ≤ N) (f g : Fin N → Int) :
    intSumAux k hk (fun x => f x + g x) = intSumAux k hk f + intSumAux k hk g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [intSumAux, ih]; omega

theorem intSum_add {N : Nat} (f g : Fin N → Int) :
    intSum (fun x => f x + g x) = intSum f + intSum g :=
  intSumAux_add N (Nat.le_refl N) f g

theorem intSumAux_sub {N : Nat} (k : Nat) (hk : k ≤ N) (f g : Fin N → Int) :
    intSumAux k hk (fun x => f x - g x) = intSumAux k hk f - intSumAux k hk g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [intSumAux, ih]; omega

theorem intSum_sub {N : Nat} (f g : Fin N → Int) :
    intSum (fun x => f x - g x) = intSum f - intSum g :=
  intSumAux_sub N (Nat.le_refl N) f g

theorem intSumAux_mul_left {N : Nat} (k : Nat) (hk : k ≤ N) (c : Int) (f : Fin N → Int) :
    intSumAux k hk (fun x => c * f x) = c * intSumAux k hk f := by
  induction k with
  | zero => simp [intSumAux]
  | succ k ih => simp only [intSumAux, ih, Int.mul_add]

theorem intSum_mul_left {N : Nat} (c : Int) (f : Fin N → Int) :
    intSum (fun x => c * f x) = c * intSum f :=
  intSumAux_mul_left N (Nat.le_refl N) c f

theorem intSumAux_le {N : Nat} (k : Nat) (hk : k ≤ N) {f g : Fin N → Int}
    (h : ∀ x, f x ≤ g x) : intSumAux k hk f ≤ intSumAux k hk g := by
  induction k with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [intSumAux]
    exact Int.add_le_add (ih (Nat.le_of_succ_le hk)) (h ⟨k, hk⟩)

theorem intSum_le {N : Nat} {f g : Fin N → Int} (h : ∀ x, f x ≤ g x) :
    intSum f ≤ intSum g := intSumAux_le N (Nat.le_refl N) h

theorem intSum_ofNat {N : Nat} (f : Fin N → Nat) :
    intSum (fun x => (f x : Int)) = (natSum f : Int) := by
  have aux : ∀ (k : Nat) (hk : k ≤ N),
      intSumAux k hk (fun x => (f x : Int)) = (natSumAux k hk f : Int) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => simp only [intSumAux, natSumAux, ih, Int.natCast_add]
  exact aux N (Nat.le_refl N)

private theorem int_pow_even_neg (a : Int) : ∀ k : Nat, (-a) ^ (2 * k) = a ^ (2 * k)
  | 0 => by simp
  | k + 1 => by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, Int.pow_succ, Int.pow_succ,
        Int.pow_succ, Int.pow_succ, int_pow_even_neg a k,
        Int.mul_assoc, Int.mul_assoc, Int.neg_mul_neg]

private theorem int_pow_odd_neg (a : Int) (k : Nat) : (-a) ^ (2 * k + 1) = -(a ^ (2 * k + 1)) := by
  rw [Int.pow_succ, Int.pow_succ, int_pow_even_neg a k, Int.mul_neg]

/-- Pure-integer tangent convexity for non-negative `u, v ≥ 0` and ALL `q : Nat`:
    `(q + 1) * u * v^q ≤ u^(q + 1) + q * v^(q + 1)`. -/
theorem nonneg_pow_tangent_succ (q : Nat) {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((q + 1 : Nat) : Int) * u * v ^ q ≤ u ^ (q + 1) + (q : Int) * v ^ (q + 1) := by
  induction q with
  | zero => simp [Int.pow_one]
  | succ r ih =>
    have hpow_mono : ∀ (a b : Int) (n : Nat), 0 ≤ a → a ≤ b → a ^ n ≤ b ^ n := by
      intro a b n ha hab
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Int.pow_succ, Int.pow_succ]
        have hnn : 0 ≤ a ^ n := Int.pow_nonneg ha
        have h1 : a ^ n * a ≤ b ^ n * a := Int.mul_le_mul_of_nonneg_right ihn ha
        have h2 : b ^ n * a ≤ b ^ n * b := Int.mul_le_mul_of_nonneg_left hab (Int.le_trans hnn ihn)
        exact Int.le_trans h1 h2
    have hprod : 0 ≤ (u - v) * (u ^ (r + 1) - v ^ (r + 1)) := by
      cases Int.le_total u v with
      | inl huv =>
        have h2 : u ^ (r + 1) ≤ v ^ (r + 1) := hpow_mono u v (r + 1) hu huv
        have h3 := Int.mul_nonneg (show 0 ≤ -(u - v) by omega) (show 0 ≤ -(u ^ (r + 1) - v ^ (r + 1)) by omega)
        rwa [Int.neg_mul_neg] at h3
      | inr hvu =>
        have h2 : v ^ (r + 1) ≤ u ^ (r + 1) := hpow_mono v u (r + 1) hv hvu
        exact Int.mul_nonneg (by omega) (by omega)
    have hexp : (u - v) * (u ^ (r + 1) - v ^ (r + 1)) =
        u ^ (r + 2) + v ^ (r + 2) - u * v ^ (r + 1) - v * u ^ (r + 1) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.pow_succ u (r + 1), Int.pow_succ v (r + 1),
          Int.mul_comm (u ^ (r + 1)) u, Int.mul_comm (v ^ (r + 1)) v]
      omega
    have hihv : v * (((r + 1 : Nat) : Int) * u * v ^ r) ≤ v * (u ^ (r + 1) + (r : Int) * v ^ (r + 1)) :=
      Int.mul_le_mul_of_nonneg_left ih hv
    have hl1 : v * (((r + 1 : Nat) : Int) * u * v ^ r) = ((r + 1 : Nat) : Int) * u * v ^ (r + 1) := by
      calc v * (((r + 1 : Nat) : Int) * u * v ^ r)
          = (((r + 1 : Nat) : Int) * u * v ^ r) * v := Int.mul_comm ..
        _ = ((r + 1 : Nat) : Int) * u * (v ^ r * v) := Int.mul_assoc ..
        _ = ((r + 1 : Nat) : Int) * u * v ^ (r + 1) := by rw [← Int.pow_succ]
    have hr1 : v * (u ^ (r + 1) + (r : Int) * v ^ (r + 1)) =
        v * u ^ (r + 1) + (r : Int) * v ^ (r + 2) := by
      rw [Int.mul_add]
      congr 1
      calc v * ((r : Int) * v ^ (r + 1))
          = (r : Int) * (v * v ^ (r + 1)) := by rw [← Int.mul_assoc, Int.mul_comm v (r : Int), Int.mul_assoc]
        _ = (r : Int) * (v ^ (r + 1) * v) := by rw [Int.mul_comm v (v ^ (r + 1))]
        _ = (r : Int) * v ^ (r + 2) := by rw [← Int.pow_succ]
    rw [hl1, hr1] at hihv
    have hr2 : ((r + 2 : Nat) : Int) * u * v ^ (r + 1) =
        ((r + 1 : Nat) : Int) * u * v ^ (r + 1) + u * v ^ (r + 1) := by
      have : ((r + 2 : Nat) : Int) = ((r + 1 : Nat) : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul, Int.add_mul]
    have hr3 : ((r + 1 : Nat) : Int) * v ^ (r + 2) = (r : Int) * v ^ (r + 2) + v ^ (r + 2) := by
      have : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul]
    have h12 : r + 1 + 1 = r + 2 := rfl
    rw [h12, hr2, hr3]
    omega

/-- Global convexity of `x ↦ x^(2m)` on ALL signed integers `u, v : Int` (`∀ m ≥ 1`). -/
theorem even_pow_tangent (m : Nat) (hm : 1 ≤ m) (u v : Int) :
    ((2 * m : Nat) : Int) * u * v ^ (2 * m - 1) ≤
      u ^ (2 * m) + ((2 * m - 1 : Nat) : Int) * v ^ (2 * m) := by
  cases m with
  | zero => omega
  | succ m' =>
    have h2m : 2 * (m' + 1) = (2 * m' + 1) + 1 := by omega
    have h2m1 : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
    rw [h2m1]
    have hnonneg_even : ∀ a : Int, 0 ≤ a ^ (2 * (m' + 1)) := fun a => by
      by_cases ha : 0 ≤ a
      · exact Int.pow_nonneg ha
      · rw [← int_pow_even_neg a (m' + 1)]; exact Int.pow_nonneg (by omega)
    by_cases hu : 0 ≤ u
    · by_cases hv : 0 ≤ v
      · rw [h2m]
        exact nonneg_pow_tangent_succ (2 * m' + 1) hu hv
      · have hpow_neg : v ^ (2 * m' + 1) ≤ 0 := by
          have h1 : 0 ≤ (-v) ^ (2 * m' + 1) := Int.pow_nonneg (by omega)
          rw [int_pow_odd_neg] at h1; omega
        have hlhs : ((2 * (m' + 1) : Nat) : Int) * u * v ^ (2 * m' + 1) ≤ 0 := by
          have h1 : 0 ≤ ((2 * (m' + 1) : Nat) : Int) * u := Int.mul_nonneg (by omega) hu
          have h2 : 0 ≤ ((2 * (m' + 1) : Nat) : Int) * u * (-(v ^ (2 * m' + 1))) := Int.mul_nonneg h1 (by omega)
          rw [Int.mul_neg] at h2; omega
        have hrhs : 0 ≤ u ^ (2 * (m' + 1)) + ((2 * m' + 1 : Nat) : Int) * v ^ (2 * (m' + 1)) :=
          Int.add_nonneg (hnonneg_even u) (Int.mul_nonneg (by omega) (hnonneg_even v))
        omega
    · by_cases hv : 0 ≤ v
      · have hlhs : ((2 * (m' + 1) : Nat) : Int) * u * v ^ (2 * m' + 1) ≤ 0 := by
          have h1 : 0 ≤ ((2 * (m' + 1) : Nat) : Int) * (-u) := Int.mul_nonneg (by omega) (by omega)
          have h2 : 0 ≤ ((2 * (m' + 1) : Nat) : Int) * (-u) * v ^ (2 * m' + 1) :=
            Int.mul_nonneg h1 (Int.pow_nonneg hv)
          rw [Int.mul_neg, Int.neg_mul] at h2; omega
        have hrhs : 0 ≤ u ^ (2 * (m' + 1)) + ((2 * m' + 1 : Nat) : Int) * v ^ (2 * (m' + 1)) :=
          Int.add_nonneg (hnonneg_even u) (Int.mul_nonneg (by omega) (hnonneg_even v))
        omega
      · have h1 := nonneg_pow_tangent_succ (2 * m' + 1) (show 0 ≤ -u by omega) (show 0 ≤ -v by omega)
        rw [← h2m, int_pow_even_neg u (m' + 1), int_pow_even_neg v (m' + 1),
            int_pow_odd_neg v m', Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.neg_neg] at h1
        exact h1

/-- **CROWN THEOREM 1G — EXACT WEIGHTED `L^{2m}` POWER-MEAN JENSEN (ALL `m ≥ 1`, SIGNED `f`):**
    For EVERY `m ≥ 1`, EVERY non-negative weight vector `w : Fin N → Nat`, and EVERY
    signed integer function `f : Fin N → Int`:
      `(∑_i w_i f_i)^{2m} ≤ (∑_i w_i)^{2m-1} · ∑_i w_i · f_i^{2m}`! -/
theorem weighted_even_power_jensen {N : Nat} (m : Nat) (hm : 1 ≤ m)
    (w : Fin N → Nat) (f : Fin N → Int) :
    (intSum (fun i => (w i : Int) * f i)) ^ (2 * m) ≤
      ((natSum w : Int) ^ (2 * m - 1)) * intSum (fun i => (w i : Int) * (f i) ^ (2 * m)) := by
  let W : Int := (natSum w : Int)
  let S : Int := intSum (fun i => (w i : Int) * f i)
  change S ^ (2 * m) ≤ W ^ (2 * m - 1) * intSum (fun i => (w i : Int) * (f i) ^ (2 * m))
  by_cases hW0 : natSum w = 0
  · have hall0 : ∀ i : Fin N, w i = 0 := by
      have aux : ∀ (k : Nat) (hk : k ≤ N), natSumAux k hk w = 0 →
          ∀ (i : Fin N), i.val < k → w i = 0 := by
        intro k hk h0 i hi
        induction k with
        | zero => omega
        | succ k ih =>
          simp only [natSumAux] at h0
          by_cases hik : i.val < k
          · exact ih (Nat.le_of_succ_le hk) (by omega) hik
          · have heq : i = ⟨k, hk⟩ := Fin.ext (show i.val = k by omega)
            rw [heq]; omega
      exact fun i => aux N (Nat.le_refl N) hW0 i i.isLt
    have hS0 : S = 0 := by
      dsimp only [S]
      rw [intSum_congr (show ∀ i, (w i : Int) * f i = 0 from fun i => by rw [hall0 i]; exact Int.zero_mul _)]
      have h0 : intSum (fun _ : Fin N => (0 : Int)) = ((natSum (fun _ : Fin N => 0)) : Int) := intSum_ofNat _
      rw [h0, natSum_const, Nat.mul_zero]; rfl
    have hRHS0 : intSum (fun i => (w i : Int) * (f i) ^ (2 * m)) = 0 := by
      rw [intSum_congr (show ∀ i, (w i : Int) * (f i) ^ (2 * m) = 0 from fun i => by rw [hall0 i]; exact Int.zero_mul _)]
      have h0 : intSum (fun _ : Fin N => (0 : Int)) = ((natSum (fun _ : Fin N => 0)) : Int) := intSum_ofNat _
      rw [h0, natSum_const, Nat.mul_zero]; rfl
    rw [hS0, hRHS0, Int.mul_zero, Int.zero_pow (by omega)]
    exact Int.le_refl 0
  · have hWpos : 0 < W := by dsimp only [W]; omega
    have hpt : ∀ i : Fin N,
        (w i : Int) * (((2 * m : Nat) : Int) * (W * f i) * S ^ (2 * m - 1)) ≤
        (w i : Int) * ((W * f i) ^ (2 * m) + ((2 * m - 1 : Nat) : Int) * S ^ (2 * m)) :=
      fun i => Int.mul_le_mul_of_nonneg_left (even_pow_tangent m hm (W * f i) S) (by omega)
    have hsum := intSum_le hpt
    have hlhs : intSum (fun i => (w i : Int) * (((2 * m : Nat) : Int) * (W * f i) * S ^ (2 * m - 1))) =
        ((2 * m : Nat) : Int) * W * S ^ (2 * m) := by
      have hre : ∀ i : Fin N,
          (w i : Int) * (((2 * m : Nat) : Int) * (W * f i) * S ^ (2 * m - 1)) =
          (((2 * m : Nat) : Int) * W * S ^ (2 * m - 1)) * ((w i : Int) * f i) := by
        intro i
        calc (w i : Int) * (((2 * m : Nat) : Int) * (W * f i) * S ^ (2 * m - 1))
            = (w i : Int) * (((2 * m : Nat) : Int) * W * S ^ (2 * m - 1) * f i) := by
                congr 1
                calc ((2 * m : Nat) : Int) * (W * f i) * S ^ (2 * m - 1)
                    = (((2 * m : Nat) : Int) * W * f i) * S ^ (2 * m - 1) := by rw [Int.mul_assoc ((2 * m : Nat) : Int) W (f i)]
                  _ = (((2 * m : Nat) : Int) * W) * (f i * S ^ (2 * m - 1)) := Int.mul_assoc ..
                  _ = (((2 * m : Nat) : Int) * W) * (S ^ (2 * m - 1) * f i) := by rw [Int.mul_comm (f i)]
                  _ = ((2 * m : Nat) : Int) * W * S ^ (2 * m - 1) * f i := (Int.mul_assoc ..).symm
          _ = (((2 * m : Nat) : Int) * W * S ^ (2 * m - 1)) * ((w i : Int) * f i) := by
                rw [← Int.mul_assoc, Int.mul_comm (w i : Int), Int.mul_assoc]
      rw [intSum_congr hre, intSum_mul_left]
      change (((2 * m : Nat) : Int) * W * S ^ (2 * m - 1)) * S = ((2 * m : Nat) : Int) * W * S ^ (2 * m)
      rw [Int.mul_assoc, ← Int.pow_succ, show (2 * m - 1).succ = 2 * m by omega]
    have hmul_pow : ∀ (a b : Int) (k : Nat), (a * b) ^ k = a ^ k * b ^ k := by
      intro a b k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]
        calc a ^ k * b ^ k * (a * b) = a ^ k * (b ^ k * (a * b)) := Int.mul_assoc ..
          _ = a ^ k * ((b ^ k * a) * b) := by rw [Int.mul_assoc (b ^ k) a b]
          _ = a ^ k * ((a * b ^ k) * b) := by rw [Int.mul_comm (b ^ k) a]
          _ = a ^ k * (a * (b ^ k * b)) := by rw [Int.mul_assoc a (b ^ k) b]
          _ = (a ^ k * a) * (b ^ k * b) := (Int.mul_assoc ..).symm
    have hrhs : intSum (fun i => (w i : Int) * ((W * f i) ^ (2 * m) + ((2 * m - 1 : Nat) : Int) * S ^ (2 * m))) =
        W ^ (2 * m) * intSum (fun i => (w i : Int) * (f i) ^ (2 * m)) +
        ((2 * m - 1 : Nat) : Int) * W * S ^ (2 * m) := by
      have hre : ∀ i : Fin N,
          (w i : Int) * ((W * f i) ^ (2 * m) + ((2 * m - 1 : Nat) : Int) * S ^ (2 * m)) =
          W ^ (2 * m) * ((w i : Int) * (f i) ^ (2 * m)) +
          (((2 * m - 1 : Nat) : Int) * S ^ (2 * m)) * (w i : Int) := by
        intro i
        rw [Int.mul_add, hmul_pow W (f i) (2 * m),
            ← Int.mul_assoc (w i : Int), Int.mul_comm (w i : Int) (W ^ (2 * m)), Int.mul_assoc,
            Int.mul_comm (w i : Int) (((2 * m - 1 : Nat) : Int) * S ^ (2 * m))]
      rw [intSum_congr hre, intSum_add, intSum_mul_left, intSum_mul_left, intSum_ofNat]
      change W ^ (2 * m) * intSum (fun i => (w i : Int) * (f i) ^ (2 * m)) +
             (((2 * m - 1 : Nat) : Int) * S ^ (2 * m)) * W = _
      congr 1
      rw [Int.mul_assoc, Int.mul_comm (S ^ (2 * m)) W, ← Int.mul_assoc]
    rw [hlhs, hrhs] at hsum
    have hdiff : ((2 * m : Nat) : Int) * W * S ^ (2 * m) -
        ((2 * m - 1 : Nat) : Int) * W * S ^ (2 * m) = W * S ^ (2 * m) := by
      have h2m : ((2 * m : Nat) : Int) = ((2 * m - 1 : Nat) : Int) + 1 := by omega
      rw [h2m, Int.add_mul, Int.one_mul, Int.add_mul]
      omega
    have hWmul : W * S ^ (2 * m) ≤ W * (W ^ (2 * m - 1) * intSum (fun i => (w i : Int) * (f i) ^ (2 * m))) := by
      have hWpow : W * W ^ (2 * m - 1) = W ^ (2 * m) := by
        rw [Int.mul_comm, ← Int.pow_succ, show (2 * m - 1).succ = 2 * m by omega]
      rw [← Int.mul_assoc, hWpow]
      omega
    by_cases hle : S ^ (2 * m) ≤ W ^ (2 * m - 1) * intSum (fun i => (w i : Int) * (f i) ^ (2 * m))
    · exact hle
    · exfalso
      have hgt : W ^ (2 * m - 1) * intSum (fun i => (w i : Int) * (f i) ^ (2 * m)) < S ^ (2 * m) := by omega
      have := Int.mul_lt_mul_of_pos_left hgt hWpos
      omega

/-- Exact 3-AP count `T_3(A) = |{(x, y) ∈ A² : 2y - x ∈ A}|` in any finite abelian group `G`. -/
def ap3Count {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) : Nat :=
  natSum (fun y => if A y then convRep G A A (G.add y y) else 0)

/-- `A ⊆ G` is 3-AP-free: whenever `x, y, z ∈ A` satisfy `x + z = y + y`, we have `x = y`. -/
def Is3APFreeGroup {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool) : Prop :=
  ∀ x y z : Fin N, A x = true → A y = true → A z = true → G.add x z = G.add y y → x = y

/-- Exact 3-AP count of a 3-AP-free set equals `|A|` (trivial progressions `(y, y, y)` only). -/
theorem ap3Count_eq_card_of_free {N : Nat} (G : FinAbGroup N) (A : Fin N → Bool)
    (hfree : Is3APFreeGroup G A) : ap3Count G A = card A := by
  unfold ap3Count card
  apply natSum_congr
  intro y
  cases hy : A y
  · rfl
  · simp only [ite_true, b2n]
    unfold convRep
    have h1 : ∀ x : Fin N,
        b2n (A x && A (G.sub (G.add y y) x)) = (if x = y then 1 else 0) := by
      intro x
      by_cases hxy : x = y
      · subst hxy
        have hsub : G.sub (G.add x x) x = x := G.sub_add_cancel x x
        rw [hsub, hy]; simp [b2n]
      · have hf : (A x && A (G.sub (G.add y y) x)) = false := by
          cases hx : A x
          · rfl
          · cases hz : A (G.sub (G.add y y) x)
            · rfl
            · exfalso
              have heq : G.add x (G.sub (G.add y y) x) = G.add y y := by
                rw [G.add_comm, G.add_sub_cancel]
              exact hxy (hfree x y (G.sub (G.add y y) x) hx hy hz heq)
        rw [hf]; simp [b2n, hxy]
    rw [natSum_congr h1, natSum_single]

/-- Bijection predicate for doubling `x ↦ x + x` (holds for EVERY odd-order finite abelian group!). -/
def HasHalf {N : Nat} (G : FinAbGroup N) : Prop :=
  ∃ half : Fin N → Fin N,
    (∀ x, G.add (half x) (half x) = x) ∧ (∀ x, half (G.add x x) = x)

/-- Every odd-order cyclic group `ℤ/Nℤ` (`N % 2 = 1`) satisfies `HasHalf`. -/
theorem zmodGroup_odd_hasHalf (N : Nat) (hodd : N % 2 = 1) :
    HasHalf (zmodGroup N (by omega)) := by
  let h : Nat := (N + 1) / 2
  have h2h : 2 * h = N + 1 := by omega
  refine ⟨fun x => ⟨(h * x.val) % N, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
  · intro x
    apply Fin.ext
    change ((h * x.val) % N + (h * x.val) % N) % N = x.val
    rw [Nat.mod_add_mod, Nat.add_mod_mod, ← Nat.two_mul, ← Nat.mul_assoc, h2h,
        Nat.add_mul, Nat.one_mul, Nat.mul_comm N x.val, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt x.isLt]
  · intro x
    apply Fin.ext
    change (h * ((x.val + x.val) % N)) % N = x.val
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.two_mul, ← Nat.mul_assoc,
        Nat.mul_comm h 2, h2h, Nat.add_mul, Nat.one_mul, Nat.mul_comm N x.val,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt x.isLt]

/-- **CROWN THEOREM 1H — KELLEY–MEKA 3-AP BALANCED DEVIATION UNBALANCING (ALL `m ≥ 1`, ALL ODD `G`):**
    For EVERY finite abelian group `G` of odd order (`HasHalf G`), EVERY 3-AP-free `A ⊆ G`,
    and EVERY even moment `2m` (`m ≥ 1`):
      `(|A|³ - N · |A|)^{2m} ≤ |A|^{2m-1} · ∑_{z ∈ G} (N · (1_A * 1_A)(z) - |A|²)^{2m}`! -/
theorem kelley_meka_3ap_unbalancing_all_even_moments {N : Nat} (G : FinAbGroup N)
    (hhalf : HasHalf G) (A : Fin N → Bool) (hfree : Is3APFreeGroup G A)
    (m : Nat) (hm : 1 ≤ m) :
    (((card A : Int) ^ 3 - (N : Int) * (card A : Int)) ^ (2 * m)) ≤
      ((card A : Int) ^ (2 * m - 1)) *
      intSum (fun z => ((N : Int) * (convRep G A A z : Int) - (card A : Int) ^ 2) ^ (2 * m)) := by
  obtain ⟨half, h2half, hhalf2⟩ := hhalf
  let w : Fin N → Nat := fun z => b2n (A (half z))
  let f : Fin N → Int := fun z => (card A : Int) ^ 2 - (N : Int) * (convRep G A A z : Int)
  have hW : natSum w = card A := by
    unfold card
    have := natSum_bijection (fun y => G.add y y) half h2half hhalf2 (fun z => b2n (A (half z)))
    rw [← this]
    apply natSum_congr
    intro y; rw [hhalf2 y]
  have hS : intSum (fun z => (w z : Int) * f z) =
      (card A : Int) ^ 3 - (N : Int) * (card A : Int) := by
    have hsplit : ∀ z : Fin N,
        (w z : Int) * f z =
        (card A : Int) ^ 2 * (w z : Int) -
        (N : Int) * ((w z * convRep G A A z : Nat) : Int) := by
      intro z; dsimp only [f]
      rw [Int.mul_sub, Int.mul_comm (w z : Int) ((card A : Int) ^ 2),
          Int.natCast_mul, ← Int.mul_assoc, Int.mul_comm (w z : Int) (N : Int), Int.mul_assoc]
    rw [intSum_congr hsplit, intSum_sub, intSum_mul_left, intSum_mul_left,
        intSum_ofNat, intSum_ofNat, hW]
    have hap : natSum (fun z => w z * convRep G A A z) = ap3Count G A := by
      unfold ap3Count
      have := natSum_bijection (fun y => G.add y y) half h2half hhalf2 (fun z => w z * convRep G A A z)
      rw [← this]
      apply natSum_congr
      intro y; dsimp only [w]; rw [hhalf2 y]
      cases A y <;> simp [b2n]
    rw [hap, ap3Count_eq_card_of_free G A hfree]
    have h3 : (card A : Int) ^ 2 * (card A : Int) = (card A : Int) ^ 3 := (Int.pow_succ (card A : Int) 2).symm
    rw [h3]
  have hj := weighted_even_power_jensen m hm w f
  rw [hW, hS] at hj
  have heven_nn : ∀ (a : Int), 0 ≤ a ^ (2 * m) := fun a => by
    by_cases ha : 0 ≤ a
    · exact Int.pow_nonneg ha
    · rw [← int_pow_even_neg a m]; exact Int.pow_nonneg (by omega)
  have hdrop : intSum (fun z => (w z : Int) * (f z) ^ (2 * m)) ≤
      intSum (fun z => ((N : Int) * (convRep G A A z : Int) - (card A : Int) ^ 2) ^ (2 * m)) := by
    apply intSum_le
    intro z
    have hflip : ((N : Int) * (convRep G A A z : Int) - (card A : Int) ^ 2) ^ (2 * m) =
        (f z) ^ (2 * m) := by
      have : (N : Int) * (convRep G A A z : Int) - (card A : Int) ^ 2 = -(f z) := by
        dsimp only [f]; omega
      rw [this, int_pow_even_neg]
    rw [hflip]
    have hnn := heven_nn (f z)
    dsimp only [w]
    cases A (half z) <;> simp [b2n, hnn]
  have hcard_nn : 0 ≤ (card A : Int) ^ (2 * m - 1) := Int.pow_nonneg (by omega)
  exact Int.le_trans hj (Int.mul_le_mul_of_nonneg_left hdrop hcard_nn)

/-! ### Part 5: Concrete Strict Sum-vs-Difference `L^3` Separation Witness (`27 < 33` on `ℤ/7ℤ`) -/

def z7SidonSet : Fin 7 → Bool := fun x =>
  x.val == 0 || x.val == 1 || x.val == 3

/-- Concrete witness certifying non-vacuity and strictness of `sum_le_diff_energy_all_k` at `k = 3`:
    on `A = {0, 1, 3} ⊂ ℤ/7ℤ`, `A` is 3-AP-free (`|A| = 3`), and
    `∑ (1_A * 1_A)³ = 27 < 33 = ∑ (1_A ∘ 1_A)³`! -/
theorem z7_strict_sum_lt_diff_cube_witness :
    let G := zmodGroup 7 (by decide)
    card z7SidonSet = 3 ∧
    natSum (fun z => (convRep G z7SidonSet z7SidonSet z) ^ 3) = 27 ∧
    natSum (fun x => (diffRep G z7SidonSet x) ^ 3) = 33 ∧
    27 < 33 := by
  decide +kernel

end SevenPillars.KelleyMekaSifting
