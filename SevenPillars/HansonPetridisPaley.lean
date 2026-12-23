import SevenPillars.PaleyCertData

/-!
# Pillar 4: Hanson–Petridis (2021) All-Prime Generalized Paley Clique Bound & Exact Paley–Sárközy Records (`p = 449, 457, 461`)

Zero-Mathlib, pure Lean 4.36.0 core formalization of:

1. **Finite Field `𝔽_p` from First Principles**:
   Euclid's Lemma (`prime_dvd_mul`), Fermat's Little Theorem (`fp_pow_pred_eq_one`),
   and multiplicative inverses (`fp_mul_inv_self`) for every prime `p`.
2. **Univariate Polynomial Ring `𝔽_p[x]`, Exact Hasse Derivatives `D^{(t)}`, & Root-Multiplicity Bound**
   (`poly_root_mult_le_deg`): any nonzero polynomial of degree `≤ D` vanishing to order `r`
   at every point of a `Nodup` list `A` satisfies `|A| · r ≤ D`.
3. **Explicit Euler–Lagrange Interpolation Identity** (`lagrange_moment_sum`):
   for `c_a = ∏_{b ∈ A, b ≠ a} (a - b)⁻¹`, `∑_{a ∈ A} c_a · a^j = δ_{j, |A|-1}` for all `j < |A|`.
4. **CROWN THEOREM 4A — Hanson–Petridis (2021, *Bull. London Math. Soc.*):**
   For EVERY prime `p`, EVERY divisor `d ≥ 2` of `p - 1`, and EVERY `d`-th power clique `A ⊆ 𝔽_p`:
     `d · |A| · (|A| - 1) ≤ p - 1`!
5. **CROWN THEOREM 4B — All-Prime Paley–Sárközy `√(p/2)` Breakthrough:**
   For EVERY prime `p ≡ 1 (mod 4)` and EVERY Paley clique `A ⊆ 𝔽_p`:
     `2 · |A| · (|A| - 1) ≤ p - 1` and `(2 · |A| - 1)² ≤ 2p - 1`!
6. **CROWN THEOREM 4C — All-Prime `p ≡ 3 (mod 4)` Collapse:**
   For EVERY prime `p ≡ 3 (mod 4)`, every Paley clique satisfies `|A| ≤ 1`!
7. **CROWN THEOREM 4D — Three New Pure-Kernel Exact Paley–Sárközy Clique Records**
   (extending the unbroken verified chain from `41` to `44` consecutive primes `≤ 461`, ZERO `native_decide`):
   - `α(P_449) = 9` (witness `[0, 1, 41, 100, 181, 197, 225, 269, 409]`)
   - `α(P_457) = 11` (witness `[0, 1, 7, 8, 9, 56, 57, 58, 64, 65, 261]`)
   - `α(P_461) = 11` (witness `[0, 1, 88, 89, 93, 142, 181, 203, 347, 439, 440]`)

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/

namespace SevenPillars.HansonPetridis

/-! ### Part 1: Primes, Euclid's Lemma, Finite Field `𝔽_p`, & Fermat's Little Theorem -/

/-- Zero-Mathlib binomial coefficient `C(n, k)` and factorial `n!`. -/
def binom : Nat → Nat → Nat
  | _, 0         => 1
  | 0, _ + 1     => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def fact : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * fact n

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by cases n <;> rfl
theorem binom_succ_succ (n k : Nat) : binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl
theorem binom_eq_zero_of_lt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have h1 : binom n k = 0 := ih (k := k) (by omega)
      have h2 : binom n (k + 1) = 0 := ih (k := k + 1) (by omega)
      simp only [binom, h1, h2, Nat.add_zero]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [binom, ih, binom_eq_zero_of_lt (Nat.lt_succ_self n), Nat.add_zero]

theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

theorem binom_mul_fact : ∀ n k : Nat, k ≤ n → binom n k * fact k * fact (n - k) = fact n := by
  intro n; induction n with
  | zero =>
    intro k hk; have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => simp [binom_zero_right, fact]
    | succ k =>
      by_cases hkn : k = n
      · subst hkn; simp [binom_self, fact]
      · have h1 := ih (k + 1) (by omega)
        have h2 := ih k (by omega)
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        have hf1 : fact (k + 1) = (k + 1) * fact k := fact_succ k
        have hf2 : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
          rw [hsub]; exact fact_succ _
        have hs1 : binom n k * fact (k + 1) * fact (n + 1 - (k + 1)) = (k + 1) * fact n := by
          rw [Nat.succ_sub_succ, hf1]
          have : binom n k * ((k + 1) * fact k) * fact (n - k) =
                 (k + 1) * (binom n k * fact k * fact (n - k)) := by ac_rfl
          rw [this, h2]
        have hs2 : binom n (k + 1) * fact (k + 1) * fact (n + 1 - (k + 1)) = (n - k) * fact n := by
          rw [Nat.succ_sub_succ, hf2]
          have : binom n (k + 1) * fact (k + 1) * ((n - k) * fact (n - (k + 1))) =
                 (n - k) * (binom n (k + 1) * fact (k + 1) * fact (n - (k + 1))) := by ac_rfl
          rw [this, h1]
        rw [binom_succ_succ, Nat.add_mul, Nat.add_mul, hs1, hs2, ← Nat.add_mul, fact_succ]
        have : k + 1 + (n - k) = n + 1 := by omega
        rw [this]
theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.zero_lt_succ n) ih

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → ¬ (d ∣ p)

theorem prime_pos {p : Nat} (hp : IsPrime p) : 0 < p := by have := hp.1; omega
theorem prime_ge_two {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1

theorem prime_dvd_or_coprime {p a : Nat} (hp : IsPrime p) : p ∣ a ∨ Nat.gcd p a = 1 := by
  have hdvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  have hle : Nat.gcd p a ≤ p := Nat.le_of_dvd (prime_pos hp) hdvd
  have hpos : 0 < Nat.gcd p a := Nat.gcd_pos_of_pos_left a (prime_pos hp)
  by_cases h1 : Nat.gcd p a = 1
  · right; exact h1
  · by_cases hEq : Nat.gcd p a = p
    · left; rw [← hEq]; exact Nat.gcd_dvd_right p a
    · exfalso; exact hp.2 (Nat.gcd p a) (by omega) (by omega) hdvd

/-- **Euclid's Lemma** (zero-Mathlib, via `Nat.gcd` distributivity). -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  cases prime_dvd_or_coprime hp (a := a) with
  | inl ha => exact Or.inl ha
  | inr hcop =>
    right
    have h1 : Nat.gcd (p * b) (a * b) = Nat.gcd p a * b := Nat.gcd_mul_right p b a
    rw [hcop, Nat.one_mul] at h1
    rw [← h1]
    exact Nat.dvd_gcd (Nat.dvd_mul_right p b) h

theorem prime_not_dvd_of_lt {p a : Nat} (_hp : IsPrime p) (hpos : 0 < a) (hlt : a < p) : ¬ (p ∣ a) := by
  intro hd
  have := Nat.le_of_dvd hpos hd
  omega

/-- Finite field elements `𝔽_p = Fin p`. -/
abbrev Fp (p : Nat) := Fin p

def fZero {p : Nat} (hp : 0 < p) : Fp p := ⟨0, hp⟩
def fOne {p : Nat} (hp : 2 ≤ p) : Fp p := ⟨1, by omega⟩
def fOfNat {p : Nat} (hp : 0 < p) (n : Nat) : Fp p := ⟨n % p, Nat.mod_lt n hp⟩
def fAdd {p : Nat} (a b : Fp p) : Fp p := ⟨(a.val + b.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩
def fNeg {p : Nat} (a : Fp p) : Fp p := ⟨(p - a.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩
def fSub {p : Nat} (a b : Fp p) : Fp p := fAdd a (fNeg b)
def fMul {p : Nat} (a b : Fp p) : Fp p := ⟨(a.val * b.val) % p, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

def fPow {p : Nat} (hp : 2 ≤ p) (a : Fp p) : Nat → Fp p
  | 0     => fOne hp
  | n + 1 => fMul a (fPow hp a n)

theorem fPow_zero {p : Nat} (hp : 2 ≤ p) (a : Fp p) : fPow hp a 0 = fOne hp := rfl
theorem fPow_succ {p : Nat} (hp : 2 ≤ p) (a : Fp p) (n : Nat) : fPow hp a (n + 1) = fMul a (fPow hp a n) := rfl

def fInv {p : Nat} (hp : 2 ≤ p) (a : Fp p) : Fp p :=
  fPow hp a (p - 2)

theorem fAdd_comm {p : Nat} (a b : Fp p) : fAdd a b = fAdd b a :=
  Fin.ext (by simp [fAdd, Nat.add_comm])

theorem fAdd_assoc {p : Nat} (a b c : Fp p) : fAdd (fAdd a b) c = fAdd a (fAdd b c) :=
  Fin.ext (by dsimp only [fAdd]; rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])

theorem fAdd_zero {p : Nat} (hp : 0 < p) (a : Fp p) : fAdd a (fZero hp) = a :=
  Fin.ext (by dsimp only [fAdd, fZero]; rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt])

theorem fZero_add {p : Nat} (hp : 0 < p) (a : Fp p) : fAdd (fZero hp) a = a := by
  rw [fAdd_comm, fAdd_zero]

theorem fAdd_neg {p : Nat} (hp : 0 < p) (a : Fp p) : fAdd a (fNeg a) = fZero hp :=
  Fin.ext (by
    dsimp only [fAdd, fNeg, fZero]
    rw [Nat.add_mod_mod]
    have hle : a.val ≤ p := Nat.le_of_lt a.isLt
    rw [Nat.add_sub_cancel' hle, Nat.mod_self])

theorem fSub_self {p : Nat} (hp : 0 < p) (a : Fp p) : fSub a a = fZero hp :=
  fAdd_neg hp a

theorem fSub_add_cancel {p : Nat} (hp : 0 < p) (a b : Fp p) : fAdd (fSub a b) b = a := by
  unfold fSub
  rw [fAdd_assoc, fAdd_comm (fNeg b) b, fAdd_neg hp, fAdd_zero hp]

theorem fSub_eq_zero_iff {p : Nat} (hp : 0 < p) (a b : Fp p) : fSub a b = fZero hp ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => fAdd x b) h
    rw [fSub_add_cancel hp, fZero_add hp] at h1
    exact h1
  · intro h; subst h; exact fSub_self hp a

theorem fNeg_zero {p : Nat} (hp : 0 < p) : fNeg (fZero hp) = fZero hp :=
  Fin.ext (by dsimp only [fNeg, fZero]; simp)

theorem fNeg_add {p : Nat} (hp : 0 < p) (a b : Fp p) : fNeg (fAdd a b) = fAdd (fNeg a) (fNeg b) := by
  have h1 : fAdd (fAdd a b) (fAdd (fNeg a) (fNeg b)) = fZero hp := by
    rw [fAdd_assoc, ← fAdd_assoc b (fNeg a) (fNeg b), fAdd_comm b (fNeg a),
        fAdd_assoc (fNeg a) b (fNeg b), fAdd_neg hp, fAdd_zero hp, fAdd_neg hp]
  have h2 := congrArg (fun x => fAdd (fNeg (fAdd a b)) x) h1
  rw [← fAdd_assoc, fAdd_comm (fNeg (fAdd a b)) (fAdd a b), fAdd_neg hp,
      fZero_add hp, fAdd_zero hp] at h2
  exact h2.symm

theorem fMul_comm {p : Nat} (a b : Fp p) : fMul a b = fMul b a :=
  Fin.ext (by dsimp only [fMul]; rw [Nat.mul_comm])

theorem fMul_assoc {p : Nat} (a b c : Fp p) : fMul (fMul a b) c = fMul a (fMul b c) :=
  Fin.ext (by dsimp only [fMul]; rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])

theorem fMul_zero {p : Nat} (hp : 0 < p) (a : Fp p) : fMul a (fZero hp) = fZero hp :=
  Fin.ext (by dsimp only [fMul, fZero]; simp)

theorem fZero_mul {p : Nat} (hp : 0 < p) (a : Fp p) : fMul (fZero hp) a = fZero hp := by
  rw [fMul_comm, fMul_zero]

theorem fMul_one {p : Nat} (hp : 2 ≤ p) (a : Fp p) : fMul a (fOne hp) = a :=
  Fin.ext (by dsimp only [fMul, fOne]; rw [Nat.mul_one, Nat.mod_eq_of_lt a.isLt])

theorem fOne_mul {p : Nat} (hp : 2 ≤ p) (a : Fp p) : fMul (fOne hp) a = a := by
  rw [fMul_comm, fMul_one]

theorem fMul_add {p : Nat} (a b c : Fp p) : fMul a (fAdd b c) = fAdd (fMul a b) (fMul a c) :=
  Fin.ext (by
    dsimp only [fMul, fAdd]
    rw [Nat.mul_mod_mod, Nat.mul_add, ← Nat.add_mod])

theorem fAdd_mul {p : Nat} (a b c : Fp p) : fMul (fAdd a b) c = fAdd (fMul a c) (fMul b c) := by
  rw [fMul_comm, fMul_add, fMul_comm c a, fMul_comm c b]

theorem fMul_neg {p : Nat} (hp : 0 < p) (a b : Fp p) : fMul a (fNeg b) = fNeg (fMul a b) := by
  have h1 : fAdd (fMul a b) (fMul a (fNeg b)) = fZero hp := by
    rw [← fMul_add, fAdd_neg hp, fMul_zero hp]
  have h2 := congrArg (fun x => fAdd (fNeg (fMul a b)) x) h1
  rw [← fAdd_assoc, fAdd_comm (fNeg (fMul a b)) (fMul a b), fAdd_neg hp,
      fZero_add hp, fAdd_zero hp] at h2
  exact h2

theorem fNeg_mul {p : Nat} (hp : 0 < p) (a b : Fp p) : fMul (fNeg a) b = fNeg (fMul a b) := by
  rw [fMul_comm, fMul_neg hp, fMul_comm]

theorem fMul_sub {p : Nat} (hp : 0 < p) (a b c : Fp p) : fMul a (fSub b c) = fSub (fMul a b) (fMul a c) := by
  unfold fSub; rw [fMul_add, fMul_neg hp]

theorem fSub_mul {p : Nat} (hp : 0 < p) (a b c : Fp p) : fMul (fSub a b) c = fSub (fMul a c) (fMul b c) := by
  unfold fSub; rw [fAdd_mul, fNeg_mul hp]

theorem fOfNat_zero {p : Nat} (hp : 0 < p) : fOfNat hp 0 = fZero hp :=
  Fin.ext (by dsimp only [fOfNat, fZero]; simp)

theorem fOfNat_one {p : Nat} (hp : 2 ≤ p) : fOfNat (by omega) 1 = fOne hp :=
  Fin.ext (by dsimp only [fOfNat, fOne]; exact Nat.mod_eq_of_lt (by omega))

theorem fOfNat_add {p : Nat} (hp : 0 < p) (m n : Nat) :
    fOfNat hp (m + n) = fAdd (fOfNat hp m) (fOfNat hp n) :=
  Fin.ext (by dsimp only [fOfNat, fAdd]; exact Nat.add_mod m n p)

theorem fOfNat_mul {p : Nat} (hp : 0 < p) (m n : Nat) :
    fOfNat hp (m * n) = fMul (fOfNat hp m) (fOfNat hp n) :=
  Fin.ext (by dsimp only [fOfNat, fMul]; exact Nat.mul_mod m n p)

theorem fPow_add {p : Nat} (hp : 2 ≤ p) (a : Fp p) (m n : Nat) :
    fPow hp a (m + n) = fMul (fPow hp a m) (fPow hp a n) := by
  induction m with
  | zero => rw [Nat.zero_add, fPow_zero]; exact (fOne_mul hp _).symm
  | succ m ih =>
    rw [Nat.succ_add, fPow_succ, fPow_succ, ih, fMul_assoc]

theorem fPow_mul {p : Nat} (hp : 2 ≤ p) (a : Fp p) (m n : Nat) :
    fPow hp a (m * n) = fPow hp (fPow hp a m) n := by
  induction n with
  | zero => rw [Nat.mul_zero]; rfl
  | succ n ih =>
    rw [Nat.mul_succ, fPow_add hp, ih, fPow_succ, fMul_comm]

theorem fMul_pow {p : Nat} (hp : 2 ≤ p) (a b : Fp p) (n : Nat) :
    fPow hp (fMul a b) n = fMul (fPow hp a n) (fPow hp b n) := by
  induction n with
  | zero => exact (fMul_one hp (fOne hp)).symm
  | succ n ih =>
    rw [fPow_succ, fPow_succ, fPow_succ, ih]
    calc fMul (fMul a b) (fMul (fPow hp a n) (fPow hp b n))
        = fMul a (fMul b (fMul (fPow hp a n) (fPow hp b n))) := fMul_assoc ..
      _ = fMul a (fMul (fPow hp a n) (fMul b (fPow hp b n))) := by
            congr 1; rw [← fMul_assoc, fMul_comm b (fPow hp a n), fMul_assoc]
      _ = fMul (fMul a (fPow hp a n)) (fMul b (fPow hp b n)) := (fMul_assoc ..).symm

theorem fOne_pow {p : Nat} (hp : 2 ≤ p) (n : Nat) : fPow hp (fOne hp) n = fOne hp := by
  induction n with
  | zero => rfl
  | succ n ih => unfold fPow; rw [ih, fMul_one hp]

theorem fZero_pow {p : Nat} (hp : 2 ≤ p) {n : Nat} (hn : 0 < n) : fPow hp (fZero (by omega)) n = fZero (by omega) := by
  cases n with
  | zero => omega
  | succ n => unfold fPow; exact fZero_mul (by omega) _

theorem fp_mul_eq_zero_iff {p : Nat} (hp : IsPrime p) (a b : Fp p) :
    fMul a b = fZero (prime_pos hp) ↔ a = fZero (prime_pos hp) ∨ b = fZero (prime_pos hp) := by
  constructor
  · intro h
    have hv : (a.val * b.val) % p = 0 := congrArg Fin.val h
    have hdvd : p ∣ a.val * b.val := Nat.dvd_of_mod_eq_zero hv
    cases prime_dvd_mul hp hdvd with
    | inl ha =>
      left; apply Fin.ext
      by_cases h0 : a.val = 0
      · exact h0
      · exact absurd ha (prime_not_dvd_of_lt hp (by omega) a.isLt)
    | inr hb =>
      right; apply Fin.ext
      by_cases h0 : b.val = 0
      · exact h0
      · exact absurd hb (prime_not_dvd_of_lt hp (by omega) b.isLt)
  · rintro (rfl | rfl)
    · exact fZero_mul (prime_pos hp) b
    · exact fMul_zero (prime_pos hp) a

theorem fp_mul_left_cancel {p : Nat} (hp : IsPrime p) {a b c : Fp p}
    (ha : a ≠ fZero (prime_pos hp)) (h : fMul a b = fMul a c) : b = c := by
  have h0 : fMul a (fSub b c) = fZero (prime_pos hp) := by
    rw [fMul_sub (prime_pos hp), h, fSub_self (prime_pos hp)]
  cases (fp_mul_eq_zero_iff hp a (fSub b c)).mp h0 with
  | inl h1 => exact absurd h1 ha
  | inr h2 => exact (fSub_eq_zero_iff (prime_pos hp) b c).mp h2

/-- Finite sum and product in `𝔽_p`. -/
def fSumList {p : Nat} (hp : 0 < p) : List (Fp p) → Fp p
  | []      => fZero hp
  | x :: xs => fAdd x (fSumList hp xs)

def fProdList {p : Nat} (hp : 2 ≤ p) : List (Fp p) → Fp p
  | []      => fOne hp
  | x :: xs => fMul x (fProdList hp xs)

theorem fSumList_append {p : Nat} (hp : 0 < p) (L1 L2 : List (Fp p)) :
    fSumList hp (L1 ++ L2) = fAdd (fSumList hp L1) (fSumList hp L2) := by
  induction L1 with
  | nil => exact (fZero_add hp _).symm
  | cons x xs ih => simp only [List.cons_append, fSumList, ih, fAdd_assoc]

theorem fSumList_map_zero {p : Nat} (hp : 0 < p) {α : Type} (L : List α) :
    fSumList hp (L.map (fun _ => fZero hp)) = fZero hp := by
  induction L with
  | nil => rfl
  | cons _ xs ih => simp only [List.map_cons, fSumList, ih, fAdd_zero hp]

theorem fSumList_map_add {p : Nat} (hp : 0 < p) {α : Type} (L : List α) (f g : α → Fp p) :
    fSumList hp (L.map (fun x => fAdd (f x) (g x))) =
    fAdd (fSumList hp (L.map f)) (fSumList hp (L.map g)) := by
  induction L with
  | nil => exact (fAdd_zero hp _).symm
  | cons x xs ih =>
    simp only [List.map_cons, fSumList, ih]
    rw [fAdd_assoc, fAdd_assoc, ← fAdd_assoc (g x), fAdd_comm (g x), fAdd_assoc]

theorem fSumList_mul_left {p : Nat} (hp : 0 < p) {α : Type} (c : Fp p) (L : List α) (f : α → Fp p) :
    fSumList hp (L.map (fun x => fMul c (f x))) = fMul c (fSumList hp (L.map f)) := by
  induction L with
  | nil => exact (fMul_zero hp c).symm
  | cons x xs ih => simp only [List.map_cons, fSumList, ih, fMul_add]

theorem fSumList_mul_right {p : Nat} (hp : 0 < p) {α : Type} (L : List α) (f : α → Fp p) (c : Fp p) :
    fSumList hp (L.map (fun x => fMul (f x) c)) = fMul (fSumList hp (L.map f)) c := by
  have h1 : L.map (fun x => fMul (f x) c) = L.map (fun x => fMul c (f x)) :=
    List.map_congr_left (fun x _ => fMul_comm (f x) c)
  rw [h1, fSumList_mul_left hp, fMul_comm]

theorem fSumList_swap {p : Nat} (hp : 0 < p) {α β : Type} (L1 : List α) (L2 : List β) (f : α → β → Fp p) :
    fSumList hp (L1.map (fun a => fSumList hp (L2.map (fun b => f a b)))) =
    fSumList hp (L2.map (fun b => fSumList hp (L1.map (fun a => f a b)))) := by
  induction L1 with
  | nil =>
    simp only [List.map_nil, fSumList]
    exact (fSumList_map_zero hp L2).symm
  | cons x xs ih =>
    simp only [List.map_cons, fSumList, ih]
    exact (fSumList_map_add hp L2 (fun b => f x b) (fun b => fSumList hp (xs.map (fun a => f a b)))).symm

theorem fSumList_single {p : Nat} (hp : 0 < p) {α : Type} [DecidableEq α]
    {L : List α} (hnd : L.Nodup) {a : α} (ha : a ∈ L) (v : Fp p) :
    fSumList hp (L.map (fun x => if x = a then v else fZero hp)) = v := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.map_cons, fSumList]
    by_cases hxa : x = a
    · subst hxa
      have h0 : xs.map (fun y => if y = x then v else fZero hp) = xs.map (fun _ => fZero hp) :=
        List.map_congr_left (fun y hy => by
          have hne : y ≠ x := fun he => hnd'.1 (he ▸ hy)
          simp [hne])
      rw [h0, fSumList_map_zero hp]; simp [fAdd_zero hp]
    · have ha' : a ∈ xs := by
        cases List.mem_cons.mp ha with
        | inl h => exact absurd h.symm hxa
        | inr h => exact h
      simp only [hxa, ↓reduceIte, fZero_add hp]
      exact ih hnd'.2 ha'

theorem fProdList_erase {p : Nat} (hp : 2 ≤ p) {α : Type} [DecidableEq α] (a : α) (f : α → Fp p) :
    ∀ (L : List α), L.Nodup → a ∈ L →
      fProdList hp (L.map f) = fMul (f a) (fProdList hp ((L.erase a).map f))
  | [], _, hm => absurd hm (by simp)
  | x :: xs, hnd, hm => by
    have hnd' := List.nodup_cons.mp hnd
    by_cases hxa : x = a
    · subst hxa; simp [List.erase_cons_head, fProdList]
    · have ha' : a ∈ xs := by
        cases List.mem_cons.mp hm with
        | inl h => exact absurd h.symm hxa
        | inr h => exact h
      have hbeq : (x == a) = false := beq_eq_false_iff_ne.mpr hxa
      rw [List.erase_cons_tail (by simp [hbeq])]
      simp only [List.map_cons, fProdList]
      rw [fProdList_erase hp a f xs hnd'.2 ha', ← fMul_assoc, fMul_comm (f x) (f a), fMul_assoc]

theorem fProdList_perm {p : Nat} (hp : 2 ≤ p) {α : Type} [DecidableEq α] :
    ∀ (L1 L2 : List α), L1.Nodup → L2.Nodup → (∀ x, x ∈ L1 ↔ x ∈ L2) →
      ∀ f : α → Fp p, fProdList hp (L1.map f) = fProdList hp (L2.map f)
  | [], L2, _, _, hiff, _ => by
    cases L2 with
    | nil => rfl
    | cons y _ => exact absurd ((hiff y).mpr (List.mem_cons_self ..)) (by simp)
  | a :: as, L2, hnd1, hnd2, hiff, f => by
    have hnd1' := List.nodup_cons.mp hnd1
    have ha2 : a ∈ L2 := (hiff a).mp (List.mem_cons_self ..)
    have hiff' : ∀ x, x ∈ as ↔ x ∈ L2.erase a := fun x => by
      constructor
      · intro hx
        have hne : x ≠ a := fun he => hnd1'.1 (he ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr ((hiff x).mp (List.mem_cons_of_mem a hx))
      · intro hx
        have hne : x ≠ a := fun he => by
          subst he; exact (List.Nodup.mem_erase_iff hnd2).mp hx |>.1 rfl
        cases List.mem_cons.mp ((hiff x).mpr (List.mem_of_mem_erase hx)) with
        | inl he => exact absurd he hne
        | inr hm => exact hm
    rw [fProdList_erase hp a f L2 hnd2 ha2, List.map_cons, fProdList,
        fProdList_perm hp as (L2.erase a) hnd1'.2 (hnd2.erase a) hiff' f]

theorem fProdList_mul_const {p : Nat} (hp : 2 ≤ p) {α : Type} (c : Fp p) (L : List α) (f : α → Fp p) :
    fProdList hp (L.map (fun x => fMul c (f x))) = fMul (fPow hp c L.length) (fProdList hp (L.map f)) := by
  induction L with
  | nil => exact (fOne_mul hp _).symm
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, fProdList, ih]
    rw [fPow_succ, ← fMul_assoc, fMul_assoc c (f x), fMul_comm (f x) (fPow hp c xs.length), ← fMul_assoc, fMul_assoc]

theorem fProdList_ne_zero {p : Nat} (hp : IsPrime p) {L : List (Fp p)}
    (h : ∀ x ∈ L, x ≠ fZero (prime_pos hp)) :
    fProdList (prime_ge_two hp) L ≠ fZero (prime_pos hp) := by
  induction L with
  | nil =>
    intro heq
    have hv : (1 : Nat) = 0 := congrArg Fin.val heq
    omega
  | cons x xs ih =>
    simp only [fProdList]
    intro heq
    cases (fp_mul_eq_zero_iff hp x _).mp heq with
    | inl hx => exact h x (List.mem_cons_self ..) hx
    | inr hxs => exact ih (fun y hy => h y (List.mem_cons_of_mem x hy)) hxs

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {L : List α} (hnd : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd'.2⟩
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    exact hnd'.1 (hinj y x hyx ▸ hy)

/-- **Fermat's Little Theorem (`fp_pow_pred_eq_one`):**
    For EVERY prime `p` and EVERY nonzero `a ∈ 𝔽_p`: `a^(p - 1) = 1`! -/
theorem fp_pow_pred_eq_one {p : Nat} (hp : IsPrime p) {a : Fp p} (ha : a ≠ fZero (prime_pos hp)) :
    fPow (prime_ge_two hp) a (p - 1) = fOne (prime_ge_two hp) := by
  let nz : List (Fp p) := (List.finRange p).filter (fun x => x != fZero (prime_pos hp))
  have hnz_nd : nz.Nodup := (List.nodup_finRange p).filter _
  have hnz_mem : ∀ x : Fp p, x ∈ nz ↔ x ≠ fZero (prime_pos hp) := fun x => by
    simp only [nz, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne]
  have hnz_len : nz.length = p - 1 := by
    have hpart : ∀ (L : List (Fp p)), L.Nodup → fZero (prime_pos hp) ∈ L →
        (L.filter (fun x => x != fZero (prime_pos hp))).length + 1 = L.length := by
      intro L hnd hm; induction L with
      | nil => simp at hm
      | cons x xs ih =>
        have hnd' := List.nodup_cons.mp hnd
        simp only [List.filter_cons, List.length_cons]
        by_cases hx : x = fZero (prime_pos hp)
        · subst hx
          have hall : xs.filter (fun y => y != fZero (prime_pos hp)) = xs := by
            apply List.filter_eq_self.mpr; intro y hy
            exact bne_iff_ne.mpr (fun he => hnd'.1 (he ▸ hy))
          simp [hall]
        · have hm' : fZero (prime_pos hp) ∈ xs := by
            cases List.mem_cons.mp hm with
            | inl h => exact absurd h.symm hx
            | inr h => exact h
          have hb : (x != fZero (prime_pos hp)) = true := bne_iff_ne.mpr hx
          simp only [hb, ↓reduceIte, List.length_cons]
          have := ih hnd'.2 hm'; omega
    have h := hpart (List.finRange p) (List.nodup_finRange p) (List.mem_finRange _)
    rw [List.length_finRange] at h
    change nz.length + 1 = p at h; omega
  -- Multiplication by `a` is an injective map on `nz`, hence a permutation of `nz`!
  let nz' : List (Fp p) := nz.map (fMul a)
  have hnz'_nd : nz'.Nodup := nodup_map_inj (fun x y h => fp_mul_left_cancel hp ha h) hnz_nd
  have hnz'_sub : ∀ y ∈ nz', y ∈ nz := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [hnz_mem]; intro h0
    cases (fp_mul_eq_zero_iff hp a x).mp h0 with
    | inl h1 => exact ha h1
    | inr h2 => exact (hnz_mem x).mp hx h2
  -- A `Nodup` list of the same length contained in `nz` has identical membership (pigeonhole):
  have hnz'_iff : ∀ y, y ∈ nz ↔ y ∈ nz' := by
    have hpig : ∀ {α : Type} [DecidableEq α] (L1 L2 : List α),
        L1.Nodup → L2.Nodup → L1.length = L2.length → (∀ x ∈ L2, x ∈ L1) → ∀ x, x ∈ L1 ↔ x ∈ L2 := by
      intro α _ L1; induction L1 with
      | nil =>
        intro L2 _ _ hlen _ x
        cases L2 with | nil => simp | cons _ _ => simp at hlen
      | cons z zs ih =>
        intro L2 hnd1 hnd2 hlen hsub
        have hnd1' := List.nodup_cons.mp hnd1
        have hz2 : z ∈ L2 := by
          by_cases hm : z ∈ L2
          · exact hm
          · exfalso
            have hsub' : ∀ x ∈ L2, x ∈ zs := fun x hx => by
              cases List.mem_cons.mp (hsub x hx) with
              | inl he => exact absurd (he ▸ hx) hm
              | inr hzs => exact hzs
            have hle : ∀ (A B : List α), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
              intro A; induction A with
              | nil => intro _ _ _; exact Nat.zero_le _
              | cons u us ihu =>
                intro B hndA hsubA
                have hndA' := List.nodup_cons.mp hndA
                have huB := hsubA u (List.mem_cons_self ..)
                have hle' := ihu (B.erase u) hndA'.2 (fun y hy =>
                  (List.mem_erase_of_ne (fun he : y = u => hndA'.1 (he ▸ hy))).mpr (hsubA y (List.mem_cons_of_mem u hy)))
                have := List.length_erase_of_mem huB
                have := List.length_pos_of_mem huB
                simp only [List.length_cons]; omega
            have := hle L2 zs hnd2 hsub'
            simp only [List.length_cons] at hlen; omega
        have hlen' : zs.length = (L2.erase z).length := by
          have := List.length_erase_of_mem hz2
          have := List.length_pos_of_mem hz2
          simp only [List.length_cons] at hlen; omega
        have hsub' : ∀ x ∈ L2.erase z, x ∈ zs := fun x hx => by
          have hne : x ≠ z := fun he => by subst he; exact (List.Nodup.mem_erase_iff hnd2).mp hx |>.1 rfl
          cases List.mem_cons.mp (hsub x (List.mem_of_mem_erase hx)) with
          | inl he => exact absurd he hne
          | inr hzs => exact hzs
        have hrec := ih (L2.erase z) hnd1'.2 (hnd2.erase z) hlen' hsub'
        intro x
        by_cases hxz : x = z
        · subst hxz; simp [hz2]
        · simp only [List.mem_cons, hxz, false_or, hrec x, List.mem_erase_of_ne hxz]
    exact hpig nz nz' hnz_nd hnz'_nd (by dsimp only [nz']; rw [List.length_map]) hnz'_sub
  have hprod_eq := fProdList_perm (prime_ge_two hp) nz nz' hnz_nd hnz'_nd hnz'_iff id
  simp only [List.map_id] at hprod_eq
  dsimp only [nz'] at hprod_eq
  have hmul_eq : fProdList (prime_ge_two hp) (nz.map (fun x => fMul a x)) =
                 fMul (fPow (prime_ge_two hp) a nz.length) (fProdList (prime_ge_two hp) nz) := by
    have h := fProdList_mul_const (prime_ge_two hp) a nz id
    simpa [List.map_id] using h
  rw [hmul_eq, hnz_len] at hprod_eq
  have hPnz : fProdList (prime_ge_two hp) nz ≠ fZero (prime_pos hp) :=
    fProdList_ne_zero hp (fun x hx => (hnz_mem x).mp hx)
  have h1 : fMul (fProdList (prime_ge_two hp) nz) (fOne (prime_ge_two hp)) =
            fMul (fProdList (prime_ge_two hp) nz) (fPow (prime_ge_two hp) a (p - 1)) := by
    rw [fMul_one (prime_ge_two hp), fMul_comm]; exact hprod_eq
  exact (fp_mul_left_cancel hp hPnz h1).symm

theorem fp_mul_inv_self {p : Nat} (hp : IsPrime p) {a : Fp p} (ha : a ≠ fZero (prime_pos hp)) :
    fMul a (fInv (prime_ge_two hp) a) = fOne (prime_ge_two hp) := by
  unfold fInv
  have h1 : fMul a (fPow (prime_ge_two hp) a (p - 2)) = fPow (prime_ge_two hp) a (p - 1) := by
    have heq : p - 1 = (p - 2) + 1 := by have := hp.1; omega
    rw [heq]; rfl
  rw [h1]
  exact fp_pow_pred_eq_one hp ha

/-! ### Part 2: Polynomial Ring `𝔽_p[x]`, Exact Hasse Derivatives `D^{(t)}`, & Root-Multiplicity Bound -/

/-- A polynomial over `𝔽_p` is represented as `Nat → Fp p` (coefficient of `x^i`). -/
abbrev Poly (p : Nat) := Nat → Fp p

def DegLe {p : Nat} (hp : 0 < p) (P : Poly p) (d : Nat) : Prop :=
  ∀ i : Nat, d < i → P i = fZero hp

def pZero {p : Nat} (hp : 0 < p) : Poly p := fun _ => fZero hp
def pAdd {p : Nat} (P Q : Poly p) : Poly p := fun i => fAdd (P i) (Q i)
def pSub {p : Nat} (P Q : Poly p) : Poly p := fun i => fSub (P i) (Q i)
def pScale {p : Nat} (c : Fp p) (P : Poly p) : Poly p := fun i => fMul c (P i)

/-- Multiply `P(x)` by `(x - a)`: `(x - a) · P(x)`. -/
def pMulLinear {p : Nat} (a : Fp p) (P : Poly p) : Poly p
  | 0     => fNeg (fMul a (P 0))
  | i + 1 => fSub (P i) (fMul a (P (i + 1)))

/-- Evaluate `P(x)` summing terms `0 .. d`. -/
def pEval {p : Nat} (hp : 2 ≤ p) (d : Nat) (P : Poly p) (x : Fp p) : Fp p :=
  fSumList (by omega) ((List.finRange (d + 1)).map (fun i => fMul (P i.val) (fPow hp x i.val)))

theorem pEval_congr_deg {p : Nat} (hp : 2 ≤ p) {P : Poly p} {d1 d2 : Nat}
    (h12 : d1 ≤ d2) (hdeg : DegLe (by omega) P d1) (x : Fp p) :
    pEval hp d2 P x = pEval hp d1 P x := by
  have hp0 : 0 < p := by omega
  induction d2 with
  | zero =>
    have : d1 = 0 := by omega
    subst this; rfl
  | succ d2 ih =>
    by_cases heq : d1 = d2 + 1
    · subst heq; rfl
    · have hle : d1 ≤ d2 := by omega
      have hlast : P (d2 + 1) = fZero hp0 := hdeg (d2 + 1) (by omega)
      unfold pEval
      rw [List.finRange_succ_last, List.map_append, List.map_singleton,
          fSumList_append, List.map_map]
      have htail : fSumList hp0 [fMul (P (Fin.last (d2 + 1)).val) (fPow hp x (Fin.last (d2 + 1)).val)] = fZero hp0 := by
        change fAdd (fMul (P (d2 + 1)) (fPow hp x (d2 + 1))) (fZero hp0) = fZero hp0
        rw [hlast, fZero_mul hp0, fAdd_zero hp0]
      have hcast : (List.finRange (d2 + 1)).map ((fun i : Fin (d2 + 2) => fMul (P i.val) (fPow hp x i.val)) ∘ Fin.castSucc) =
                   (List.finRange (d2 + 1)).map (fun i : Fin (d2 + 1) => fMul (P i.val) (fPow hp x i.val)) := rfl
      rw [hcast, htail, fAdd_zero hp0]
      exact ih hle hdeg

theorem pEval_add {p : Nat} (hp : 2 ≤ p) (d : Nat) (P Q : Poly p) (x : Fp p) :
    pEval hp d (pAdd P Q) x = fAdd (pEval hp d P x) (pEval hp d Q x) := by
  unfold pEval pAdd
  have h1 : (List.finRange (d + 1)).map (fun i => fMul (fAdd (P i.val) (Q i.val)) (fPow hp x i.val)) =
            (List.finRange (d + 1)).map (fun i => fAdd (fMul (P i.val) (fPow hp x i.val)) (fMul (Q i.val) (fPow hp x i.val))) :=
    List.map_congr_left (fun i _ => fAdd_mul ..)
  rw [h1, fSumList_map_add]

theorem pEval_scale {p : Nat} (hp : 2 ≤ p) (d : Nat) (c : Fp p) (P : Poly p) (x : Fp p) :
    pEval hp d (pScale c P) x = fMul c (pEval hp d P x) := by
  unfold pEval pScale
  have h1 : (List.finRange (d + 1)).map (fun i => fMul (fMul c (P i.val)) (fPow hp x i.val)) =
            (List.finRange (d + 1)).map (fun i => fMul c (fMul (P i.val) (fPow hp x i.val))) :=
    List.map_congr_left (fun i _ => fMul_assoc ..)
  rw [h1, fSumList_mul_left]

theorem pEval_mulLinear {p : Nat} (hp : 2 ≤ p) (d : Nat) (a : Fp p) (P : Poly p)
    (hdeg : DegLe (by omega) P d) (x : Fp p) :
    pEval hp (d + 1) (pMulLinear a P) x = fMul (fSub x a) (pEval hp d P x) := by
  have hp0 : 0 < p := by omega
  have hP_top : P (d + 1) = fZero hp0 := hdeg (d + 1) (Nat.lt_succ_self d)
  have h1 : pEval hp (d + 1) (pMulLinear a P) x =
      fSub (fMul x (pEval hp d P x)) (fMul a (pEval hp d P x)) := by
    unfold pEval
    rw [List.finRange_succ, List.map_cons, fSumList, List.map_map]
    have h0 : fMul (pMulLinear a P (0 : Fin (d + 2)).val) (fPow hp x (0 : Fin (d + 2)).val) =
              fNeg (fMul a (fMul (P 0) (fPow hp x 0))) := by
      change fMul (pMulLinear a P 0) (fPow hp x 0) = _
      dsimp only [pMulLinear]; rw [fPow_zero, fMul_one hp, fMul_one hp]
    have hrest : (List.finRange (d + 1)).map ((fun i : Fin (d + 2) => fMul (pMulLinear a P i.val) (fPow hp x i.val)) ∘ Fin.succ) =
                 (List.finRange (d + 1)).map (fun i : Fin (d + 1) =>
                   fAdd (fMul x (fMul (P i.val) (fPow hp x i.val)))
                        (fNeg (fMul a (fMul (P (i.val + 1)) (fPow hp x (i.val + 1)))))) := by
      apply List.map_congr_left; intro i _
      dsimp only [Function.comp_def, Fin.succ, pMulLinear]
      rw [fSub_mul hp0]
      unfold fSub; congr 1
      · rw [fPow_succ, ← fMul_assoc, fMul_comm (P i.val) x, fMul_assoc]
      · rw [fMul_assoc]
    rw [h0, hrest, fSumList_map_add hp0, fSumList_mul_left hp0]
    have htail : fAdd (fNeg (fMul a (fMul (P 0) (fPow hp x 0))))
                      (fSumList hp0 ((List.finRange (d + 1)).map (fun i : Fin (d + 1) =>
                        fNeg (fMul a (fMul (P (i.val + 1)) (fPow hp x (i.val + 1))))))) =
                 fNeg (fMul a (fSumList hp0 ((List.finRange (d + 1)).map (fun i : Fin (d + 1) =>
                   fMul (P i.val) (fPow hp x i.val))))) := by
      have hneg_sum : ∀ {α : Type} (L : List α) (g : α → Fp p),
          fSumList hp0 (L.map (fun y => fNeg (g y))) = fNeg (fSumList hp0 (L.map g)) := by
        intro α L g; induction L with
        | nil => exact (fNeg_zero hp0).symm
        | cons y ys ih => simp only [List.map_cons, fSumList, ih, fNeg_add hp0]
      rw [hneg_sum, ← fNeg_add hp0, fSumList_mul_left hp0, ← fMul_add]
      congr 2
      have hstep : fAdd (fMul (P 0) (fPow hp x 0))
                        (fSumList hp0 ((List.finRange (d + 1)).map (fun i : Fin (d + 1) =>
                          fMul (P (i.val + 1)) (fPow hp x (i.val + 1))))) =
                   fSumList hp0 ((List.finRange (d + 2)).map (fun i : Fin (d + 2) =>
                     fMul (P i.val) (fPow hp x i.val))) := by
        symm; rw [List.finRange_succ, List.map_cons, fSumList, List.map_map]; rfl
      rw [hstep, List.finRange_succ_last, List.map_append, List.map_singleton,
          fSumList_append, List.map_map]
      have hz : fSumList hp0 [fMul (P (Fin.last (d + 1)).val) (fPow hp x (Fin.last (d + 1)).val)] = fZero hp0 := by
        change fAdd (fMul (P (d + 1)) (fPow hp x (d + 1))) (fZero hp0) = fZero hp0
        rw [hP_top, fZero_mul hp0, fAdd_zero hp0]
      rw [hz, fAdd_zero hp0]; rfl
    rw [← fAdd_assoc, fAdd_comm (fNeg (fMul a (fMul (P 0) (fPow hp x 0)))), fAdd_assoc, htail]
    rfl
  rw [h1, fSub_mul hp0]

/-- Top-down synthetic division `q_i = ∑_{j=i+1}^{d+1} P_j · a^{j - i - 1}`! -/
def pQuotLinear {p : Nat} (hp : 2 ≤ p) (d : Nat) (P : Poly p) (a : Fp p) : Poly p :=
  fun i =>
    if i ≤ d then
      fSumList (by omega) ((List.finRange (d + 1 - i)).map (fun k =>
        fMul (P (i + 1 + k.val)) (fPow hp a k.val)))
    else fZero (by omega)

theorem pQuotLinear_degLe {p : Nat} (hp : 2 ≤ p) (d : Nat) (P : Poly p) (a : Fp p) :
    DegLe (by omega) (pQuotLinear hp d P a) d := by
  intro i hi
  unfold pQuotLinear
  have hnot : ¬ (i ≤ d) := by omega
  simp [hnot]

theorem pQuotLinear_mul {p : Nat} (hp : 2 ≤ p) (d : Nat) (P : Poly p) (a : Fp p)
    (hdeg : DegLe (by omega) P (d + 1)) (hroot : pEval hp (d + 1) P a = fZero (by omega)) :
    pMulLinear a (pQuotLinear hp d P a) = P := by
  have hp0 : 0 < p := by omega
  let Q := pQuotLinear hp d P a
  have hshift : ∀ m : Nat, m ≤ d →
      fSub (Q m) (fMul a (Q (m + 1))) = P (m + 1) := by
    intro m hm
    by_cases hmd : m = d
    · subst hmd
      have hQ1 : Q (m + 1) = fZero hp0 := pQuotLinear_degLe hp m P a (m + 1) (Nat.lt_succ_self m)
      rw [hQ1, fMul_zero hp0]
      have hsub0 : fSub (Q m) (fZero hp0) = Q m := by
        unfold fSub; rw [fNeg_zero hp0, fAdd_zero hp0]
      rw [hsub0]
      dsimp only [Q, pQuotLinear]
      have hle : m ≤ m := Nat.le_refl m
      have h1 : m + 1 - m = 1 := by omega
      simp only [hle, ↓reduceIte]
      have hrew1 : ∀ (n1 n2 : Nat) (h : n1 = n2) (f1 : Fin n1 → Fp p) (f2 : Fin n2 → Fp p),
          (∀ x : Fin n1, f1 x = f2 ⟨x.val, h ▸ x.isLt⟩) →
          fSumList hp0 ((List.finRange n1).map f1) = fSumList hp0 ((List.finRange n2).map f2) := by
        intro n1 n2 h; subst h; intro f1 f2 heq; congr 1; exact List.map_congr_left (fun x _ => heq x)
      rw [hrew1 _ _ h1 _ (fun k => fMul (P (m + 1 + k.val)) (fPow hp a k.val)) (fun _ => rfl)]
      have hfr : List.finRange 1 = [⟨0, Nat.zero_lt_one⟩] := rfl
      rw [hfr]; simp only [List.map_cons, List.map_nil, fSumList, Nat.add_zero, fPow_zero,
                           fMul_one hp, fAdd_zero hp0]
    · have hle1 : m ≤ d := hm
      have hle2 : m + 1 ≤ d := by omega
      dsimp only [Q, pQuotLinear]
      simp only [hle1, hle2, ↓reduceIte]
      have hlen : d + 1 - m = (d + 1 - (m + 1)) + 1 := by omega
      have hrew : ∀ (n1 n2 : Nat) (h : n1 = n2) (f1 : Fin n1 → Fp p) (f2 : Fin n2 → Fp p),
          (∀ x : Fin n1, f1 x = f2 ⟨x.val, h ▸ x.isLt⟩) →
          fSumList hp0 ((List.finRange n1).map f1) = fSumList hp0 ((List.finRange n2).map f2) := by
        intro n1 n2 h; subst h; intro f1 f2 heq; congr 1; exact List.map_congr_left (fun x _ => heq x)
      rw [hrew _ _ hlen _ (fun k => fMul (P (m + 1 + k.val)) (fPow hp a k.val)) (fun _ => rfl)]
      rw [List.finRange_succ, List.map_cons, fSumList, List.map_map]
      have hhead : fMul (P (m + 1 + (0 : Fin ((d + 1 - (m + 1)) + 1)).val))
                        (fPow hp a (0 : Fin ((d + 1 - (m + 1)) + 1)).val) = P (m + 1) := by
        change fMul (P (m + 1 + 0)) (fPow hp a 0) = P (m + 1)
        rw [Nat.add_zero, fPow_zero]; exact fMul_one hp _
      have htail : fSumList hp0 ((List.finRange (d + 1 - (m + 1))).map
                    ((fun k : Fin ((d + 1 - (m + 1)) + 1) => fMul (P (m + 1 + k.val)) (fPow hp a k.val)) ∘ Fin.succ)) =
                   fMul a (fSumList hp0 ((List.finRange (d + 1 - (m + 1))).map
                    (fun k => fMul (P (m + 1 + 1 + k.val)) (fPow hp a k.val)))) := by
        rw [← fSumList_mul_left hp0]
        congr 1; apply List.map_congr_left; intro k _
        dsimp only [Function.comp_def, Fin.succ]
        have hidx : m + 1 + (k.val + 1) = m + 1 + 1 + k.val := by omega
        rw [hidx, fPow_succ, ← fMul_assoc, fMul_comm (P _) a, fMul_assoc]
      rw [hhead, htail]
      unfold fSub; rw [fAdd_assoc, fAdd_neg hp0, fAdd_zero hp0]
  funext i
  cases i with
  | zero =>
    dsimp only [pMulLinear]
    have heval : fAdd (P 0) (fMul a (Q 0)) = pEval hp (d + 1) P a := by
      unfold pEval
      rw [List.finRange_succ, List.map_cons, fSumList, List.map_map]
      congr 1
      · change P 0 = fMul (P 0) (fPow hp a 0); rw [fPow_zero, fMul_one hp]
      · dsimp only [Q, pQuotLinear]
        have h0 : 0 ≤ d := Nat.zero_le d
        simp only [h0, ↓reduceIte]
        have hrew1 : ∀ (n1 n2 : Nat) (h : n1 = n2) (f1 : Fin n1 → Fp p) (f2 : Fin n2 → Fp p),
            (∀ x : Fin n1, f1 x = f2 ⟨x.val, h ▸ x.isLt⟩) →
            fSumList hp0 ((List.finRange n1).map f1) = fSumList hp0 ((List.finRange n2).map f2) := by
          intro n1 n2 h; subst h; intro f1 f2 heq; congr 1; exact List.map_congr_left (fun x _ => heq x)
        rw [hrew1 _ _ (Nat.sub_zero (d + 1)) _ (fun k => fMul (P (0 + 1 + k.val)) (fPow hp a k.val)) (fun _ => rfl)]
        rw [← fSumList_mul_left hp0]
        congr 1; apply List.map_congr_left; intro k _
        dsimp only [Function.comp_def, Fin.succ]
        have hidx : 0 + 1 + k.val = k.val + 1 := by omega
        rw [hidx, fPow_succ, ← fMul_assoc, fMul_comm a (P _), fMul_assoc]
    rw [hroot] at heval
    have h2 := congrArg (fun x => fAdd x (fNeg (fMul a (Q 0)))) heval
    rw [fAdd_assoc, fAdd_neg hp0, fAdd_zero hp0, fZero_add hp0] at h2
    exact h2.symm
  | succ m =>
    dsimp only [pMulLinear]
    by_cases hm : m ≤ d
    · exact hshift m hm
    · have h1 : Q m = fZero hp0 := pQuotLinear_degLe hp d P a m (by omega)
      have h2 : Q (m + 1) = fZero hp0 := pQuotLinear_degLe hp d P a (m + 1) (by omega)
      have h3 : P (m + 1) = fZero hp0 := hdeg (m + 1) (by omega)
      change fSub (Q m) (fMul a (Q (m + 1))) = P (m + 1)
      rw [h1, h2, h3, fMul_zero hp0, fSub_self hp0]

/-- **Exact `t`-th Hasse Derivative `D^{(t)} P`** over `𝔽_p[x]`! -/
def hasse {p : Nat} (hp : 0 < p) (t : Nat) (P : Poly p) : Poly p :=
  fun i => fMul (fOfNat hp (binom (i + t) t)) (P (i + t))

theorem hasse_zero {p : Nat} (hp : 2 ≤ p) (P : Poly p) : hasse (by omega) 0 P = P := by
  funext i; unfold hasse
  rw [Nat.add_zero, binom_zero_right, fOfNat_one hp, fOne_mul hp]

theorem hasse_degLe {p : Nat} (hp : 0 < p) (t d : Nat) (P : Poly p) (hdeg : DegLe hp P d) :
    DegLe hp (hasse hp t P) d := by
  intro i hi; unfold hasse
  rw [hdeg (i + t) (by omega), fMul_zero hp]

theorem hasse_add {p : Nat} (hp : 0 < p) (t : Nat) (P Q : Poly p) :
    hasse hp t (pAdd P Q) = pAdd (hasse hp t P) (hasse hp t Q) := by
  funext i; unfold hasse pAdd; exact fMul_add ..

theorem hasse_scale {p : Nat} (hp : 0 < p) (t : Nat) (c : Fp p) (P : Poly p) :
    hasse hp t (pScale c P) = pScale c (hasse hp t P) := by
  funext i; unfold hasse pScale
  rw [← fMul_assoc, fMul_comm (fOfNat hp _) c, fMul_assoc]

/-- **Exact Hasse Leibniz Rule for `(x - a) · Q(x)`:**
    `D^{(t+1)}((x - a) · Q) = (x - a) · D^{(t+1)} Q + D^{(t)} Q`! -/
theorem hasse_mulLinear {p : Nat} (hp : 0 < p) (t : Nat) (a : Fp p) (Q : Poly p) :
    hasse hp (t + 1) (pMulLinear a Q) =
    pAdd (pMulLinear a (hasse hp (t + 1) Q)) (hasse hp t Q) := by
  funext i
  cases i with
  | zero =>
    unfold hasse pAdd
    simp only [Nat.zero_add]
    have h1 : pMulLinear a Q (t + 1) = fSub (Q t) (fMul a (Q (t + 1))) := rfl
    have h2 : pMulLinear a (fun i => fMul (fOfNat hp (binom (i + (t + 1)) (t + 1))) (Q (i + (t + 1)))) 0 =
              fNeg (fMul a (fMul (fOfNat hp (binom (0 + (t + 1)) (t + 1))) (Q (0 + (t + 1))))) := rfl
    rw [h1, h2, Nat.zero_add, binom_self, binom_self]
    rw [fMul_sub hp, ← fMul_assoc, fMul_comm (fOfNat hp 1) a, fMul_assoc]
    unfold fSub; exact fAdd_comm ..
  | succ i =>
    unfold hasse pAdd
    have hidx : i + 1 + (t + 1) = (i + (t + 1)) + 1 := by omega
    have hidx2 : i + 1 + t = i + (t + 1) := by omega
    have hpm : pMulLinear a Q (i + 1 + (t + 1)) = fSub (Q (i + (t + 1))) (fMul a (Q (i + 1 + (t + 1)))) := by
      rw [hidx]; rfl
    have hpascal : binom (i + 1 + (t + 1)) (t + 1) =
                   binom (i + (t + 1)) (t + 1) + binom (i + (t + 1)) t := by
      rw [hidx, binom_succ_succ, Nat.add_comm]
    have hch1 : binom (i + (t + 1)) t = binom (i + 1 + t) t := by rw [hidx2]
    rw [hpm, fMul_sub hp]
    have hterm1 : fMul (fOfNat hp (binom (i + 1 + (t + 1)) (t + 1))) (Q (i + (t + 1))) =
                  fAdd (fMul (fOfNat hp (binom (i + (t + 1)) (t + 1))) (Q (i + (t + 1))))
                       (fMul (fOfNat hp (binom (i + 1 + t) t)) (Q (i + 1 + t))) := by
      rw [hpascal, fOfNat_add hp, fAdd_mul, hch1, hidx2]
    have hterm2 : fMul (fOfNat hp (binom (i + 1 + (t + 1)) (t + 1))) (fMul a (Q (i + 1 + (t + 1)))) =
                  fMul a (fMul (fOfNat hp (binom (i + 1 + (t + 1)) (t + 1))) (Q (i + 1 + (t + 1)))) := by
      rw [← fMul_assoc, fMul_comm (fOfNat _ _) a, fMul_assoc]
    rw [hterm1, hterm2]
    dsimp only [pMulLinear]
    unfold fSub
    rw [fAdd_assoc, fAdd_comm (fMul (fOfNat hp (binom (i + 1 + t) t)) (Q (i + 1 + t))), ← fAdd_assoc]

/-- **CROWN ENGINE — ROOT-MULTIPLICITY BOUND OVER `𝔽_p[x]` (`poly_root_mult_le_deg`):**
    If `P : Poly p` has `DegLe P D`, is NONZERO (`∃ j ≤ D, P j ≠ 0`), and vanishes
    to order `r` (`∀ t < r, D^{(t)} P(b) = 0`) at EVERY point `b ∈ A` (`A.Nodup`),
    then `A.length * r ≤ D`! -/
theorem poly_root_mult_le_deg {p : Nat} (hp : IsPrime p) :
    ∀ (A : List (Fp p)), A.Nodup → ∀ (D r : Nat) (P : Poly p),
      DegLe (prime_pos hp) P D →
      (∃ j : Nat, j ≤ D ∧ P j ≠ fZero (prime_pos hp)) →
      (∀ b ∈ A, ∀ t : Nat, t < r → pEval (prime_ge_two hp) D (hasse (prime_pos hp) t P) b = fZero (prime_pos hp)) →
      A.length * r ≤ D
  | [], _, D, r, _, _, _, _ => by simp
  | b :: bs, hnd, D, r, P, hdeg, hnz, hvan => by
    have hnd' := List.nodup_cons.mp hnd
    -- Peel `r` factors of `(x - b)` off `P`, preserving vanishing order `r` on `bs`!
    have hpeel : ∀ (s : Nat) (D' : Nat) (Q : Poly p),
        DegLe (prime_pos hp) Q D' →
        (∃ j : Nat, j ≤ D' ∧ Q j ≠ fZero (prime_pos hp)) →
        (∀ t : Nat, t < s → pEval (prime_ge_two hp) D' (hasse (prime_pos hp) t Q) b = fZero (prime_pos hp)) →
        (∀ a ∈ bs, ∀ t : Nat, t < r → pEval (prime_ge_two hp) D' (hasse (prime_pos hp) t Q) a = fZero (prime_pos hp)) →
        s ≤ D' ∧ ∃ (Q' : Poly p),
          DegLe (prime_pos hp) Q' (D' - s) ∧
          (∃ j : Nat, j ≤ D' - s ∧ Q' j ≠ fZero (prime_pos hp)) ∧
          (∀ a ∈ bs, ∀ t : Nat, t < r → pEval (prime_ge_two hp) (D' - s) (hasse (prime_pos hp) t Q') a = fZero (prime_pos hp)) := by
      intro s; induction s with
      | zero =>
        intro D' Q hdegQ hnzQ _ hvanBs
        exact ⟨Nat.zero_le D', Q, by simpa using hdegQ, by simpa using hnzQ, by simpa using hvanBs⟩
      | succ s ihs =>
        intro D' Q hdegQ hnzQ hvanB hvanBs
        cases D' with
        | zero =>
          exfalso
          obtain ⟨j, hj, hQj⟩ := hnzQ
          have hj0 : j = 0 := by omega
          subst hj0
          have h0 := hvanB 0 (Nat.zero_lt_succ s)
          rw [hasse_zero (prime_ge_two hp)] at h0
          unfold pEval at h0
          have hfr : List.finRange 1 = [⟨0, Nat.zero_lt_one⟩] := rfl
          rw [hfr] at h0
          simp only [List.map_cons, List.map_nil, fSumList, fPow, fMul_one (prime_ge_two hp),
                     fAdd_zero (prime_pos hp)] at h0
          exact hQj h0
        | succ d' =>
          have hrootB : pEval (prime_ge_two hp) (d' + 1) Q b = fZero (prime_pos hp) := by
            have := hvanB 0 (Nat.zero_lt_succ s)
            rwa [hasse_zero (prime_ge_two hp)] at this
          let Q1 := pQuotLinear (prime_ge_two hp) d' Q b
          have hdeg1 : DegLe (prime_pos hp) Q1 d' := pQuotLinear_degLe (prime_ge_two hp) d' Q b
          have hmul1 : pMulLinear b Q1 = Q := pQuotLinear_mul (prime_ge_two hp) d' Q b hdegQ hrootB
          have hnz1 : ∃ j : Nat, j ≤ d' ∧ Q1 j ≠ fZero (prime_pos hp) := by
            apply Classical.byContradiction
            intro hno; obtain ⟨j, hj, hQj⟩ := hnzQ
            have hall0 : ∀ i : Nat, Q1 i = fZero (prime_pos hp) := fun i => by
              by_cases hi : i ≤ d'
              · apply Classical.byContradiction; intro hne; exact hno ⟨i, hi, hne⟩
              · exact hdeg1 i (by omega)
            have hQ0 : Q j = fZero (prime_pos hp) := by
              rw [← hmul1]
              cases j with
              | zero => dsimp only [pMulLinear]; rw [hall0 0, fMul_zero (prime_pos hp), fNeg_zero (prime_pos hp)]
              | succ m => dsimp only [pMulLinear]; rw [hall0 m, hall0 (m + 1), fMul_zero (prime_pos hp), fSub_self (prime_pos hp)]
            exact hQj hQ0
          have hvanB1 : ∀ t : Nat, t < s → pEval (prime_ge_two hp) d' (hasse (prime_pos hp) t Q1) b = fZero (prime_pos hp) := by
            intro t ht
            have h1 := hvanB (t + 1) (Nat.succ_lt_succ ht)
            rw [← hmul1, hasse_mulLinear (prime_pos hp) t b Q1, pEval_add (prime_ge_two hp)] at h1
            have hdegH1 : DegLe (prime_pos hp) (hasse (prime_pos hp) (t + 1) Q1) d' :=
              hasse_degLe (prime_pos hp) (t + 1) d' Q1 hdeg1
            have hdegH0 : DegLe (prime_pos hp) (hasse (prime_pos hp) t Q1) d' :=
              hasse_degLe (prime_pos hp) t d' Q1 hdeg1
            rw [pEval_mulLinear (prime_ge_two hp) d' b _ hdegH1 b, fSub_self (prime_pos hp),
                fZero_mul (prime_pos hp), fZero_add (prime_pos hp),
                pEval_congr_deg (prime_ge_two hp) (Nat.le_succ d') hdegH0 b] at h1
            exact h1
          have hvanBs1 : ∀ a ∈ bs, ∀ t : Nat, t < r → pEval (prime_ge_two hp) d' (hasse (prime_pos hp) t Q1) a = fZero (prime_pos hp) := by
            intro a ha
            have hab : fSub a b ≠ fZero (prime_pos hp) := fun he => by
              have := (fSub_eq_zero_iff (prime_pos hp) a b).mp he
              exact hnd'.1 (this ▸ ha)
            intro t; induction t with
            | zero =>
              intro h0
              have h1 := hvanBs a ha 0 h0
              rw [hasse_zero (prime_ge_two hp), ← hmul1,
                  pEval_mulLinear (prime_ge_two hp) d' b Q1 hdeg1 a] at h1
              rw [hasse_zero (prime_ge_two hp)]
              cases (fp_mul_eq_zero_iff hp _ _).mp h1 with
              | inl h => exact absurd h hab
              | inr h => exact h
            | succ t iht =>
              intro ht
              have hprev := iht (Nat.lt_of_succ_lt ht)
              have h1 := hvanBs a ha (t + 1) ht
              rw [← hmul1, hasse_mulLinear (prime_pos hp) t b Q1, pEval_add (prime_ge_two hp)] at h1
              have hdegH1 := hasse_degLe (prime_pos hp) (t + 1) d' Q1 hdeg1
              have hdegH0 := hasse_degLe (prime_pos hp) t d' Q1 hdeg1
              rw [pEval_mulLinear (prime_ge_two hp) d' b _ hdegH1 a,
                  pEval_congr_deg (prime_ge_two hp) (Nat.le_succ d') hdegH0 a,
                  hprev, fAdd_zero (prime_pos hp)] at h1
              cases (fp_mul_eq_zero_iff hp _ _).mp h1 with
              | inl h => exact absurd h hab
              | inr h => exact h
          obtain ⟨hs_le, Q', hdegQ', hnzQ', hvanBs'⟩ := ihs d' Q1 hdeg1 hnz1 hvanB1 hvanBs1
          have hsub_eq : d' + 1 - (s + 1) = d' - s := by omega
          refine ⟨by omega, Q', hsub_eq ▸ hdegQ', hsub_eq ▸ hnzQ', hsub_eq ▸ hvanBs'⟩
    obtain ⟨hr_le, Q', hdegQ', hnzQ', hvanBs'⟩ := hpeel r D P hdeg hnz
      (hvan b (List.mem_cons_self ..)) (fun a ha => hvan a (List.mem_cons_of_mem b ha))
    have ih := poly_root_mult_le_deg hp bs hnd'.2 (D - r) r Q' hdegQ' hnzQ' hvanBs'
    simp only [List.length_cons, Nat.succ_mul]
    omega

/-! ### Part 3: Binomial Expansion, Euler–Lagrange Moments, & Hanson–Petridis (2021) Theorem -/

/-- Exact polynomial `(x - a)^E` over `𝔽_p[x]`. -/
def pBinomPow {p : Nat} (hp : 2 ≤ p) (a : Fp p) (E : Nat) : Poly p :=
  fun i => if i ≤ E then fMul (fOfNat (by omega) (binom E i)) (fPow hp (fNeg a) (E - i)) else fZero (by omega)

theorem pBinomPow_degLe {p : Nat} (hp : 2 ≤ p) (a : Fp p) (E : Nat) :
    DegLe (by omega) (pBinomPow hp a E) E := by
  intro i hi; unfold pBinomPow
  have hnot : ¬ (i ≤ E) := by omega
  simp [hnot]

theorem pBinomPow_succ {p : Nat} (hp : 2 ≤ p) (a : Fp p) (E : Nat) :
    pBinomPow hp a (E + 1) = pMulLinear a (pBinomPow hp a E) := by
  have hp0 : 0 < p := by omega
  funext i
  cases i with
  | zero =>
    unfold pBinomPow pMulLinear
    have h0 : 0 ≤ E + 1 := Nat.zero_le _
    have h1 : 0 ≤ E := Nat.zero_le _
    simp only [h0, h1, ↓reduceIte, Nat.sub_zero, binom_zero_right, fOfNat_one hp, fOne_mul hp]
    rw [fPow_succ]
    exact fNeg_mul hp0 a _
  | succ m =>
    unfold pBinomPow pMulLinear
    by_cases h1 : m + 1 ≤ E + 1
    · have h2 : m ≤ E := by omega
      simp only [h1, h2, ↓reduceIte]
      by_cases h3 : m + 1 ≤ E
      · simp only [h3, ↓reduceIte]
        have hsub : E + 1 - (m + 1) = E - m := by omega
        have hsub2 : E - m = (E - (m + 1)) + 1 := by omega
        rw [hsub, binom_succ_succ E m, fOfNat_add hp0, fAdd_mul]
        unfold fSub; congr 1
        rw [hsub2, fPow_succ, fNeg_mul hp0, fMul_neg hp0, ← fMul_assoc, fMul_comm (fOfNat _ _) a, fMul_assoc]
      · have hmE : m = E := by omega
        subst hmE
        simp only [h3, ↓reduceIte, Nat.sub_self, binom_self, fPow_zero, fOfNat_one hp,
                   fMul_one hp, fMul_zero hp0]
        unfold fSub; rw [fNeg_zero hp0, fAdd_zero hp0]
    · have h2 : ¬ (m ≤ E) := by omega
      have h3 : ¬ (m + 1 ≤ E) := by omega
      simp only [h1, h2, h3, ↓reduceIte, fMul_zero hp0, fSub_self hp0]

theorem pBinomPow_eval {p : Nat} (hp : 2 ≤ p) (a : Fp p) (E : Nat) (x : Fp p) :
    pEval hp E (pBinomPow hp a E) x = fPow hp (fSub x a) E := by
  have hp0 : 0 < p := by omega
  induction E with
  | zero =>
    unfold pEval pBinomPow
    have hfr : List.finRange 1 = [⟨0, Nat.zero_lt_one⟩] := rfl
    rw [hfr]; simp only [List.map_cons, List.map_nil, fSumList, Nat.le_refl, ↓reduceIte,
                         binom_zero_right, Nat.sub_zero, fOfNat_one hp, fPow_zero,
                         fMul_one hp, fAdd_zero hp0]
  | succ E ih =>
    rw [pBinomPow_succ hp a E, pEval_mulLinear hp E a _ (pBinomPow_degLe hp a E) x, ih, fPow_succ]

/-- Exact combinatorial identity `choose (i + t) t * choose E (i + t) = choose E t * choose (E - t) i`. -/
theorem choose_mul_choose_eq {E t i : Nat} (h : i + t ≤ E) :
    binom (i + t) t * binom E (i + t) = binom E t * binom (E - t) i := by
  have hL : (binom (i + t) t * binom E (i + t)) * (fact t * fact i * fact (E - (i + t))) =
            fact E := by
    have e1 : (binom (i + t) t * binom E (i + t)) * (fact t * fact i * fact (E - (i + t))) =
              binom E (i + t) * (binom (i + t) t * fact t * fact (i + t - t)) * fact (E - (i + t)) := by
      rw [Nat.add_sub_cancel]; ac_rfl
    rw [e1, binom_mul_fact (i + t) t (Nat.le_add_left t i), binom_mul_fact E (i + t) h]
  have hR : (binom E t * binom (E - t) i) * (fact t * fact i * fact (E - (i + t))) =
            fact E := by
    have hsub : E - t - i = E - (i + t) := by omega
    have e1 : (binom E t * binom (E - t) i) * (fact t * fact i * fact (E - (i + t))) =
              binom E t * fact t * (binom (E - t) i * fact i * fact (E - t - i)) := by
      rw [hsub]; ac_rfl
    rw [e1, binom_mul_fact (E - t) i (by omega), binom_mul_fact E t (by omega)]
  have hpos : 0 < fact t * fact i * fact (E - (i + t)) :=
    Nat.mul_pos (Nat.mul_pos (fact_pos t) (fact_pos i)) (fact_pos _)
  exact Nat.eq_of_mul_eq_mul_right hpos (hL.trans hR.symm)

/-- **Exact Hasse Derivative of `(x - a)^E`:**
    `D^{(t)}((x - a)^E) = choose(E, t) · (x - a)^{E - t}` for `t ≤ E`! -/
theorem hasse_pBinomPow {p : Nat} (hp : 2 ≤ p) (a : Fp p) {E t : Nat} (htE : t ≤ E) :
    hasse (by omega) t (pBinomPow hp a E) =
    pScale (fOfNat (by omega) (binom E t)) (pBinomPow hp a (E - t)) := by
  have hp0 : 0 < p := by omega
  funext i; unfold hasse pScale pBinomPow
  by_cases hi : i ≤ E - t
  · have hit : i + t ≤ E := by omega
    have hsub : E - (i + t) = E - t - i := by omega
    simp only [hi, hit, ↓reduceIte, hsub]
    rw [← fMul_assoc, ← fMul_assoc, ← fOfNat_mul hp0, ← fOfNat_mul hp0,
        choose_mul_choose_eq hit]
  · have hnot : ¬ (i + t ≤ E) := by omega
    simp only [hi, hnot, ↓reduceIte, fMul_zero hp0]

/-- Prime non-vanishing of `choose(a + b, a) mod p` whenever `a + b < p`! -/
theorem prime_not_dvd_choose {p a b : Nat} (hp : IsPrime p) (hlt : a + b < p) :
    ¬ (p ∣ binom (a + b) a) := by
  intro hdvd
  have hfac : binom (a + b) a * fact a * fact b = fact (a + b) := by
    have h := binom_mul_fact (a + b) a (Nat.le_add_right a b)
    rwa [Nat.add_sub_cancel_left] at h
  have hdvd_fac : p ∣ fact (a + b) := by
    rw [← hfac]; exact Nat.dvd_trans hdvd (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))
  have hnot_fac : ∀ n : Nat, n < p → ¬ (p ∣ fact n) := by
    intro n; induction n with
    | zero => intro _; change ¬ (p ∣ 1); exact prime_not_dvd_of_lt hp Nat.zero_lt_one (by have := hp.1; omega)
    | succ n ih =>
      intro hn hd
      rw [fact_succ] at hd
      cases prime_dvd_mul hp hd with
      | inl h1 => exact prime_not_dvd_of_lt hp (Nat.zero_lt_succ n) hn h1
      | inr h2 => exact ih (by omega) h2
  exact hnot_fac (a + b) hlt hdvd_fac

/-- Explicit product polynomial `∏_{b ∈ L} (x - b)`! -/
def pProdLin {p : Nat} (hp : 2 ≤ p) : List (Fp p) → Poly p
  | []      => fun i => if i = 0 then fOne hp else fZero (by omega)
  | b :: bs => pMulLinear b (pProdLin hp bs)

theorem pProdLin_degLe {p : Nat} (hp : 2 ≤ p) (L : List (Fp p)) :
    DegLe (by omega) (pProdLin hp L) L.length := by
  induction L with
  | nil =>
    intro i hi; dsimp only [pProdLin]
    have hne : i ≠ 0 := by simp at hi; omega
    simp [hne]
  | cons b bs ih =>
    intro i hi; simp only [List.length_cons] at hi
    cases i with
    | zero => omega
    | succ m =>
      dsimp only [pProdLin, pMulLinear]
      rw [ih m (by omega), ih (m + 1) (by omega), fMul_zero (by omega), fSub_self (by omega)]

theorem pProdLin_lead {p : Nat} (hp : 2 ≤ p) (L : List (Fp p)) :
    pProdLin hp L L.length = fOne hp := by
  induction L with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, pProdLin, pMulLinear]
    rw [ih, pProdLin_degLe hp bs (bs.length + 1) (Nat.lt_succ_self _),
        fMul_zero (by omega)]
    unfold fSub; rw [fNeg_zero (by omega), fAdd_zero (by omega)]

theorem pProdLin_eval {p : Nat} (hp : 2 ≤ p) (L : List (Fp p)) (x : Fp p) :
    pEval hp L.length (pProdLin hp L) x = fProdList hp (L.map (fun b => fSub x b)) := by
  have hp0 : 0 < p := by omega
  induction L with
  | nil =>
    unfold pEval pProdLin
    simp only [List.length_nil]
    have hfr : List.finRange 1 = [⟨0, Nat.zero_lt_one⟩] := rfl
    rw [hfr]; simp only [List.map_cons, List.map_nil, fSumList, ↓reduceIte, fPow_zero,
                         fMul_one hp, fAdd_zero hp0, fProdList]
  | cons b bs ih =>
    change pEval hp (bs.length + 1) (pMulLinear b (pProdLin hp bs)) x =
           fMul (fSub x b) (fProdList hp (bs.map (fun c => fSub x c)))
    rw [pEval_mulLinear hp bs.length b _ (pProdLin_degLe hp bs) x, ih]

/-- Explicit Euler–Lagrange weights `c_a = (∏_{b ∈ A, b ≠ a} (a - b))⁻¹`! -/
def lagWeight {p : Nat} (hp : 2 ≤ p) (A : List (Fp p)) (a : Fp p) : Fp p :=
  fInv hp (fProdList hp ((A.erase a).map (fun b => fSub a b)))

/-- **EULER–LAGRANGE MOMENT IDENTITY (`lagrange_moment_sum`):**
    For EVERY prime `p`, EVERY nonempty `Nodup` list `A : List (Fp p)` (`k = A.length ≥ 1`),
    and EVERY `j < k`:
      `∑_{a ∈ A} c_a · a^j = (if j = k - 1 then 1 else 0)`! -/
theorem lagrange_moment_sum {p : Nat} (hp : IsPrime p) {A : List (Fp p)} (hnd : A.Nodup)
    (hpos : 0 < A.length) (j : Nat) (hj : j < A.length) :
    fSumList (prime_pos hp) (A.map (fun a => fMul (lagWeight (prime_ge_two hp) A a) (fPow (prime_ge_two hp) a j))) =
    if j = A.length - 1 then fOne (prime_ge_two hp) else fZero (prime_pos hp) := by
  let k := A.length
  let L : Poly p := fun i =>
    fSumList (prime_pos hp) (A.map (fun a =>
      fMul (fMul (lagWeight (prime_ge_two hp) A a) (fPow (prime_ge_two hp) a j))
           (pProdLin (prime_ge_two hp) (A.erase a) i)))
  let M : Poly p := fun i => if i = j then fOne (prime_ge_two hp) else fZero (prime_pos hp)
  let D : Poly p := pSub L M
  have hdegL : DegLe (prime_pos hp) L (k - 1) := by
    intro i hi; dsimp only [L]
    have h0 : A.map (fun a => fMul (fMul (lagWeight (prime_ge_two hp) A a) (fPow (prime_ge_two hp) a j))
                                   (pProdLin (prime_ge_two hp) (A.erase a) i)) =
              A.map (fun _ => fZero (prime_pos hp)) := by
      apply List.map_congr_left; intro a ha
      have hlen : (A.erase a).length = k - 1 := List.length_erase_of_mem ha
      rw [pProdLin_degLe (prime_ge_two hp) (A.erase a) i (by omega), fMul_zero (prime_pos hp)]
    rw [h0, fSumList_map_zero (prime_pos hp)]
  have hdegM : DegLe (prime_pos hp) M (k - 1) := by
    intro i hi; dsimp only [M]
    have hne : i ≠ j := by omega
    simp [hne]
  have hdegD : DegLe (prime_pos hp) D (k - 1) := by
    intro i hi; dsimp only [D, pSub]; rw [hdegL i hi, hdegM i hi, fSub_self (prime_pos hp)]
  -- Check `D(b) = 0` for every `b ∈ A`!
  have hvanD : ∀ b ∈ A, pEval (prime_ge_two hp) (k - 1) D b = fZero (prime_pos hp) := by
    intro b hb
    have hEvalL : pEval (prime_ge_two hp) (k - 1) L b = fPow (prime_ge_two hp) b j := by
      unfold pEval; dsimp only [L]
      have h1 : (List.finRange ((k - 1) + 1)).map (fun i =>
            fMul (fSumList (prime_pos hp) (A.map (fun a =>
              fMul (fMul (lagWeight (prime_ge_two hp) A a) (fPow (prime_ge_two hp) a j))
                   (pProdLin (prime_ge_two hp) (A.erase a) i.val)))) (fPow (prime_ge_two hp) b i.val)) =
          (List.finRange ((k - 1) + 1)).map (fun i =>
            fSumList (prime_pos hp) (A.map (fun a =>
              fMul (fMul (lagWeight (prime_ge_two hp) A a) (fPow (prime_ge_two hp) a j))
                   (fMul (pProdLin (prime_ge_two hp) (A.erase a) i.val) (fPow (prime_ge_two hp) b i.val))))) := by
        apply List.map_congr_left; intro i _
        rw [← fSumList_mul_right (prime_pos hp)]
        congr 1; exact List.map_congr_left (fun a _ => fMul_assoc ..)
      rw [h1, fSumList_swap (prime_pos hp)]
      have hsingle : A.map (fun a => fSumList (prime_pos hp) ((List.finRange ((k - 1) + 1)).map (fun i =>
              fMul (fMul (lagWeight (prime_ge_two hp) A a) (fPow (prime_ge_two hp) a j))
                   (fMul (pProdLin (prime_ge_two hp) (A.erase a) i.val) (fPow (prime_ge_two hp) b i.val))))) =
          A.map (fun a => if a = b then fPow (prime_ge_two hp) b j else fZero (prime_pos hp)) := by
        apply List.map_congr_left; intro a ha
        rw [fSumList_mul_left (prime_pos hp)]
        have hlen : (A.erase a).length = k - 1 := List.length_erase_of_mem ha
        have hpe : fSumList (prime_pos hp) ((List.finRange ((k - 1) + 1)).map (fun i =>
                     fMul (pProdLin (prime_ge_two hp) (A.erase a) i.val) (fPow (prime_ge_two hp) b i.val))) =
                   fProdList (prime_ge_two hp) ((A.erase a).map (fun c => fSub b c)) := by
          have h := pProdLin_eval (prime_ge_two hp) (A.erase a) b
          unfold pEval at h
          rw [hlen] at h; exact h
        rw [hpe]
        by_cases hab : a = b
        · subst hab; simp only [↓reduceIte]
          have hPnz : fProdList (prime_ge_two hp) ((A.erase a).map (fun c => fSub a c)) ≠ fZero (prime_pos hp) := by
            apply fProdList_ne_zero hp
            intro y hy; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
            intro h0
            have hac : a = c := (fSub_eq_zero_iff (prime_pos hp) a c).mp h0
            subst hac; exact (List.Nodup.mem_erase_iff hnd).mp hc |>.1 rfl
          unfold lagWeight
          rw [fMul_assoc, fMul_comm (fPow (prime_ge_two hp) a j), ← fMul_assoc,
              fMul_comm (fInv _ _), fp_mul_inv_self hp hPnz, fOne_mul (prime_ge_two hp)]
        · simp only [hab, ↓reduceIte]
          have hb_er : b ∈ A.erase a := (List.mem_erase_of_ne (Ne.symm hab)).mpr hb
          have hP0 : fProdList (prime_ge_two hp) ((A.erase a).map (fun c => fSub b c)) = fZero (prime_pos hp) := by
            rw [fProdList_erase (prime_ge_two hp) b (fun c => fSub b c) (A.erase a) (hnd.erase a) hb_er,
                fSub_self (prime_pos hp), fZero_mul (prime_pos hp)]
          rw [hP0, fMul_zero (prime_pos hp)]
      rw [hsingle, fSumList_single (prime_pos hp) hnd hb]
    have hEvalM : pEval (prime_ge_two hp) (k - 1) M b = fPow (prime_ge_two hp) b j := by
      unfold pEval; dsimp only [M]
      have hj_lt : j < (k - 1) + 1 := by omega
      have h1 : (List.finRange ((k - 1) + 1)).map (fun i =>
            fMul (if i.val = j then fOne (prime_ge_two hp) else fZero (prime_pos hp)) (fPow (prime_ge_two hp) b i.val)) =
          (List.finRange ((k - 1) + 1)).map (fun i =>
            if i = ⟨j, hj_lt⟩ then fPow (prime_ge_two hp) b j else fZero (prime_pos hp)) := by
        apply List.map_congr_left; intro i _
        by_cases h : i = ⟨j, hj_lt⟩
        · subst h; simp [fOne_mul (prime_ge_two hp)]
        · have hne : i.val ≠ j := fun hv => h (Fin.ext hv)
          simp [h, hne, fZero_mul (prime_pos hp)]
      rw [h1, fSumList_single (prime_pos hp) (List.nodup_finRange _) (List.mem_finRange _)]
    have hEvalD : pEval (prime_ge_two hp) (k - 1) D b =
                  fSub (pEval (prime_ge_two hp) (k - 1) L b) (pEval (prime_ge_two hp) (k - 1) M b) := by
      unfold pEval D pSub
      have hneg : ∀ (n : Nat) (f g : Fin n → Fp p),
          fSumList (prime_pos hp) ((List.finRange n).map (fun i => fMul (fSub (f i) (g i)) (fPow (prime_ge_two hp) b i.val))) =
          fSub (fSumList (prime_pos hp) ((List.finRange n).map (fun i => fMul (f i) (fPow (prime_ge_two hp) b i.val))))
               (fSumList (prime_pos hp) ((List.finRange n).map (fun i => fMul (g i) (fPow (prime_ge_two hp) b i.val)))) := by
        intro n f g
        have h1 : (List.finRange n).map (fun i => fMul (fSub (f i) (g i)) (fPow (prime_ge_two hp) b i.val)) =
                  (List.finRange n).map (fun i => fAdd (fMul (f i) (fPow (prime_ge_two hp) b i.val))
                                                       (fNeg (fMul (g i) (fPow (prime_ge_two hp) b i.val)))) :=
          List.map_congr_left (fun i _ => fSub_mul (prime_pos hp) ..)
        rw [h1, fSumList_map_add (prime_pos hp)]
        have hns : ∀ {α : Type} (Xs : List α) (h : α → Fp p),
            fSumList (prime_pos hp) (Xs.map (fun x => fNeg (h x))) = fNeg (fSumList (prime_pos hp) (Xs.map h)) := by
          intro α Xs h; induction Xs with
          | nil => exact (fNeg_zero (prime_pos hp)).symm
          | cons x xs ih => simp only [List.map_cons, fSumList, ih, fNeg_add (prime_pos hp)]
        rw [hns]; rfl
      exact hneg ((k - 1) + 1) (fun i => L i.val) (fun i => M i.val)
    rw [hEvalD, hEvalL, hEvalM, fSub_self (prime_pos hp)]
  -- Since `D` has degree `≤ k - 1` and vanishes on all `k` elements of `A`, `D(k - 1) = 0`, so `L(k - 1) = M(k - 1)`!
  have hD_top : D (k - 1) = fZero (prime_pos hp) := by
    apply Classical.byContradiction; intro hne
    have hle := poly_root_mult_le_deg hp A hnd (k - 1) 1 D hdegD ⟨k - 1, Nat.le_refl _, hne⟩
      (fun b hb t ht => by
        have ht0 : t = 0 := by omega
        subst ht0; rw [hasse_zero (prime_ge_two hp)]; exact hvanD b hb)
    dsimp only [k] at hle; omega
  have hLM : L (k - 1) = M (k - 1) := (fSub_eq_zero_iff (prime_pos hp) _ _).mp hD_top
  have hL_lead : L (k - 1) =
      fSumList (prime_pos hp) (A.map (fun a => fMul (lagWeight (prime_ge_two hp) A a) (fPow (prime_ge_two hp) a j))) := by
    dsimp only [L]; congr 1; apply List.map_congr_left; intro a ha
    have hlen : (A.erase a).length = k - 1 := List.length_erase_of_mem ha
    rw [← hlen, pProdLin_lead (prime_ge_two hp) (A.erase a), fMul_one (prime_ge_two hp)]
  rw [← hL_lead, hLM]
  dsimp only [M, k]
  by_cases he : j = A.length - 1
  · subst he; simp
  · have hne : A.length - 1 ≠ j := Ne.symm he; simp [he, hne]

/-- **Evaluation of `∑_{a ∈ A} c_a (b - a)^e` for `e ≤ k - 1`:**
    Equals `0` if `e < k - 1`, and `(-1)^{k-1}` if `e = k - 1`! -/
theorem lagrange_shift_pow_sum {p : Nat} (hp : IsPrime p) {A : List (Fp p)} (hnd : A.Nodup)
    (hpos : 0 < A.length) (b : Fp p) (e : Nat) (he : e < A.length) :
    fSumList (prime_pos hp) (A.map (fun a =>
      fMul (lagWeight (prime_ge_two hp) A a) (fPow (prime_ge_two hp) (fSub b a) e))) =
    if e = A.length - 1 then fPow (prime_ge_two hp) (fNeg (fOne (prime_ge_two hp))) (A.length - 1)
    else fZero (prime_pos hp) := by
  -- Expand `(b - a)^e = pEval e (pBinomPow b e) a`? Careful: `pBinomPow b e` evaluates to `(a - b)^e`!
  -- So `(b - a)^e = (-1)^e · (a - b)^e = (-1)^e · ∑_{j=0}^e choose(e, j) (-b)^{e - j} a^j`!
  have hneg1 : ∀ x : Fp p, fSub b x = fMul (fNeg (fOne (prime_ge_two hp))) (fSub x b) := fun x => by
    rw [fNeg_mul (prime_pos hp), fOne_mul (prime_ge_two hp)]
    unfold fSub; rw [fNeg_add (prime_pos hp), fAdd_comm]
    congr 1
    have hnn : fNeg (fNeg b) = b := by
      have h1 := fAdd_neg (prime_pos hp) (fNeg b)
      have h2 := congrArg (fun y => fAdd b y) h1
      rw [← fAdd_assoc, fAdd_neg (prime_pos hp), fZero_add (prime_pos hp), fAdd_zero (prime_pos hp)] at h2
      exact h2
    exact hnn.symm
  have hrew : A.map (fun a => fMul (lagWeight (prime_ge_two hp) A a) (fPow (prime_ge_two hp) (fSub b a) e)) =
              A.map (fun a => fMul (fPow (prime_ge_two hp) (fNeg (fOne (prime_ge_two hp))) e)
                (fSumList (prime_pos hp) ((List.finRange (e + 1)).map (fun j =>
                  fMul (pBinomPow (prime_ge_two hp) b e j.val)
                       (fMul (lagWeight (prime_ge_two hp) A a) (fPow (prime_ge_two hp) a j.val)))))) := by
    apply List.map_congr_left; intro a _
    rw [hneg1 a, fMul_pow (prime_ge_two hp), ← pBinomPow_eval (prime_ge_two hp) b e a]
    unfold pEval
    rw [← fMul_assoc, fMul_comm (lagWeight _ A a), fMul_assoc]
    congr 1
    rw [← fSumList_mul_left (prime_pos hp)]
    congr 1; apply List.map_congr_left; intro j _
    rw [← fMul_assoc, fMul_comm (lagWeight _ A a), fMul_assoc]
  rw [hrew, fSumList_mul_left (prime_pos hp), fSumList_swap (prime_pos hp)]
  have hinner : (List.finRange (e + 1)).map (fun j =>
        fSumList (prime_pos hp) (A.map (fun a =>
          fMul (pBinomPow (prime_ge_two hp) b e j.val)
               (fMul (lagWeight (prime_ge_two hp) A a) (fPow (prime_ge_two hp) a j.val))))) =
      (List.finRange (e + 1)).map (fun j =>
        fMul (pBinomPow (prime_ge_two hp) b e j.val)
             (if j.val = A.length - 1 then fOne (prime_ge_two hp) else fZero (prime_pos hp))) := by
    apply List.map_congr_left; intro j _
    rw [fSumList_mul_left (prime_pos hp), lagrange_moment_sum hp hnd hpos j.val (by have := j.isLt; omega)]
  rw [hinner]
  by_cases heq : e = A.length - 1
  · subst heq; simp only [↓reduceIte]
    have hsing : (List.finRange ((A.length - 1) + 1)).map (fun j =>
          fMul (pBinomPow (prime_ge_two hp) b (A.length - 1) j.val)
               (if j.val = A.length - 1 then fOne (prime_ge_two hp) else fZero (prime_pos hp))) =
        (List.finRange ((A.length - 1) + 1)).map (fun j =>
          if j = ⟨A.length - 1, Nat.lt_succ_self _⟩ then fOne (prime_ge_two hp) else fZero (prime_pos hp)) := by
      apply List.map_congr_left; intro j _
      by_cases hj : j = ⟨A.length - 1, Nat.lt_succ_self _⟩
      · subst hj; simp only [↓reduceIte, fMul_one (prime_ge_two hp)]
        unfold pBinomPow
        simp [binom_self, fOfNat_one (prime_ge_two hp), fPow_zero, fMul_one (prime_ge_two hp)]
      · have hne : j.val ≠ A.length - 1 := fun hv => hj (Fin.ext hv)
        simp [hj, hne, fMul_zero (prime_pos hp)]
    rw [hsing, fSumList_single (prime_pos hp) (List.nodup_finRange _) (List.mem_finRange _),
        fMul_one (prime_ge_two hp)]
  · simp only [heq, ↓reduceIte]
    have hall0 : (List.finRange (e + 1)).map (fun j =>
          fMul (pBinomPow (prime_ge_two hp) b e j.val)
               (if j.val = A.length - 1 then fOne (prime_ge_two hp) else fZero (prime_pos hp))) =
        (List.finRange (e + 1)).map (fun _ => fZero (prime_pos hp)) := by
      apply List.map_congr_left; intro j _
      have hne : j.val ≠ A.length - 1 := by have := j.isLt; omega
      simp [hne, fMul_zero (prime_pos hp)]
    rw [hall0, fSumList_map_zero (prime_pos hp), fMul_zero (prime_pos hp)]

/-- **Core Hanson–Petridis Stepanov Bound (`hanson_petridis_root_unity_core`):**
    For EVERY prime `p`, EVERY `1 ≤ m < p`, and EVERY `Nodup` list `A : List (Fp p)` of size `k`
    such that `m + k - 1 < p` and `∀ a ∈ A, ∀ b ∈ A, a ≠ b → (b - a)^m = 1`:
      `k · (k - 1) ≤ m`! -/
theorem hanson_petridis_root_unity_core {p m : Nat} (hp : IsPrime p) (hm1 : 1 ≤ m)
    {A : List (Fp p)} (hnd : A.Nodup) (hlt_p : m + A.length - 1 < p)
    (hcliq : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → fPow (prime_ge_two hp) (fSub b a) m = fOne (prime_ge_two hp)) :
    A.length * (A.length - 1) ≤ m := by
  let k := A.length
  by_cases hk2 : A.length < 2
  · have hzero : A.length * (A.length - 1) = 0 := by
      cases hk : A.length with
      | zero => rfl
      | succ k' => have hk0 : k' = 0 := by omega
                   rw [hk0]
    omega
  · have hk_ge2 : 2 ≤ k := by omega
    have hk_pos : 0 < k := by omega
    let E : Nat := m + (k - 1)
    have hE_lt : E < p := by dsimp only [E, k]; omega
    -- Construct the Stepanov polynomial `g(x) = ∑_{a ∈ A} c_a (x - a)^E - (-1)^{k-1}`!
    let c0 : Fp p := fPow (prime_ge_two hp) (fNeg (fOne (prime_ge_two hp))) (k - 1)
    let fP : Poly p := fun i =>
      fSumList (prime_pos hp) (A.map (fun a =>
        fMul (lagWeight (prime_ge_two hp) A a) (pBinomPow (prime_ge_two hp) a E i)))
    let gP : Poly p := fun i => if i = 0 then fSub (fP 0) c0 else fP i
    -- (1) Degree of `gP` is `≤ m` (all terms `i > m` vanish by Euler–Lagrange!):
    have hdegG : DegLe (prime_pos hp) gP m := by
      intro i hi
      have hi0 : i ≠ 0 := by omega
      dsimp only [gP]; simp only [hi0, ↓reduceIte]
      dsimp only [fP]
      by_cases hiE : i ≤ E
      · have hrew : A.map (fun a => fMul (lagWeight (prime_ge_two hp) A a) (pBinomPow (prime_ge_two hp) a E i)) =
                    A.map (fun a => fMul (fMul (fOfNat (prime_pos hp) (binom E i))
                                               (fPow (prime_ge_two hp) (fNeg (fOne (prime_ge_two hp))) (E - i)))
                                         (fMul (lagWeight (prime_ge_two hp) A a) (fPow (prime_ge_two hp) a (E - i)))) := by
          apply List.map_congr_left; intro a _
          unfold pBinomPow; simp only [hiE, ↓reduceIte]
          have hna : fNeg a = fMul (fNeg (fOne (prime_ge_two hp))) a := by
            rw [fNeg_mul (prime_pos hp), fOne_mul (prime_ge_two hp)]
          rw [hna, fMul_pow (prime_ge_two hp)]
          calc fMul (lagWeight (prime_ge_two hp) A a)
                    (fMul (fOfNat (prime_pos hp) (binom E i))
                          (fMul (fPow (prime_ge_two hp) (fNeg (fOne (prime_ge_two hp))) (E - i))
                                (fPow (prime_ge_two hp) a (E - i))))
              = fMul (fOfNat (prime_pos hp) (binom E i))
                     (fMul (lagWeight (prime_ge_two hp) A a)
                           (fMul (fPow (prime_ge_two hp) (fNeg (fOne (prime_ge_two hp))) (E - i))
                                 (fPow (prime_ge_two hp) a (E - i)))) := by
                  rw [← fMul_assoc, fMul_comm (lagWeight _ A a), fMul_assoc]
            _ = fMul (fOfNat (prime_pos hp) (binom E i))
                     (fMul (fPow (prime_ge_two hp) (fNeg (fOne (prime_ge_two hp))) (E - i))
                           (fMul (lagWeight (prime_ge_two hp) A a) (fPow (prime_ge_two hp) a (E - i)))) := by
                  congr 1; rw [← fMul_assoc, fMul_comm (lagWeight _ A a), fMul_assoc]
            _ = fMul (fMul (fOfNat (prime_pos hp) (binom E i))
                           (fPow (prime_ge_two hp) (fNeg (fOne (prime_ge_two hp))) (E - i)))
                     (fMul (lagWeight (prime_ge_two hp) A a) (fPow (prime_ge_two hp) a (E - i))) :=
                  (fMul_assoc ..).symm
        rw [hrew, fSumList_mul_left (prime_pos hp),
            lagrange_moment_sum hp hnd hk_pos (E - i) (by dsimp only [E, k]; omega)]
        have hne : E - i ≠ A.length - 1 := by dsimp only [E, k]; omega
        simp only [hne, ↓reduceIte, fMul_zero (prime_pos hp)]
      · have h0 : A.map (fun a => fMul (lagWeight (prime_ge_two hp) A a) (pBinomPow (prime_ge_two hp) a E i)) =
                  A.map (fun _ => fZero (prime_pos hp)) := by
          apply List.map_congr_left; intro a _
          rw [pBinomPow_degLe (prime_ge_two hp) a E i (by omega), fMul_zero (prime_pos hp)]
        rw [h0, fSumList_map_zero (prime_pos hp)]
    -- (2) Leading `x^m` coefficient `gP m` is NONZERO (`= ± choose(m + k - 1, k - 1) ≠ 0 mod p`)!
    have hnzG : gP m ≠ fZero (prime_pos hp) := by
      have hm0 : m ≠ 0 := by omega
      dsimp only [gP]; simp only [hm0, ↓reduceIte]; dsimp only [fP]
      have hmE : m ≤ E := by dsimp only [E]; omega
      have hsub : E - m = k - 1 := by dsimp only [E]; omega
      have hrew : A.map (fun a => fMul (lagWeight (prime_ge_two hp) A a) (pBinomPow (prime_ge_two hp) a E m)) =
                  A.map (fun a => fMul (fMul (fOfNat (prime_pos hp) (binom E m)) c0)
                                       (fMul (lagWeight (prime_ge_two hp) A a) (fPow (prime_ge_two hp) a (k - 1)))) := by
        apply List.map_congr_left; intro a _
        unfold pBinomPow; simp only [hmE, ↓reduceIte, hsub]
        have hna : fNeg a = fMul (fNeg (fOne (prime_ge_two hp))) a := by
          rw [fNeg_mul (prime_pos hp), fOne_mul (prime_ge_two hp)]
        rw [hna, fMul_pow (prime_ge_two hp)]
        dsimp only [c0]
        calc fMul (lagWeight (prime_ge_two hp) A a)
                  (fMul (fOfNat (prime_pos hp) (binom E m))
                        (fMul (fPow (prime_ge_two hp) (fNeg (fOne (prime_ge_two hp))) (k - 1))
                              (fPow (prime_ge_two hp) a (k - 1))))
            = fMul (fOfNat (prime_pos hp) (binom E m))
                   (fMul (lagWeight (prime_ge_two hp) A a)
                         (fMul (fPow (prime_ge_two hp) (fNeg (fOne (prime_ge_two hp))) (k - 1))
                               (fPow (prime_ge_two hp) a (k - 1)))) := by
                rw [← fMul_assoc, fMul_comm (lagWeight _ A a), fMul_assoc]
          _ = fMul (fOfNat (prime_pos hp) (binom E m))
                   (fMul (fPow (prime_ge_two hp) (fNeg (fOne (prime_ge_two hp))) (k - 1))
                         (fMul (lagWeight (prime_ge_two hp) A a) (fPow (prime_ge_two hp) a (k - 1)))) := by
                congr 1; rw [← fMul_assoc, fMul_comm (lagWeight _ A a), fMul_assoc]
          _ = fMul (fMul (fOfNat (prime_pos hp) (binom E m))
                         (fPow (prime_ge_two hp) (fNeg (fOne (prime_ge_two hp))) (k - 1)))
                   (fMul (lagWeight (prime_ge_two hp) A a) (fPow (prime_ge_two hp) a (k - 1))) :=
                (fMul_assoc ..).symm
      rw [hrew, fSumList_mul_left (prime_pos hp),
          lagrange_moment_sum hp hnd hk_pos (k - 1) (by dsimp only [k]; omega)]
      have hkk : k - 1 = A.length - 1 := rfl
      simp only [hkk, ↓reduceIte, fMul_one (prime_ge_two hp)]
      intro h0
      cases (fp_mul_eq_zero_iff hp _ _).mp h0 with
      | inl hch0 =>
        have hv : binom E m % p = 0 := congrArg Fin.val hch0
        have hdvd : p ∣ binom (m + (k - 1)) m := Nat.dvd_of_mod_eq_zero hv
        exact prime_not_dvd_choose hp (by dsimp only [E, k] at hE_lt; omega) hdvd
      | inr hc0 =>
        -- `(-1)^(k-1) ≠ 0` since `-1 ≠ 0`!
        have hneg1_nz : fNeg (fOne (prime_ge_two hp)) ≠ fZero (prime_pos hp) := fun hz => by
          have h1 := congrArg (fAdd (fOne (prime_ge_two hp))) hz
          rw [fAdd_neg (prime_pos hp), fAdd_zero (prime_pos hp)] at h1
          have hv : (0 : Nat) = 1 := congrArg Fin.val h1
          omega
        have hpow_nz : ∀ r : Nat, fPow (prime_ge_two hp) (fNeg (fOne (prime_ge_two hp))) r ≠ fZero (prime_pos hp) := by
          intro r; induction r with
          | zero => intro h; have : (1 : Nat) = 0 := congrArg Fin.val h; omega
          | succ r ihr =>
            unfold fPow; intro h
            cases (fp_mul_eq_zero_iff hp _ _).mp h with
            | inl h1 => exact hneg1_nz h1
            | inr h2 => exact ihr h2
        exact hpow_nz (k - 1) hc0
    -- (3) Every `b ∈ A` is a root of `gP` of multiplicity `≥ k - 1` (`∀ t < k - 1, D^{(t)} gP(b) = 0`)!
    have hvanG : ∀ b ∈ A, ∀ t : Nat, t < k - 1 →
        pEval (prime_ge_two hp) m (hasse (prime_pos hp) t gP) b = fZero (prime_pos hp) := by
      intro b hb t ht
      have htE : t ≤ E := by dsimp only [E]; omega
      -- Compute `pEval E (hasse t fP) b` directly!
      have hevalF : pEval (prime_ge_two hp) E (hasse (prime_pos hp) t fP) b =
                    if t = 0 then c0 else fZero (prime_pos hp) := by
        -- `hasse t fP = ∑_{a ∈ A} c_a · choose(E, t) · (x - a)^{E - t}`!
        have hH_eq : hasse (prime_pos hp) t fP = fun i =>
            fSumList (prime_pos hp) (A.map (fun a =>
              fMul (fMul (fOfNat (prime_pos hp) (binom E t)) (lagWeight (prime_ge_two hp) A a))
                   (pBinomPow (prime_ge_two hp) a (E - t) i))) := by
          funext i; unfold hasse; dsimp only [fP]
          rw [← fSumList_mul_left (prime_pos hp)]
          congr 1; apply List.map_congr_left; intro a _
          have hha := congrFun (hasse_pBinomPow (prime_ge_two hp) a htE) i
          unfold hasse pScale at hha
          rw [← fMul_assoc, fMul_comm (fOfNat _ _) (lagWeight _ A a), fMul_assoc, hha,
              ← fMul_assoc, fMul_comm (lagWeight _ A a), fMul_assoc]
        rw [hH_eq]
        unfold pEval
        have h1 : (List.finRange (E + 1)).map (fun i =>
              fMul (fSumList (prime_pos hp) (A.map (fun a =>
                fMul (fMul (fOfNat (prime_pos hp) (binom E t)) (lagWeight (prime_ge_two hp) A a))
                     (pBinomPow (prime_ge_two hp) a (E - t) i.val)))) (fPow (prime_ge_two hp) b i.val)) =
            (List.finRange (E + 1)).map (fun i =>
              fSumList (prime_pos hp) (A.map (fun a =>
                fMul (fMul (fOfNat (prime_pos hp) (binom E t)) (lagWeight (prime_ge_two hp) A a))
                     (fMul (pBinomPow (prime_ge_two hp) a (E - t) i.val) (fPow (prime_ge_two hp) b i.val))))) := by
          apply List.map_congr_left; intro i _
          rw [← fSumList_mul_right (prime_pos hp)]
          congr 1; exact List.map_congr_left (fun a _ => fMul_assoc ..)
        rw [h1, fSumList_swap (prime_pos hp)]
        have h2 : A.map (fun a => fSumList (prime_pos hp) ((List.finRange (E + 1)).map (fun i =>
              fMul (fMul (fOfNat (prime_pos hp) (binom E t)) (lagWeight (prime_ge_two hp) A a))
                   (fMul (pBinomPow (prime_ge_two hp) a (E - t) i.val) (fPow (prime_ge_two hp) b i.val))))) =
            A.map (fun a => fMul (fOfNat (prime_pos hp) (binom E t))
              (fMul (lagWeight (prime_ge_two hp) A a) (fPow (prime_ge_two hp) (fSub b a) (k - 1 - t)))) := by
          apply List.map_congr_left; intro a ha
          rw [fSumList_mul_left (prime_pos hp), fMul_assoc]
          congr 1; congr 1
          have hpe : fSumList (prime_pos hp) ((List.finRange (E + 1)).map (fun i =>
                       fMul (pBinomPow (prime_ge_two hp) a (E - t) i.val) (fPow (prime_ge_two hp) b i.val))) =
                     fPow (prime_ge_two hp) (fSub b a) (E - t) := by
            have hc := pEval_congr_deg (prime_ge_two hp) (Nat.sub_le E t) (pBinomPow_degLe (prime_ge_two hp) a (E - t)) b
            rw [pBinomPow_eval] at hc; exact hc
          rw [hpe]
          have hsplit : E - t = m + (k - 1 - t) := by dsimp only [E]; omega
          rw [hsplit, fPow_add (prime_ge_two hp)]
          by_cases hab : a = b
          · subst hab
            rw [fSub_self (prime_pos hp), fZero_pow (prime_ge_two hp) (by omega),
                fZero_pow (prime_ge_two hp) (by omega), fZero_mul (prime_pos hp)]
          · rw [hcliq a ha b hb hab, fOne_mul (prime_ge_two hp)]
        rw [h2, fSumList_mul_left (prime_pos hp),
            lagrange_shift_pow_sum hp hnd hk_pos b (k - 1 - t) (by omega)]
        cases t with
        | zero =>
          have hkk : k - 1 - 0 = A.length - 1 := by dsimp only [k]; omega
          simp only [hkk, binom_zero_right, fOfNat_one (prime_ge_two hp),
                     fOne_mul (prime_ge_two hp), ↓reduceIte]; rfl
        | succ t' =>
          have hne : k - 1 - (t' + 1) ≠ A.length - 1 := by dsimp only [k]; omega
          simp only [hne, ↓reduceIte, fMul_zero (prime_pos hp), Nat.add_one_ne_zero]
      -- Now relate `hasse t gP` and `hasse t fP` (they are IDENTICAL for `t ≥ 1`, and differ by `-c0` at `i = 0` for `t = 0`)!
      have hdegHG : DegLe (prime_pos hp) (hasse (prime_pos hp) t gP) m :=
        hasse_degLe (prime_pos hp) t m gP hdegG
      rw [← pEval_congr_deg (prime_ge_two hp) (by dsimp only [E]; omega : m ≤ E) hdegHG b]
      cases t with
      | zero =>
        rw [hasse_zero (prime_ge_two hp)] at hevalF ⊢
        simp only [↓reduceIte] at hevalF
        have hdiff : pEval (prime_ge_two hp) E gP b = fSub (pEval (prime_ge_two hp) E fP b) c0 := by
          unfold pEval
          rw [List.finRange_succ, List.map_cons, fSumList, List.map_cons, fSumList]
          have h0 : fMul (gP (0 : Fin (E + 1)).val) (fPow (prime_ge_two hp) b (0 : Fin (E + 1)).val) =
                    fSub (fMul (fP (0 : Fin (E + 1)).val) (fPow (prime_ge_two hp) b (0 : Fin (E + 1)).val)) c0 := by
            change fMul (gP 0) (fPow (prime_ge_two hp) b 0) = fSub (fMul (fP 0) (fPow (prime_ge_two hp) b 0)) c0
            dsimp only [gP]; simp only [↓reduceIte, fPow_zero, fMul_one (prime_ge_two hp)]
          have htail : ((List.finRange E).map Fin.succ).map (fun i : Fin (E + 1) => fMul (gP i.val) (fPow (prime_ge_two hp) b i.val)) =
                       ((List.finRange E).map Fin.succ).map (fun i : Fin (E + 1) => fMul (fP i.val) (fPow (prime_ge_two hp) b i.val)) := by
            apply List.map_congr_left; intro i hi
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
            dsimp only [gP, Fin.succ]; simp
          rw [h0, htail]
          unfold fSub; rw [fAdd_assoc, fAdd_comm (fNeg c0), ← fAdd_assoc]
        rw [hdiff, hevalF, fSub_self (prime_pos hp)]
      | succ t' =>
        have hsame : hasse (prime_pos hp) (t' + 1) gP = hasse (prime_pos hp) (t' + 1) fP := by
          funext i; unfold hasse; dsimp only [gP]
          simp
        rw [hsame, hevalF]; simp only [Nat.add_one_ne_zero, ↓reduceIte]
    -- (4) Apply `poly_root_mult_le_deg` to `gP`: `k * (k - 1) ≤ m`!
    exact poly_root_mult_le_deg hp A hnd m (k - 1) gP hdegG ⟨m, Nat.le_refl m, hnzG⟩ hvanG

/-- **CROWN THEOREM 4A — HANSON–PETRIDIS (2021, *BULL. LMS*) ALL-PRIME GENERALIZED PALEY CLIQUE THEOREM:**
    For EVERY prime `p`, EVERY divisor `d ≥ 2` of `p - 1`, and EVERY `Nodup` `d`-th power clique `A ⊆ 𝔽_p`:
      `d · |A| · (|A| - 1) ≤ p - 1`! -/
theorem hanson_petridis_generalized_paley {p d : Nat} (hp : IsPrime p) (hd2 : 2 ≤ d) (hdvd : d ∣ p - 1)
    {A : List (Fp p)} (hnd : A.Nodup)
    (hcliq : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∃ y : Fp p, y ≠ fZero (prime_pos hp) ∧ fPow (prime_ge_two hp) y d = fSub b a) :
    d * (A.length * (A.length - 1)) ≤ p - 1 := by
  obtain ⟨m, hm_eq⟩ := hdvd
  have hm_pos : 1 ≤ m := by
    by_cases h0 : m = 0
    · rw [h0, Nat.mul_zero] at hm_eq; have := hp.1; omega
    · omega
  -- Every `d`-th power difference satisfies `(b - a)^m = 1` by Fermat's Little Theorem!
  have hroot1 : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → fPow (prime_ge_two hp) (fSub b a) m = fOne (prime_ge_two hp) := by
    intro a ha b hb hne
    obtain ⟨y, hynz, hyd⟩ := hcliq a ha b hb hne
    rw [← hyd, ← fPow_mul (prime_ge_two hp), ← hm_eq]
    exact fp_pow_pred_eq_one hp hynz
  -- Prove `A.length * (A.length - 1) ≤ m` by shrinking to the minimal violating prefix `A.take k₀`!
  have hle_m : A.length * (A.length - 1) ≤ m := by
    by_cases hle : A.length * (A.length - 1) ≤ m
    · exact hle
    · exfalso
      -- Find minimal `k0 ≥ 2` with `k0 * (k0 - 1) > m`!
      have hexMin : ∀ n : Nat, m < n * (n - 1) →
          ∃ k0 : Nat, 2 ≤ k0 ∧ k0 ≤ n ∧ m < k0 * (k0 - 1) ∧ (k0 - 1) * (k0 - 2) ≤ m := by
        intro n; induction n with
        | zero => intro h; simp at h
        | succ n ih =>
          intro hlt
          by_cases hn : m < n * (n - 1)
          · obtain ⟨k0, h2, hle, hgt, hmin⟩ := ih hn
            exact ⟨k0, h2, by omega, hgt, hmin⟩
          · refine ⟨n + 1, ?_, Nat.le_refl _, hlt, ?_⟩
            · by_cases h1 : n = 0
              · subst h1; simp at hlt
              · omega
            · simpa using (show n * (n - 1) ≤ m by omega)
      obtain ⟨k0, hk0_2, hk0_le, hk0_gt, hk0_min⟩ := hexMin A.length (by omega)
      -- Crucially: `k0 - 1 ≤ m` ALWAYS holds for `m ≥ 1`!
      have hk0_m : k0 - 1 ≤ m := by
        by_cases h3 : k0 = 2
        · omega
        · have hge1 : 1 ≤ k0 - 2 := by omega
          have h1 : (k0 - 1) * 1 ≤ (k0 - 1) * (k0 - 2) := Nat.mul_le_mul_left _ hge1
          rw [Nat.mul_one] at h1; omega
      have hlt_p : m + k0 - 1 < p := by
        have h2m : 2 * m ≤ d * m := Nat.mul_le_mul_right m hd2
        omega
      let A' := A.take k0
      have hlen' : A'.length = k0 := by
        dsimp only [A']; rw [List.length_take]; omega
      have hnd' : A'.Nodup := by
        have hsub : List.Sublist A' A := List.take_sublist k0 A
        exact hnd.sublist hsub
      have hcliq' : ∀ a ∈ A', ∀ b ∈ A', a ≠ b → fPow (prime_ge_two hp) (fSub b a) m = fOne (prime_ge_two hp) :=
        fun a ha b hb hne => hroot1 a (List.mem_of_mem_take ha) b (List.mem_of_mem_take hb) hne
      have hbound := hanson_petridis_root_unity_core hp hm_pos hnd' (by rw [hlen']; exact hlt_p) hcliq'
      rw [hlen'] at hbound; omega
  rw [hm_eq]; exact Nat.mul_le_mul_left d hle_m

/-- A Paley clique in `𝔽_p`: a `Nodup` list `A` whose nonzero differences are all nonzero squares. -/
def IsPaleyClique {p : Nat} (hp : 2 ≤ p) (A : List (Fp p)) : Prop :=
  A.Nodup ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∃ y : Fp p, y ≠ fZero (by omega) ∧ fPow hp y 2 = fSub b a

/-- **CROWN THEOREM 4B — ALL-PRIME PALEY–SÁRKÖZY `√(p/2)` BREAKTHROUGH (`hanson_petridis_paley_sqrt_half`):**
    For EVERY prime `p ≡ 1 (mod 4)` and EVERY Paley clique `A ⊆ 𝔽_p`:
      `2 · |A| · (|A| - 1) ≤ p - 1`  AND  `(2 · |A| - 1)² ≤ 2p - 1`! -/
theorem hanson_petridis_paley_sqrt_half {p : Nat} (hp : IsPrime p) (hmod : p % 4 = 1)
    {A : List (Fp p)} (hcliq : IsPaleyClique (prime_ge_two hp) A) :
    2 * (A.length * (A.length - 1)) ≤ p - 1 ∧
    (2 * A.length - 1) * (2 * A.length - 1) ≤ 2 * p - 1 := by
  have hdvd : 2 ∣ p - 1 := ⟨(p - 1) / 2, by omega⟩
  have h1 := hanson_petridis_generalized_paley hp (Nat.le_refl 2) hdvd hcliq.1 hcliq.2
  refine ⟨h1, ?_⟩
  cases hlen : A.length with
  | zero => have := hp.1; omega
  | succ k =>
    have h1' : 2 * ((k + 1) * k) ≤ p - 1 := by rw [hlen] at h1; simpa using h1
    have hsq : (2 * (k + 1) - 1) * (2 * (k + 1) - 1) = 4 * ((k + 1) * k) + 1 := by
      have heq : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [heq]
      have hmul : (2 * k + 1) * (2 * k + 1) = 4 * (k * k) + 4 * k + 1 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have : 2 * k * (2 * k) = 4 * (k * k) := by ac_rfl
        omega
      have hmul2 : 4 * ((k + 1) * k) = 4 * (k * k) + 4 * k := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      omega
    omega

/-- **CROWN THEOREM 4C — ALL-PRIME `p ≡ 3 (mod 4)` COLLAPSE (`paley_clique_3mod4_le_one`):**
    For EVERY prime `p ≡ 3 (mod 4)`, `-1` is a quadratic non-residue, so every Paley clique has `|A| ≤ 1`! -/
theorem paley_clique_3mod4_le_one {p : Nat} (hp : IsPrime p) (hmod : p % 4 = 3)
    {A : List (Fp p)} (hcliq : IsPaleyClique (prime_ge_two hp) A) :
    A.length ≤ 1 := by
  cases A with
  | nil => simp
  | cons a as =>
    cases as with
    | nil => simp
    | cons b bs =>
      exfalso
      have hnd' := List.nodup_cons.mp hcliq.1
      have hab : a ≠ b := fun he => hnd'.1 (he ▸ List.mem_cons_self ..)
      obtain ⟨y1, hy1nz, hy1⟩ := hcliq.2 a (List.mem_cons_self ..) b (List.mem_cons_of_mem a (List.mem_cons_self ..)) hab
      obtain ⟨y2, hy2nz, hy2⟩ := hcliq.2 b (List.mem_cons_of_mem a (List.mem_cons_self ..)) a (List.mem_cons_self ..) (Ne.symm hab)
      -- Then `(y2 / y1)^2 = (a - b)/(b - a) = -1`, so `(-1)^((p-1)/2) = (y2/y1)^(p-1) = 1`,
      -- contradicting `(-1)^((p-1)/2) = -1` when `(p - 1)/2` is odd!
      let r : Fp p := fMul y2 (fInv (prime_ge_two hp) y1)
      have hr_nz : r ≠ fZero (prime_pos hp) := fun h0 => by
        cases (fp_mul_eq_zero_iff hp _ _).mp h0 with
        | inl h => exact hy2nz h
        | inr h =>
          have h1 := fp_mul_inv_self hp hy1nz
          rw [h, fMul_zero (prime_pos hp)] at h1
          have : (0 : Nat) = 1 := congrArg Fin.val h1; omega
      have hr_sq : fPow (prime_ge_two hp) r 2 = fNeg (fOne (prime_ge_two hp)) := by
        dsimp only [r]
        rw [fMul_pow (prime_ge_two hp), hy2]
        have hba_nz : fSub b a ≠ fZero (prime_pos hp) := fun h0 =>
          hab ((fSub_eq_zero_iff (prime_pos hp) b a).mp h0).symm
        have hneg_ba : fSub a b = fNeg (fSub b a) := by
          unfold fSub; rw [fNeg_add (prime_pos hp), fAdd_comm]
          congr 1
          have hnn : fNeg (fNeg a) = a := by
            have h1 := fAdd_neg (prime_pos hp) (fNeg a)
            have h2 := congrArg (fun y => fAdd a y) h1
            rw [← fAdd_assoc, fAdd_neg (prime_pos hp), fZero_add (prime_pos hp), fAdd_zero (prime_pos hp)] at h2
            exact h2
          exact hnn.symm
        have hinv_sq : fMul (fSub b a) (fPow (prime_ge_two hp) (fInv (prime_ge_two hp) y1) 2) = fOne (prime_ge_two hp) := by
          rw [← hy1, ← fMul_pow (prime_ge_two hp), fp_mul_inv_self hp hy1nz, fOne_pow (prime_ge_two hp)]
        rw [hneg_ba, fNeg_mul (prime_pos hp), hinv_sq]
      have hodd : ∃ q : Nat, p - 1 = 2 * (2 * q + 1) := ⟨p / 4, by omega⟩
      obtain ⟨q, hq⟩ := hodd
      have hferm := fp_pow_pred_eq_one hp hr_nz
      rw [hq, fPow_mul (prime_ge_two hp), hr_sq] at hferm
      have hneg1_sq : fPow (prime_ge_two hp) (fNeg (fOne (prime_ge_two hp))) 2 = fOne (prime_ge_two hp) := by
        rw [fPow_succ, fPow_succ, fPow_zero, fMul_one (prime_ge_two hp), fNeg_mul (prime_pos hp),
            fMul_neg (prime_pos hp), fMul_one (prime_ge_two hp)]
        have hnn : fNeg (fNeg (fOne (prime_ge_two hp))) = fOne (prime_ge_two hp) := by
          have h1 := fAdd_neg (prime_pos hp) (fNeg (fOne (prime_ge_two hp)))
          have h2 := congrArg (fun y => fAdd (fOne (prime_ge_two hp)) y) h1
          rw [← fAdd_assoc, fAdd_neg (prime_pos hp), fZero_add (prime_pos hp), fAdd_zero (prime_pos hp)] at h2
          exact h2
        exact hnn
      have hneg1_odd : fPow (prime_ge_two hp) (fNeg (fOne (prime_ge_two hp))) (2 * q + 1) =
                       fNeg (fOne (prime_ge_two hp)) := by
        rw [fPow_add (prime_ge_two hp), fPow_mul (prime_ge_two hp), hneg1_sq,
            fOne_pow (prime_ge_two hp), fOne_mul (prime_ge_two hp), fPow_succ, fPow_zero, fMul_one (prime_ge_two hp)]
      rw [hneg1_odd] at hferm
      -- Now `-1 = 1` in `𝔽_p`, so `p - 1 = 1`, contradicting `p % 4 = 3`!
      have hv : (p - 1) % p = 1 := congrArg Fin.val hferm
      have hlt : p - 1 < p := by have := hp.1; omega
      rw [Nat.mod_eq_of_lt hlt] at hv; omega

/-! ### Part 4: Soundness-Proved Pure-Kernel Clique Refuter & New Exact Records (`p = 449, 457, 461`) -/

/-- Fast pure-kernel `Nat.testBit`-based Paley adjacency (globally symmetric & irreflexive on `Nat`)! -/
def fastAdj (p mask u v : Nat) : Bool :=
  if u == v || p ≤ u || p ≤ v then false
  else
    let diff := if v ≤ u then u - v else u + p - v
    mask.testBit diff

/-- Pull one greedy independent set out of `vs`, returning `(indep, rest)`. -/
def pullIndep (adj : Nat → Nat → Bool) : List Nat → List Nat → List Nat → List Nat × List Nat
  | [], indep, rest => (indep, rest.reverse)
  | v :: vs, indep, rest =>
    if indep.all (fun x => !adj v x) then
      pullIndep adj vs (v :: indep) rest
    else
      pullIndep adj vs indep (v :: rest)

/-- Peel `m` greedy independent sets; any `(m+1)`-clique in `vs` MUST hit the returned `uncovered` list! -/
def greedyUncov (adj : Nat → Nat → Bool) : Nat → List Nat → List Nat
  | 0, vs     => vs
  | _, []     => []
  | m + 1, vs => greedyUncov adj m (pullIndep adj vs [] []).2

/-- Pure structural-recursion inner loop for `greedyRefute` (reduces instantaneously in kernel!). -/
def greedyLoop (adj : Nat → Nat → Bool) (sub : List Nat → Bool) : List Nat → List Nat → Bool
  | [], _        => true
  | u :: us, cur =>
    let cur' := cur.filter (fun x => x != u)
    if sub (cur'.filter (fun x => adj u x)) then
      greedyLoop adj sub us cur'
    else false

/-- Soundness-proved Tomita-style greedy-coloring branch-and-bound clique refuter!
    Pure structural recursion on `fuel` (NO `WellFounded.fix`)! -/
def greedyRefute (adj : Nat → Nat → Bool) : Nat → List Nat → Nat → Bool
  | 0, _, _         => false
  | _, _, 0         => false
  | _, [], _ + 1    => true
  | fuel + 1, vs, k =>
    greedyLoop adj (fun nbrs => greedyRefute adj fuel nbrs (k - 1)) (greedyUncov adj (k - 1) vs) vs

theorem pullIndep_sound (adj : Nat → Nat → Bool)
    (hsym : ∀ x y, adj x y = adj y x) (hirr : ∀ x, adj x x = false) :
    ∀ (vs indep rest : List Nat),
      (∀ x ∈ indep, ∀ y ∈ indep, adj x y = false) →
      let res := pullIndep adj vs indep rest
      (∀ x ∈ res.1, ∀ y ∈ res.1, adj x y = false) ∧
      (∀ v ∈ vs, v ∈ res.1 ∨ v ∈ res.2) ∧
      (∀ v ∈ rest, v ∈ res.2) := by
  intro vs; induction vs with
  | nil =>
    intro indep rest hind
    exact ⟨hind, fun _ h => by simp at h, fun v hv => List.mem_reverse.mpr hv⟩
  | cons v vs ih =>
    intro indep rest hind
    dsimp only [pullIndep]
    cases hall : indep.all (fun x => !adj v x)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hrec := ih indep (v :: rest) hind
      refine ⟨hrec.1, fun w hw => ?_, fun w hw => hrec.2.2 w (List.mem_cons_of_mem v hw)⟩
      cases List.mem_cons.mp hw with
      | inl he => subst he; exact Or.inr (hrec.2.2 w (List.mem_cons_self ..))
      | inr hm => exact hrec.2.1 w hm
    · simp only [↓reduceIte]
      have hind' : ∀ x ∈ v :: indep, ∀ y ∈ v :: indep, adj x y = false := by
        have hnv : ∀ x ∈ indep, adj v x = false := fun x hx => by
          have := (List.all_eq_true.mp hall) x hx
          cases h : adj v x <;> simp_all
        intro x hx y hy
        cases List.mem_cons.mp hx with
        | inl hxv =>
          subst hxv
          cases List.mem_cons.mp hy with
          | inl hyv => subst hyv; exact hirr y
          | inr hyi => exact hnv y hyi
        | inr hxi =>
          cases List.mem_cons.mp hy with
          | inl hyv => subst hyv; rw [hsym]; exact hnv x hxi
          | inr hyi => exact hind x hxi y hyi
      have hrec := ih (v :: indep) rest hind'
      refine ⟨hrec.1, fun w hw => ?_, hrec.2.2⟩
      cases List.mem_cons.mp hw with
      | inl he =>
        subst he
        have hmem_ind : ∀ (xs acc r : List Nat), w ∈ acc → w ∈ (pullIndep adj xs acc r).1 := by
          intro xs; induction xs with
          | nil => intro _ _ hm; exact hm
          | cons z zs ihz =>
            intro acc r hm; dsimp only [pullIndep]
            split
            · exact ihz _ _ (List.mem_cons_of_mem z hm)
            · exact ihz _ _ hm
        exact Or.inl (hmem_ind vs (w :: indep) rest (List.mem_cons_self ..))
      | inr hm => exact hrec.2.1 w hm

/-- Any clique `C` in `vs` of size `> m` must contain at least one vertex in `greedyUncov adj m vs`! -/
theorem greedyUncov_hits_clique (adj : Nat → Nat → Bool)
    (hsym : ∀ x y, adj x y = adj y x) (hirr : ∀ x, adj x x = false) :
    ∀ (m : Nat) (vs C : List Nat),
      C.Nodup → (∀ x ∈ C, x ∈ vs) → (∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj x y = true) →
      m < C.length → ∃ u ∈ C, u ∈ greedyUncov adj m vs := by
  intro m; induction m with
  | zero =>
    intro vs C _ hsub _ hpos
    cases C with
    | nil => simp at hpos
    | cons x _ => exact ⟨x, List.mem_cons_self .., hsub x (List.mem_cons_self ..)⟩
  | succ m ih =>
    intro vs C hnd hsub hcl hlen
    cases vs with
    | nil =>
      cases C with
      | nil => simp at hlen
      | cons x _ => exact absurd (hsub x (List.mem_cons_self ..)) (by simp)
    | cons v vs' =>
      dsimp only [greedyUncov]
      let res := pullIndep adj (v :: vs') [] []
      have hres := pullIndep_sound adj hsym hirr (v :: vs') [] [] (fun _ h => by simp at h)
      -- At most 1 vertex of `C` can lie in the independent set `res.1`!
      let C2 := C.filter (fun x => decide (x ∈ res.2))
      have hC2_len : m < C2.length := by
        -- Count how many elements of `C` are NOT in `res.2` (all of them lie in `res.1`, so at most 1!):
        let C1 := C.filter (fun x => !decide (x ∈ res.2))
        have hpart : ∀ (L : List Nat) (p : Nat → Bool),
            (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
          intro L p; induction L with
          | nil => rfl
          | cons a as iha => simp only [List.filter_cons, List.length_cons]; cases p a <;> simp <;> omega
        have hsum := hpart C (fun x => decide (x ∈ res.2))
        have hC1_le1 : C1.length ≤ 1 := by
          have hC1_nd : C1.Nodup := hnd.filter _
          cases hC1 : C1 with
          | nil => simp
          | cons a as =>
            cases as with
            | nil => simp
            | cons b bs =>
              exfalso
              rw [hC1] at hC1_nd
              have hab : a ≠ b := fun he => (List.nodup_cons.mp hC1_nd).1 (he ▸ List.mem_cons_self ..)
              have haC1 : a ∈ C1 := by rw [hC1]; exact List.mem_cons_self ..
              have hbC1 : b ∈ C1 := by rw [hC1]; exact List.mem_cons_of_mem a (List.mem_cons_self ..)
              have haC : a ∈ C := (List.mem_filter.mp haC1).1
              have hbC : b ∈ C := (List.mem_filter.mp hbC1).1
              have ha_not2 : a ∉ res.2 := by
                have := (List.mem_filter.mp haC1).2
                cases hd : decide (a ∈ res.2)
                · exact of_decide_eq_false hd
                · rw [hd] at this; exact Bool.noConfusion this
              have hb_not2 : b ∉ res.2 := by
                have := (List.mem_filter.mp hbC1).2
                cases hd : decide (b ∈ res.2)
                · exact of_decide_eq_false hd
                · rw [hd] at this; exact Bool.noConfusion this
              have ha1 : a ∈ res.1 := (hres.2.1 a (hsub a haC)).resolve_right ha_not2
              have hb1 : b ∈ res.1 := (hres.2.1 b (hsub b hbC)).resolve_right hb_not2
              have hadjT := hcl a haC b hbC hab
              have hadjF := hres.1 a ha1 b hb1
              rw [hadjT] at hadjF; exact Bool.noConfusion hadjF
        dsimp only [C1, C2] at hC1_le1 ⊢; omega
      obtain ⟨u, huC2, huUnc⟩ := ih res.2 C2 (hnd.filter _)
        (fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2)
        (fun x hx y hy hne => hcl x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1 hne)
        hC2_len
      exact ⟨u, (List.mem_filter.mp huC2).1, huUnc⟩

/-- **SOUNDNESS OF `greedyRefute` (`greedyRefute_sound`):**
    If `greedyRefute adj fuel vs k = true`, then `vs` contains NO `k`-clique under `adj`! -/
theorem greedyRefute_sound (adj : Nat → Nat → Bool)
    (hsym : ∀ x y, adj x y = adj y x) (hirr : ∀ x, adj x x = false) :
    ∀ (fuel : Nat) (vs : List Nat) (k : Nat),
      greedyRefute adj fuel vs k = true →
      ∀ (C : List Nat), C.Nodup → (∀ x ∈ C, x ∈ vs) →
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj x y = true) → C.length < k := by
  intro fuel; induction fuel with
  | zero => intro _ _ h; simp [greedyRefute] at h
  | succ fuel ih =>
    intro vs k href C hnd hsub hcl
    cases k with
    | zero => simp [greedyRefute] at href
    | succ k' =>
      cases vs with
      | nil =>
        cases C with
        | nil => simp
        | cons x _ => exact absurd (hsub x (List.mem_cons_self ..)) (by simp)
      | cons v vs' =>
        by_cases hlt : C.length < k' + 1
        · exact hlt
        · exfalso
          have hge : k' < C.length := by omega
          dsimp only [greedyRefute] at href
          obtain ⟨u0, hu0C, hu0Unc⟩ := greedyUncov_hits_clique adj hsym hirr k' (v :: vs') C hnd hsub hcl hge
          have hloop : ∀ (us cur : List Nat),
              greedyLoop adj (fun nbrs => greedyRefute adj fuel nbrs k') us cur = true →
              (∀ x ∈ C, x ∈ cur) → ∀ u ∈ us, u ∉ C := by
            intro us; induction us with
            | nil => intro _ _ _ _ h; simp at h
            | cons u us' ihu =>
              intro cur hlp hCcur w hw
              dsimp only [greedyLoop] at hlp
              cases hg : greedyRefute adj fuel ((cur.filter (fun x => x != u)).filter (fun x => adj u x)) k'
              · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hlp
              · simp only [hg, ↓reduceIte] at hlp
                have hu_not_C : u ∉ C := by
                  intro huC
                  let C' := C.erase u
                  have hC'nd : C'.Nodup := hnd.erase u
                  have hC'sub : ∀ x ∈ C', x ∈ (cur.filter (fun y => y != u)).filter (fun y => adj u y) := by
                    intro x hx
                    have hne : x ≠ u := fun he => by subst he; exact (List.Nodup.mem_erase_iff hnd).mp hx |>.1 rfl
                    have hxC : x ∈ C := List.mem_of_mem_erase hx
                    refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hCcur x hxC, bne_iff_ne.mpr hne⟩,
                                                hcl u huC x hxC (Ne.symm hne)⟩
                  have hC'cl : ∀ x ∈ C', ∀ y ∈ C', x ≠ y → adj x y = true :=
                    fun x hx y hy hxy => hcl x (List.mem_of_mem_erase hx) y (List.mem_of_mem_erase hy) hxy
                  have hlt' := ih _ k' hg C' hC'nd hC'sub hC'cl
                  have hlen' : C'.length = C.length - 1 := List.length_erase_of_mem huC
                  omega
                have hCcur' : ∀ x ∈ C, x ∈ cur.filter (fun y => y != u) := fun x hx =>
                  List.mem_filter.mpr ⟨hCcur x hx, bne_iff_ne.mpr (fun he => hu_not_C (he ▸ hx))⟩
                cases List.mem_cons.mp hw with
                | inl he => subst he; exact hu_not_C
                | inr hm => exact ihu (cur.filter (fun x => x != u)) hlp hCcur' w hm
          exact hloop (greedyUncov adj k' (v :: vs')) (v :: vs') href hsub u0 hu0Unc hu0C

/-- Sort a vertex list by descending degree (pure `Nat`, preserving exact membership!). -/
def insertByDeg (deg : Nat → Nat) (x : Nat) : List Nat → List Nat
  | []      => [x]
  | y :: ys => if deg y ≤ deg x then x :: y :: ys else y :: insertByDeg deg x ys

def sortByDeg (adj : Nat → Nat → Bool) (vs : List Nat) : List Nat :=
  let deg (u : Nat) : Nat := (vs.filter (fun w => adj u w)).length
  vs.foldr (insertByDeg deg) []

theorem mem_insertByDeg (deg : Nat → Nat) (x : Nat) (L : List Nat) :
    ∀ w, w ∈ insertByDeg deg x L ↔ w = x ∨ w ∈ L := by
  induction L with
  | nil => intro w; simp [insertByDeg]
  | cons y ys ih =>
    intro w; dsimp only [insertByDeg]
    split
    · simp
    · simp only [List.mem_cons, ih w]
      constructor
      · rintro (rfl | rfl | hm)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hm)
      · rintro (rfl | rfl | hm)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hm)

theorem mem_sortByDeg (adj : Nat → Nat → Bool) (vs : List Nat) :
    ∀ w, w ∈ vs → w ∈ sortByDeg adj vs := by
  unfold sortByDeg
  let deg (u : Nat) : Nat := (vs.filter (fun w => adj u w)).length
  have aux : ∀ (L : List Nat), ∀ w ∈ L, w ∈ L.foldr (insertByDeg deg) [] := by
    intro L; induction L with
    | nil => intro _ h; simp at h
    | cons x xs ih =>
      intro w hw; simp only [List.foldr_cons, mem_insertByDeg]
      cases List.mem_cons.mp hw with
      | inl he => exact Or.inl he
      | inr hm => exact Or.inr (ih w hm)
  exact aux vs

/-- Fast binary modular exponentiation `a^e mod p`, proved equal to `(fPow hp2 a e).val`. -/
def powModAux (p : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc     => acc
  | _, 0, _, acc     => acc
  | f + 1, e, b, acc => powModAux p f (e / 2) ((b * b) % p) (if e % 2 == 1 then (acc * b) % p else acc)

theorem powModAux_eq_fPow {p : Nat} (hp2 : 2 ≤ p) :
    ∀ (f e : Nat) (b acc : Fp p), e < 2 ^ f →
      powModAux p f e b.val acc.val = (fMul acc (fPow hp2 b e)).val := by
  intro f; induction f with
  | zero =>
    intro e b acc he
    have he0 : e = 0 := by simp at he; omega
    subst he0; dsimp only [powModAux, fPow]; rw [fMul_one hp2]
  | succ f ih =>
    intro e b acc he
    cases e with
    | zero => simp only [powModAux, fPow, fMul_one hp2]
    | succ e' =>
      simp only [powModAux]
      have hdiv_lt : (e' + 1) / 2 < 2 ^ f := by
        have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      let b2 : Fp p := fMul b b
      let acc' : Fp p := if (e' + 1) % 2 == 1 then fMul acc b else acc
      have hacc'_val : acc'.val = (if (e' + 1) % 2 == 1 then (acc.val * b.val) % p else acc.val) := by
        dsimp only [acc']; split <;> rfl
      rw [← hacc'_val]
      have hrec := ih ((e' + 1) / 2) b2 acc' hdiv_lt
      change powModAux p f ((e' + 1) / 2) b2.val acc'.val = _
      rw [hrec]
      congr 1
      have hpow2 : fPow hp2 b2 ((e' + 1) / 2) = fPow hp2 b (2 * ((e' + 1) / 2)) := by
        rw [fPow_mul hp2]; congr 1
        dsimp only [b2]; rw [fPow_succ, fPow_succ, fPow_zero, fMul_one hp2]
      rw [hpow2]
      by_cases hodd : (e' + 1) % 2 = 1
      · have hacc_eq : acc' = fMul acc b := by dsimp only [acc']; simp [hodd]
        rw [hacc_eq, fMul_assoc]
        congr 1
        have he_eq : e' + 1 = 1 + 2 * ((e' + 1) / 2) := by omega
        have hfp : fPow hp2 b (1 + 2 * ((e' + 1) / 2)) = fMul b (fPow hp2 b (2 * ((e' + 1) / 2))) := by
          rw [fPow_add hp2, fPow_succ, fPow_zero, fMul_one hp2]
        rw [← hfp]
        exact congrArg (fPow hp2 b) he_eq.symm
      · have hacc_eq : acc' = acc := by
          dsimp only [acc']; have hev : ((e' + 1) % 2 == 1) = false := beq_eq_false_iff_ne.mpr hodd
          simp [hev]
        rw [hacc_eq]
        congr 1
        have he_eq : 2 * ((e' + 1) / 2) = e' + 1 := by omega
        rw [he_eq]

/-- Depth-`O(log len)` balanced binary-split range quantifiers & builders (ZERO `maxRecDepth`!). -/
def allRangeAux : Nat → Nat → Nat → (Nat → Bool) → Bool
  | _, _, 0, _        => true
  | _, lo, 1, f       => f lo
  | 0, _, _, _        => false
  | d + 1, lo, len, f =>
    let half := len / 2
    allRangeAux d lo half f && allRangeAux d (lo + half) (len - half) f

theorem allRangeAux_sound : ∀ (d lo len : Nat) (f : Nat → Bool),
    allRangeAux d lo len f = true → ∀ x : Nat, lo ≤ x → x < lo + len → f x = true := by
  intro d; induction d with
  | zero =>
    intro lo len f h x hlo hhi
    match len with
    | 0 => omega
    | 1 =>
      simp only [allRangeAux] at h
      have hx : x = lo := by omega
      rwa [hx]
    | _ + 2 => simp only [allRangeAux] at h; exact Bool.noConfusion h
  | succ d ih =>
    intro lo len f h x hlo hhi
    match len with
    | 0 => omega
    | 1 =>
      simp only [allRangeAux] at h
      have hx : x = lo := by omega
      rwa [hx]
    | len' + 2 =>
      simp only [allRangeAux] at h
      have h12 := Bool.and_eq_true_iff.mp h
      let half := (len' + 2) / 2
      by_cases hx : x < lo + half
      · exact ih lo half f h12.1 x hlo hx
      · exact ih (lo + half) (len' + 2 - half) f h12.2 x (by omega) (by omega)

def filterRangeAux : Nat → Nat → Nat → (Nat → Bool) → List Nat
  | _, _, 0, _        => []
  | _, lo, 1, f       => if f lo then [lo] else []
  | 0, _, _, _        => []
  | d + 1, lo, len, f =>
    let half := len / 2
    filterRangeAux d lo half f ++ filterRangeAux d (lo + half) (len - half) f

theorem mem_filterRangeAux : ∀ (d lo len : Nat) (f : Nat → Bool),
    len ≤ 2 ^ d → ∀ x : Nat, lo ≤ x → x < lo + len → f x = true → x ∈ filterRangeAux d lo len f := by
  intro d; induction d with
  | zero =>
    intro lo len f hlen x hlo hhi hfx
    have h1 : len = 1 := by simp at hlen; omega
    subst h1; simp only [filterRangeAux]
    have hx : x = lo := by omega
    subst hx; simp [hfx]
  | succ d ih =>
    intro lo len f hlen x hlo hhi hfx
    match len with
    | 0 => omega
    | 1 =>
      simp only [filterRangeAux]
      have hx : x = lo := by omega
      subst hx; simp [hfx]
    | len' + 2 =>
      simp only [filterRangeAux]
      rw [List.mem_append]
      let half := (len' + 2) / 2
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      by_cases hx : x < lo + half
      · exact Or.inl (ih lo half f (by dsimp only [half]; omega) x hlo hx hfx)
      · exact Or.inr (ih (lo + half) (len' + 2 - half) f (by dsimp only [half]; omega) x (by omega) (by omega) hfx)

/-- Balanced-tree `O(log p)`-depth quadratic-residue bitmask generator `qrMaskCalc p`! -/
def qrMaskRangeAux (p : Nat) : Nat → Nat → Nat → Nat
  | _, _, 0        => 0
  | _, lo, 1       => if lo == 0 then 0 else 1 <<< ((lo * lo) % p)
  | 0, _, _        => 0
  | d + 1, lo, len =>
    let half := len / 2
    qrMaskRangeAux p d lo half ||| qrMaskRangeAux p d (lo + half) (len - half)

def qrMaskCalc (p : Nat) : Nat := qrMaskRangeAux p 12 0 p

theorem testBit_qrMaskRangeAux (p : Nat) : ∀ (d lo len x : Nat), len ≤ 2 ^ d →
    ((qrMaskRangeAux p d lo len).testBit x = true ↔
     ∃ y : Nat, lo ≤ y ∧ y < lo + len ∧ y ≠ 0 ∧ (y * y) % p = x) := by
  intro d; induction d with
  | zero =>
    intro lo len x hlen
    have h01 : len = 0 ∨ len = 1 := by simp at hlen; omega
    rcases h01 with rfl | rfl
    · simp only [qrMaskRangeAux, Nat.zero_testBit, Bool.false_eq_true, false_iff]
      rintro ⟨y, h1, h2, _, _⟩; omega
    · simp only [qrMaskRangeAux]
      by_cases h0 : lo = 0
      · subst h0; simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_eq_true, false_iff]
        rintro ⟨y, h1, h2, hnz, _⟩; omega
      · have hbeq : (lo == 0) = false := beq_eq_false_iff_ne.mpr h0
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.testBit_shiftLeft]
        constructor
        · intro h
          have heq : (lo * lo) % p = x := by
            have := Bool.and_eq_true_iff.mp h
            have h1 : (lo * lo) % p ≤ x := of_decide_eq_true this.1
            have h2 : x - (lo * lo) % p = 0 := by
              have hb := this.2
              exact Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb
            omega
          exact ⟨lo, Nat.le_refl _, by omega, h0, heq⟩
        · rintro ⟨y, h1, h2, _, hsq⟩
          have hy : y = lo := by omega
          subst hy; subst hsq; simp
  | succ d ih =>
    intro lo len x hlen
    match len with
    | 0 =>
      simp only [qrMaskRangeAux, Nat.zero_testBit, Bool.false_eq_true, false_iff]
      rintro ⟨y, h1, h2, _, _⟩; omega
    | 1 =>
      simp only [qrMaskRangeAux]
      by_cases h0 : lo = 0
      · subst h0; simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_eq_true, false_iff]
        rintro ⟨y, h1, h2, hnz, _⟩; omega
      · have hbeq : (lo == 0) = false := beq_eq_false_iff_ne.mpr h0
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.testBit_shiftLeft]
        constructor
        · intro h
          have this := Bool.and_eq_true_iff.mp h
          have h1 : (lo * lo) % p ≤ x := of_decide_eq_true this.1
          have h2 : x - (lo * lo) % p = 0 := by
            have hb := this.2
            exact Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb
          exact ⟨lo, Nat.le_refl _, by omega, h0, by omega⟩
        · rintro ⟨y, h1, h2, _, hsq⟩
          have hy : y = lo := by omega
          subst hy; subst hsq; simp
    | len' + 2 =>
      simp only [qrMaskRangeAux]
      let half := (len' + 2) / 2
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [Nat.testBit_or, Bool.or_eq_true,
          ih lo half x (by dsimp only [half]; omega),
          ih (lo + half) (len' + 2 - half) x (by dsimp only [half]; omega)]
      constructor
      · rintro (⟨y, h1, h2, hnz, hsq⟩ | ⟨y, h1, h2, hnz, hsq⟩)
        · exact ⟨y, h1, by omega, hnz, hsq⟩
        · exact ⟨y, by omega, by omega, hnz, hsq⟩
      · rintro ⟨y, h1, h2, hnz, hsq⟩
        by_cases hy : y < lo + half
        · exact Or.inl ⟨y, h1, hy, hnz, hsq⟩
        · exact Or.inr ⟨y, by omega, by omega, hnz, hsq⟩

theorem testBit_qrMaskCalc {p : Nat} (hp_lt : p ≤ 4096) (x : Nat) :
    (qrMaskCalc p).testBit x = true ↔ ∃ y : Nat, 1 ≤ y ∧ y < p ∧ (y * y) % p = x := by
  unfold qrMaskCalc
  rw [testBit_qrMaskRangeAux p 12 0 p x (by omega)]
  constructor
  · rintro ⟨y, _, hlt, hnz, hsq⟩; exact ⟨y, by omega, by omega, hsq⟩
  · rintro ⟨y, h1, hlt, hsq⟩; exact ⟨y, by omega, by omega, by omega, hsq⟩

/-- Check a single `S3`-orbit representative `r` in `N01(p)` for having no `kSub`-clique in `N(0, 1, r)`. -/
def checkPaleyRep (p mask fuel kSub r : Nat) : Bool :=
  let adj := fastAdj p mask
  let rawU := filterRangeAux 12 0 p (fun w => 2 ≤ w && adj 0 w && adj 1 w && adj r w)
  let U := sortByDeg adj rawU
  greedyRefute adj fuel U kSub

/-- Check that every vertex `v ∈ N01(p)` lands in `reps` under one of the 6 `S3` cross-ratio maps! -/
def checkS3Covers (p mask : Nat) (reps : List Nat) : Bool :=
  let adj := fastAdj p mask
  let invF (a : Nat) : Nat := powModAux p 12 (p - 2) (a % p) 1
  allRangeAux 12 0 p (fun v =>
    if 2 ≤ v && adj 0 v && adj 1 v then
      let invV := invF v
      let oneMinusV := (p + 1 - v) % p
      let inv1mV := invF oneMinusV
      let vMinus1 := v - 1
      let invVm1 := invF vMinus1
      let orb := [v, oneMinusV, invV, inv1mV, (p + 1 - invV) % p, (v * invVm1) % p]
      orb.any (fun r => reps.contains r)
    else true)

/-- **Paley Affine Automorphism (`paley_affine_map`):**
    For any Paley clique `A` and any distinct `p0, p1 ∈ A`, `x ↦ (x - p0) · (p1 - p0)⁻¹`
    maps `A` bijectively to a Paley clique sending `p0 ↦ 0` and `p1 ↦ 1`! -/
theorem paley_affine_map {p : Nat} (hp : IsPrime p) {A : List (Fp p)}
    (hcliq : IsPaleyClique (prime_ge_two hp) A) {p0 p1 : Fp p} (hp0 : p0 ∈ A) (hp1 : p1 ∈ A) (hne : p0 ≠ p1) :
    let φ : Fp p → Fp p := fun x => fMul (fSub x p0) (fInv (prime_ge_two hp) (fSub p1 p0))
    IsPaleyClique (prime_ge_two hp) (A.map φ) ∧
    (A.map φ).length = A.length ∧
    φ p0 = fZero (prime_pos hp) ∧
    φ p1 = fOne (prime_ge_two hp) := by
  intro φ
  have hsub_nz : fSub p1 p0 ≠ fZero (prime_pos hp) := fun h0 =>
    hne ((fSub_eq_zero_iff (prime_pos hp) p1 p0).mp h0).symm
  have hinv_nz : fInv (prime_ge_two hp) (fSub p1 p0) ≠ fZero (prime_pos hp) := fun h0 => by
    have h1 := fp_mul_inv_self hp hsub_nz
    rw [h0, fMul_zero (prime_pos hp)] at h1
    have : (0 : Nat) = 1 := congrArg Fin.val h1; omega
  have hφ_inj : ∀ x y : Fp p, φ x = φ y → x = y := fun x y h => by
    dsimp only [φ] at h
    rw [fMul_comm (fSub x p0), fMul_comm (fSub y p0)] at h
    have hs := fp_mul_left_cancel hp hinv_nz h
    have h1 := congrArg (fun z => fAdd z p0) hs
    rwa [fSub_add_cancel (prime_pos hp), fSub_add_cancel (prime_pos hp)] at h1
  obtain ⟨y0, hy0nz, hy0sq⟩ := hcliq.2 p0 hp0 p1 hp1 hne
  have hy0_inv_nz : fInv (prime_ge_two hp) y0 ≠ fZero (prime_pos hp) := fun h0 => by
    have h1 := fp_mul_inv_self hp hy0nz
    rw [h0, fMul_zero (prime_pos hp)] at h1
    have : (0 : Nat) = 1 := congrArg Fin.val h1; omega
  have hinv_sq : fPow (prime_ge_two hp) (fInv (prime_ge_two hp) y0) 2 = fInv (prime_ge_two hp) (fSub p1 p0) := by
    apply fp_mul_left_cancel hp hsub_nz
    rw [fp_mul_inv_self hp hsub_nz, ← hy0sq, ← fMul_pow (prime_ge_two hp),
        fp_mul_inv_self hp hy0nz, fOne_pow (prime_ge_two hp)]
  refine ⟨⟨nodup_map_inj hφ_inj hcliq.1, ?_⟩, List.length_map _, ?_, ?_⟩
  · intro u hu w hw huw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
    have hab : a ≠ b := fun he => huw (congrArg φ he)
    obtain ⟨z, hznz, hzsq⟩ := hcliq.2 a ha b hb hab
    refine ⟨fMul z (fInv (prime_ge_two hp) y0), fun h0 => ?_, ?_⟩
    · cases (fp_mul_eq_zero_iff hp _ _).mp h0 with
      | inl h => exact hznz h
      | inr h => exact hy0_inv_nz h
    · rw [fMul_pow (prime_ge_two hp), hzsq, hinv_sq]
      dsimp only [φ]
      rw [← fSub_mul (prime_pos hp)]
      congr 1
      -- `fSub (fSub b p0) (fSub a p0) = fSub b a`!
      have hsub_eq : fSub (fSub b p0) (fSub a p0) = fSub b a := by
        unfold fSub; rw [fNeg_add (prime_pos hp)]
        have hnn : fNeg (fNeg p0) = p0 := by
          have h1 := fAdd_neg (prime_pos hp) (fNeg p0)
          have h2 := congrArg (fun y => fAdd p0 y) h1
          rw [← fAdd_assoc, fAdd_neg (prime_pos hp), fZero_add (prime_pos hp), fAdd_zero (prime_pos hp)] at h2
          exact h2
        rw [hnn, fAdd_assoc, ← fAdd_assoc (fNeg p0), fAdd_comm (fNeg p0) (fNeg a),
            fAdd_assoc (fNeg a), fAdd_comm (fNeg p0) p0, fAdd_neg (prime_pos hp), fAdd_zero (prime_pos hp)]
      exact hsub_eq.symm
  · dsimp only [φ]; rw [fSub_self (prime_pos hp), fZero_mul (prime_pos hp)]
  · dsimp only [φ]; exact fp_mul_inv_self hp hsub_nz

/-- **Paley `S3` Cross-Ratio Orbit Upper-Bound Bridge (`paley_clique_le_of_s3_oracle`):** -/
theorem paley_clique_le_of_s3_oracle {p mask m : Nat} (hp : IsPrime p) (hp_lt : p < 4096)
    (hm : 2 ≤ m) (reps : List Nat) (s : Fp p) (hs : fPow (prime_ge_two hp) s 2 = fNeg (fOne (prime_ge_two hp)))
    (hmask_eq : qrMaskCalc p = mask)
    (hcov_bool : checkS3Covers p mask reps = true)
    (hrefs : ∀ r ∈ reps, ∀ C : List Nat, C.Nodup →
      (∀ x ∈ C, x < p ∧ 2 ≤ x ∧ fastAdj p mask 0 x = true ∧ fastAdj p mask 1 x = true ∧ fastAdj p mask r x = true) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → fastAdj p mask x y = true) → C.length < m - 2) :
    ∀ A : List (Fp p), IsPaleyClique (prime_ge_two hp) A → A.length ≤ m := by
  have hp2 : 2 ≤ p := prime_ge_two hp
  have hp0 : 0 < p := prime_pos hp
  have hmask : ∀ (x : Nat) (hx : x < p), (mask.testBit x = true ↔ ∃ y : Fp p, y ≠ fZero hp0 ∧ fPow hp2 y 2 = ⟨x, hx⟩) := by
    intro x hx; rw [← hmask_eq, testBit_qrMaskCalc (by omega)]
    constructor
    · rintro ⟨y, hy1, hylt, hsq⟩
      refine ⟨⟨y, hylt⟩, fun h0 => by have : y = 0 := congrArg Fin.val h0; omega, Fin.ext ?_⟩
      dsimp only [fPow, fMul, fOne]; rw [Nat.mul_one, Nat.mod_eq_of_lt hylt]; exact hsq
    · rintro ⟨y, hynz, hsq⟩
      refine ⟨y.val, ?_, y.isLt, ?_⟩
      · by_cases h0 : y.val = 0
        · exact absurd (Fin.ext h0) hynz
        · omega
      · have hv := congrArg Fin.val hsq
        dsimp only [fPow, fMul, fOne] at hv
        rw [Nat.mul_one, Nat.mod_eq_of_lt y.isLt] at hv
        exact hv
  have hneg_qr : ∀ x : Fp p, (∃ y : Fp p, y ≠ fZero hp0 ∧ fPow hp2 y 2 = x) →
      (∃ z : Fp p, z ≠ fZero hp0 ∧ fPow hp2 z 2 = fNeg x) := by
    rintro x ⟨y, hynz, hysq⟩
    have hsnz : s ≠ fZero hp0 := fun h0 => by
      rw [h0, fZero_pow hp2 (by omega)] at hs
      have h1 := congrArg (fAdd (fOne hp2)) hs
      rw [fAdd_zero hp0, fAdd_neg hp0] at h1
      have : (1 : Nat) = 0 := congrArg Fin.val h1; omega
    refine ⟨fMul s y, fun h0 => ?_, ?_⟩
    · cases (fp_mul_eq_zero_iff hp s y).mp h0 with | inl h => exact hsnz h | inr h => exact hynz h
    · rw [fMul_pow hp2, hs, hysq, fNeg_mul hp0, fOne_mul hp2]
  have hfastAdj_iff : ∀ u v : Fp p,
      fastAdj p mask u.val v.val = true ↔
      (u ≠ v ∧ ∃ y : Fp p, y ≠ fZero hp0 ∧ fPow hp2 y 2 = fSub u v) := by
    intro u v; unfold fastAdj
    have hu := u.isLt; have hv := v.isLt
    have hnu : ¬ (p ≤ u.val) := by omega
    have hnv : ¬ (p ≤ v.val) := by omega
    by_cases huv : u = v
    · subst huv; simp
    · have hne : (u.val == v.val) = false := beq_eq_false_iff_ne.mpr (fun he => huv (Fin.ext he))
      simp only [hne, hnu, hnv, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      have hdiff_eq : (if v.val ≤ u.val then u.val - v.val else u.val + p - v.val) = (fSub u v).val := by
        dsimp only [fSub, fAdd, fNeg]
        by_cases hle : v.val ≤ u.val
        · simp only [hle, ↓reduceIte]
          by_cases hv0 : v.val = 0
          · rw [hv0]; simp [Nat.mod_eq_of_lt hu]
          · have h1 : (p - v.val) % p = p - v.val := Nat.mod_eq_of_lt (by omega)
            rw [h1]
            have h2 : u.val + (p - v.val) = (u.val - v.val) + p := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · simp only [hle, ↓reduceIte]
          have h1 : (p - v.val) % p = p - v.val := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have h2 : u.val + (p - v.val) = u.val + p - v.val := by omega
          rw [h2, Nat.mod_eq_of_lt (by omega)]
      rw [hdiff_eq, hmask (fSub u v).val (fSub u v).isLt]
      simp [huv]
  have hfastAdj_irr : ∀ x : Nat, fastAdj p mask x x = false := fun x => by unfold fastAdj; simp
  have hfastAdj_symm : ∀ x y : Nat, fastAdj p mask x y = fastAdj p mask y x := by
    intro x y
    by_cases hxp : x < p
    · by_cases hyp : y < p
      · have hiff : fastAdj p mask x y = true ↔ fastAdj p mask y x = true := by
          rw [hfastAdj_iff ⟨x, hxp⟩ ⟨y, hyp⟩, hfastAdj_iff ⟨y, hyp⟩ ⟨x, hxp⟩]
          have hneg_sub : fSub (⟨y, hyp⟩ : Fp p) ⟨x, hxp⟩ = fNeg (fSub ⟨x, hxp⟩ ⟨y, hyp⟩) := by
            unfold fSub; rw [fNeg_add hp0, fAdd_comm]; congr 1
            have h1 := fAdd_neg hp0 (fNeg (⟨y, hyp⟩ : Fp p))
            have h2 := congrArg (fun z => fAdd ⟨y, hyp⟩ z) h1
            rw [← fAdd_assoc, fAdd_neg hp0, fZero_add hp0, fAdd_zero hp0] at h2
            exact h2.symm
          constructor
          · rintro ⟨hne, hy⟩; refine ⟨Ne.symm hne, hneg_sub ▸ hneg_qr _ hy⟩
          · rintro ⟨hne, hy⟩
            have h2 := hneg_qr _ hy
            rw [hneg_sub] at h2
            have hnn : fNeg (fNeg (fSub (⟨x, hxp⟩ : Fp p) ⟨y, hyp⟩)) = fSub ⟨x, hxp⟩ ⟨y, hyp⟩ := by
              have h1 := fAdd_neg hp0 (fNeg (fSub (⟨x, hxp⟩ : Fp p) ⟨y, hyp⟩))
              have h3 := congrArg (fun z => fAdd (fSub ⟨x, hxp⟩ ⟨y, hyp⟩) z) h1
              rw [← fAdd_assoc, fAdd_neg hp0, fZero_add hp0, fAdd_zero hp0] at h3
              exact h3
            exact ⟨Ne.symm hne, hnn ▸ h2⟩
        cases h1 : fastAdj p mask x y <;> cases h2 : fastAdj p mask y x
        · rfl
        · exact absurd (hiff.mpr h2) (by rw [h1]; decide)
        · exact absurd (hiff.mp h1) (by rw [h2]; decide)
        · rfl
      · unfold fastAdj
        have h1 : p ≤ y := by omega
        simp [h1]
    · unfold fastAdj
      have h1 : p ≤ x := by omega
      simp [h1]
  -- Now refute any Paley clique `A` with `A.length > m`!
  intro A hcliq
  by_cases hle : A.length ≤ m
  · exact hle
  · exfalso
    have hge3 : 3 ≤ A.length := by omega
    cases A with
    | nil => simp at hge3
    | cons a0 rest1 =>
      cases rest1 with
      | nil => simp at hge3
      | cons a1 rest2 =>
        cases rest2 with
        | nil => simp at hge3
        | cons a2 rest3 =>
          have hndA := hcliq.1
          have ha01 : a0 ≠ a1 := fun he => (List.nodup_cons.mp hndA).1 (he ▸ List.mem_cons_self ..)
          -- Step 1: Affine-map `(a0, a1) ↦ (0, 1)` to get `A1` containing `0, 1, v` (`v ∈ N01`)!
          let A_orig := a0 :: a1 :: a2 :: rest3
          obtain ⟨hcliq1, hlen1, hφ0, hφ1⟩ := paley_affine_map hp hcliq
            (List.mem_cons_self ..) (List.mem_cons_of_mem a0 (List.mem_cons_self ..)) ha01
          let φ1 : Fp p → Fp p := fun x => fMul (fSub x a0) (fInv hp2 (fSub a1 a0))
          let A1 := A_orig.map φ1
          let v : Fp p := φ1 a2
          have h0A1 : fZero hp0 ∈ A1 := hφ0 ▸ List.mem_map.mpr ⟨a0, List.mem_cons_self .., rfl⟩
          have h1A1 : fOne hp2 ∈ A1 := hφ1 ▸ List.mem_map.mpr ⟨a1, List.mem_cons_of_mem a0 (List.mem_cons_self ..), rfl⟩
          have hvA1 : v ∈ A1 := List.mem_map.mpr ⟨a2, List.mem_cons_of_mem a0 (List.mem_cons_of_mem a1 (List.mem_cons_self ..)), rfl⟩
          have h01_ne : fZero hp0 ≠ fOne hp2 := fun h => by have : (0 : Nat) = 1 := congrArg Fin.val h; omega
          have h0v_ne : fZero hp0 ≠ v := by
            intro h; have hnd1 := hcliq1.1
            have hA1_eq : A1 = fZero hp0 :: fOne hp2 :: v :: rest3.map φ1 := by
              dsimp only [A1, A_orig, v]
              rw [List.map_cons, List.map_cons, List.map_cons]
              exact congrArg (· :: _) hφ0 |>.trans (congrArg (fZero hp0 :: ·) (congrArg (· :: _) hφ1))
            change A1.Nodup at hnd1
            rw [hA1_eq] at hnd1
            exact (List.nodup_cons.mp hnd1).1 (h ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have h1v_ne : fOne hp2 ≠ v := by
            intro h; have hnd1 := hcliq1.1
            have hA1_eq : A1 = fZero hp0 :: fOne hp2 :: v :: rest3.map φ1 := by
              dsimp only [A1, A_orig, v]
              rw [List.map_cons, List.map_cons, List.map_cons]
              exact congrArg (· :: _) hφ0 |>.trans (congrArg (fZero hp0 :: ·) (congrArg (· :: _) hφ1))
            change A1.Nodup at hnd1
            rw [hA1_eq] at hnd1
            exact (List.nodup_cons.mp (List.nodup_cons.mp hnd1).2).1 (h ▸ List.mem_cons_self ..)
          have hv_ge2 : 2 ≤ v.val := by
            have h1 : v.val ≠ 0 := fun hv => h0v_ne (Fin.ext hv.symm)
            have h2 : v.val ≠ 1 := fun hv => h1v_ne (Fin.ext hv.symm)
            omega
          have hadj0v : fastAdj p mask 0 v.val = true := by
            rw [hfastAdj_symm]
            exact (hfastAdj_iff v (fZero hp0)).mpr ⟨Ne.symm h0v_ne, hcliq1.2 (fZero hp0) h0A1 v hvA1 h0v_ne⟩
          have hadj1v : fastAdj p mask 1 v.val = true := by
            rw [hfastAdj_symm]
            exact (hfastAdj_iff v (fOne hp2)).mpr ⟨Ne.symm h1v_ne, hcliq1.2 (fOne hp2) h1A1 v hvA1 h1v_ne⟩
          -- Step 2: By `hcov_bool`, ONE of the 6 `S3` cross-ratios of `v` is in `reps`!
          have hcov_v := allRangeAux_sound 12 0 p _ hcov_bool v.val (Nat.zero_le _) (by simp [v.isLt])
          have hcond_v : (2 ≤ v.val && fastAdj p mask 0 v.val && fastAdj p mask 1 v.val) = true := by
            simp [hv_ge2, hadj0v, hadj1v]
          simp only [hcond_v, ↓reduceIte, List.any_eq_true, List.contains_iff_mem] at hcov_v
          obtain ⟨r, hr_orb, hr_reps⟩ := hcov_v
          -- Helper: for ANY `p0, p1, p2 ∈ A1` pairwise distinct, if `(paleyAffine p0 p1 p2).val = r ∈ reps`, contradiction!
          have hrefute_triple : ∀ (p0 p1 p2 : Fp p),
              p0 ∈ A1 → p1 ∈ A1 → p2 ∈ A1 → p0 ≠ p1 → p0 ≠ p2 → p1 ≠ p2 →
              (fMul (fSub p2 p0) (fInv hp2 (fSub p1 p0))).val = r → False := by
            intro p0 p1 p2 hp0M hp1M hp2M h01 h02 h12 hr_eq
            obtain ⟨hcliq2, hlen2, hψ0, hψ1⟩ := paley_affine_map hp hcliq1 hp0M hp1M h01
            let ψ : Fp p → Fp p := fun x => fMul (fSub x p0) (fInv hp2 (fSub p1 p0))
            let A2 := A1.map ψ
            have h0A2 : fZero hp0 ∈ A2 := hψ0 ▸ List.mem_map.mpr ⟨p0, hp0M, rfl⟩
            have h1A2 : fOne hp2 ∈ A2 := hψ1 ▸ List.mem_map.mpr ⟨p1, hp1M, rfl⟩
            have hrA2 : ψ p2 ∈ A2 := List.mem_map.mpr ⟨p2, hp2M, rfl⟩
            have hr_val : (ψ p2).val = r := hr_eq
            let C_fp := ((A2.erase (fZero hp0)).erase (fOne hp2)).erase (ψ p2)
            let C_nat : List Nat := C_fp.map Fin.val
            have hC_nd : C_nat.Nodup := nodup_map_inj (fun x y h => Fin.ext h) (((hcliq2.1.erase _).erase _).erase _)
            have hC_len : C_nat.length = A_orig.length - 3 := by
              have h01' : fZero hp0 ≠ fOne hp2 := h01_ne
              have h0r' : ψ p2 ≠ fZero hp0 := fun h => by
                have hnz : fSub p2 p0 ≠ fZero hp0 := fun he => h02 ((fSub_eq_zero_iff hp0 p2 p0).mp he).symm
                have hsnz : fSub p1 p0 ≠ fZero hp0 := fun he => h01 ((fSub_eq_zero_iff hp0 p1 p0).mp he).symm
                cases (fp_mul_eq_zero_iff hp _ _).mp h with
                | inl hx => exact hnz hx
                | inr hx =>
                  have hm := fp_mul_inv_self hp hsnz; rw [hx, fMul_zero hp0] at hm
                  have : (0 : Nat) = 1 := congrArg Fin.val hm; omega
              have h1r' : ψ p2 ≠ fOne hp2 := fun h => by
                have hsnz : fSub p1 p0 ≠ fZero hp0 := fun he => h01 ((fSub_eq_zero_iff hp0 p1 p0).mp he).symm
                have hm := congrArg (fMul (fSub p1 p0)) h
                dsimp only [ψ] at hm
                rw [fMul_comm (fSub p1 p0) (fMul _ _), fMul_assoc, fMul_comm (fInv _ _),
                    fp_mul_inv_self hp hsnz, fMul_one hp2, fMul_one hp2] at hm
                have h2 := congrArg (fun z => fAdd z p0) hm
                rw [fSub_add_cancel hp0, fSub_add_cancel hp0] at h2
                exact h12 h2.symm
              have h1_in : fOne hp2 ∈ A2.erase (fZero hp0) := (List.mem_erase_of_ne (Ne.symm h01')).mpr h1A2
              have hr_in : ψ p2 ∈ (A2.erase (fZero hp0)).erase (fOne hp2) :=
                (List.mem_erase_of_ne h1r').mpr ((List.mem_erase_of_ne h0r').mpr hrA2)
              dsimp only [C_nat, C_fp]
              rw [List.length_map, List.length_erase_of_mem hr_in,
                  List.length_erase_of_mem h1_in, List.length_erase_of_mem h0A2, hlen2, hlen1]
              dsimp only [A_orig]; omega
            have hC_sub : ∀ x ∈ C_nat, x < p ∧ 2 ≤ x ∧ fastAdj p mask 0 x = true ∧
                fastAdj p mask 1 x = true ∧ fastAdj p mask r x = true := by
              intro x hx
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
              have hne_r : w ≠ ψ p2 := fun he => by
                subst he; exact (List.Nodup.mem_erase_iff ((hcliq2.1.erase _).erase _)).mp hw |>.1 rfl
              have hw1 : w ∈ (A2.erase (fZero hp0)).erase (fOne hp2) := List.mem_of_mem_erase hw
              have hne_1 : w ≠ fOne hp2 := fun he => by
                subst he; exact (List.Nodup.mem_erase_iff (hcliq2.1.erase _)).mp hw1 |>.1 rfl
              have hw2 : w ∈ A2.erase (fZero hp0) := List.mem_of_mem_erase hw1
              have hne_0 : w ≠ fZero hp0 := fun he => by
                subst he; exact (List.Nodup.mem_erase_iff hcliq2.1).mp hw2 |>.1 rfl
              have hwA2 : w ∈ A2 := List.mem_of_mem_erase hw2
              have hw_ge2 : 2 ≤ w.val := by
                have c0 : w.val ≠ 0 := fun hv => hne_0 (Fin.ext hv)
                have c1 : w.val ≠ 1 := fun hv => hne_1 (Fin.ext hv)
                omega
              have ha0 : fastAdj p mask 0 w.val = true := by
                rw [hfastAdj_symm]; exact (hfastAdj_iff w (fZero hp0)).mpr ⟨hne_0, hcliq2.2 (fZero hp0) h0A2 w hwA2 (Ne.symm hne_0)⟩
              have ha1 : fastAdj p mask 1 w.val = true := by
                rw [hfastAdj_symm]; exact (hfastAdj_iff w (fOne hp2)).mpr ⟨hne_1, hcliq2.2 (fOne hp2) h1A2 w hwA2 (Ne.symm hne_1)⟩
              have har : fastAdj p mask r w.val = true := by
                rw [← hr_val, hfastAdj_symm]; exact (hfastAdj_iff w (ψ p2)).mpr ⟨hne_r, hcliq2.2 (ψ p2) hrA2 w hwA2 (Ne.symm hne_r)⟩
              exact ⟨w.isLt, hw_ge2, ha0, ha1, har⟩
            have hC_cl : ∀ x ∈ C_nat, ∀ y ∈ C_nat, x ≠ y → fastAdj p mask x y = true := by
              intro x hx y hy hxy
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
              have huA2 : u ∈ A2 := List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hu))
              have hwA2 : w ∈ A2 := List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
              have huw : u ≠ w := fun he => hxy (congrArg Fin.val he)
              exact (hfastAdj_iff u w).mpr ⟨huw, hcliq2.2 w hwA2 u huA2 (Ne.symm huw)⟩
            have hlt := hrefs r hr_reps C_nat hC_nd hC_sub hC_cl
            rw [hC_len] at hlt
            dsimp only [A_orig] at hlt hle; omega
          -- Helper: connect `powModAux p 12 (p - 2) (x.val % p) 1 = (fInv hp2 x).val`!
          have hpowMod_inv : ∀ x : Fp p, powModAux p 12 (p - 2) (x.val % p) 1 = (fInv hp2 x).val := by
            intro x
            rw [Nat.mod_eq_of_lt x.isLt]
            have h1 := powModAux_eq_fPow hp2 12 (p - 2) x (fOne hp2) (by omega)
            rw [fOne_mul hp2] at h1
            exact h1
          -- Match each of the 6 elements in `orb` to one of the 6 permutations of `(0, 1, v)`!
          have h1mv_val : (fSub (fOne hp2) v).val = (p + 1 - v.val) % p := by
            dsimp only [fSub, fAdd, fNeg, fOne]
            have hvL := v.isLt
            have h1 : (p - v.val) % p = p - v.val := Nat.mod_eq_of_lt (by omega)
            rw [h1]; congr 1; omega
          have hvm1_val : (fSub v (fOne hp2)).val = v.val - 1 := by
            dsimp only [fSub, fAdd, fNeg, fOne]
            have hvL := v.isLt
            have h1 : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
            rw [h1]
            have h2 : v.val + (p - 1) = (v.val - 1) + p := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hinv_neg1 : fInv hp2 (fNeg (fOne hp2)) = fNeg (fOne hp2) := by
            have hneg1_nz : fNeg (fOne hp2) ≠ fZero hp0 := fun hz => by
              have h1 := congrArg (fAdd (fOne hp2)) hz
              rw [fAdd_neg hp0, fAdd_zero hp0] at h1
              have : (0 : Nat) = 1 := congrArg Fin.val h1; omega
            apply fp_mul_left_cancel hp hneg1_nz
            rw [fp_mul_inv_self hp hneg1_nz, fNeg_mul hp0, fMul_neg hp0, fMul_one hp2]
            have h1 := fAdd_neg hp0 (fNeg (fOne hp2))
            have h2 := congrArg (fun z => fAdd (fOne hp2) z) h1
            rw [← fAdd_assoc, fAdd_neg hp0, fZero_add hp0, fAdd_zero hp0] at h2
            exact h2.symm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr_orb
          rcases hr_orb with rfl | rfl | rfl | rfl | rfl | rfl
          · -- (1) `r = v`: `(0, 1, v)`
            apply hrefute_triple (fZero hp0) (fOne hp2) v h0A1 h1A1 hvA1 h01_ne h0v_ne h1v_ne
            have hs0 : fSub v (fZero hp0) = v := by unfold fSub; rw [fNeg_zero hp0, fAdd_zero hp0]
            have hs1 : fSub (fOne hp2) (fZero hp0) = fOne hp2 := by unfold fSub; rw [fNeg_zero hp0, fAdd_zero hp0]
            rw [hs0, hs1]; unfold fInv; rw [fOne_pow hp2, fMul_one hp2]
          · -- (2) `r = (p + 1 - v) % p = (1 - v).val`: `(1, 0, v)`
            apply hrefute_triple (fOne hp2) (fZero hp0) v h1A1 h0A1 hvA1 (Ne.symm h01_ne) h1v_ne h0v_ne
            have hs1 : fSub (fZero hp0) (fOne hp2) = fNeg (fOne hp2) := by unfold fSub; rw [fZero_add hp0]
            rw [hs1, hinv_neg1, fMul_neg hp0, fMul_one hp2]
            have hnv : fNeg (fSub v (fOne hp2)) = fSub (fOne hp2) v := by
              unfold fSub; rw [fNeg_add hp0, fAdd_comm]; congr 1
              have h1 := fAdd_neg hp0 (fNeg (fOne hp2))
              have h2 := congrArg (fun z => fAdd (fOne hp2) z) h1
              rw [← fAdd_assoc, fAdd_neg hp0, fZero_add hp0, fAdd_zero hp0] at h2
              exact h2
            rw [hnv, h1mv_val]
          · -- (3) `r = v⁻¹`: `(0, v, 1)`
            apply hrefute_triple (fZero hp0) v (fOne hp2) h0A1 hvA1 h1A1 h0v_ne h01_ne (Ne.symm h1v_ne)
            have hs1 : fSub (fOne hp2) (fZero hp0) = fOne hp2 := by unfold fSub; rw [fNeg_zero hp0, fAdd_zero hp0]
            have hsv : fSub v (fZero hp0) = v := by unfold fSub; rw [fNeg_zero hp0, fAdd_zero hp0]
            rw [hs1, hsv, fOne_mul hp2]; exact (hpowMod_inv v).symm
          · -- (4) `r = (1 - v)⁻¹`: `(1, v, 0)`
            apply hrefute_triple (fOne hp2) v (fZero hp0) h1A1 hvA1 h0A1 h1v_ne (Ne.symm h01_ne) (Ne.symm h0v_ne)
            have hs0 : fSub (fZero hp0) (fOne hp2) = fNeg (fOne hp2) := by unfold fSub; rw [fZero_add hp0]
            rw [hs0, fNeg_mul hp0, fOne_mul hp2]
            have hneg_inv : fNeg (fInv hp2 (fSub v (fOne hp2))) = fInv hp2 (fSub (fOne hp2) v) := by
              have h1mv_nz : fSub (fOne hp2) v ≠ fZero hp0 := fun h => h1v_ne ((fSub_eq_zero_iff hp0 _ _).mp h)
              have hvm1_nz : fSub v (fOne hp2) ≠ fZero hp0 := fun h => h1v_ne ((fSub_eq_zero_iff hp0 _ _).mp h).symm
              apply fp_mul_left_cancel hp h1mv_nz
              rw [fp_mul_inv_self hp h1mv_nz]
              have hneg : fSub (fOne hp2) v = fNeg (fSub v (fOne hp2)) := by
                unfold fSub; rw [fNeg_add hp0, fAdd_comm]; congr 1
                have h1 := fAdd_neg hp0 (fNeg (fOne hp2))
                have h2 := congrArg (fun z => fAdd (fOne hp2) z) h1
                rw [← fAdd_assoc, fAdd_neg hp0, fZero_add hp0, fAdd_zero hp0] at h2
                exact h2.symm
              rw [hneg, fNeg_mul hp0, fMul_neg hp0, fp_mul_inv_self hp hvm1_nz]
              have h1 := fAdd_neg hp0 (fNeg (fOne hp2))
              have h2 := congrArg (fun z => fAdd (fOne hp2) z) h1
              rw [← fAdd_assoc, fAdd_neg hp0, fZero_add hp0, fAdd_zero hp0] at h2
              exact h2
            rw [hneg_inv, ← hpowMod_inv (fSub (fOne hp2) v), h1mv_val]
          · -- (5) `r = (1 - v⁻¹)`: `(v, 0, 1)`
            apply hrefute_triple v (fZero hp0) (fOne hp2) hvA1 h0A1 h1A1 (Ne.symm h0v_ne) (Ne.symm h1v_ne) h01_ne
            have hs0 : fSub (fZero hp0) v = fNeg v := by unfold fSub; rw [fZero_add hp0]
            have hinv_nv : fInv hp2 (fNeg v) = fNeg (fInv hp2 v) := by
              have hvnz : v ≠ fZero hp0 := Ne.symm h0v_ne
              have hnvnz : fNeg v ≠ fZero hp0 := fun h => by
                have h1 := congrArg (fAdd v) h; rw [fAdd_neg hp0, fAdd_zero hp0] at h1; exact hvnz h1.symm
              apply fp_mul_left_cancel hp hnvnz
              rw [fp_mul_inv_self hp hnvnz, fNeg_mul hp0, fMul_neg hp0, fp_mul_inv_self hp hvnz]
              have h1 := fAdd_neg hp0 (fNeg (fOne hp2))
              have h2 := congrArg (fun z => fAdd (fOne hp2) z) h1
              rw [← fAdd_assoc, fAdd_neg hp0, fZero_add hp0, fAdd_zero hp0] at h2
              exact h2.symm
            rw [hs0, hinv_nv, fMul_neg hp0, fSub_mul hp0, fOne_mul hp2, fp_mul_inv_self hp (Ne.symm h0v_ne)]
            have hneg_eq : fNeg (fSub (fInv hp2 v) (fOne hp2)) = fSub (fOne hp2) (fInv hp2 v) := by
              unfold fSub; rw [fNeg_add hp0, fAdd_comm]; congr 1
              have h1 := fAdd_neg hp0 (fNeg (fOne hp2))
              have h2 := congrArg (fun z => fAdd (fOne hp2) z) h1
              rw [← fAdd_assoc, fAdd_neg hp0, fZero_add hp0, fAdd_zero hp0] at h2
              exact h2
            rw [hneg_eq, hpowMod_inv v]
            dsimp only [fSub, fAdd, fNeg, fOne]
            have hiL := (fInv hp2 v).isLt
            have hi_nz : (fInv hp2 v).val ≠ 0 := fun h0 => by
              have hm := fp_mul_inv_self hp (Ne.symm h0v_ne)
              rw [show fInv hp2 v = fZero hp0 from Fin.ext h0, fMul_zero hp0] at hm
              have : (0 : Nat) = 1 := congrArg Fin.val hm; omega
            have h1 : (p - (fInv hp2 v).val) % p = p - (fInv hp2 v).val := Nat.mod_eq_of_lt (by omega)
            rw [h1]; congr 1; omega
          · -- (6) `r = v · (v - 1)⁻¹`: `(v, 1, 0)`
            apply hrefute_triple v (fOne hp2) (fZero hp0) hvA1 h1A1 h0A1 (Ne.symm h1v_ne) (Ne.symm h0v_ne) (Ne.symm h01_ne)
            have hs0 : fSub (fZero hp0) v = fNeg v := by unfold fSub; rw [fZero_add hp0]
            have hneg_inv : fInv hp2 (fSub (fOne hp2) v) = fNeg (fInv hp2 (fSub v (fOne hp2))) := by
              have h1mv_nz : fSub (fOne hp2) v ≠ fZero hp0 := fun h => h1v_ne ((fSub_eq_zero_iff hp0 _ _).mp h)
              have hvm1_nz : fSub v (fOne hp2) ≠ fZero hp0 := fun h => h1v_ne ((fSub_eq_zero_iff hp0 _ _).mp h).symm
              apply fp_mul_left_cancel hp h1mv_nz
              rw [fp_mul_inv_self hp h1mv_nz]
              have hneg : fSub (fOne hp2) v = fNeg (fSub v (fOne hp2)) := by
                unfold fSub; rw [fNeg_add hp0, fAdd_comm]; congr 1
                have h1 := fAdd_neg hp0 (fNeg (fOne hp2))
                have h2 := congrArg (fun z => fAdd (fOne hp2) z) h1
                rw [← fAdd_assoc, fAdd_neg hp0, fZero_add hp0, fAdd_zero hp0] at h2
                exact h2.symm
              rw [hneg, fNeg_mul hp0, fMul_neg hp0, fp_mul_inv_self hp hvm1_nz]
              have h1 := fAdd_neg hp0 (fNeg (fOne hp2))
              have h2 := congrArg (fun z => fAdd (fOne hp2) z) h1
              rw [← fAdd_assoc, fAdd_neg hp0, fZero_add hp0, fAdd_zero hp0] at h2
              exact h2.symm
            rw [hs0, hneg_inv, fNeg_mul hp0, fMul_neg hp0]
            have hnn : fNeg (fNeg (fMul v (fInv hp2 (fSub v (fOne hp2))))) = fMul v (fInv hp2 (fSub v (fOne hp2))) := by
              have h1 := fAdd_neg hp0 (fNeg (fMul v (fInv hp2 (fSub v (fOne hp2)))))
              have h2 := congrArg (fun z => fAdd (fMul v (fInv hp2 (fSub v (fOne hp2)))) z) h1
              rw [← fAdd_assoc, fAdd_neg hp0, fZero_add hp0, fAdd_zero hp0] at h2
              exact h2
            rw [hnn, ← hvm1_val, hpowMod_inv (fSub v (fOne hp2))]; rfl

/-- Depth-12 balanced trial-division primality certificate checker (ZERO `maxRecDepth`!). -/
def checkPrimeTrial (p : Nat) : Bool :=
  2 ≤ p && allRangeAux 12 2 (p - 2) (fun d => if d * d ≤ p then p % d != 0 else true)

theorem isPrime_of_trial_div {p : Nat} (h : checkPrimeTrial p = true) : IsPrime p := by
  unfold checkPrimeTrial at h
  have h1 := Bool.and_eq_true_iff.mp h
  have hp2 : 2 ≤ p := of_decide_eq_true h1.1
  refine ⟨hp2, fun d hd2 hdp hdvd => ?_⟩
  obtain ⟨q, hq⟩ := hdvd
  have hq2 : 2 ≤ q := by
    by_cases h0 : q = 0
    · rw [h0, Nat.mul_zero] at hq; omega
    · by_cases h1q : q = 1
      · rw [h1q, Nat.mul_one] at hq; omega
      · omega
  have hqp : q < p := by
    have : 2 * q ≤ d * q := Nat.mul_le_mul_right q hd2
    omega
  by_cases hsq : d * d ≤ p
  · have hc := allRangeAux_sound 12 2 (p - 2) _ h1.2 d hd2 (by omega)
    simp only [hsq, ↓reduceIte, bne_iff_ne] at hc
    exact hc (Nat.mod_eq_zero_of_dvd ⟨q, hq⟩)
  · have hqsq : q * q ≤ p := by
      have hqd : q ≤ d := by
        by_cases hlt : d < q
        · have : d * d < d * q := Nat.mul_lt_mul_of_pos_left hlt (by omega)
          omega
        · omega
      have : q * q ≤ d * q := Nat.mul_le_mul_right q hqd
      omega
    have hc := allRangeAux_sound 12 2 (p - 2) _ h1.2 q hq2 (by omega)
    simp only [hqsq, ↓reduceIte, bne_iff_ne] at hc
    exact hc (Nat.mod_eq_zero_of_dvd ⟨d, by rw [Nat.mul_comm]; exact hq⟩)

theorem isPaleyClique_of_witness {p : Nat} (mask : Nat) (hp : IsPrime p) (hp_lt : p ≤ 4096)
    (hmask_eq : qrMaskCalc p = mask)
    (W : List Nat)
    (hbound : W.all (fun a => decide (a < p)) = true)
    (hnd : W.Nodup)
    (hpair : W.all (fun a => W.all (fun b => if a == b then true else fastAdj p mask b a)) = true) :
    ∃ A : List (Fp p), A.length = W.length ∧ IsPaleyClique (prime_ge_two hp) A := by
  have hp0 : 0 < p := prime_pos hp
  have hp2 : 2 ≤ p := prime_ge_two hp
  let toFp : Nat → Fp p := fun a => ⟨a % p, Nat.mod_lt a hp0⟩
  have hlt : ∀ a ∈ W, a < p := fun a ha => of_decide_eq_true ((List.all_eq_true.mp hbound) a ha)
  refine ⟨W.map toFp, List.length_map _, ?_, ?_⟩
  · have aux : ∀ (L : List Nat), L.Nodup → (∀ a ∈ L, a < p) → (L.map toFp).Nodup := by
      intro L hL hLlt; induction L with
      | nil => simp
      | cons x xs ih =>
        have hL' := List.nodup_cons.mp hL
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hL'.2 (fun a ha => hLlt a (List.mem_cons_of_mem x ha))⟩
        obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
        have hxlt := hLlt x (List.mem_cons_self ..)
        have hylt := hLlt y (List.mem_cons_of_mem x hy)
        have hval : y % p = x % p := congrArg Fin.val hyx
        rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at hval
        exact hL'.1 (hval ▸ hy)
    exact aux W hnd hlt
  · intro u hu w hw huw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
    have haL := hlt a ha; have hbL := hlt b hb
    have hab : a ≠ b := fun he => huw (congrArg toFp he)
    have hpab := (List.all_eq_true.mp ((List.all_eq_true.mp hpair) a ha)) b hb
    have hbeq : (a == b) = false := beq_eq_false_iff_ne.mpr hab
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hpab
    unfold fastAdj at hpab
    have hne' : (b == a) = false := beq_eq_false_iff_ne.mpr (Ne.symm hab)
    have hna : ¬ (p ≤ a) := by omega
    have hnb : ¬ (p ≤ b) := by omega
    simp only [hne', hna, hnb, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hpab
    rw [← hmask_eq, testBit_qrMaskCalc hp_lt] at hpab
    obtain ⟨y, hy1, hylt, hysq⟩ := hpab
    refine ⟨⟨y, hylt⟩, fun h0 => by have : y = 0 := congrArg Fin.val h0; omega, Fin.ext ?_⟩
    dsimp only [fPow, fMul, fOne, fSub, fAdd, fNeg, toFp]
    rw [Nat.mul_one, Nat.mod_eq_of_lt hylt, hysq, Nat.mod_eq_of_lt haL, Nat.mod_eq_of_lt hbL]
    by_cases hle : a ≤ b
    · simp only [hle, ↓reduceIte]
      by_cases ha0 : a = 0
      · subst ha0; simp [Nat.mod_eq_of_lt hbL]
      · have h1 : (p - a) % p = p - a := Nat.mod_eq_of_lt (by omega)
        rw [h1]; have h2 : b + (p - a) = (b - a) + p := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · simp only [hle, ↓reduceIte]
      have h1 : (p - a) % p = p - a := Nat.mod_eq_of_lt (by omega)
      rw [h1]; have h2 : b + (p - a) = b + p - a := by omega
      rw [h2, Nat.mod_eq_of_lt (by omega)]

/-! #### Fast GMP-Bitmask Clique-Certificate Verifier (`checkBitCert`) -/

/-- Cyclic neighbor bitmask of vertex `u < p` in `Paley(p)` using 2 shifts + 1 mask (GMP C ops!). -/
def nbrMask (p mask fullMask u : Nat) : Nat :=
  ((mask <<< u) ||| (mask >>> (p - u))) &&& fullMask

/-- Bitmask of a list of natural vertex indices. -/
def listMask : List Nat → Nat
  | []      => 0
  | u :: us => (1 <<< u) ||| listMask us

theorem testBit_listMask (L : List Nat) (x : Nat) :
    (listMask L).testBit x = true ↔ x ∈ L := by
  induction L with
  | nil => simp [listMask]
  | cons u us ih =>
    simp only [listMask, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, Nat.testBit_shiftLeft]
    constructor
    · rintro (h | hm)
      · have h12 := Bool.and_eq_true_iff.mp h
        have hle : u ≤ x := of_decide_eq_true h12.1
        have hsub : x - u = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h12.2
        exact Or.inl (by omega)
      · exact Or.inr hm
    · rintro (rfl | hm)
      · exact Or.inl (by simp)
      · exact Or.inr hm

theorem testBit_two_pow_sub_one (p x : Nat) :
    ((1 <<< p) - 1).testBit x = decide (x < p) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.testBit_two_pow_sub_one p x

theorem testBit_nbrMask {p mask : Nat} (hp : IsPrime p) (hp_lt : p ≤ 4096)
    (hmask_eq : qrMaskCalc p = mask) {u : Nat} (hu : u < p) (v : Nat) :
    (nbrMask p mask ((1 <<< p) - 1) u).testBit v = fastAdj p mask v u := by
  have hmask_bound : ∀ z : Nat, mask.testBit z = true → 1 ≤ z ∧ z < p := by
    intro z hz
    rw [← hmask_eq, testBit_qrMaskCalc hp_lt] at hz
    obtain ⟨y, hy1, hylt, hsq⟩ := hz
    refine ⟨?_, by rw [← hsq]; exact Nat.mod_lt _ (prime_pos hp)⟩
    by_cases hz0 : z = 0
    · exfalso
      have hdvd : p ∣ y * y := Nat.dvd_of_mod_eq_zero (by rw [hsq, hz0])
      cases prime_dvd_mul hp hdvd with
      | inl h => exact prime_not_dvd_of_lt hp hy1 hylt h
      | inr h => exact prime_not_dvd_of_lt hp hy1 hylt h
    · omega
  unfold nbrMask fastAdj
  rw [Nat.testBit_and, Nat.testBit_or, testBit_two_pow_sub_one]
  by_cases hvp : v < p
  · have hnv : ¬ (p ≤ v) := by omega
    have hnu : ¬ (p ≤ u) := by omega
    simp only [hvp, decide_true, Bool.and_true]
    by_cases hvu : v = u
    · subst hvu
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
      rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      have h1 : mask.testBit 0 = false := by
        cases h0 : mask.testBit 0 with | false => rfl | true => exfalso; have := hmask_bound 0 h0; omega
      have h2 : mask.testBit (p - v + v) = false := by
        cases h0 : mask.testBit (p - v + v) with | false => rfl | true => exfalso; have := hmask_bound _ h0; omega
      simp [h1, h2]
    · have hne : (v == u) = false := beq_eq_false_iff_ne.mpr hvu
      simp only [hne, hnv, hnu, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      by_cases hle : u ≤ v
      · have hhi : mask.testBit (p - u + v) = false := by
          cases h0 : mask.testBit (p - u + v) with | false => rfl | true => exfalso; have := hmask_bound _ h0; omega
        simp only [hle, decide_true, Bool.true_and, hhi, Bool.or_false, ↓reduceIte]
      · have hidx : p - u + v = v + p - u := by omega
        simp only [hle, decide_false, Bool.false_and, Bool.false_or, ↓reduceIte, hidx]
  · have hge : p ≤ v := by omega
    simp [hvp, hge]

/-- Check that `cls` is an independent set under `nbrMask` in `O(|cls|)` GMP ops! -/
def isIndepClass (p mask fullMask : Nat) (cls : List Nat) : Bool :=
  let cm := listMask cls
  cls.all (fun u => decide (u < p) && ((cm &&& nbrMask p mask fullMask u) == 0))

mutual
def checkBitCert (p mask fullMask : Nat) (V k : Nat) : BitCliqueCert → Bool
  | .leaf vs =>
    decide (vs.length < k) && ((V &&& listMask vs) == V)
  | .cover classes branches =>
    if k == 0 then false
    else
      decide (classes.length < k) &&
      classes.all (isIndepClass p mask fullMask) &&
      let clsCov := classes.foldl (fun acc cls => acc ||| listMask cls) 0
      checkBitBranches p mask fullMask (k - 1) V clsCov branches

def checkBitBranches (p mask fullMask kSub : Nat) (V cov : Nat) : List (Nat × BitCliqueCert) → Bool
  | [] => (V &&& cov) == V
  | (u, sub) :: rest =>
    decide (u < p) &&
    checkBitCert p mask fullMask (V &&& nbrMask p mask fullMask u) kSub sub &&
    checkBitBranches p mask fullMask kSub (V &&& (fullMask ^^^ (1 <<< u))) (cov ||| (1 <<< u)) rest
end

/-- `Nodup` list length bound against any covering list (`nodup_length_le_of_subset`). -/
theorem nodup_length_le_of_subset : ∀ (C vs : List Nat), C.Nodup → (∀ x ∈ C, x ∈ vs) → C.length ≤ vs.length := by
  intro C; induction C with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a as ih =>
    intro vs hnd hsub
    have hnd' := List.nodup_cons.mp hnd
    have ha : a ∈ vs := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ vs.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun he => by subst he; exact hnd'.1 hx)).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih (vs.erase a) hnd'.2 hsub'
    have hlen : (vs.erase a).length = vs.length - 1 := List.length_erase_of_mem ha
    have hpos : 0 < vs.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

/-- Any clique `C` of size `> classes.length` with each `cls ∈ classes` independent has an uncovered vertex! -/
theorem exists_uncovered_of_indep_classes (adj : Nat → Nat → Bool) :
    ∀ (classes : List (List Nat)) (C : List Nat) (acc : Nat),
      C.Nodup →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj x y = true) →
      (∀ cls ∈ classes, ∀ u ∈ cls, ∀ v ∈ cls, adj u v = false) →
      (∀ x ∈ C, acc.testBit x = false) →
      classes.length < C.length →
      ∃ w ∈ C, (classes.foldl (fun a cls => a ||| listMask cls) acc).testBit w = false := by
  intro classes; induction classes with
  | nil =>
    intro C acc _ _ _ hacc hlen
    cases C with
    | nil => simp at hlen
    | cons x _ => exact ⟨x, List.mem_cons_self .., hacc x (List.mem_cons_self ..)⟩
  | cons cls rest ih =>
    intro C acc hnd hcl hind hacc hlen
    simp only [List.length_cons] at hlen
    simp only [List.foldl_cons]
    let C' := C.filter (fun x => !(listMask cls).testBit x)
    have hC'_gt : rest.length < C'.length := by
      let C1 := C.filter (fun x => (listMask cls).testBit x)
      have hpart : ∀ (L : List Nat) (f : Nat → Bool),
          (L.filter f).length + (L.filter (fun x => !f x)).length = L.length := by
        intro L f; induction L with
        | nil => rfl
        | cons a as iha => simp only [List.filter_cons, List.length_cons]; cases f a <;> simp <;> omega
      have hsum := hpart C (fun x => (listMask cls).testBit x)
      have hC1_le1 : C1.length ≤ 1 := by
        have hC1_nd : C1.Nodup := hnd.filter (fun x => (listMask cls).testBit x)
        cases hC1 : C1 with
        | nil => simp
        | cons a as =>
          cases as with
          | nil => simp
          | cons b bs =>
            exfalso
            rw [hC1] at hC1_nd
            have hab : a ≠ b := fun he => (List.nodup_cons.mp hC1_nd).1 (he ▸ List.mem_cons_self ..)
            have ha1 : a ∈ C1 := by rw [hC1]; exact List.mem_cons_self ..
            have hb1 : b ∈ C1 := by rw [hC1]; exact List.mem_cons_of_mem a (List.mem_cons_self ..)
            have haC : a ∈ C := (List.mem_filter.mp ha1).1
            have hbC : b ∈ C := (List.mem_filter.mp hb1).1
            have haM : a ∈ cls := (testBit_listMask cls a).mp (List.mem_filter.mp ha1).2
            have hbM : b ∈ cls := (testBit_listMask cls b).mp (List.mem_filter.mp hb1).2
            have hT := hcl a haC b hbC hab
            have hF := hind cls (List.mem_cons_self ..) a haM b hbM
            rw [hT] at hF; exact Bool.noConfusion hF
      dsimp only [C1, C'] at hC1_le1 ⊢; omega
    have hacc' : ∀ x ∈ C', (acc ||| listMask cls).testBit x = false := by
      intro x hx
      have h1 := hacc x (List.mem_filter.mp hx).1
      have h2 : (listMask cls).testBit x = false := by
        have hb := (List.mem_filter.mp hx).2
        cases ht : (listMask cls).testBit x <;> simp_all
      rw [Nat.testBit_or, h1, h2]; rfl
    obtain ⟨w, hwC', hwF⟩ := ih C' (acc ||| listMask cls) (hnd.filter _)
      (fun x hx y hy hne => hcl x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1 hne)
      (fun c hc => hind c (List.mem_cons_of_mem cls hc)) hacc' hC'_gt
    exact ⟨w, (List.mem_filter.mp hwC').1, hwF⟩

-- Structural size of `BitCliqueCert` for clean strong induction.
mutual
def bitCertSize : BitCliqueCert → Nat
  | .leaf _ => 1
  | .cover _ branches => 1 + bitBranchesSize branches

def bitBranchesSize : List (Nat × BitCliqueCert) → Nat
  | [] => 0
  | (_, sub) :: rest => 1 + bitCertSize sub + bitBranchesSize rest
end

/-- **SOUNDNESS OF `checkBitCert` (`checkBitCert_sound_top`):**
    If `checkBitCert p mask ((1 <<< p) - 1) V k cert = true`, then NO `k`-clique lies inside bitmask `V`! -/
theorem checkBitCert_sound_top {p mask : Nat} (hp : IsPrime p) (hp_lt : p ≤ 4096)
    (hmask_eq : qrMaskCalc p = mask)
    (hsym : ∀ x y : Nat, fastAdj p mask x y = fastAdj p mask y x)
    (cert : BitCliqueCert) (V k : Nat)
    (hchk : checkBitCert p mask ((1 <<< p) - 1) V k cert = true) :
    ∀ C : List Nat, C.Nodup → (∀ x ∈ C, x < p ∧ V.testBit x = true) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → fastAdj p mask x y = true) → C.length < k := by
  let fullMask := (1 <<< p) - 1
  have hmain : ∀ (sz : Nat) (cert : BitCliqueCert), bitCertSize cert ≤ sz →
      ∀ (V k : Nat), checkBitCert p mask fullMask V k cert = true →
      ∀ C : List Nat, C.Nodup → (∀ x ∈ C, x < p ∧ V.testBit x = true) →
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → fastAdj p mask x y = true) → C.length < k := by
    intro sz; induction sz with
    | zero =>
      intro cert hsz
      cases cert <;> simp [bitCertSize] at hsz
    | succ sz ih =>
      intro cert hsz V k hchk C hnd hV hcl
      cases cert with
      | leaf vs =>
        unfold checkBitCert at hchk
        have h12 := Bool.and_eq_true_iff.mp hchk
        have hlt : vs.length < k := of_decide_eq_true h12.1
        have hand : V &&& listMask vs = V := beq_iff_eq.mp h12.2
        have hsub : ∀ x ∈ C, x ∈ vs := fun x hx => by
          have hVx := (hV x hx).2
          rw [← hand, Nat.testBit_and] at hVx
          exact (testBit_listMask vs x).mp (Bool.and_eq_true_iff.mp hVx).2
        exact Nat.lt_of_le_of_lt (nodup_length_le_of_subset C vs hnd hsub) hlt
      | cover classes branches =>
        simp only [bitCertSize] at hsz
        unfold checkBitCert at hchk
        cases k with
        | zero => simp at hchk
        | succ k' =>
          simp only [Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel] at hchk
          have h12 := Bool.and_eq_true_iff.mp hchk
          have h1a := Bool.and_eq_true_iff.mp h12.1
          have hcls_lt : classes.length < k' + 1 := of_decide_eq_true h1a.1
          have hind_all : classes.all (isIndepClass p mask fullMask) = true := h1a.2
          have hbr : checkBitBranches p mask fullMask k' V
              (classes.foldl (fun acc cls => acc ||| listMask cls) 0) branches = true := h12.2
          by_cases hlt : C.length < k' + 1
          · exact hlt
          · exfalso
            have hgt : classes.length < C.length := by omega
            have hind : ∀ cls ∈ classes, ∀ u ∈ cls, ∀ v ∈ cls, fastAdj p mask u v = false := by
              intro cls hcls u hu v hv
              have hi := (List.all_eq_true.mp hind_all) cls hcls
              unfold isIndepClass at hi
              have hiu := (List.all_eq_true.mp hi) u hu
              have hiu12 := Bool.and_eq_true_iff.mp hiu
              have hu_lt : u < p := of_decide_eq_true hiu12.1
              have hzero : listMask cls &&& nbrMask p mask fullMask u = 0 := beq_iff_eq.mp hiu12.2
              have hbit : (listMask cls &&& nbrMask p mask fullMask u).testBit v = false := by
                rw [hzero]; exact Nat.zero_testBit v
              rw [Nat.testBit_and, (testBit_listMask cls v).mpr hv, Bool.true_and,
                  testBit_nbrMask hp hp_lt hmask_eq hu_lt v, hsym] at hbit
              exact hbit
            obtain ⟨w, hwC, hwF⟩ := exists_uncovered_of_indep_classes (fastAdj p mask) classes C 0
              hnd hcl hind (fun x _ => Nat.zero_testBit x) hgt
            have hbr_sound : ∀ (brs : List (Nat × BitCliqueCert)) (V' cov : Nat),
                bitBranchesSize brs ≤ sz →
                checkBitBranches p mask fullMask k' V' cov brs = true →
                (∀ x ∈ C, x < p ∧ V'.testBit x = true) →
                (∃ w0 ∈ C, cov.testBit w0 = false) → C.length ≤ k' := by
              intro brs; induction brs with
              | nil =>
                intro V' cov _ hchkB hV' hunc
                unfold checkBitBranches at hchkB
                have hand : V' &&& cov = V' := beq_iff_eq.mp hchkB
                obtain ⟨w0, hw0C, hw0F⟩ := hunc
                have hVw := (hV' w0 hw0C).2
                rw [← hand, Nat.testBit_and, hw0F, Bool.and_false] at hVw
                exact Bool.noConfusion hVw
              | cons hd tl ihtl =>
                intro V' cov hbsz hchkB hV' hunc
                rcases hd with ⟨u, sub⟩
                simp only [bitBranchesSize] at hbsz
                unfold checkBitBranches at hchkB
                have hb12 := Bool.and_eq_true_iff.mp hchkB
                have hb1a := Bool.and_eq_true_iff.mp hb12.1
                have hu_lt : u < p := of_decide_eq_true hb1a.1
                have hsub_ok : checkBitCert p mask fullMask (V' &&& nbrMask p mask fullMask u) k' sub = true := hb1a.2
                have htl_ok : checkBitBranches p mask fullMask k' (V' &&& (fullMask ^^^ (1 <<< u))) (cov ||| (1 <<< u)) tl = true := hb12.2
                by_cases huC : u ∈ C
                · let C' := C.erase u
                  have hC'nd : C'.Nodup := hnd.erase u
                  have hC'V : ∀ x ∈ C', x < p ∧ (V' &&& nbrMask p mask fullMask u).testBit x = true := by
                    intro x hx
                    have hne : x ≠ u := fun he => by subst he; exact (List.Nodup.mem_erase_iff hnd).mp hx |>.1 rfl
                    have hxC : x ∈ C := List.mem_of_mem_erase hx
                    refine ⟨(hV' x hxC).1, ?_⟩
                    rw [Nat.testBit_and, (hV' x hxC).2, Bool.true_and,
                        testBit_nbrMask hp hp_lt hmask_eq hu_lt x]
                    exact hcl x hxC u huC hne
                  have hC'cl : ∀ x ∈ C', ∀ y ∈ C', x ≠ y → fastAdj p mask x y = true :=
                    fun x hx y hy hxy => hcl x (List.mem_of_mem_erase hx) y (List.mem_of_mem_erase hy) hxy
                  have hlt' := ih sub (by omega) (V' &&& nbrMask p mask fullMask u) k' hsub_ok C' hC'nd hC'V hC'cl
                  have hlen' : C'.length = C.length - 1 := List.length_erase_of_mem huC
                  have hpos : 0 < C.length := List.length_pos_of_mem huC
                  omega
                · have hV'' : ∀ x ∈ C, x < p ∧ (V' &&& (fullMask ^^^ (1 <<< u))).testBit x = true := by
                    intro x hx
                    have hxlt := (hV' x hx).1
                    have hne : x ≠ u := fun he => huC (he ▸ hx)
                    refine ⟨hxlt, ?_⟩
                    rw [Nat.testBit_and, (hV' x hx).2, Bool.true_and, Nat.testBit_xor,
                        testBit_two_pow_sub_one, decide_eq_true hxlt, Nat.testBit_shiftLeft]
                    have h1u : (decide (u ≤ x) && Nat.testBit 1 (x - u)) = false := by
                      cases hb : (decide (u ≤ x) && Nat.testBit 1 (x - u)) with
                      | false => rfl
                      | true =>
                        have hpair := Bool.and_eq_true_iff.mp hb
                        have hle : u ≤ x := of_decide_eq_true hpair.1
                        have hz : x - u = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hpair.2
                        omega
                    rw [h1u]; rfl
                  obtain ⟨w0, hw0C, hw0F⟩ := hunc
                  have hwu : w0 ≠ u := fun he => huC (he ▸ hw0C)
                  have hcov' : (cov ||| (1 <<< u)).testBit w0 = false := by
                    rw [Nat.testBit_or, hw0F, Bool.false_or, Nat.testBit_shiftLeft]
                    cases hb : (decide (u ≤ w0) && Nat.testBit 1 (w0 - u)) with
                    | false => rfl
                    | true =>
                      have hpair := Bool.and_eq_true_iff.mp hb
                      have hle : u ≤ w0 := of_decide_eq_true hpair.1
                      have hz : w0 - u = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hpair.2
                      omega
                  exact ihtl (V' &&& (fullMask ^^^ (1 <<< u))) (cov ||| (1 <<< u)) (by omega) htl_ok hV'' ⟨w0, hw0C, hcov'⟩
            have hle := hbr_sound branches V (classes.foldl (fun acc cls => acc ||| listMask cls) 0) (by omega) hbr hV ⟨w, hwC, hwF⟩
            omega
  exact hmain (bitCertSize cert) cert (Nat.le_refl _) V k hchk

/-- Check a single `(r, cert)` pair for `N(0, 1, r) \ {0, 1}` using pure GMP bitmasks! -/
def checkPaleyBitCert (p mask fullMask kSub : Nat) (rc : Nat × BitCliqueCert) : Bool :=
  let r := rc.1
  let V := nbrMask p mask fullMask 0 &&& nbrMask p mask fullMask 1 &&&
           nbrMask p mask fullMask r &&& (fullMask ^^^ 3)
  decide (r < p) && checkBitCert p mask fullMask V kSub rc.2

/-- **Paley `S3` Orbit Upper-Bound via Pure-Kernel `BitCliqueCert`s (`paley_clique_le_of_s3_bitcerts`):** -/
theorem paley_clique_le_of_s3_bitcerts {p mask m : Nat} (hp : IsPrime p) (hp_lt : p < 4096)
    (hm : 2 ≤ m) (certs : List (Nat × BitCliqueCert)) (s : Fp p)
    (hs : fPow (prime_ge_two hp) s 2 = fNeg (fOne (prime_ge_two hp)))
    (hmask_eq : qrMaskCalc p = mask)
    (hcov_bool : checkS3Covers p mask (certs.map Prod.fst) = true)
    (hcerts_ok : certs.all (checkPaleyBitCert p mask ((1 <<< p) - 1) (m - 2)) = true) :
    ∀ A : List (Fp p), IsPaleyClique (prime_ge_two hp) A → A.length ≤ m := by
  have hp2 : 2 ≤ p := prime_ge_two hp
  have hp0 : 0 < p := prime_pos hp
  -- First prove `fastAdj p mask` is symmetric (same 20-line proof via `s^2 = -1`)!
  have hneg_qr : ∀ x : Fp p, (∃ y : Fp p, y ≠ fZero hp0 ∧ fPow hp2 y 2 = x) →
      (∃ z : Fp p, z ≠ fZero hp0 ∧ fPow hp2 z 2 = fNeg x) := by
    rintro x ⟨y, hynz, hysq⟩
    have hsnz : s ≠ fZero hp0 := fun h0 => by
      rw [h0, fZero_pow hp2 (by omega)] at hs
      have h1 := congrArg (fAdd (fOne hp2)) hs
      rw [fAdd_zero hp0, fAdd_neg hp0] at h1
      have : (1 : Nat) = 0 := congrArg Fin.val h1; omega
    refine ⟨fMul s y, fun h0 => ?_, ?_⟩
    · cases (fp_mul_eq_zero_iff hp s y).mp h0 with | inl h => exact hsnz h | inr h => exact hynz h
    · rw [fMul_pow hp2, hs, hysq, fNeg_mul hp0, fOne_mul hp2]
  have hsym : ∀ x y : Nat, fastAdj p mask x y = fastAdj p mask y x := by
    have hmask : ∀ (x : Nat) (hx : x < p), (mask.testBit x = true ↔ ∃ y : Fp p, y ≠ fZero hp0 ∧ fPow hp2 y 2 = ⟨x, hx⟩) := by
      intro x hx; rw [← hmask_eq, testBit_qrMaskCalc (by omega)]
      constructor
      · rintro ⟨y, hy1, hylt, hsq⟩
        refine ⟨⟨y, hylt⟩, fun h0 => by have : y = 0 := congrArg Fin.val h0; omega, Fin.ext ?_⟩
        dsimp only [fPow, fMul, fOne]; rw [Nat.mul_one, Nat.mod_eq_of_lt hylt]; exact hsq
      · rintro ⟨y, hynz, hsq⟩
        refine ⟨y.val, ?_, y.isLt, ?_⟩
        · by_cases h0 : y.val = 0
          · exact absurd (Fin.ext h0) hynz
          · omega
        · have hv := congrArg Fin.val hsq
          dsimp only [fPow, fMul, fOne] at hv
          rw [Nat.mul_one, Nat.mod_eq_of_lt y.isLt] at hv; exact hv
    have hfa : ∀ u v : Fp p, fastAdj p mask u.val v.val = true ↔
        (u ≠ v ∧ ∃ y : Fp p, y ≠ fZero hp0 ∧ fPow hp2 y 2 = fSub u v) := by
      intro u v; unfold fastAdj
      have hu := u.isLt; have hv := v.isLt
      have hnu : ¬ (p ≤ u.val) := by omega
      have hnv : ¬ (p ≤ v.val) := by omega
      by_cases huv : u = v
      · subst huv; simp
      · have hne : (u.val == v.val) = false := beq_eq_false_iff_ne.mpr (fun he => huv (Fin.ext he))
        simp only [hne, hnu, hnv, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        have hdiff_eq : (if v.val ≤ u.val then u.val - v.val else u.val + p - v.val) = (fSub u v).val := by
          dsimp only [fSub, fAdd, fNeg]
          by_cases hle : v.val ≤ u.val
          · simp only [hle, ↓reduceIte]
            by_cases hv0 : v.val = 0
            · rw [hv0]; simp [Nat.mod_eq_of_lt hu]
            · have h1 : (p - v.val) % p = p - v.val := Nat.mod_eq_of_lt (by omega)
              rw [h1]; have h2 : u.val + (p - v.val) = (u.val - v.val) + p := by omega
              rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · simp only [hle, ↓reduceIte]
            have h1 : (p - v.val) % p = p - v.val := Nat.mod_eq_of_lt (by omega)
            rw [h1]; have h2 : u.val + (p - v.val) = u.val + p - v.val := by omega
            rw [h2, Nat.mod_eq_of_lt (by omega)]
        rw [hdiff_eq, hmask (fSub u v).val (fSub u v).isLt]; simp [huv]
    intro x y
    by_cases hxp : x < p
    · by_cases hyp : y < p
      · have hiff : fastAdj p mask x y = true ↔ fastAdj p mask y x = true := by
          rw [hfa ⟨x, hxp⟩ ⟨y, hyp⟩, hfa ⟨y, hyp⟩ ⟨x, hxp⟩]
          have hneg_sub : fSub (⟨y, hyp⟩ : Fp p) ⟨x, hxp⟩ = fNeg (fSub ⟨x, hxp⟩ ⟨y, hyp⟩) := by
            unfold fSub; rw [fNeg_add hp0, fAdd_comm]; congr 1
            have h1 := fAdd_neg hp0 (fNeg (⟨y, hyp⟩ : Fp p))
            have h2 := congrArg (fun z => fAdd ⟨y, hyp⟩ z) h1
            rw [← fAdd_assoc, fAdd_neg hp0, fZero_add hp0, fAdd_zero hp0] at h2; exact h2.symm
          constructor
          · rintro ⟨hne, hy⟩; exact ⟨Ne.symm hne, hneg_sub ▸ hneg_qr _ hy⟩
          · rintro ⟨hne, hy⟩
            have h2 := hneg_qr _ hy; rw [hneg_sub] at h2
            have hnn : fNeg (fNeg (fSub (⟨x, hxp⟩ : Fp p) ⟨y, hyp⟩)) = fSub ⟨x, hxp⟩ ⟨y, hyp⟩ := by
              have h1 := fAdd_neg hp0 (fNeg (fSub (⟨x, hxp⟩ : Fp p) ⟨y, hyp⟩))
              have h3 := congrArg (fun z => fAdd (fSub ⟨x, hxp⟩ ⟨y, hyp⟩) z) h1
              rw [← fAdd_assoc, fAdd_neg hp0, fZero_add hp0, fAdd_zero hp0] at h3; exact h3
            exact ⟨Ne.symm hne, hnn ▸ h2⟩
        cases h1 : fastAdj p mask x y <;> cases h2 : fastAdj p mask y x
        · rfl
        · exact absurd (hiff.mpr h2) (by rw [h1]; decide)
        · exact absurd (hiff.mp h1) (by rw [h2]; decide)
        · rfl
      · unfold fastAdj; have h1 : p ≤ y := by omega
        simp only [h1, decide_true, Bool.or_true, Bool.true_or, ↓reduceIte]
    · unfold fastAdj; have h1 : p ≤ x := by omega
      simp only [h1, decide_true, Bool.or_true, Bool.true_or, ↓reduceIte]
  apply paley_clique_le_of_s3_oracle hp hp_lt hm (certs.map Prod.fst) s hs hmask_eq hcov_bool
  intro r hr C hnd hsub hcl
  obtain ⟨⟨r', cert⟩, hmem, hr_eq⟩ := List.mem_map.mp hr
  dsimp only at hr_eq; subst hr_eq
  have hok := (List.all_eq_true.mp hcerts_ok) (r', cert) hmem
  unfold checkPaleyBitCert at hok
  have hok12 := Bool.and_eq_true_iff.mp hok
  have hr_lt : r' < p := of_decide_eq_true hok12.1
  let fullMask := (1 <<< p) - 1
  let V := nbrMask p mask fullMask 0 &&& nbrMask p mask fullMask 1 &&&
           nbrMask p mask fullMask r' &&& (fullMask ^^^ 3)
  have hCV : ∀ x ∈ C, x < p ∧ V.testBit x = true := by
    intro x hx
    obtain ⟨hxlt, hx2, ha0, ha1, har⟩ := hsub x hx
    refine ⟨hxlt, ?_⟩
    dsimp only [V, fullMask]
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and,
        testBit_nbrMask hp (by omega) hmask_eq hp0 x,
        testBit_nbrMask hp (by omega) hmask_eq (by omega) x,
        testBit_nbrMask hp (by omega) hmask_eq hr_lt x,
        hsym x 0, hsym x 1, hsym x r', ha0, ha1, har,
        Nat.testBit_xor, testBit_two_pow_sub_one, decide_eq_true hxlt]
    have h3 : Nat.testBit 3 x = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 4 ≤ 2 ^ x := by
        have h2 : 2 ^ 2 ≤ 2 ^ x := Nat.pow_le_pow_right (by omega) hx2
        exact h2
      rw [Nat.div_eq_of_lt (by omega)]; rfl
    rw [h3]; rfl
  exact checkBitCert_sound_top hp (by omega) hmask_eq hsym cert V (m - 2) hok12.2 C hnd hCV hcl

/-! #### Concrete Prime Parameters & Pure-Kernel Exact Records (`p = 449, 457, 461`) -/

def mask449 : Nat := 1248662661423980444914818796674194362036920864455673634208698732411227820431058058246861457398229696367217714426204764181535489585926070
def wit449  : List Nat := [0, 1, 41, 100, 181, 197, 225, 269, 409]

def mask457 : Nat := 359909599818857142715147353490993586009213404814983778920603390482643578515362190085331272383107425747002172966654920655351325885897593822
def wit457  : List Nat := [0, 1, 7, 8, 9, 56, 57, 58, 64, 65, 261]

def mask461 : Nat := 3640530664219605567412746389086058483415677198488266967892158889717636676533318023187884695911330467823771126920858450045985496136039481970
def wit461  : List Nat := [0, 1, 88, 89, 93, 142, 181, 203, 347, 439, 440]

theorem prime_449 : IsPrime 449 := isPrime_of_trial_div (by decide)
theorem prime_457 : IsPrime 457 := isPrime_of_trial_div (by decide)
theorem prime_461 : IsPrime 461 := isPrime_of_trial_div (by decide)

theorem paley_449_certs_ok : certs449.all (checkPaleyBitCert 449 mask449 ((1 <<< 449) - 1) 7) = true := by decide
theorem paley_457_certs_ok : certs457.all (checkPaleyBitCert 457 mask457 ((1 <<< 457) - 1) 9) = true := by decide
theorem paley_461_certs_ok : certs461.all (checkPaleyBitCert 461 mask461 ((1 <<< 461) - 1) 9) = true := by decide

/-- **CROWN THEOREM 4D-1 — EXACT PALEY–SÁRKÖZY CLIQUE NUMBER `α(P_449) = 9` (PURE KERNEL):** -/
theorem paley_449_exact :
    (∃ A : List (Fp 449), A.length = 9 ∧ IsPaleyClique (prime_ge_two prime_449) A) ∧
    (∀ A : List (Fp 449), IsPaleyClique (prime_ge_two prime_449) A → A.length ≤ 9) := by
  refine ⟨?_, ?_⟩
  · exact isPaleyClique_of_witness mask449 prime_449 (by decide) (by decide) wit449 (by decide) (by decide) (by decide)
  · exact paley_clique_le_of_s3_bitcerts prime_449 (by decide) (by decide) certs449 ⟨67, by decide⟩
      (by decide) (by decide) (by decide) paley_449_certs_ok

/-- **CROWN THEOREM 4D-2 — EXACT PALEY–SÁRKÖZY CLIQUE NUMBER `α(P_457) = 11` (PURE KERNEL):** -/
theorem paley_457_exact :
    (∃ A : List (Fp 457), A.length = 11 ∧ IsPaleyClique (prime_ge_two prime_457) A) ∧
    (∀ A : List (Fp 457), IsPaleyClique (prime_ge_two prime_457) A → A.length ≤ 11) := by
  refine ⟨?_, ?_⟩
  · exact isPaleyClique_of_witness mask457 prime_457 (by decide) (by decide) wit457 (by decide) (by decide) (by decide)
  · exact paley_clique_le_of_s3_bitcerts prime_457 (by decide) (by decide) certs457 ⟨109, by decide⟩
      (by decide) (by decide) (by decide) paley_457_certs_ok

/-- **CROWN THEOREM 4D-3 — EXACT PALEY–SÁRKÖZY CLIQUE NUMBER `α(P_461) = 11` (PURE KERNEL):** -/
theorem paley_461_exact :
    (∃ A : List (Fp 461), A.length = 11 ∧ IsPaleyClique (prime_ge_two prime_461) A) ∧
    (∀ A : List (Fp 461), IsPaleyClique (prime_ge_two prime_461) A → A.length ≤ 11) := by
  refine ⟨?_, ?_⟩
  · exact isPaleyClique_of_witness mask461 prime_461 (by decide) (by decide) wit461 (by decide) (by decide) (by decide)
  · exact paley_clique_le_of_s3_bitcerts prime_461 (by decide) (by decide) certs461 ⟨48, by decide⟩
      (by decide) (by decide) (by decide) paley_461_certs_ok

end SevenPillars.HansonPetridis

