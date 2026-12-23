/-!
# Pillar 3: Szemerédi Weighted Regularity, Triangle Removal, Roth's Theorem & Varnavides on `ℤ`

Zero-Mathlib, zero-`Real`, exact-rational/integer end-to-end formalization of the
entire graph-regularity combinatorial tower from first principles in Lean 4.36.0 core:

1. **Exact Rational Arithmetic & Engel/Titu Cauchy–Schwarz** (`term_titu_two`,
   `term_titu_sum`, `term_titu_jump`): zero-division-error variance decomposition.
2. **Szemerédi's Weighted Regularity Lemma** (`szemeredi_weighted_regularity`):
   for every precision `M ≥ 1` (`ε = 1 / M`) and every simple graph `G` on `n` vertices,
   there exists a partition `part : Fin n → Fin k` with `1 ≤ k ≤ regTower (M ^ 5) 1`
   such that the total weight of `1/M`-irregular pairs is at most `n^2 / M`.
3. **Triangle Counting Lemma** (`triangle_counting_lemma`):
   any three mutually `1/M`-regular sets (`M ≥ 6`) with pairwise densities `≥ 2/M`
   contain at least `((M - 2) / M^4) · |A| · |B| · |C|` ordered triangles.
4. **Ruzsa–Szemerédi Triangle Removal Lemma** (`triangle_removal_lemma`):
   for every `D ≥ 1`, there exists `H ≥ 1` (explicitly `H = (6D)^7 · K^3`) such that
   every graph on `n` vertices with `H · orderedTriangles(G) < n^3` admits a
   triangle-free subgraph `G' ⊆ G` deleting at most `n^2 / D` ordered edges.
5. **Unconditional Roth's Theorem on the Integers `ℤ`** (`roth_theorem_integers_unconditional`):
   for every `D ≥ 1`, there exists `N₀ ≥ 1` such that for all `N ≥ N₀`, every 3-AP-free
   subset `A ⊆ {0, …, N-1}` satisfies `D · |A| ≤ N`.
6. **Unconditional Varnavides (1959) Supersaturation Theorem on `ℤ`**
   (`varnavides_integers_unconditional`):
   for every `D ≥ 1`, there exist `C ≥ 1` and `N₁ ≥ 1` such that for all `N ≥ N₁`,
   every subset `A ⊆ {0, …, N-1}` with `D · |A| ≥ N` contains at least `N^2 / C`
   strictly increasing nontrivial 3-term arithmetic progressions.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/

namespace SevenPillars.RegularityRoth

/-! ### Part 1: Finite Sums, Bijections, and Exact Rational Numbers `Q` -/

def b2n : Bool → Nat
  | true  => 1
  | false => 0

def sumFin (n : Nat) (f : Fin n → Nat) : Nat :=
  ((List.finRange n).map f).sum

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  unfold sumFin
  congr 1
  exact List.map_congr_left (fun i _ => h i)

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  unfold sumFin
  have aux : ∀ (L : List (Fin n)), (L.map (fun i => f i + g i)).sum = (L.map f).sum + (L.map g).sum := by
    intro L; induction L with | nil => rfl | cons x xs ih => simp [ih]; omega
  exact aux (List.finRange n)

theorem sumFin_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  unfold sumFin
  have aux : ∀ (L : List (Fin n)), (L.map f).sum ≤ (L.map g).sum := by
    intro L; induction L with
    | nil => exact Nat.le_refl 0
    | cons x xs ih => simp only [List.map_cons, List.sum_cons]; have := h x; omega
  exact aux (List.finRange n)

theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  unfold sumFin
  have aux : ∀ {α : Type} (L : List α), (L.map (fun _ => c)).sum = L.length * c := by
    intro α L; induction L with
    | nil => simp
    | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega
  rw [aux (List.finRange n), List.length_finRange]

theorem sumFin_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  unfold sumFin
  have aux : ∀ (L : List (Fin n)), (L.map (fun i => c * f i)).sum = c * (L.map f).sum := by
    intro L; induction L with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
  exact aux (List.finRange n)

theorem sumFin_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    sumFin n (fun i => f i * c) = sumFin n f * c := by
  have h1 : sumFin n (fun i => f i * c) = sumFin n (fun i => c * f i) :=
    sumFin_congr (fun i => Nat.mul_comm (f i) c)
  rw [h1, sumFin_mul_left, Nat.mul_comm]

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  unfold sumFin
  have aux : ∀ (L1 : List (Fin m)) (L2 : List (Fin n)),
      (L1.map (fun i => (L2.map (fun j => f i j)).sum)).sum =
      (L2.map (fun j => (L1.map (fun i => f i j)).sum)).sum := by
    intro L1 L2
    induction L1 with
    | nil =>
      induction L2 with
      | nil => rfl
      | cons _ ys ihy =>
        simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, Nat.zero_add] at ihy ⊢
        exact ihy
    | cons x xs ihx =>
      simp only [List.map_cons, List.sum_cons, ihx]
      have hadd : ∀ (M : List (Fin n)) (g1 g2 : Fin n → Nat),
          (M.map (fun j => g1 j + g2 j)).sum = (M.map g1).sum + (M.map g2).sum := by
        intro M g1 g2; induction M with | nil => rfl | cons y ys ih => simp [ih]; omega
      exact (hadd L2 (fun j => f x j) (fun j => (xs.map (fun i => f i j)).sum)).symm
  exact aux (List.finRange m) (List.finRange n)

theorem sumFin_single {n : Nat} (i0 : Fin n) (v : Nat) :
    sumFin n (fun i => if i = i0 then v else 0) = v := by
  unfold sumFin
  have aux : ∀ {α : Type} [DecidableEq α] (L : List α) (a : α),
      L.Nodup → a ∈ L → (L.map (fun x => if x = a then v else 0)).sum = v := by
    intro α _ L a hnd hm
    induction L with
    | nil => simp at hm
    | cons x xs ih =>
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons]
      by_cases hxa : x = a
      · subst hxa
        have h0 : (xs.map (fun y => if y = x then v else 0)).sum = 0 := by
          have : ∀ (M : List α), (∀ y ∈ M, y ≠ x) → (M.map (fun y => if y = x then v else 0)).sum = 0 := by
            intro M hM; induction M with
            | nil => rfl
            | cons z zs ihz =>
              have hne := hM z (List.mem_cons_self ..)
              simp only [List.map_cons, List.sum_cons, hne, ↓reduceIte, Nat.zero_add]
              exact ihz (fun y hy => hM y (List.mem_cons_of_mem z hy))
          exact this xs (fun y hy heq => hnd'.1 (heq ▸ hy))
        simp [h0]
      · have ha' : a ∈ xs := by
          cases List.mem_cons.mp hm with
          | inl h => exact absurd h.symm hxa
          | inr h => exact h
        simp only [hxa, ↓reduceIte, Nat.zero_add]
        exact ih hnd'.2 ha'
  exact aux (List.finRange n) i0 (List.nodup_finRange n) (List.mem_finRange i0)

theorem sumFin_split_bool {n : Nat} (p : Fin n → Bool) (f : Fin n → Nat) :
    sumFin n f = sumFin n (fun i => if p i then f i else 0) +
                 sumFin n (fun i => if !p i then f i else 0) := by
  rw [← sumFin_add]
  apply sumFin_congr
  intro i
  cases p i <;> simp

theorem sumFin_eq_zero_iff {n : Nat} {f : Fin n → Nat} :
    sumFin n f = 0 ↔ ∀ i : Fin n, f i = 0 := by
  unfold sumFin
  have aux : ∀ (L : List (Fin n)), (L.map f).sum = 0 ↔ ∀ i ∈ L, f i = 0 := by
    intro L; induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff, ih, List.mem_cons]
      constructor
      · rintro ⟨hx, hxs⟩ i (rfl | hm)
        · exact hx
        · exact hxs i hm
      · intro h
        exact ⟨h x (Or.inl rfl), fun i hi => h i (Or.inr hi)⟩
  rw [aux (List.finRange n)]
  exact ⟨fun h i => h i (List.mem_finRange i), fun h i _ => h i⟩

theorem sumFin_ge_single {n : Nat} (f : Fin n → Nat) (i0 : Fin n) :
    f i0 ≤ sumFin n f := by
  have hle : sumFin n (fun i => if i = i0 then f i0 else 0) ≤ sumFin n f :=
    sumFin_le (fun i => by by_cases hi : i = i0 <;> simp [hi])
  rwa [sumFin_single i0 (f i0)] at hle

theorem sumFin_pos_of_witness {n : Nat} {f : Fin n → Nat} (i0 : Fin n) (h : 0 < f i0) :
    0 < sumFin n f :=
  Nat.lt_of_lt_of_le h (sumFin_ge_single f i0)

theorem sumFin_succ_last {n : Nat} (f : Fin (n + 1) → Nat) :
    sumFin (n + 1) f = sumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩ := by
  unfold sumFin
  simp only [List.finRange_succ_last, List.map_append, List.map_singleton, List.sum_append,
             List.sum_cons, List.sum_nil, Nat.add_zero, List.map_map]
  rfl

theorem sumFin_add_split {a b : Nat} (f : Fin (a + b) → Nat) :
    sumFin (a + b) f =
    sumFin a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
    sumFin b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
    unfold sumFin; simp
  | succ b ih =>
    have hstep : ∀ (m n : Nat) (hmn : m = n) (g : Fin m → Nat) (g' : Fin n → Nat),
        (∀ x : Fin m, g x = g' ⟨x.val, hmn ▸ x.isLt⟩) → sumFin m g = sumFin n g' := by
      intro m n hmn; subst hmn; intro g g' heq; exact sumFin_congr heq
    have heq1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [hstep _ _ heq1 f (fun x => f ⟨x.val, by have := x.isLt; omega⟩) (fun _ => rfl)]
    rw [sumFin_succ_last, ih (fun x => f ⟨x.val, by have := x.isLt; omega⟩), sumFin_succ_last]
    exact Nat.add_assoc ..

def pairFin {k B : Nat} (i : Fin k) (b : Fin B) : Fin (k * B) :=
  ⟨i.val * B + b.val, by
    have h1 : (i.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B i.isLt
    have h2 : (i.val + 1) * B = i.val * B + B := Nat.succ_mul i.val B
    have hb := b.isLt
    omega⟩

theorem sumFin_mul_split {k B : Nat} (f : Fin (k * B) → Nat) :
    sumFin (k * B) f = sumFin k (fun i => sumFin B (fun b => f (pairFin i b))) := by
  induction k with
  | zero =>
    have hnil : List.finRange (0 * B) = [] := by
      rw [List.eq_nil_iff_length_eq_zero, List.length_finRange, Nat.zero_mul]
    unfold sumFin; rw [hnil]; rfl
  | succ k ih =>
    have hstep : ∀ (m n : Nat) (hmn : m = n) (g : Fin m → Nat) (g' : Fin n → Nat),
        (∀ x : Fin m, g x = g' ⟨x.val, hmn ▸ x.isLt⟩) → sumFin m g = sumFin n g' := by
      intro m n hmn; subst hmn; intro g g' heq; exact sumFin_congr heq
    have hkb : (k + 1) * B = k * B + B := Nat.succ_mul k B
    rw [hstep _ _ hkb f (fun x => f ⟨x.val, by have := x.isLt; omega⟩) (fun _ => rfl)]
    rw [sumFin_add_split, ih, sumFin_succ_last]
    rfl

/-- Exact rational numbers `num / den` (`den > 0`). -/
structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def zero : Q := ⟨0, 1, Nat.zero_lt_one⟩
def ofNat (m : Nat) : Q := ⟨(m : Int), 1, Nat.zero_lt_one⟩
def ofFrac (num den : Nat) (h : 0 < den) : Q := ⟨(num : Int), den, h⟩

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

theorem le_refl (a : Q) : le a a := Int.le_refl _

theorem le_trans {a b c : Q} (h1 : le a b) (h2 : le b c) : le a c := by
  unfold le at h1 h2 ⊢
  have hbp : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.den_pos
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg c.den)
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg a.den)
  have hcomb : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have eq1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
    have eq2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
    have eq3 : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by ac_rfl
    rw [eq1, eq3]; exact Int.le_trans m1 (eq2 ▸ m2)
  exact Int.le_of_mul_le_mul_right hcomb hbp

theorem lt_of_le_of_lt {a b c : Q} (h1 : le a b) (h2 : lt b c) : lt a c := by
  unfold le at h1; unfold lt at h2 ⊢
  have hbp : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.den_pos
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg c.den)
  have m2 := Int.mul_lt_mul_of_pos_right h2 (Int.natCast_pos.mpr a.den_pos)
  have hcomb : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    have eq1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
    have eq2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
    have eq3 : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by ac_rfl
    rw [eq1, eq3]; exact Int.lt_of_le_of_lt m1 (eq2 ▸ m2)
  exact Int.lt_of_mul_lt_mul_right hcomb (Int.le_of_lt hbp)

theorem lt_of_lt_of_le {a b c : Q} (h1 : lt a b) (h2 : le b c) : lt a c := by
  unfold lt at h1 ⊢; unfold le at h2
  have hbp : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.den_pos
  have m1 := Int.mul_lt_mul_of_pos_right h1 (Int.natCast_pos.mpr c.den_pos)
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg a.den)
  have hcomb : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    have eq1 : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by ac_rfl
    have eq2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
    have eq3 : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by ac_rfl
    rw [eq1, eq3]; exact Int.lt_of_lt_of_le m1 (eq2 ▸ m2)
  exact Int.lt_of_mul_lt_mul_right hcomb (Int.le_of_lt hbp)

theorem not_lt_of_le {a b : Q} (h1 : le a b) (h2 : lt b a) : False := by
  unfold le at h1; unfold lt at h2; omega

theorem add_le_add {a b c d : Q} (h1 : le a c) (h2 : le b d) : le (add a b) (add c d) := by
  unfold le at h1 h2; unfold le add
  simp only [Int.natCast_mul, Int.add_mul]
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (Int.natCast_nonneg b.den) (Int.natCast_nonneg d.den))
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg (Int.natCast_nonneg a.den) (Int.natCast_nonneg c.den))
  have e1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) =
            a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) := by ac_rfl
  have e2 : b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) =
            b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
  have e3 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) =
            c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) := by ac_rfl
  have e4 : d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) =
            d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
  rw [e1, e2, e3, e4]; omega

theorem add_lt_add_of_le_of_lt {a b c d : Q} (h1 : le a c) (h2 : lt b d) : lt (add a b) (add c d) := by
  unfold le at h1; unfold lt at h2; unfold lt add
  simp only [Int.natCast_mul, Int.add_mul]
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (Int.natCast_nonneg b.den) (Int.natCast_nonneg d.den))
  have m2 := Int.mul_lt_mul_of_pos_right h2 (Int.mul_pos (Int.natCast_pos.mpr a.den_pos) (Int.natCast_pos.mpr c.den_pos))
  have e1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) =
            a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) := by ac_rfl
  have e2 : b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) =
            b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
  have e3 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) =
            c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) := by ac_rfl
  have e4 : d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) =
            d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
  rw [e1, e2, e3, e4]; omega

theorem add_lt_add_of_lt_of_le {a b c d : Q} (h1 : lt a c) (h2 : le b d) : lt (add a b) (add c d) := by
  unfold lt at h1; unfold le at h2; unfold lt add
  simp only [Int.natCast_mul, Int.add_mul]
  have m1 := Int.mul_lt_mul_of_pos_right h1 (Int.mul_pos (Int.natCast_pos.mpr b.den_pos) (Int.natCast_pos.mpr d.den_pos))
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg (Int.natCast_nonneg a.den) (Int.natCast_nonneg c.den))
  have e1 : a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) =
            a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) := by ac_rfl
  have e2 : b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) =
            b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
  have e3 : c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) =
            c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) := by ac_rfl
  have e4 : d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) =
            d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by ac_rfl
  rw [e1, e2, e3, e4]; omega

theorem zero_add_le (a : Q) : le a (add zero a) ∧ le (add zero a) a := by
  unfold le add zero; simp

theorem add_zero_le (a : Q) : le a (add a zero) ∧ le (add a zero) a := by
  unfold le add zero; simp

theorem add_assoc_le (a b c : Q) :
    le (add (add a b) c) (add a (add b c)) ∧ le (add a (add b c)) (add (add a b) c) := by
  have heq : (add (add a b) c).num * ((add a (add b c)).den : Int) =
             (add a (add b c)).num * ((add (add a b) c).den : Int) := by
    unfold add
    simp only [Int.natCast_mul, Int.add_mul]
    have t1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
              a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
    have t2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
              b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
    have t3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
              c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
    rw [t1, t2, t3]
    omega
  exact ⟨Int.le_of_eq heq, Int.le_of_eq heq.symm⟩

theorem add_comm_le (a b : Q) : le (add a b) (add b a) := by
  unfold le add
  simp only [Int.natCast_mul]
  have h1 : a.num * (b.den : Int) + b.num * (a.den : Int) = b.num * (a.den : Int) + a.num * (b.den : Int) := by omega
  have h2 : (b.den : Int) * (a.den : Int) = (a.den : Int) * (b.den : Int) := by ac_rfl
  rw [h1, h2]; exact Int.le_refl _

theorem ofFrac_add_le (a b d : Nat) (hd : 0 < d) :
    le (ofFrac (a + b) d hd) (add (ofFrac a d hd) (ofFrac b d hd)) ∧
    le (add (ofFrac a d hd) (ofFrac b d hd)) (ofFrac (a + b) d hd) := by
  unfold le add ofFrac
  simp only [Int.natCast_add, Int.natCast_mul, Int.add_mul, Int.mul_assoc]
  exact ⟨Int.le_refl _, Int.le_refl _⟩

theorem ofNat_add_le (a b : Nat) :
    le (ofNat (a + b)) (add (ofNat a) (ofNat b)) ∧ le (add (ofNat a) (ofNat b)) (ofNat (a + b)) := by
  unfold le add ofNat; simp

def qSumList : List Q → Q
  | []      => zero
  | x :: xs => add x (qSumList xs)

def qSumFin (n : Nat) (f : Fin n → Q) : Q :=
  qSumList ((List.finRange n).map f)

theorem qSumList_le {L1 L2 : List Q} (hlen : L1.length = L2.length)
    (h : ∀ i (hi1 : i < L1.length) (hi2 : i < L2.length), le (L1[i]'hi1) (L2[i]'hi2)) :
    le (qSumList L1) (qSumList L2) := by
  induction L1 generalizing L2 with
  | nil =>
    cases L2 with
    | nil => exact le_refl zero
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases L2 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [qSumList]
      apply add_le_add (h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
      apply ih (by simp at hlen; exact hlen)
      intro i hi1 hi2
      exact h (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2)

theorem qSumFin_le {n : Nat} {f g : Fin n → Q} (h : ∀ i, le (f i) (g i)) :
    le (qSumFin n f) (qSumFin n g) := by
  unfold qSumFin
  have aux : ∀ (L : List (Fin n)), le (qSumList (L.map f)) (qSumList (L.map g)) := by
    intro L; induction L with
    | nil => exact le_refl zero
    | cons x xs ih => exact add_le_add (h x) ih
  exact aux (List.finRange n)

theorem qSumList_append (L1 L2 : List Q) :
    le (qSumList (L1 ++ L2)) (add (qSumList L1) (qSumList L2)) ∧
    le (add (qSumList L1) (qSumList L2)) (qSumList (L1 ++ L2)) := by
  induction L1 with
  | nil =>
    simp only [List.nil_append, qSumList]
    exact zero_add_le (qSumList L2)
  | cons x xs ih =>
    simp only [List.cons_append, qSumList]
    constructor
    · exact le_trans (add_le_add (le_refl x) ih.1) (add_assoc_le x (qSumList xs) (qSumList L2)).2
    · exact le_trans (add_assoc_le x (qSumList xs) (qSumList L2)).1 (add_le_add (le_refl x) ih.2)

theorem qSumFin_add_le {n : Nat} (f g : Fin n → Q) :
    le (add (qSumFin n f) (qSumFin n g)) (qSumFin n (fun i => add (f i) (g i))) ∧
    le (qSumFin n (fun i => add (f i) (g i))) (add (qSumFin n f) (qSumFin n g)) := by
  unfold qSumFin
  have aux : ∀ (L : List (Fin n)),
      le (add (qSumList (L.map f)) (qSumList (L.map g))) (qSumList (L.map (fun i => add (f i) (g i)))) ∧
      le (qSumList (L.map (fun i => add (f i) (g i)))) (add (qSumList (L.map f)) (qSumList (L.map g))) := by
    intro L; induction L with
    | nil =>
      simp only [List.map_nil, qSumList]
      exact ⟨(zero_add_le zero).2, (zero_add_le zero).1⟩
    | cons x xs ih =>
      simp only [List.map_cons, qSumList]
      have hre : ∀ a b c d : Q,
          le (add (add a b) (add c d)) (add (add a c) (add b d)) := fun a b c d =>
        le_trans (add_assoc_le a b (add c d)).1
          (le_trans (add_le_add (le_refl a)
            (le_trans (add_assoc_le b c d).2
              (le_trans (add_le_add (add_comm_le b c) (le_refl d))
                (add_assoc_le c b d).1)))
            (add_assoc_le a c (add b d)).2)
      constructor
      · exact le_trans (hre (f x) _ (g x) _) (add_le_add (le_refl _) ih.1)
      · exact le_trans (add_le_add (le_refl _) ih.2) (hre (f x) (g x) _ _)
  exact aux (List.finRange n)

theorem qSumFin_split_bool {n : Nat} (p : Fin n → Bool) (f : Fin n → Q) :
    le (add (qSumFin n (fun i => if p i then f i else zero))
            (qSumFin n (fun i => if !p i then f i else zero))) (qSumFin n f) := by
  apply le_trans (qSumFin_add_le _ _).1
  apply qSumFin_le
  intro i
  cases p i
  · exact (zero_add_le (f i)).2
  · exact (add_zero_le (f i)).2

theorem qSumFin_ofFrac {n d : Nat} (hd : 0 < d) (f : Fin n → Nat) :
    le (ofFrac (sumFin n f) d hd) (qSumFin n (fun i => ofFrac (f i) d hd)) ∧
    le (qSumFin n (fun i => ofFrac (f i) d hd)) (ofFrac (sumFin n f) d hd) := by
  unfold sumFin qSumFin
  have aux : ∀ (L : List (Fin n)),
      le (ofFrac (L.map f).sum d hd) (qSumList (L.map (fun i => ofFrac (f i) d hd))) ∧
      le (qSumList (L.map (fun i => ofFrac (f i) d hd))) (ofFrac (L.map f).sum d hd) := by
    intro L; induction L with
    | nil =>
      simp only [List.map_nil, List.sum_nil, qSumList]
      unfold le ofFrac zero; simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, qSumList]
      have hsp := ofFrac_add_le (f x) (xs.map f).sum d hd
      constructor
      · exact le_trans hsp.1 (add_le_add (le_refl _) ih.1)
      · exact le_trans (add_le_add (le_refl _) ih.2) hsp.2
  exact aux (List.finRange n)

theorem qSumFin_ofNat {n : Nat} (f : Fin n → Nat) :
    le (qSumFin n (fun i => ofNat (f i))) (ofNat (sumFin n f)) := by
  have h := (qSumFin_ofFrac Nat.zero_lt_one f).2
  exact h

theorem qSumFin_succ_last {n : Nat} (f : Fin (n + 1) → Q) :
    le (add (qSumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩))
       (qSumFin (n + 1) f) ∧
    le (qSumFin (n + 1) f)
       (add (qSumFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩)) := by
  unfold qSumFin
  rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.map_map]
  have hap := qSumList_append ((List.finRange n).map (f ∘ Fin.castSucc)) [f ⟨n, Nat.lt_succ_self n⟩]
  have h1 : qSumList [f ⟨n, Nat.lt_succ_self n⟩] = add (f ⟨n, Nat.lt_succ_self n⟩) zero := rfl
  have hsing := add_zero_le (f ⟨n, Nat.lt_succ_self n⟩)
  constructor
  · exact le_trans (add_le_add (le_refl _) hsing.1) (h1 ▸ hap.2)
  · exact le_trans hap.1 (add_le_add (le_refl _) (h1 ▸ hsing.2))

theorem qSumFin_add_split {a b : Nat} (f : Fin (a + b) → Q) :
    le (add (qSumFin a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩))
            (qSumFin b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)))
       (qSumFin (a + b) f) := by
  induction b with
  | zero =>
    unfold qSumFin; simp only [List.finRange_zero, List.map_nil, qSumList]
    exact le_trans (add_zero_le _).2 (qSumFin_le (fun _ => le_refl _))
  | succ b ih =>
    have hstep : ∀ (m n : Nat) (hmn : m = n) (g : Fin m → Q) (g' : Fin n → Q),
        (∀ x : Fin m, g x = g' ⟨x.val, hmn ▸ x.isLt⟩) →
        le (qSumFin n g') (qSumFin m g) := by
      intro m n hmn; subst hmn; intro g g' heq
      exact qSumFin_le (fun x => heq x ▸ le_refl _)
    have heq1 : a + (b + 1) = (a + b) + 1 := by omega
    apply le_trans _ (hstep _ _ heq1 f (fun x => f ⟨x.val, by have := x.isLt; omega⟩) (fun _ => rfl))
    apply le_trans _ (qSumFin_succ_last (fun x => f ⟨x.val, by have := x.isLt; omega⟩)).1
    have h2 := (qSumFin_succ_last (fun j : Fin (b + 1) => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)).2
    have h3 := add_le_add (le_refl (qSumFin a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a (b + 1))⟩))) h2
    have h4 := le_trans h3 (add_assoc_le _ _ _).2
    have hih := ih (fun x => f ⟨x.val, by have := x.isLt; omega⟩)
    exact le_trans h4 (add_le_add hih (le_refl _))

theorem qSumFin_mul_split {k B : Nat} (f : Fin (k * B) → Q) :
    le (qSumFin k (fun i => qSumFin B (fun b => f (pairFin i b)))) (qSumFin (k * B) f) := by
  induction k with
  | zero =>
    have hnil : List.finRange (0 * B) = [] := by
      rw [List.eq_nil_iff_length_eq_zero, List.length_finRange, Nat.zero_mul]
    unfold qSumFin; rw [hnil]; simp only [List.finRange_zero, List.map_nil, qSumList]; exact le_refl zero
  | succ k ih =>
    have hstep : ∀ (m n : Nat) (hmn : m = n) (g : Fin m → Q) (g' : Fin n → Q),
        (∀ x : Fin m, g x = g' ⟨x.val, hmn ▸ x.isLt⟩) →
        le (qSumFin n g') (qSumFin m g) := by
      intro m n hmn; subst hmn; intro g g' heq
      exact qSumFin_le (fun x => heq x ▸ le_refl _)
    have hkb : (k + 1) * B = k * B + B := Nat.succ_mul k B
    apply le_trans _ (hstep _ _ hkb f (fun x => f ⟨x.val, by have := x.isLt; omega⟩) (fun _ => rfl))
    apply le_trans _ (qSumFin_add_split (fun x => f ⟨x.val, by have := x.isLt; omega⟩))
    have h1 := (qSumFin_succ_last (fun i : Fin (k + 1) => qSumFin B (fun b => f (pairFin i b)))).2
    apply le_trans h1
    apply add_le_add
    · exact ih (fun x => f ⟨x.val, by have := x.isLt; omega⟩)
    · exact qSumFin_le (fun _ => le_refl _)

theorem qSumFin_swap_le {m n : Nat} (f : Fin m → Fin n → Q) :
    le (qSumFin n (fun j => qSumFin m (fun i => f i j)))
       (qSumFin m (fun i => qSumFin n (fun j => f i j))) := by
  unfold qSumFin
  have aux : ∀ (L1 : List (Fin m)),
      le (qSumFin n (fun j => qSumList (L1.map (fun i => f i j))))
         (qSumList (L1.map (fun i => qSumFin n (fun j => f i j)))) := by
    intro L1; induction L1 with
    | nil =>
      simp only [List.map_nil, qSumList]
      have h0 : ∀ (L2 : List (Fin n)), le (qSumList (L2.map (fun _ => zero))) zero := by
        intro L2; induction L2 with
        | nil => exact le_refl zero
        | cons _ ys ihy =>
          simp only [List.map_cons, qSumList]
          exact le_trans (add_le_add (le_refl zero) ihy) (zero_add_le zero).2
      exact h0 (List.finRange n)
    | cons x xs ih =>
      simp only [List.map_cons, qSumList]
      have hsp := (qSumFin_add_le (fun j => f x j) (fun j => qSumList (xs.map (fun i => f i j)))).2
      exact le_trans hsp (add_le_add (le_refl _) ih)
  exact aux (List.finRange m)

end Q

/-! ### Part 2: Energy Term `e² / w`, Engel/Titu Cauchy–Schwarz, & Strict Defect Jump -/

def term (e w : Nat) : Q :=
  if h : 0 < w then Q.ofFrac (e * e) w h else Q.zero

theorem term_le_ofNat (e w : Nat) (h : e ≤ w) : Q.le (term e w) (Q.ofNat w) := by
  unfold term
  by_cases hw : 0 < w
  · simp only [hw, ↓reduceDIte]
    unfold Q.le Q.ofFrac Q.ofNat
    have hmul : e * e ≤ w * w := Nat.mul_le_mul h h
    have : ((e * e : Nat) : Int) ≤ ((w * w : Nat) : Int) := Int.ofNat_le.mpr hmul
    simp only [Int.natCast_mul] at this
    dsimp only; omega
  · simp only [hw, ↓reduceDIte]
    unfold Q.le Q.zero Q.ofNat; simp

theorem int_sq_nonneg (x : Int) : (0 : Int) ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hneg : 0 ≤ -x := by omega
    have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hsq]; exact Int.mul_nonneg hneg hneg

/-- **2-Term Engel/Titu Lemma:** `(e1+e2)²/(w1+w2) ≤ e1²/w1 + e2²/w2`. -/
theorem term_titu_two (e1 w1 e2 w2 : Nat) (h1 : w1 = 0 → e1 = 0) (h2 : w2 = 0 → e2 = 0) :
    Q.le (term (e1 + e2) (w1 + w2)) (Q.add (term e1 w1) (term e2 w2)) := by
  by_cases hw1 : 0 < w1
  · by_cases hw2 : 0 < w2
    · have hw12 : 0 < w1 + w2 := by omega
      unfold term
      simp only [hw1, hw2, hw12, ↓reduceDIte]
      unfold Q.le Q.add Q.ofFrac
      simp only [Int.natCast_add, Int.natCast_mul]
      let a : Int := (e1 : Int); let b : Int := (e2 : Int)
      let u : Int := (w1 : Int); let v : Int := (w2 : Int)
      have hsq : 0 ≤ (a * v - b * u) * (a * v - b * u) := int_sq_nonneg _
      have hid : (a * a * v + b * b * u) * (u + v) - (a + b) * (a + b) * (u * v) =
                 (a * v - b * u) * (a * v - b * u) := by
        simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub]
        have s1 : a * a * v * u = a * a * (u * v) := by ac_rfl
        have s2 : a * a * v * v = a * v * (a * v) := by ac_rfl
        have s3 : b * b * u * u = b * u * (b * u) := by ac_rfl
        have s4 : b * b * u * v = b * b * (u * v) := by ac_rfl
        have s5 : a * b * (u * v) = a * v * (b * u) := by ac_rfl
        have s6 : b * a * (u * v) = b * u * (a * v) := by ac_rfl
        have s7 : a * a * (u * v) = a * a * (u * v) := rfl
        rw [s1, s2, s3, s4, s5, s6]
        omega
      change (a + b) * (a + b) * (u * v) ≤ (a * a * v + b * b * u) * (u + v)
      omega
    · have hw20 : w2 = 0 := by omega
      have he20 : e2 = 0 := h2 hw20
      subst hw20; subst he20
      unfold term; simp only [Nat.add_zero, Nat.lt_irrefl, ↓reduceDIte]
      exact (Q.add_zero_le _).1
  · have hw10 : w1 = 0 := by omega
    have he10 : e1 = 0 := h1 hw10
    subst hw10; subst he10
    unfold term; simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceDIte]
    exact (Q.zero_add_le _).1

/-- **Arbitrary-Length Engel/Titu Lemma:** `(∑ e_i)²/(∑ w_i) ≤ ∑ (e_i²/w_i)`. -/
theorem term_titu_sum {n : Nat} (e w : Fin n → Nat) (hz : ∀ i, w i = 0 → e i = 0) :
    Q.le (term (sumFin n e) (sumFin n w)) (Q.qSumFin n (fun i => term (e i) (w i))) := by
  unfold sumFin Q.qSumFin
  have aux : ∀ (L : List (Fin n)),
      ((L.map w).sum = 0 → (L.map e).sum = 0) ∧
      Q.le (term (L.map e).sum (L.map w).sum) (Q.qSumList (L.map (fun i => term (e i) (w i)))) := by
    intro L; induction L with
    | nil =>
      simp only [List.map_nil, List.sum_nil, Q.qSumList]
      exact ⟨fun _ => trivial, by unfold term; simp [Q.le_refl]⟩
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Q.qSumList]
      refine ⟨fun h => ?_, ?_⟩
      · have hw1 : w x = 0 := by omega
        have hw2 : (xs.map w).sum = 0 := by omega
        rw [hz x hw1, ih.1 hw2]
      · exact Q.le_trans (term_titu_two (e x) (w x) (xs.map e).sum (xs.map w).sum (hz x) ih.1)
                         (Q.add_le_add (Q.le_refl _) ih.2)
  exact (aux (List.finRange n)).2

/-- **Quantitative 2-Piece Energy Defect Jump:**
    If `w1 + w2 = W`, `e1 + e2 = E`, `M² · w1 ≥ W`, and `M · |e1 · W - E · w1| > w1 · W`,
    then `E²/W + W/M⁴ ≤ e1²/w1 + e2²/w2`! -/
theorem term_titu_jump {M e1 w1 e2 w2 : Nat} (hM : 0 < M)
    (h1z : w1 = 0 → e1 = 0) (h2z : w2 = 0 → e2 = 0)
    (hsz : M * M * w1 ≥ w1 + w2)
    (hdev : M * e1 * (w1 + w2) > M * (e1 + e2) * w1 + w1 * (w1 + w2) ∨
            M * (e1 + e2) * w1 > M * e1 * (w1 + w2) + w1 * (w1 + w2)) :
    Q.le (Q.add (term (e1 + e2) (w1 + w2)) (Q.ofFrac (w1 + w2) (M * M * M * M)
            (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM hM) hM) hM)))
         (Q.add (term e1 w1) (term e2 w2)) := by
  have hw1_pos : 0 < w1 := by
    by_cases h0 : w1 = 0
    · exfalso; have he0 := h1z h0; subst h0; subst he0; simp at hdev
    · omega
  have hw2_pos : 0 < w2 := by
    by_cases h0 : w2 = 0
    · exfalso; have he0 := h2z h0; subst h0; subst he0
      simp only [Nat.add_zero] at hdev
      have hcomm : M * e1 * w1 = M * e1 * w1 := rfl
      omega
    · omega
  have hW_pos : 0 < w1 + w2 := by omega
  have hM4_pos : 0 < M * M * M * M := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM hM) hM) hM
  unfold term
  simp only [hw1_pos, hw2_pos, hW_pos, ↓reduceDIte]
  unfold Q.le Q.add Q.ofFrac
  simp only [Int.natCast_add, Int.natCast_mul]
  let a : Int := (e1 : Int); let b : Int := (e2 : Int)
  let u : Int := (w1 : Int); let v : Int := (w2 : Int)
  let m : Int := (M : Int)
  let W : Int := u + v; let E : Int := a + b
  let Δ : Int := a * v - b * u
  have hΔ_eq : a * W - E * u = Δ := by
    dsimp only [W, E, Δ]; simp only [Int.mul_add, Int.add_mul]
    have h1 : a * u = a * u := rfl; omega
  have hMΔ_gt : m * Δ > u * W ∨ m * (-Δ) > u * W := by
    have he1 : ((M * e1 * (w1 + w2) : Nat) : Int) = m * (a * W) := by
      dsimp only [m, a, W, u, v]; simp only [Int.natCast_add, Int.natCast_mul]; ac_rfl
    have he2 : ((M * (e1 + e2) * w1 : Nat) : Int) = m * (E * u) := by
      dsimp only [m, E, a, b, u]; simp only [Int.natCast_add, Int.natCast_mul]; ac_rfl
    have he3 : ((w1 * (w1 + w2) : Nat) : Int) = u * W := by
      dsimp only [u, W, v]; simp only [Int.natCast_add, Int.natCast_mul]
    cases hdev with
    | inl h =>
      left
      have hi : ((M * (e1 + e2) * w1 + w1 * (w1 + w2) : Nat) : Int) < ((M * e1 * (w1 + w2) : Nat) : Int) :=
        Int.ofNat_lt.mpr h
      rw [Int.natCast_add, he1, he2, he3] at hi
      have hmul : m * (a * W) - m * (E * u) = m * Δ := by rw [← Int.mul_sub, hΔ_eq]
      omega
    | inr h =>
      right
      have hi : ((M * e1 * (w1 + w2) + w1 * (w1 + w2) : Nat) : Int) < ((M * (e1 + e2) * w1 : Nat) : Int) :=
        Int.ofNat_lt.mpr h
      rw [Int.natCast_add, he1, he2, he3] at hi
      have hmul : m * (E * u) - m * (a * W) = m * (-Δ) := by
        rw [← Int.mul_sub]
        have : E * u - a * W = -Δ := by omega
        rw [this]
      omega
  have huW_nn : (0 : Int) ≤ u * W := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hsq_bound : m * m * (Δ * Δ) ≥ (u * W) * (u * W) := by
    cases hMΔ_gt with
    | inl h =>
      have hle : u * W ≤ m * Δ := Int.le_of_lt h
      have h1 := Int.mul_le_mul hle hle huW_nn (Int.le_trans huW_nn hle)
      have heq : (m * Δ) * (m * Δ) = m * m * (Δ * Δ) := by ac_rfl
      rwa [heq] at h1
    | inr h =>
      have hle : u * W ≤ m * (-Δ) := Int.le_of_lt h
      have h1 := Int.mul_le_mul hle hle huW_nn (Int.le_trans huW_nn hle)
      have heq : (m * (-Δ)) * (m * (-Δ)) = m * m * (Δ * Δ) := by
        calc (m * (-Δ)) * (m * (-Δ)) = (m * m) * ((-Δ) * (-Δ)) := by ac_rfl
          _ = m * m * (Δ * Δ) := by rw [Int.neg_mul_neg]
      rwa [heq] at h1
  have hm2u : W ≤ m * m * u := by
    have hi : ((w1 + w2 : Nat) : Int) ≤ ((M * M * w1 : Nat) : Int) := Int.ofNat_le.mpr hsz
    simpa only [Int.natCast_add, Int.natCast_mul] using hi
  have hm4Δ : m * m * m * m * (Δ * Δ) ≥ W * W * (u * v) := by
    have hm2_nn : (0 : Int) ≤ m * m := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have step1 : (m * m) * (m * m * (Δ * Δ)) ≥ (m * m) * ((u * W) * (u * W)) :=
      Int.mul_le_mul_of_nonneg_left hsq_bound hm2_nn
    have step2 : (m * m * u) * (u * W * W) ≥ W * (u * W * W) :=
      Int.mul_le_mul_of_nonneg_right hm2u (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (Int.natCast_nonneg _))
    have hv_le_W : v ≤ W := by dsimp only [W, u, v]; omega
    have step3 : W * W * u * W ≥ W * W * u * v :=
      Int.mul_le_mul_of_nonneg_left hv_le_W (Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) (Int.natCast_nonneg _))
    have eL : (m * m) * (m * m * (Δ * Δ)) = m * m * m * m * (Δ * Δ) := by ac_rfl
    have eM1 : (m * m) * ((u * W) * (u * W)) = (m * m * u) * (u * W * W) := by ac_rfl
    have eM2 : W * (u * W * W) = W * W * u * W := by ac_rfl
    have eR : W * W * u * v = W * W * (u * v) := by ac_rfl
    rw [eL, eM1] at step1; rw [eM2] at step2; rw [eR] at step3
    exact Int.le_trans step3 (Int.le_trans step2 step1)
  have hid : (a * a * v + b * b * u) * W - E * E * (u * v) = Δ * Δ := by
    dsimp only [W, E, Δ]
    simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_sub]
    have s1 : a * a * v * u = a * a * (u * v) := by ac_rfl
    have s2 : a * a * v * v = a * v * (a * v) := by ac_rfl
    have s3 : b * b * u * u = b * u * (b * u) := by ac_rfl
    have s4 : b * b * u * v = b * b * (u * v) := by ac_rfl
    have s5 : a * b * (u * v) = a * v * (b * u) := by ac_rfl
    have s6 : b * a * (u * v) = b * u * (a * v) := by ac_rfl
    rw [s1, s2, s3, s4, s5, s6]; omega
  change (E * E * (m * m * m * m) + W * W) * (u * v) ≤
         (a * a * v + b * b * u) * (W * (m * m * m * m))
  have hre : (a * a * v + b * b * u) * (W * (m * m * m * m)) -
             (E * E * (m * m * m * m) + W * W) * (u * v) =
             m * m * m * m * ((a * a * v + b * b * u) * W - E * E * (u * v)) - W * W * (u * v) := by
    have t1 : (a * a * v + b * b * u) * (W * (m * m * m * m)) =
              m * m * m * m * ((a * a * v + b * b * u) * W) := by ac_rfl
    have t2 : E * E * (m * m * m * m) * (u * v) = m * m * m * m * (E * E * (u * v)) := by ac_rfl
    rw [t1, Int.add_mul (E * E * (m * m * m * m)) (W * W) (u * v), t2, Int.mul_sub]; omega
  rw [hid] at hre
  omega

/-! ### Part 3: Graphs, Regular Pairs, Bitmask Refinement, & Weighted Regularity Lemma -/

structure Graph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

def setCard {n : Nat} (P : Fin n → Bool) : Nat :=
  sumFin n (fun v => b2n (P v))

def edgeCount {n : Nat} (G : Graph n) (P R : Fin n → Bool) : Nat :=
  sumFin n (fun u => sumFin n (fun v => b2n (P u && R v && G.adj u v)))

theorem edgeCount_symm {n : Nat} (G : Graph n) (P R : Fin n → Bool) :
    edgeCount G P R = edgeCount G R P := by
  unfold edgeCount
  rw [sumFin_swap]
  apply sumFin_congr; intro v
  apply sumFin_congr; intro u
  rw [G.symm u v]
  cases P u <;> cases R v <;> cases G.adj v u <;> rfl

theorem edgeCount_le_prod {n : Nat} (G : Graph n) (P R : Fin n → Bool) :
    edgeCount G P R ≤ setCard P * setCard R := by
  unfold edgeCount setCard
  have h1 : sumFin n (fun u => sumFin n (fun v => b2n (P u && R v && G.adj u v))) ≤
            sumFin n (fun u => sumFin n (fun v => b2n (P u) * b2n (R v))) := by
    apply sumFin_le; intro u; apply sumFin_le; intro v
    cases P u <;> cases R v <;> cases G.adj u v <;> decide
  have h2 : sumFin n (fun u => sumFin n (fun v => b2n (P u) * b2n (R v))) =
            sumFin n (fun u => b2n (P u)) * sumFin n (fun v => b2n (R v)) := by
    have ha : ∀ u, sumFin n (fun v => b2n (P u) * b2n (R v)) = b2n (P u) * sumFin n (fun v => b2n (R v)) :=
      fun u => sumFin_mul_left _ _
    rw [sumFin_congr ha, sumFin_mul_right]
  omega

theorem setCard_le_of_sub {n : Nat} {X P : Fin n → Bool} (h : ∀ v, X v = true → P v = true) :
    setCard X ≤ setCard P := by
  unfold setCard; apply sumFin_le; intro v
  cases hx : X v
  · simp [b2n]
  · rw [h v hx]; exact Nat.le_refl 1

theorem edgeCount_le_of_sub {n : Nat} (G : Graph n) {X P Y R : Fin n → Bool}
    (hX : ∀ v, X v = true → P v = true) (hY : ∀ v, Y v = true → R v = true) :
    edgeCount G X Y ≤ edgeCount G P R := by
  unfold edgeCount
  apply sumFin_le; intro u; apply sumFin_le; intro v
  cases hx : X u
  · simp [b2n]
  · cases hy : Y v
    · simp [b2n]
    · rw [hX u hx, hY v hy]; exact Nat.le_refl _

/-- Exact `1/M`-regularity of a pair `(P, R)` with ZERO division or rounding. -/
def IsRegPair {n : Nat} (G : Graph n) (M : Nat) (P R : Fin n → Bool) : Prop :=
  ∀ X Y : Fin n → Bool,
    (∀ v, X v = true → P v = true) →
    (∀ v, Y v = true → R v = true) →
    M * setCard X ≥ setCard P →
    M * setCard Y ≥ setCard R →
    let eXY := edgeCount G X Y
    let ePR := edgeCount G P R
    let wXY := setCard X * setCard Y
    let wPR := setCard P * setCard R
    M * eXY * wPR ≤ M * ePR * wXY + wXY * wPR ∧
    M * ePR * wXY ≤ M * eXY * wPR + wXY * wPR

theorem isRegPair_symm {n : Nat} (G : Graph n) (M : Nat) (P R : Fin n → Bool) :
    IsRegPair G M P R ↔ IsRegPair G M R P := by
  constructor
  · intro h X Y hX hY hszX hszY
    have h1 := h Y X hY hX hszY hszX
    simp only [edgeCount_symm G Y X, edgeCount_symm G P R, Nat.mul_comm (setCard Y) (setCard X),
               Nat.mul_comm (setCard P) (setCard R)] at h1
    exact h1
  · intro h X Y hX hY hszX hszY
    have h1 := h Y X hY hX hszY hszX
    simp only [edgeCount_symm G Y X, edgeCount_symm G R P, Nat.mul_comm (setCard Y) (setCard X),
               Nat.mul_comm (setCard R) (setCard P)] at h1
    exact h1

def partPred {n k : Nat} (part : Fin n → Fin k) (i : Fin k) : Fin n → Bool :=
  fun v => part v == i

def partSize {n k : Nat} (part : Fin n → Fin k) (i : Fin k) : Nat :=
  setCard (partPred part i)

def partEdges {n k : Nat} (G : Graph n) (part : Fin n → Fin k) (i j : Fin k) : Nat :=
  edgeCount G (partPred part i) (partPred part j)

theorem sum_partSize {n k : Nat} (part : Fin n → Fin k) :
    sumFin k (fun i => partSize part i) = n := by
  unfold partSize setCard partPred
  rw [sumFin_swap]
  have h1 : ∀ v : Fin n, sumFin k (fun i => b2n (part v == i)) = 1 := by
    intro v
    have hcongr : sumFin k (fun i => b2n (part v == i)) =
                  sumFin k (fun i => if i = part v then 1 else 0) := by
      apply sumFin_congr; intro i
      by_cases hi : i = part v
      · subst hi; simp [b2n]
      · have hne : (part v == i) = false := beq_eq_false_iff_ne.mpr (Ne.symm hi)
        simp [hi, hne, b2n]
    rw [hcongr, sumFin_single]
  rw [sumFin_congr h1, sumFin_const, Nat.mul_one]

def energyNum {n k : Nat} (G : Graph n) (part : Fin n → Fin k) : Q :=
  Q.qSumFin k (fun i => Q.qSumFin k (fun j =>
    term (partEdges G part i j) (partSize part i * partSize part j)))

theorem energyNum_le_sq {n k : Nat} (G : Graph n) (part : Fin n → Fin k) :
    Q.le (energyNum G part) (Q.ofNat (n * n)) := by
  unfold energyNum
  have h1 : Q.le (Q.qSumFin k (fun i => Q.qSumFin k (fun j =>
              term (partEdges G part i j) (partSize part i * partSize part j))))
            (Q.qSumFin k (fun i => Q.ofNat (sumFin k (fun j => partSize part i * partSize part j)))) := by
    apply Q.qSumFin_le; intro i
    apply Q.le_trans _ (Q.qSumFin_ofNat (fun j => partSize part i * partSize part j))
    apply Q.qSumFin_le; intro j
    exact term_le_ofNat _ _ (edgeCount_le_prod G _ _)
  have h2 : Q.le (Q.qSumFin k (fun i => Q.ofNat (sumFin k (fun j => partSize part i * partSize part j))))
                 (Q.ofNat (sumFin k (fun i => sumFin k (fun j => partSize part i * partSize part j)))) :=
    Q.qSumFin_ofNat _
  have hsum : sumFin k (fun i => sumFin k (fun j => partSize part i * partSize part j)) = n * n := by
    have ha : ∀ i, sumFin k (fun j => partSize part i * partSize part j) = partSize part i * n := by
      intro i; rw [sumFin_mul_left, sum_partSize]
    rw [sumFin_congr ha, sumFin_mul_right, sum_partSize]
  rw [hsum] at h2
  exact Q.le_trans h1 h2

noncomputable def irregWeight {n k : Nat} (G : Graph n) (M : Nat) (part : Fin n → Fin k) : Nat :=
  letI : ∀ i j : Fin k, Decidable (IsRegPair G M (partPred part i) (partPred part j)) :=
    fun _ _ => Classical.propDecidable _
  sumFin k (fun i => sumFin k (fun j =>
    if IsRegPair G M (partPred part i) (partPred part j) then 0
    else partSize part i * partSize part j))

/-- Bitmask encoding/decoding `Fin m → Bool ≃ Fin (2^m)` for partition refinement. -/
def encodeBits : (m : Nat) → (Fin m → Bool) → Fin (2 ^ m)
  | 0, _ => ⟨0, by decide⟩
  | m + 1, bs =>
    let rest := encodeBits m (fun i => bs i.succ)
    ⟨b2n (bs 0) + 2 * rest.val, by
      have hr := rest.isLt
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      cases bs 0 <;> simp [b2n] <;> omega⟩

def decodeBit : (m : Nat) → Fin (2 ^ m) → Fin m → Bool
  | 0, _, r => absurd r.isLt (Nat.not_lt_zero _)
  | m + 1, x, r =>
    if h0 : r.val = 0 then (x.val % 2 == 1)
    else decodeBit m ⟨x.val / 2, by
      have hx := x.isLt
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      omega⟩ ⟨r.val - 1, by have := r.isLt; omega⟩

theorem decodeBit_encodeBits (m : Nat) (bs : Fin m → Bool) (r : Fin m) :
    decodeBit m (encodeBits m bs) r = bs r := by
  induction m with
  | zero => exact absurd r.isLt (Nat.not_lt_zero _)
  | succ m ih =>
    unfold encodeBits decodeBit
    by_cases h0 : r.val = 0
    · simp only [h0, ↓reduceDIte]
      have hr0 : r = 0 := Fin.ext h0
      rw [hr0]
      cases bs 0 <;> simp [b2n]
    · simp only [h0, ↓reduceDIte]
      have hdiv : (b2n (bs 0) + 2 * (encodeBits m (fun i => bs i.succ)).val) / 2 =
                  (encodeBits m (fun i => bs i.succ)).val := by
        cases bs 0 <;> simp [b2n] <;> omega
      have hfin : (⟨(b2n (bs 0) + 2 * (encodeBits m (fun i => bs i.succ)).val) / 2,
                    by have hx := (encodeBits m (fun i => bs i.succ)).isLt; omega⟩ : Fin (2 ^ m)) =
                  encodeBits m (fun i => bs i.succ) := Fin.ext hdiv
      rw [hfin, ih (fun i => bs i.succ) ⟨r.val - 1, by have := r.isLt; omega⟩]
      congr 1; apply Fin.ext; simp [Fin.succ]; omega

/-- **ONE-STEP WEIGHTED REGULARITY REFINEMENT (`refine_partition_energy_jump`):**
    If `M · irregWeight(G, M, part) > n²`, there exists a refined partition
    `part' : Fin n → Fin (k * 2^(k+1))` whose energy strictly increases by `> n² / M⁵`! -/
theorem refine_partition_energy_jump {n k M : Nat} (hM : 0 < M) (_hk : 0 < k)
    (G : Graph n) (part : Fin n → Fin k)
    (hirreg : M * irregWeight G M part > n * n) :
    ∃ part' : Fin n → Fin (k * 2 ^ (k + 1)),
      Q.lt (Q.add (energyNum G part)
                  (Q.ofFrac (n * n) (M * M * M * M * M)
                    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM hM) hM) hM) hM)))
           (energyNum G part') := by
  letI : ∀ i j : Fin k, Decidable (IsRegPair G M (partPred part i) (partPred part j)) :=
    fun i j => Classical.propDecidable _
  have hexWit : ∀ i j : Fin k,
      ∃ AB : (Fin n → Bool) × (Fin n → Bool),
        (¬ IsRegPair G M (partPred part i) (partPred part j)) →
          (∀ v, AB.1 v = true → partPred part i v = true) ∧
          (∀ v, AB.2 v = true → partPred part j v = true) ∧
          M * setCard AB.1 ≥ partSize part i ∧
          M * setCard AB.2 ≥ partSize part j ∧
          (M * edgeCount G AB.1 AB.2 * (partSize part i * partSize part j) >
            M * partEdges G part i j * (setCard AB.1 * setCard AB.2) +
            (setCard AB.1 * setCard AB.2) * (partSize part i * partSize part j) ∨
           M * partEdges G part i j * (setCard AB.1 * setCard AB.2) >
            M * edgeCount G AB.1 AB.2 * (partSize part i * partSize part j) +
            (setCard AB.1 * setCard AB.2) * (partSize part i * partSize part j)) := by
    intro i j
    by_cases hreg : IsRegPair G M (partPred part i) (partPred part j)
    · exact ⟨(fun _ => false, fun _ => false), fun h => absurd hreg h⟩
    · have hnot : ∃ X Y : Fin n → Bool,
          (∀ v, X v = true → partPred part i v = true) ∧
          (∀ v, Y v = true → partPred part j v = true) ∧
          M * setCard X ≥ partSize part i ∧
          M * setCard Y ≥ partSize part j ∧
          ¬ (M * edgeCount G X Y * (partSize part i * partSize part j) ≤
              M * partEdges G part i j * (setCard X * setCard Y) +
              (setCard X * setCard Y) * (partSize part i * partSize part j) ∧
             M * partEdges G part i j * (setCard X * setCard Y) ≤
              M * edgeCount G X Y * (partSize part i * partSize part j) +
              (setCard X * setCard Y) * (partSize part i * partSize part j)) := by
        apply Classical.byContradiction
        intro hno; apply hreg
        intro X Y hX hY hszX hszY
        apply Classical.byContradiction
        intro hfail; exact hno ⟨X, Y, hX, hY, hszX, hszY, hfail⟩
      obtain ⟨X, Y, hX, hY, hszX, hszY, hfail⟩ := hnot
      refine ⟨(X, Y), fun _ => ⟨hX, hY, hszX, hszY, ?_⟩⟩
      dsimp only
      by_cases hc1 : M * edgeCount G X Y * (partSize part i * partSize part j) ≤
          M * partEdges G part i j * (setCard X * setCard Y) +
          (setCard X * setCard Y) * (partSize part i * partSize part j)
      · right
        by_cases hc2 : M * partEdges G part i j * (setCard X * setCard Y) ≤
            M * edgeCount G X Y * (partSize part i * partSize part j) +
            (setCard X * setCard Y) * (partSize part i * partSize part j)
        · exact absurd ⟨hc1, hc2⟩ hfail
        · omega
      · left; omega
  let witA (i j : Fin k) : Fin n → Bool := (Classical.choose (hexWit i j)).1
  let witB (i j : Fin k) : Fin n → Bool := (Classical.choose (hexWit i j)).2
  have hwitSpec : ∀ i j : Fin k, ¬ IsRegPair G M (partPred part i) (partPred part j) →
      (∀ v, witA i j v = true → partPred part i v = true) ∧
      (∀ v, witB i j v = true → partPred part j v = true) ∧
      M * setCard (witA i j) ≥ partSize part i ∧
      M * setCard (witB i j) ≥ partSize part j ∧
      (M * edgeCount G (witA i j) (witB i j) * (partSize part i * partSize part j) >
        M * partEdges G part i j * (setCard (witA i j) * setCard (witB i j)) +
        (setCard (witA i j) * setCard (witB i j)) * (partSize part i * partSize part j) ∨
       M * partEdges G part i j * (setCard (witA i j) * setCard (witB i j)) >
        M * edgeCount G (witA i j) (witB i j) * (partSize part i * partSize part j) +
        (setCard (witA i j) * setCard (witB i j)) * (partSize part i * partSize part j)) :=
    fun i j => Classical.choose_spec (hexWit i j)
  let B : Nat := 2 ^ (k + 1)
  -- For each vertex `v` in part `i = part v`, assign `k+1` witness membership bits:
  -- bit `r < k`: if `r < i` then `witB r i v`, else `witA i r v`
  -- bit `k`: `witB i i v`
  let vBits (v : Fin n) : Fin (k + 1) → Bool := fun r =>
    let i := part v
    if hr : r.val < k then
      let j : Fin k := ⟨r.val, hr⟩
      if j.val < i.val then witB j i v else witA i j v
    else
      witB i i v
  let vCode (v : Fin n) : Fin B := encodeBits (k + 1) (vBits v)
  let part' : Fin n → Fin (k * B) := fun v => pairFin (part v) (vCode v)
  refine ⟨part', ?_⟩
  have hpart'_iff : ∀ (v : Fin n) (i : Fin k) (b : Fin B),
      partPred part' (pairFin i b) v = (partPred part i v && (vCode v == b)) := by
    intro v i b
    unfold partPred
    have heq : (part' v == pairFin i b) = ((part v == i) && (vCode v == b)) := by
      have hBpos : 0 < B := Nat.pos_of_ne_zero (by intro hz; exact absurd hz (Nat.ne_of_gt (Nat.two_pow_pos _)))
      cases h1 : (part v == i) <;> cases h2 : (vCode v == b)
      · simp only [Bool.false_and]; apply beq_eq_false_iff_ne.mpr
        intro h; have hv : (part v).val * B + (vCode v).val = i.val * B + b.val := congrArg Fin.val h
        have hdiv : (part v).val = i.val := by
          have hb1 := (vCode v).isLt; have hb2 := b.isLt
          have q1 : ((part v).val * B + (vCode v).val) / B = (part v).val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hb1, Nat.zero_add]
          have q2 : (i.val * B + b.val) / B = i.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hb2, Nat.zero_add]
          rw [← q1, ← q2, hv]
        have := beq_iff_eq.mpr (Fin.ext hdiv); rw [h1] at this; exact Bool.noConfusion this
      · simp only [Bool.false_and]; apply beq_eq_false_iff_ne.mpr
        intro h; have hv : (part v).val * B + (vCode v).val = i.val * B + b.val := congrArg Fin.val h
        have hdiv : (part v).val = i.val := by
          have hb1 := (vCode v).isLt; have hb2 := b.isLt
          have q1 : ((part v).val * B + (vCode v).val) / B = (part v).val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hb1, Nat.zero_add]
          have q2 : (i.val * B + b.val) / B = i.val := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt hb2, Nat.zero_add]
          rw [← q1, ← q2, hv]
        have := beq_iff_eq.mpr (Fin.ext hdiv); rw [h1] at this; exact Bool.noConfusion this
      · simp only [Bool.and_false]; apply beq_eq_false_iff_ne.mpr
        intro h; have hv : (part v).val * B + (vCode v).val = i.val * B + b.val := congrArg Fin.val h
        have hpi : part v = i := beq_iff_eq.mp h1
        rw [hpi] at hv
        have hvb : (vCode v).val = b.val := by omega
        have := beq_iff_eq.mpr (Fin.ext hvb); rw [h2] at this; exact Bool.noConfusion this
      · simp only [Bool.and_true]; apply beq_iff_eq.mpr
        have hpi : part v = i := beq_iff_eq.mp h1
        have hvb : vCode v = b := beq_iff_eq.mp h2
        dsimp only [part']; rw [hpi, hvb]
    exact heq
  -- Helper: sum of `partSize part' (pairFin i b)` filtered by predicate `q : Fin B → Bool`
  have hsum_sz_filt : ∀ (i : Fin k) (q : Fin B → Bool),
      sumFin B (fun b => if q b then partSize part' (pairFin i b) else 0) =
      setCard (fun v => partPred part i v && q (vCode v)) := by
    intro i q
    unfold partSize setCard
    have hre : sumFin B (fun b => if q b then sumFin n (fun v => b2n (partPred part' (pairFin i b) v)) else 0) =
               sumFin B (fun b => sumFin n (fun v => if q b then b2n (partPred part' (pairFin i b) v) else 0)) := by
      apply sumFin_congr; intro b; cases q b
      · simp [sumFin_const]
      · rfl
    rw [hre, sumFin_swap]
    apply sumFin_congr; intro v
    have hsingle : sumFin B (fun b => if q b then b2n (partPred part' (pairFin i b) v) else 0) =
                   sumFin B (fun b => if b = vCode v then b2n (partPred part i v && q (vCode v)) else 0) := by
      apply sumFin_congr; intro b
      rw [hpart'_iff v i b]
      by_cases hbv : b = vCode v
      · subst hbv; simp only [↓reduceIte, beq_self_eq_true, Bool.and_true]
        cases q (vCode v) <;> cases partPred part i v <;> rfl
      · have hne : (vCode v == b) = false := beq_eq_false_iff_ne.mpr (Ne.symm hbv)
        simp only [hbv, hne, Bool.and_false, ↓reduceIte]
        cases q b <;> rfl
    rw [hsingle, sumFin_single]
  have hsum_ed_filt : ∀ (i j : Fin k) (q1 q2 : Fin B → Bool),
      sumFin B (fun b1 => sumFin B (fun b2 =>
        if q1 b1 && q2 b2 then partEdges G part' (pairFin i b1) (pairFin j b2) else 0)) =
      edgeCount G (fun u => partPred part i u && q1 (vCode u))
                  (fun v => partPred part j v && q2 (vCode v)) := by
    intro i j q1 q2
    unfold partEdges edgeCount
    have hre1 : ∀ b1 : Fin B,
        sumFin B (fun b2 => if q1 b1 && q2 b2 then
          sumFin n (fun u => sumFin n (fun v => b2n (partPred part' (pairFin i b1) u && partPred part' (pairFin j b2) v && G.adj u v))) else 0) =
        sumFin B (fun b2 => sumFin n (fun u => sumFin n (fun v =>
          if q1 b1 && q2 b2 then b2n (partPred part' (pairFin i b1) u && partPred part' (pairFin j b2) v && G.adj u v) else 0))) := by
      intro b1; apply sumFin_congr; intro b2; cases q1 b1 && q2 b2
      · simp [sumFin_const]
      · rfl
    rw [sumFin_congr hre1]
    -- swap b2 inside u, v, then swap b1 inside u, v
    have hstep1 : ∀ b1 : Fin B,
        sumFin B (fun b2 => sumFin n (fun u => sumFin n (fun v =>
          if q1 b1 && q2 b2 then b2n (partPred part' (pairFin i b1) u && partPred part' (pairFin j b2) v && G.adj u v) else 0))) =
        sumFin n (fun u => sumFin n (fun v =>
          if q1 b1 then b2n (partPred part' (pairFin i b1) u && (partPred part j v && q2 (vCode v)) && G.adj u v) else 0)) := by
      intro b1
      rw [sumFin_swap]
      apply sumFin_congr; intro u
      rw [sumFin_swap]
      apply sumFin_congr; intro v
      have hs : sumFin B (fun b2 => if q1 b1 && q2 b2 then b2n (partPred part' (pairFin i b1) u && partPred part' (pairFin j b2) v && G.adj u v) else 0) =
                sumFin B (fun b2 => if b2 = vCode v then
                  (if q1 b1 then b2n (partPred part' (pairFin i b1) u && (partPred part j v && q2 (vCode v)) && G.adj u v) else 0) else 0) := by
        apply sumFin_congr; intro b2
        rw [hpart'_iff v j b2]
        by_cases hb2 : b2 = vCode v
        · subst hb2; simp only [↓reduceIte, beq_self_eq_true, Bool.and_true]
          cases q1 b1 <;> cases q2 (vCode v) <;> cases partPred part' (pairFin i b1) u <;>
            cases partPred part j v <;> cases G.adj u v <;> rfl
        · have hne : (vCode v == b2) = false := beq_eq_false_iff_ne.mpr (Ne.symm hb2)
          simp only [hb2, hne, Bool.and_false, Bool.false_and, ↓reduceIte]
          cases q1 b1 && q2 b2 <;> rfl
      rw [hs, sumFin_single]
    rw [sumFin_congr hstep1, sumFin_swap]
    apply sumFin_congr; intro u
    rw [sumFin_swap]
    apply sumFin_congr; intro v
    have hs : sumFin B (fun b1 => if q1 b1 then b2n (partPred part' (pairFin i b1) u && (partPred part j v && q2 (vCode v)) && G.adj u v) else 0) =
              sumFin B (fun b1 => if b1 = vCode u then b2n ((partPred part i u && q1 (vCode u)) && (partPred part j v && q2 (vCode v)) && G.adj u v) else 0) := by
      apply sumFin_congr; intro b1
      rw [hpart'_iff u i b1]
      by_cases hb1 : b1 = vCode u
      · subst hb1; simp only [↓reduceIte, beq_self_eq_true, Bool.and_true]
        cases q1 (vCode u) <;> cases partPred part i u <;> cases (partPred part j v && q2 (vCode v)) <;>
          cases G.adj u v <;> rfl
      · have hne : (vCode u == b1) = false := beq_eq_false_iff_ne.mpr (Ne.symm hb1)
        simp only [hb1, hne, Bool.and_false, Bool.false_and, ↓reduceIte]
        cases q1 b1 <;> rfl
    rw [hs, sumFin_single]
  have hsum_sz_all : ∀ i : Fin k, sumFin B (fun b => partSize part' (pairFin i b)) = partSize part i := by
    intro i
    have h := hsum_sz_filt i (fun _ => true)
    simp only [↓reduceIte, Bool.and_true] at h
    exact h
  have hsum_ed_all : ∀ i j : Fin k,
      sumFin B (fun b1 => sumFin B (fun b2 => partEdges G part' (pairFin i b1) (pairFin j b2))) =
      partEdges G part i j := by
    intro i j
    have h := hsum_ed_filt i j (fun _ => true) (fun _ => true)
    simp only [Bool.and_self, ↓reduceIte, Bool.and_true] at h
    exact h
  -- Pairwise energy lower bound on every block `(i, j)`
  have hM4_pos : 0 < M * M * M * M := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM hM) hM) hM
  have hpair_bound : ∀ i j : Fin k,
      Q.le (Q.add (term (partEdges G part i j) (partSize part i * partSize part j))
                  (Q.ofFrac (if IsRegPair G M (partPred part i) (partPred part j) then 0
                             else partSize part i * partSize part j) (M * M * M * M) hM4_pos))
           (Q.qSumFin B (fun b1 => Q.qSumFin B (fun b2 =>
              term (partEdges G part' (pairFin i b1) (pairFin j b2))
                   (partSize part' (pairFin i b1) * partSize part' (pairFin j b2))))) := by
    intro i j
    let eCell : Fin (B * B) → Nat := fun idx =>
      let b1 : Fin B := ⟨idx.val / B, Nat.div_lt_of_lt_mul idx.isLt⟩
      let b2 : Fin B := ⟨idx.val % B, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      partEdges G part' (pairFin i b1) (pairFin j b2)
    let wCell : Fin (B * B) → Nat := fun idx =>
      let b1 : Fin B := ⟨idx.val / B, Nat.div_lt_of_lt_mul idx.isLt⟩
      let b2 : Fin B := ⟨idx.val % B, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
      partSize part' (pairFin i b1) * partSize part' (pairFin j b2)
    have hBpos : 0 < B := Nat.two_pow_pos _
    have hpair_cell : ∀ (b1 b2 : Fin B),
        eCell (pairFin b1 b2) = partEdges G part' (pairFin i b1) (pairFin j b2) ∧
        wCell (pairFin b1 b2) = partSize part' (pairFin i b1) * partSize part' (pairFin j b2) := by
      intro b1 b2
      have hd : (b1.val * B + b2.val) / B = b1.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt b2.isLt, Nat.zero_add]
      have hm : (b1.val * B + b2.val) % B = b2.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b2.isLt]
      have h1 : (⟨(pairFin b1 b2).val / B, Nat.div_lt_of_lt_mul (pairFin b1 b2).isLt⟩ : Fin B) = b1 := Fin.ext hd
      have h2 : (⟨(pairFin b1 b2).val % B, Nat.mod_lt _ hBpos⟩ : Fin B) = b2 := Fin.ext hm
      dsimp only [eCell, wCell]; rw [h1, h2]; exact ⟨rfl, rfl⟩
    have hzero_cell : ∀ idx : Fin (B * B), wCell idx = 0 → eCell idx = 0 := by
      intro idx hw
      let b1 : Fin B := ⟨idx.val / B, Nat.div_lt_of_lt_mul idx.isLt⟩
      let b2 : Fin B := ⟨idx.val % B, Nat.mod_lt _ hBpos⟩
      have hle := edgeCount_le_prod G (partPred part' (pairFin i b1)) (partPred part' (pairFin j b2))
      change eCell idx ≤ wCell idx at hle; omega
    have hq_eq : Q.le (Q.qSumFin (B * B) (fun idx => term (eCell idx) (wCell idx)))
                      (Q.qSumFin B (fun b1 => Q.qSumFin B (fun b2 =>
                        term (partEdges G part' (pairFin i b1) (pairFin j b2))
                             (partSize part' (pairFin i b1) * partSize part' (pairFin j b2))))) := by
      -- Prove the reverse direction of `qSumFin_mul_split` directly via `Fin (B*B)`
      have hrev : ∀ (k1 B1 : Nat) (g : Fin (k1 * B1) → Q),
          Q.le (Q.qSumFin (k1 * B1) g) (Q.qSumFin k1 (fun r => Q.qSumFin B1 (fun c => g (pairFin r c)))) := by
        intro k1 B1 g
        induction k1 with
        | zero =>
          have hnil : List.finRange (0 * B1) = [] := by
            rw [List.eq_nil_iff_length_eq_zero, List.length_finRange, Nat.zero_mul]
          unfold Q.qSumFin; rw [hnil]; simp only [List.finRange_zero, List.map_nil, Q.qSumList]; exact Q.le_refl Q.zero
        | succ k1 ihk =>
          have hstep : ∀ (m1 m2 : Nat) (hm : m1 = m2) (g1 : Fin m1 → Q) (g2 : Fin m2 → Q),
              (∀ x : Fin m1, g1 x = g2 ⟨x.val, hm ▸ x.isLt⟩) →
              Q.le (Q.qSumFin m1 g1) (Q.qSumFin m2 g2) := by
            intro m1 m2 hm; subst hm; intro g1 g2 heq; exact Q.qSumFin_le (fun x => heq x ▸ Q.le_refl _)
          have hadd_rev : ∀ (a1 b1 : Nat) (h : Fin (a1 + b1) → Q),
              Q.le (Q.qSumFin (a1 + b1) h)
                   (Q.add (Q.qSumFin a1 (fun x => h ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right a1 b1)⟩))
                          (Q.qSumFin b1 (fun y => h ⟨a1 + y.val, Nat.add_lt_add_left y.isLt a1⟩))) := by
            intro a1 b1 h; induction b1 with
            | zero =>
              unfold Q.qSumFin; simp only [List.finRange_zero, List.map_nil, Q.qSumList]
              exact Q.le_trans (Q.qSumFin_le (fun _ => Q.le_refl _)) (Q.add_zero_le _).1
            | succ b1 ihb =>
              have heq1 : a1 + (b1 + 1) = (a1 + b1) + 1 := by omega
              apply Q.le_trans (hstep _ _ heq1 h (fun x => h ⟨x.val, by have := x.isLt; omega⟩) (fun _ => rfl))
              apply Q.le_trans (Q.qSumFin_succ_last (fun x => h ⟨x.val, by have := x.isLt; omega⟩)).2
              apply Q.le_trans (Q.add_le_add (ihb (fun x => h ⟨x.val, by have := x.isLt; omega⟩)) (Q.le_refl _))
              apply Q.le_trans (Q.add_assoc_le _ _ _).1
              exact Q.add_le_add (Q.le_refl _) (Q.qSumFin_succ_last (fun y : Fin (b1 + 1) => h ⟨a1 + y.val, Nat.add_lt_add_left y.isLt a1⟩)).1
          have hkb : (k1 + 1) * B1 = k1 * B1 + B1 := Nat.succ_mul k1 B1
          apply Q.le_trans (hstep _ _ hkb g (fun x => g ⟨x.val, by have := x.isLt; omega⟩) (fun _ => rfl))
          apply Q.le_trans (hadd_rev (k1 * B1) B1 _)
          apply Q.le_trans _ (Q.qSumFin_succ_last (fun r : Fin (k1 + 1) => Q.qSumFin B1 (fun c => g (pairFin r c)))).1
          exact Q.add_le_add (ihk (fun x => g ⟨x.val, by have := x.isLt; omega⟩)) (Q.qSumFin_le (fun _ => Q.le_refl _))
      apply Q.le_trans (hrev B B (fun idx => term (eCell idx) (wCell idx)))
      apply Q.qSumFin_le; intro b1; apply Q.qSumFin_le; intro b2
      rw [(hpair_cell b1 b2).1, (hpair_cell b1 b2).2]; exact Q.le_refl _
    have hsum_wCell : sumFin (B * B) wCell = partSize part i * partSize part j := by
      rw [sumFin_mul_split]
      have h1 : ∀ b1 : Fin B, sumFin B (fun b2 => wCell (pairFin b1 b2)) =
          partSize part' (pairFin i b1) * partSize part j := by
        intro b1
        have ha : ∀ b2 : Fin B, wCell (pairFin b1 b2) = partSize part' (pairFin i b1) * partSize part' (pairFin j b2) :=
          fun b2 => (hpair_cell b1 b2).2
        rw [sumFin_congr ha, sumFin_mul_left, hsum_sz_all j]
      rw [sumFin_congr h1, sumFin_mul_right, hsum_sz_all i]
    have hsum_eCell : sumFin (B * B) eCell = partEdges G part i j := by
      rw [sumFin_mul_split]
      have h1 : ∀ b1 : Fin B, sumFin B (fun b2 => eCell (pairFin b1 b2)) =
          sumFin B (fun b2 => partEdges G part' (pairFin i b1) (pairFin j b2)) :=
        fun b1 => sumFin_congr (fun b2 => (hpair_cell b1 b2).1)
      rw [sumFin_congr h1, hsum_ed_all i j]
    by_cases hreg : IsRegPair G M (partPred part i) (partPred part j)
    · simp only [hreg, ↓reduceIte]
      have hz0 : Q.le (Q.add (term (partEdges G part i j) (partSize part i * partSize part j))
                             (Q.ofFrac 0 (M * M * M * M) hM4_pos))
                      (term (partEdges G part i j) (partSize part i * partSize part j)) := by
        unfold Q.le Q.add Q.ofFrac
        simp only [Int.natCast_zero, Int.zero_mul, Int.add_zero, Int.natCast_mul]
        exact Int.le_of_eq (by ac_rfl)
      apply Q.le_trans hz0
      rw [← hsum_eCell, ← hsum_wCell]
      exact Q.le_trans (term_titu_sum eCell wCell hzero_cell) hq_eq
    · simp only [hreg, ↓reduceIte]
      -- Pick the two bit positions `(r1, r2)` and exact witness predicates `(A, Bw)` for `(i, j)`!
      let A : Fin n → Bool := if i.val ≤ j.val then witA i j else witB j i
      let Bw : Fin n → Bool := if i.val ≤ j.val then witB i j else witA j i
      let r1 : Fin (k + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
      let r2 : Fin (k + 1) := if i.val = j.val then ⟨k, Nat.lt_succ_self k⟩ else ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      have hA_bit : ∀ v : Fin n, partPred part i v = true → A v = decodeBit (k + 1) (vCode v) r1 := by
        intro v hv
        have hpv : part v = i := beq_iff_eq.mp hv
        rw [decodeBit_encodeBits]
        dsimp only [vBits, r1, A]
        simp only [j.isLt, ↓reduceDIte, hpv]
        by_cases hij : i.val ≤ j.val
        · have hnot : ¬ (j.val < i.val) := by omega
          simp only [hij, hnot, ↓reduceIte]
        · have hlt : j.val < i.val := by omega
          simp only [hij, hlt, ↓reduceIte]
      have hB_bit : ∀ v : Fin n, partPred part j v = true → Bw v = decodeBit (k + 1) (vCode v) r2 := by
        intro v hv
        have hpv : part v = j := beq_iff_eq.mp hv
        rw [decodeBit_encodeBits]
        dsimp only [vBits, r2, Bw]
        by_cases heq : i.val = j.val
        · have hij : i = j := Fin.ext heq
          have hnot : ¬ (k < k) := Nat.lt_irrefl k
          simp only [hnot, ↓reduceIte, ↓reduceDIte, hpv, hij, Nat.le_refl]
        · have hlt_k : i.val < k := i.isLt
          simp only [heq, ↓reduceIte, hlt_k, ↓reduceDIte, hpv]
          by_cases hij : i.val ≤ j.val
          · have hlt : i.val < j.val := by omega
            simp only [hij, hlt, ↓reduceIte]
          · have hnot : ¬ (i.val < j.val) := by omega
            simp only [hij, hnot, ↓reduceIte]
      -- Witness properties for `(A, Bw)` on `(partPred part i, partPred part j)`:
      have hAB_spec :
          (∀ v, A v = true → partPred part i v = true) ∧
          (∀ v, Bw v = true → partPred part j v = true) ∧
          M * setCard A ≥ partSize part i ∧
          M * setCard Bw ≥ partSize part j ∧
          (M * edgeCount G A Bw * (partSize part i * partSize part j) >
            M * partEdges G part i j * (setCard A * setCard Bw) +
            (setCard A * setCard Bw) * (partSize part i * partSize part j) ∨
           M * partEdges G part i j * (setCard A * setCard Bw) >
            M * edgeCount G A Bw * (partSize part i * partSize part j) +
            (setCard A * setCard Bw) * (partSize part i * partSize part j)) := by
        dsimp only [A, Bw]
        by_cases hij : i.val ≤ j.val
        · simp only [hij, ↓reduceIte]; exact hwitSpec i j hreg
        · simp only [hij, ↓reduceIte]
          have hreg_ji : ¬ IsRegPair G M (partPred part j) (partPred part i) :=
            fun h => hreg ((isRegPair_symm G M _ _).mpr h)
          obtain ⟨h1, h2, h3, h4, h5⟩ := hwitSpec j i hreg_ji
          refine ⟨h2, h1, h4, h3, ?_⟩
          have he1 : edgeCount G (witB j i) (witA j i) = edgeCount G (witA j i) (witB j i) := edgeCount_symm ..
          have he2 : partEdges G part i j = partEdges G part j i := edgeCount_symm ..
          rw [he1, he2, Nat.mul_comm (partSize part i) (partSize part j),
              Nat.mul_comm (setCard (witB j i)) (setCard (witA j i))]
          exact h5
      -- Indicator on `Fin (B * B)` for cells lying inside `A × Bw`:
      let q1 : Fin B → Bool := fun b => decodeBit (k + 1) b r1
      let q2 : Fin B → Bool := fun b => decodeBit (k + 1) b r2
      let inWit : Fin (B * B) → Bool := fun idx =>
        let b1 : Fin B := ⟨idx.val / B, Nat.div_lt_of_lt_mul idx.isLt⟩
        let b2 : Fin B := ⟨idx.val % B, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
        q1 b1 && q2 b2
      let eIn : Fin (B * B) → Nat := fun idx => if inWit idx then eCell idx else 0
      let wIn : Fin (B * B) → Nat := fun idx => if inWit idx then wCell idx else 0
      let eOut : Fin (B * B) → Nat := fun idx => if !inWit idx then eCell idx else 0
      let wOut : Fin (B * B) → Nat := fun idx => if !inWit idx then wCell idx else 0
      have hA_eq : ∀ v, (partPred part i v && q1 (vCode v)) = A v := fun v => by
        cases hpi : partPred part i v
        · cases hAv : A v
          · rfl
          · exfalso; have := hAB_spec.1 v hAv; rw [hpi] at this; exact Bool.noConfusion this
        · simp only [Bool.true_and, q1]; exact (hA_bit v hpi).symm
      have hB_eq : ∀ v, (partPred part j v && q2 (vCode v)) = Bw v := fun v => by
        cases hpj : partPred part j v
        · cases hBv : Bw v
          · rfl
          · exfalso; have := hAB_spec.2.1 v hBv; rw [hpj] at this; exact Bool.noConfusion this
        · simp only [Bool.true_and, q2]; exact (hB_bit v hpj).symm
      have hinWit_pair : ∀ (b1 b2 : Fin B), inWit (pairFin b1 b2) = (q1 b1 && q2 b2) := by
        intro b1 b2
        have hd : (b1.val * B + b2.val) / B = b1.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hBpos, Nat.div_eq_of_lt b2.isLt, Nat.zero_add]
        have hm : (b1.val * B + b2.val) % B = b2.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b2.isLt]
        have h1 : (⟨(pairFin b1 b2).val / B, Nat.div_lt_of_lt_mul (pairFin b1 b2).isLt⟩ : Fin B) = b1 := Fin.ext hd
        have h2 : (⟨(pairFin b1 b2).val % B, Nat.mod_lt _ hBpos⟩ : Fin B) = b2 := Fin.ext hm
        dsimp only [inWit]; rw [h1, h2]
      have hwIn_sum : sumFin (B * B) wIn = setCard A * setCard Bw := by
        rw [sumFin_mul_split]
        have h1 : ∀ b1 : Fin B, sumFin B (fun b2 => wIn (pairFin b1 b2)) =
            (if q1 b1 then partSize part' (pairFin i b1) else 0) *
            sumFin B (fun b2 => if q2 b2 then partSize part' (pairFin j b2) else 0) := by
          intro b1
          rw [← sumFin_mul_left]
          apply sumFin_congr; intro b2
          dsimp only [wIn]; rw [hinWit_pair b1 b2, (hpair_cell b1 b2).2]
          cases q1 b1 <;> cases q2 b2 <;> simp
        rw [sumFin_congr h1, sumFin_mul_right, hsum_sz_filt i q1, hsum_sz_filt j q2]
        unfold setCard
        rw [sumFin_congr (fun v => congrArg b2n (hA_eq v)),
            sumFin_congr (fun v => congrArg b2n (hB_eq v))]
      have heIn_sum : sumFin (B * B) eIn = edgeCount G A Bw := by
        rw [sumFin_mul_split]
        have h1 : ∀ b1 : Fin B, sumFin B (fun b2 => eIn (pairFin b1 b2)) =
            sumFin B (fun b2 => if q1 b1 && q2 b2 then partEdges G part' (pairFin i b1) (pairFin j b2) else 0) := by
          intro b1; apply sumFin_congr; intro b2
          dsimp only [eIn]; rw [hinWit_pair b1 b2, (hpair_cell b1 b2).1]
        rw [sumFin_congr h1, hsum_ed_filt i j q1 q2]
        unfold edgeCount
        apply sumFin_congr; intro u; apply sumFin_congr; intro v
        dsimp only
        rw [hA_eq u, hB_eq v]
      have hw_split : sumFin (B * B) wIn + sumFin (B * B) wOut = partSize part i * partSize part j := by
        rw [← hsum_wCell]; exact (sumFin_split_bool inWit wCell).symm
      have he_split : sumFin (B * B) eIn + sumFin (B * B) eOut = partEdges G part i j := by
        rw [← hsum_eCell]; exact (sumFin_split_bool inWit eCell).symm
      have hsz_prod : M * M * sumFin (B * B) wIn ≥ sumFin (B * B) wIn + sumFin (B * B) wOut := by
        rw [hw_split, hwIn_sum]
        have hm := Nat.mul_le_mul hAB_spec.2.2.1 hAB_spec.2.2.2.1
        have heq : M * setCard A * (M * setCard Bw) = M * M * (setCard A * setCard Bw) := by ac_rfl
        omega
      have hzIn : sumFin (B * B) wIn = 0 → sumFin (B * B) eIn = 0 := by
        intro h0; rw [sumFin_eq_zero_iff] at h0 ⊢
        intro idx; have hi := h0 idx; dsimp only [wIn, eIn] at hi ⊢
        cases hin : inWit idx with
        | false => simp
        | true => rw [hin] at hi; simp only [↓reduceIte] at hi ⊢; exact hzero_cell idx hi
      have hzOut : sumFin (B * B) wOut = 0 → sumFin (B * B) eOut = 0 := by
        intro h0; rw [sumFin_eq_zero_iff] at h0 ⊢
        intro idx; have hi := h0 idx; dsimp only [wOut, eOut] at hi ⊢
        cases hin : inWit idx with
        | false => rw [hin] at hi; simp only [Bool.not_false, ↓reduceIte] at hi ⊢; exact hzero_cell idx hi
        | true => simp
      have hdev : M * sumFin (B * B) eIn * (sumFin (B * B) wIn + sumFin (B * B) wOut) >
                  M * (sumFin (B * B) eIn + sumFin (B * B) eOut) * sumFin (B * B) wIn +
                  sumFin (B * B) wIn * (sumFin (B * B) wIn + sumFin (B * B) wOut) ∨
                  M * (sumFin (B * B) eIn + sumFin (B * B) eOut) * sumFin (B * B) wIn >
                  M * sumFin (B * B) eIn * (sumFin (B * B) wIn + sumFin (B * B) wOut) +
                  sumFin (B * B) wIn * (sumFin (B * B) wIn + sumFin (B * B) wOut) := by
        rw [hw_split, he_split, hwIn_sum, heIn_sum]; exact hAB_spec.2.2.2.2
      have hjump := term_titu_jump hM hzIn hzOut hsz_prod hdev
      rw [he_split, hw_split] at hjump
      have htIn := term_titu_sum eIn wIn (fun idx h => by
        dsimp only [wIn, eIn] at h ⊢
        cases hin : inWit idx with
        | false => simp
        | true => rw [hin] at h; simp only [↓reduceIte] at h ⊢; exact hzero_cell idx h)
      have htOut := term_titu_sum eOut wOut (fun idx h => by
        dsimp only [wOut, eOut] at h ⊢
        cases hin : inWit idx with
        | false => rw [hin] at h; simp only [Bool.not_false, ↓reduceIte] at h ⊢; exact hzero_cell idx h
        | true => simp)
      have hcomb := Q.le_trans hjump (Q.add_le_add htIn htOut)
      have hsplit_q : Q.le (Q.add (Q.qSumFin (B * B) (fun idx => term (eIn idx) (wIn idx)))
                                  (Q.qSumFin (B * B) (fun idx => term (eOut idx) (wOut idx))))
                           (Q.qSumFin (B * B) (fun idx => term (eCell idx) (wCell idx))) := by
        have h1 : Q.le (Q.qSumFin (B * B) (fun idx => term (eIn idx) (wIn idx)))
                       (Q.qSumFin (B * B) (fun idx => if inWit idx then term (eCell idx) (wCell idx) else Q.zero)) := by
          apply Q.qSumFin_le; intro idx; dsimp only [eIn, wIn]
          cases inWit idx
          · unfold term; simp [Q.le_refl]
          · exact Q.le_refl _
        have h2 : Q.le (Q.qSumFin (B * B) (fun idx => term (eOut idx) (wOut idx)))
                       (Q.qSumFin (B * B) (fun idx => if !inWit idx then term (eCell idx) (wCell idx) else Q.zero)) := by
          apply Q.qSumFin_le; intro idx; dsimp only [eOut, wOut]
          cases inWit idx
          · exact Q.le_refl _
          · unfold term; simp [Q.le_refl]
        exact Q.le_trans (Q.add_le_add h1 h2) (Q.qSumFin_split_bool inWit _)
      exact Q.le_trans (Q.le_trans hcomb hsplit_q) hq_eq
  -- Sum `hpair_bound` over all `(i, j) : Fin k × Fin k`!
  have hall_sum :
      Q.le (Q.add (energyNum G part) (Q.ofFrac (irregWeight G M part) (M * M * M * M) hM4_pos))
           (energyNum G part') := by
    have hstep1 :
        Q.le (Q.add (energyNum G part)
                    (Q.qSumFin k (fun i => Q.qSumFin k (fun j =>
                      Q.ofFrac (if IsRegPair G M (partPred part i) (partPred part j) then 0
                                else partSize part i * partSize part j) (M * M * M * M) hM4_pos))))
             (Q.qSumFin k (fun i => Q.qSumFin k (fun j =>
                Q.qSumFin B (fun b1 => Q.qSumFin B (fun b2 =>
                  term (partEdges G part' (pairFin i b1) (pairFin j b2))
                       (partSize part' (pairFin i b1) * partSize part' (pairFin j b2))))))) := by
      unfold energyNum
      apply Q.le_trans (Q.qSumFin_add_le _ _).1
      apply Q.qSumFin_le; intro i
      apply Q.le_trans (Q.qSumFin_add_le _ _).1
      apply Q.qSumFin_le; intro j
      exact hpair_bound i j
    have hirreg_q :
        Q.le (Q.ofFrac (irregWeight G M part) (M * M * M * M) hM4_pos)
             (Q.qSumFin k (fun i => Q.qSumFin k (fun j =>
               Q.ofFrac (if IsRegPair G M (partPred part i) (partPred part j) then 0
                         else partSize part i * partSize part j) (M * M * M * M) hM4_pos))) := by
      unfold irregWeight
      apply Q.le_trans (Q.qSumFin_ofFrac hM4_pos _).1
      apply Q.qSumFin_le; intro i
      exact (Q.qSumFin_ofFrac hM4_pos _).1
    have hen_split :
        Q.le (Q.qSumFin k (fun i => Q.qSumFin k (fun j =>
                Q.qSumFin B (fun b1 => Q.qSumFin B (fun b2 =>
                  term (partEdges G part' (pairFin i b1) (pairFin j b2))
                       (partSize part' (pairFin i b1) * partSize part' (pairFin j b2)))))))
             (energyNum G part') := by
      unfold energyNum
      apply Q.le_trans _ (Q.qSumFin_mul_split (fun c1 =>
        Q.qSumFin (k * B) (fun c2 => term (partEdges G part' c1 c2) (partSize part' c1 * partSize part' c2))))
      apply Q.qSumFin_le; intro i
      apply Q.le_trans (Q.qSumFin_swap_le (fun b1 j =>
        Q.qSumFin B (fun b2 => term (partEdges G part' (pairFin i b1) (pairFin j b2))
                                    (partSize part' (pairFin i b1) * partSize part' (pairFin j b2)))))
      apply Q.qSumFin_le; intro b1
      exact Q.qSumFin_mul_split (fun c2 => term (partEdges G part' (pairFin i b1) c2)
                                                (partSize part' (pairFin i b1) * partSize part' c2))
    exact Q.le_trans (Q.add_le_add (Q.le_refl _) hirreg_q) (Q.le_trans hstep1 hen_split)
  have hstrict :
      Q.lt (Q.ofFrac (n * n) (M * M * M * M * M)
              (Nat.mul_pos hM4_pos hM))
           (Q.ofFrac (irregWeight G M part) (M * M * M * M) hM4_pos) := by
    unfold Q.lt Q.ofFrac
    have hm : (n * n) * (M * M * M * M) < irregWeight G M part * (M * M * M * M * M) := by
      have h1 : irregWeight G M part * (M * M * M * M * M) = (M * irregWeight G M part) * (M * M * M * M) := by ac_rfl
      rw [h1]
      exact Nat.mul_lt_mul_of_pos_right hirreg hM4_pos
    exact Int.ofNat_lt.mpr hm
  exact Q.lt_of_lt_of_le (Q.add_lt_add_of_le_of_lt (Q.le_refl _) hstrict) hall_sum

/-- Explicit finite tower bound `regTower steps k₀` for Szemerédi's Regularity Lemma. -/
def regTower : Nat → Nat → Nat
  | 0, k     => k
  | s + 1, k => regTower s (k * 2 ^ (k + 1))

theorem regTower_mono_k (s : Nat) : ∀ {a b : Nat}, a ≤ b → regTower s a ≤ regTower s b := by
  induction s with
  | zero => intro _ _ h; exact h
  | succ s ih =>
    intro a b hab
    apply ih
    have hpow : 2 ^ (a + 1) ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hab)
    exact Nat.mul_le_mul hab hpow

theorem le_regTower (s k : Nat) : k ≤ regTower s k := by
  induction s generalizing k with
  | zero => exact Nat.le_refl k
  | succ s ih =>
    have h1 : k ≤ k * 2 ^ (k + 1) := Nat.le_mul_of_pos_right k (Nat.two_pow_pos _)
    exact Nat.le_trans h1 (ih _)

/-- **CROWN THEOREM 3A — SZEMERÉDI'S WEIGHTED REGULARITY LEMMA (`szemeredi_weighted_regularity`):**
    For EVERY precision `M ≥ 1` (`ε = 1/M`) and EVERY simple graph `G` on `n` vertices,
    there exists a partition `part : Fin n → Fin k` with `1 ≤ k ≤ regTower (M^5) 1`
    whose total irregular-pair weight satisfies `M · irregWeight(G, M, part) ≤ n²`! -/
theorem szemeredi_weighted_regularity {n M : Nat} (hM : 0 < M) (G : Graph n) :
    ∃ (k : Nat), 1 ≤ k ∧ k ≤ regTower (M ^ 5) 1 ∧
      ∃ part : Fin n → Fin k, M * irregWeight G M part ≤ n * n := by
  have hM5_pos : 0 < M * M * M * M * M :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM hM) hM) hM) hM
  have hM5_eq : M ^ 5 = M * M * M * M * M := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  -- Recursion on remaining fuel `s`, maintaining energy lower bound `Q.ofFrac (step * n^2) M^5`:
  have recStep : ∀ (s step k : Nat) (hk : 1 ≤ k) (part : Fin n → Fin k),
      (step = 0 ∨ Q.lt (Q.ofFrac (step * (n * n)) (M * M * M * M * M) hM5_pos) (energyNum G part)) →
      s + step = M ^ 5 →
      ∃ (k' : Nat), 1 ≤ k' ∧ k' ≤ regTower s k ∧
        ∃ part' : Fin n → Fin k', M * irregWeight G M part' ≤ n * n := by
    intro s
    induction s with
    | zero =>
      intro step k hk part hen hsum
      have hstep : step = M ^ 5 := by omega
      cases hen with
      | inl h0 =>
        exfalso; have : M ^ 5 = 0 := by omega
        rw [hM5_eq] at this; omega
      | inr hlt =>
        exfalso
        have heq_nn : Q.le (Q.ofNat (n * n)) (Q.ofFrac (step * (n * n)) (M * M * M * M * M) hM5_pos) := by
          unfold Q.le Q.ofNat Q.ofFrac
          rw [hstep, hM5_eq]
          simp only [Int.natCast_mul]
          have hcomm : (n : Int) * (n : Int) * (((M : Int) * (M : Int) * (M : Int) * (M : Int)) * (M : Int)) =
                       ((M : Int) * (M : Int) * (M : Int) * (M : Int)) * (M : Int) * ((n : Int) * (n : Int)) * (1 : Int) := by
            rw [Int.mul_one]; ac_rfl
          rw [hcomm]; exact Int.le_refl _
        exact Q.not_lt_of_le (energyNum_le_sq G part) (Q.lt_of_le_of_lt heq_nn hlt)
    | succ s ih =>
      intro step k hk part hen hsum
      by_cases hgood : M * irregWeight G M part ≤ n * n
      · exact ⟨k, hk, le_regTower (s + 1) k, part, hgood⟩
      · have hirreg : M * irregWeight G M part > n * n := by omega
        obtain ⟨part', hlt'⟩ := refine_partition_energy_jump hM (by omega) G part hirreg
        have hk' : 1 ≤ k * 2 ^ (k + 1) := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
        have hstep_en : Q.lt (Q.ofFrac ((step + 1) * (n * n)) (M * M * M * M * M) hM5_pos) (energyNum G part') := by
          have hadd_f : Q.le (Q.ofFrac ((step + 1) * (n * n)) (M * M * M * M * M) hM5_pos)
                             (Q.add (Q.ofFrac (step * (n * n)) (M * M * M * M * M) hM5_pos)
                                    (Q.ofFrac (n * n) (M * M * M * M * M) hM5_pos)) := by
            have heq : (step + 1) * (n * n) = step * (n * n) + n * n := Nat.succ_mul ..
            rw [heq]; exact (Q.ofFrac_add_le _ _ _ hM5_pos).1
          cases hen with
          | inl h0 =>
            subst h0
            have h0le : Q.le (Q.ofFrac (0 * (n * n)) (M * M * M * M * M) hM5_pos) (energyNum G part) := by
              have hnonneg : ∀ (m : Nat) (g : Fin m → Q), (∀ x, Q.le Q.zero (g x)) → Q.le Q.zero (Q.qSumFin m g) := by
                intro m g hg; unfold Q.qSumFin
                have aux : ∀ (L : List (Fin m)), Q.le Q.zero (Q.qSumList (L.map g)) := by
                  intro L; induction L with
                  | nil => exact Q.le_refl Q.zero
                  | cons x xs ihL =>
                    exact Q.le_trans (Q.zero_add_le Q.zero).1 (Q.add_le_add (hg x) ihL)
                exact aux (List.finRange m)
              have hz_eq : Q.le (Q.ofFrac (0 * (n * n)) (M * M * M * M * M) hM5_pos) Q.zero := by
                unfold Q.le Q.ofFrac Q.zero; simp
              apply Q.le_trans hz_eq
              apply hnonneg; intro i; apply hnonneg; intro j
              unfold term; split
              · unfold Q.le Q.zero Q.ofFrac; simp; exact Int.natCast_nonneg _
              · exact Q.le_refl Q.zero
            exact Q.lt_of_le_of_lt (Q.le_trans hadd_f (Q.add_le_add h0le (Q.le_refl _))) hlt'
          | inr hlt0 =>
            have h1 := Q.add_lt_add_of_lt_of_le hlt0 (Q.le_refl (Q.ofFrac (n * n) (M * M * M * M * M) hM5_pos))
            exact Q.lt_of_le_of_lt hadd_f (Q.lt_of_lt_of_le h1 (by
              -- `hlt' : Q.lt (add (energyNum part) ...) (energyNum part')`
              unfold Q.le; unfold Q.lt at hlt'; exact Int.le_of_lt hlt'))
        exact ih (step + 1) (k * 2 ^ (k + 1)) hk' part' (Or.inr hstep_en) (by omega)
  exact recStep (M ^ 5) 0 1 (Nat.le_refl 1) (fun _ => ⟨0, Nat.zero_lt_one⟩) (Or.inl rfl) (by omega)

/-! ### Part 4: Triangle Counting Lemma & Ruzsa–Szemerédi Triangle Removal Lemma -/

def triCountSet {n : Nat} (G : Graph n) (A B C : Fin n → Bool) : Nat :=
  sumFin n (fun a => sumFin n (fun b => sumFin n (fun c =>
    b2n (A a && B b && C c && G.adj a b && G.adj b c && G.adj a c))))

def orderedTriangles {n : Nat} (G : Graph n) : Nat :=
  sumFin n (fun a => sumFin n (fun b => sumFin n (fun c =>
    b2n (G.adj a b && G.adj b c && G.adj a c))))

theorem triCountSet_le_orderedTriangles {n : Nat} (G : Graph n) (A B C : Fin n → Bool) :
    triCountSet G A B C ≤ orderedTriangles G := by
  unfold triCountSet orderedTriangles
  apply sumFin_le; intro a; apply sumFin_le; intro b; apply sumFin_le; intro c
  cases A a <;> cases B b <;> cases C c <;> cases G.adj a b <;> cases G.adj b c <;> cases G.adj a c <;> decide

/-- **CROWN THEOREM 3B — TRIANGLE COUNTING LEMMA (`triangle_counting_lemma`):**
    For any three subsets `A, B, C ⊆ V(G)` (not necessarily disjoint!) that are pairwise
    `1/M`-regular (`M ≥ 6`) with pairwise edge densities `≥ 2/M`:
      `M⁴ · triCountSet G A B C ≥ (M - 2) · |A| · |B| · |C|`! -/
theorem triangle_counting_lemma {n M : Nat} (hM : 6 ≤ M) (G : Graph n)
    (A B C : Fin n → Bool)
    (hregAB : IsRegPair G M A B) (hregBC : IsRegPair G M B C) (hregAC : IsRegPair G M A C)
    (hdAB : M * edgeCount G A B ≥ 2 * (setCard A * setCard B))
    (hdBC : M * edgeCount G B C ≥ 2 * (setCard B * setCard C))
    (hdAC : M * edgeCount G A C ≥ 2 * (setCard A * setCard C)) :
    M * M * M * M * triCountSet G A B C ≥ (M - 2) * (setCard A * setCard B * setCard C) := by
  by_cases hA0 : setCard A = 0
  · rw [hA0]; simp
  by_cases hB0 : setCard B = 0
  · rw [hB0]; simp
  by_cases hC0 : setCard C = 0
  · rw [hC0]; simp
  have hAp : 0 < setCard A := by omega
  have hBp : 0 < setCard B := by omega
  have hCp : 0 < setCard C := by omega
  let degIn (S : Fin n → Bool) (a : Fin n) : Nat := sumFin n (fun v => b2n (S v && G.adj a v))
  let badB : Fin n → Bool := fun a => A a && decide (M * setCard A * degIn B a + setCard A * setCard B < M * edgeCount G A B)
  let badC : Fin n → Bool := fun a => A a && decide (M * setCard A * degIn C a + setCard A * setCard C < M * edgeCount G A C)
  have hbadB : M * setCard badB ≤ setCard A := by
    by_cases hle : M * setCard badB ≤ setCard A
    · exact hle
    · exfalso
      have hge : M * setCard badB ≥ setCard A := by omega
      have hsub : ∀ v, badB v = true → A v = true := fun v hv => (Bool.and_eq_true_iff.mp hv).1
      have hM1 : M * setCard B ≥ setCard B := Nat.le_mul_of_pos_left (setCard B) (by omega)
      have hreg_app := (hregAB badB B hsub (fun _ h => h) hge hM1).2
      have hbad_pos : 0 < setCard badB := by
        by_cases h0 : setCard badB = 0
        · rw [h0, Nat.mul_zero] at hle; omega
        · omega
      have h1 : edgeCount G badB B = sumFin n (fun a => if badB a then degIn B a else 0) := by
        unfold edgeCount; apply sumFin_congr; intro a
        cases badB a
        · simp [b2n, sumFin_const]
        · rfl
      have haux : ∀ (L : List (Fin n)),
          (∀ a ∈ L, badB a = true → M * setCard A * degIn B a + setCard A * setCard B < M * edgeCount G A B) →
          (M * setCard A * (L.map (fun a => if badB a then degIn B a else 0)).sum +
           (L.map (fun a => b2n (badB a))).sum * (setCard A * setCard B) ≤
           (L.map (fun a => b2n (badB a))).sum * (M * edgeCount G A B)) ∧
          (0 < (L.map (fun a => b2n (badB a))).sum →
           M * setCard A * (L.map (fun a => if badB a then degIn B a else 0)).sum +
           (L.map (fun a => b2n (badB a))).sum * (setCard A * setCard B) <
           (L.map (fun a => b2n (badB a))).sum * (M * edgeCount G A B)) := by
        intro L hL; induction L with
        | nil => simp
        | cons x xs ih =>
          have hih := ih (fun a ha => hL a (List.mem_cons_of_mem x ha))
          simp only [List.map_cons, List.sum_cons]
          cases hbx : badB x
          · have hb0 : b2n false = 0 := rfl
            rw [hb0]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact hih
          · have hx := hL x (List.mem_cons_self ..) hbx
            have hb1 : b2n true = 1 := rfl
            rw [hb1]; simp only [↓reduceIte, Nat.mul_add, Nat.add_mul, Nat.one_mul]
            exact ⟨by omega, fun _ => by omega⟩
      have hstrict := (haux (List.finRange n) (fun a _ ha => of_decide_eq_true (Bool.and_eq_true_iff.mp ha).2)).2 hbad_pos
      change M * setCard A * sumFin n (fun a => if badB a = true then degIn B a else 0) +
             setCard badB * (setCard A * setCard B) < setCard badB * (M * edgeCount G A B) at hstrict
      rw [← h1] at hstrict
      have hmul := Nat.mul_lt_mul_of_pos_right hstrict hBp
      have e1 : (M * setCard A * edgeCount G badB B + setCard badB * (setCard A * setCard B)) * setCard B =
                M * edgeCount G badB B * (setCard A * setCard B) +
                (setCard badB * setCard B) * (setCard A * setCard B) := by
        rw [Nat.add_mul]; congr 1 <;> ac_rfl
      have e2 : setCard badB * (M * edgeCount G A B) * setCard B =
                M * edgeCount G A B * (setCard badB * setCard B) := by ac_rfl
      rw [e1, e2] at hmul; omega
  have hbadC : M * setCard badC ≤ setCard A := by
    by_cases hle : M * setCard badC ≤ setCard A
    · exact hle
    · exfalso
      have hge : M * setCard badC ≥ setCard A := by omega
      have hsub : ∀ v, badC v = true → A v = true := fun v hv => (Bool.and_eq_true_iff.mp hv).1
      have hM1 : M * setCard C ≥ setCard C := Nat.le_mul_of_pos_left (setCard C) (by omega)
      have hreg_app := (hregAC badC C hsub (fun _ h => h) hge hM1).2
      have hbad_pos : 0 < setCard badC := by
        by_cases h0 : setCard badC = 0
        · rw [h0, Nat.mul_zero] at hle; omega
        · omega
      have h1 : edgeCount G badC C = sumFin n (fun a => if badC a then degIn C a else 0) := by
        unfold edgeCount; apply sumFin_congr; intro a
        cases badC a
        · simp [b2n, sumFin_const]
        · rfl
      have haux : ∀ (L : List (Fin n)),
          (∀ a ∈ L, badC a = true → M * setCard A * degIn C a + setCard A * setCard C < M * edgeCount G A C) →
          (M * setCard A * (L.map (fun a => if badC a then degIn C a else 0)).sum +
           (L.map (fun a => b2n (badC a))).sum * (setCard A * setCard C) ≤
           (L.map (fun a => b2n (badC a))).sum * (M * edgeCount G A C)) ∧
          (0 < (L.map (fun a => b2n (badC a))).sum →
           M * setCard A * (L.map (fun a => if badC a then degIn C a else 0)).sum +
           (L.map (fun a => b2n (badC a))).sum * (setCard A * setCard C) <
           (L.map (fun a => b2n (badC a))).sum * (M * edgeCount G A C)) := by
        intro L hL; induction L with
        | nil => simp
        | cons x xs ih =>
          have hih := ih (fun a ha => hL a (List.mem_cons_of_mem x ha))
          simp only [List.map_cons, List.sum_cons]
          cases hbx : badC x
          · have hb0 : b2n false = 0 := rfl
            rw [hb0]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact hih
          · have hx := hL x (List.mem_cons_self ..) hbx
            have hb1 : b2n true = 1 := rfl
            rw [hb1]; simp only [↓reduceIte, Nat.mul_add, Nat.add_mul, Nat.one_mul]
            exact ⟨by omega, fun _ => by omega⟩
      have hstrict := (haux (List.finRange n) (fun a _ ha => of_decide_eq_true (Bool.and_eq_true_iff.mp ha).2)).2 hbad_pos
      change M * setCard A * sumFin n (fun a => if badC a = true then degIn C a else 0) +
             setCard badC * (setCard A * setCard C) < setCard badC * (M * edgeCount G A C) at hstrict
      rw [← h1] at hstrict
      have hmul := Nat.mul_lt_mul_of_pos_right hstrict hCp
      have e1 : (M * setCard A * edgeCount G badC C + setCard badC * (setCard A * setCard C)) * setCard C =
                M * edgeCount G badC C * (setCard A * setCard C) +
                (setCard badC * setCard C) * (setCard A * setCard C) := by
        rw [Nat.add_mul]; congr 1 <;> ac_rfl
      have e2 : setCard badC * (M * edgeCount G A C) * setCard C =
                M * edgeCount G A C * (setCard badC * setCard C) := by ac_rfl
      rw [e1, e2] at hmul; omega
  let goodA : Fin n → Bool := fun a => A a && !badB a && !badC a
  have hgood_card : setCard A ≤ setCard goodA + setCard badB + setCard badC := by
    unfold setCard
    rw [← sumFin_add, ← sumFin_add]
    apply sumFin_le; intro a
    dsimp only [goodA]
    cases A a <;> cases badB a <;> cases badC a <;> decide
  have hgood_lower : M * setCard goodA ≥ (M - 2) * setCard A := by
    have h1 : M * setCard A ≤ M * setCard goodA + M * setCard badB + M * setCard badC := by
      have := Nat.mul_le_mul_left M hgood_card
      rw [Nat.mul_add, Nat.mul_add] at this; exact this
    have h2 : (M - 2) * setCard A + 2 * setCard A = M * setCard A := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  -- For every good `a`, `M^3 * e(N_B(a), N_C(a)) ≥ |B| * |C|`!
  have hgood_tri : ∀ a : Fin n, goodA a = true →
      M * M * M * sumFin n (fun b => sumFin n (fun c =>
        b2n (A a && B b && C c && G.adj a b && G.adj b c && G.adj a c))) ≥
      setCard B * setCard C := by
    intro a hga
    have hAa : A a = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hga).1).1
    have hnbB : badB a = false := by
      have := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hga).1).2
      cases hb : badB a <;> simp_all
    have hnbC : badC a = false := by
      have := (Bool.and_eq_true_iff.mp hga).2
      cases hc : badC a <;> simp_all
    have hdegB : M * degIn B a ≥ setCard B := by
      have hnot : ¬ (M * setCard A * degIn B a + setCard A * setCard B < M * edgeCount G A B) := by
        dsimp only [badB] at hnbB; rw [hAa, Bool.true_and] at hnbB
        exact of_decide_eq_false hnbB
      have h1 : M * setCard A * degIn B a + setCard A * setCard B ≥ 2 * (setCard A * setCard B) :=
        Nat.le_trans hdAB (by omega)
      have h2 : setCard A * (M * degIn B a) ≥ setCard A * setCard B := by
        have e1 : M * setCard A * degIn B a = setCard A * (M * degIn B a) := by ac_rfl
        omega
      exact Nat.le_of_mul_le_mul_left h2 hAp
    have hdegC : M * degIn C a ≥ setCard C := by
      have hnot : ¬ (M * setCard A * degIn C a + setCard A * setCard C < M * edgeCount G A C) := by
        dsimp only [badC] at hnbC; rw [hAa, Bool.true_and] at hnbC
        exact of_decide_eq_false hnbC
      have h1 : M * setCard A * degIn C a + setCard A * setCard C ≥ 2 * (setCard A * setCard C) :=
        Nat.le_trans hdAC (by omega)
      have h2 : setCard A * (M * degIn C a) ≥ setCard A * setCard C := by
        have e1 : M * setCard A * degIn C a = setCard A * (M * degIn C a) := by ac_rfl
        omega
      exact Nat.le_of_mul_le_mul_left h2 hAp
    let NB : Fin n → Bool := fun b => B b && G.adj a b
    let NC : Fin n → Bool := fun c => C c && G.adj a c
    have hNB_card : setCard NB = degIn B a := rfl
    have hNC_card : setCard NC = degIn C a := rfl
    have hreg_app := (hregBC NB NC
      (fun b hb => (Bool.and_eq_true_iff.mp hb).1)
      (fun c hc => (Bool.and_eq_true_iff.mp hc).1)
      (hNB_card ▸ hdegB) (hNC_card ▸ hdegC)).2
    have hBC_pos : 0 < setCard B * setCard C := Nat.mul_pos hBp hCp
    have hstep1 : M * edgeCount G NB NC * (setCard B * setCard C) +
                  (setCard NB * setCard NC) * (setCard B * setCard C) ≥
                  2 * (setCard B * setCard C) * (setCard NB * setCard NC) :=
      Nat.le_trans (Nat.mul_le_mul_right _ hdBC) hreg_app
    have hstep2 : (setCard B * setCard C) * (M * edgeCount G NB NC) ≥
                  (setCard B * setCard C) * (setCard NB * setCard NC) := by
      have e1 : M * edgeCount G NB NC * (setCard B * setCard C) =
                (setCard B * setCard C) * (M * edgeCount G NB NC) := by ac_rfl
      have e2 : (setCard NB * setCard NC) * (setCard B * setCard C) =
                (setCard B * setCard C) * (setCard NB * setCard NC) := by ac_rfl
      have e3 : 2 * (setCard B * setCard C) * (setCard NB * setCard NC) =
                (setCard B * setCard C) * (setCard NB * setCard NC) +
                (setCard B * setCard C) * (setCard NB * setCard NC) := by
        rw [Nat.two_mul, Nat.add_mul]
      omega
    have hed_lb : M * edgeCount G NB NC ≥ setCard NB * setCard NC :=
      Nat.le_of_mul_le_mul_left hstep2 hBC_pos
    have hprod_lb : M * M * (setCard NB * setCard NC) ≥ setCard B * setCard C := by
      have hm := Nat.mul_le_mul hdegB hdegC
      have e1 : M * degIn B a * (M * degIn C a) = M * M * (setCard NB * setCard NC) := by
        rw [hNB_card, hNC_card]; ac_rfl
      omega
    have hed_eq : edgeCount G NB NC =
        sumFin n (fun b => sumFin n (fun c => b2n (A a && B b && C c && G.adj a b && G.adj b c && G.adj a c))) := by
      unfold edgeCount; apply sumFin_congr; intro b; apply sumFin_congr; intro c
      dsimp only [NB, NC]; rw [hAa]
      cases B b <;> cases C c <;> cases G.adj a b <;> cases G.adj b c <;> cases G.adj a c <;> rfl
    rw [← hed_eq]
    have hcomb := Nat.mul_le_mul_left (M * M) hed_lb
    have e1 : M * M * (M * edgeCount G NB NC) = M * M * M * edgeCount G NB NC := by ac_rfl
    omega
  -- Sum over all `a ∈ Fin n`:
  have hsum_tri : M * M * M * triCountSet G A B C ≥ setCard goodA * (setCard B * setCard C) := by
    unfold triCountSet
    rw [← sumFin_mul_left]
    have hle : sumFin n (fun a => b2n (goodA a) * (setCard B * setCard C)) ≤
               sumFin n (fun a => M * M * M * sumFin n (fun b => sumFin n (fun c =>
                 b2n (A a && B b && C c && G.adj a b && G.adj b c && G.adj a c)))) := by
      apply sumFin_le; intro a
      cases hga : goodA a
      · simp [b2n]
      · simp only [b2n, Nat.one_mul]; exact hgood_tri a hga
    rw [sumFin_mul_right] at hle
    exact hle
  have hfinal := Nat.mul_le_mul_left M hsum_tri
  have hfinal2 := Nat.mul_le_mul_right (setCard B * setCard C) hgood_lower
  have eL : M * (M * M * M * triCountSet G A B C) = M * M * M * M * triCountSet G A B C := by ac_rfl
  have eM : M * (setCard goodA * (setCard B * setCard C)) = M * setCard goodA * (setCard B * setCard C) := by ac_rfl
  have eR : (M - 2) * setCard A * (setCard B * setCard C) = (M - 2) * (setCard A * setCard B * setCard C) := by ac_rfl
  omega

-- Clean up unused helper warning? Wait: we wrote `hbad_bound` with `nlinarith_aux` above — let's remove `hbad_bound`!
-- (Wait: remove `hbad_bound` right below — actually let's not include `hbad_bound` at all in the file!)

def IsSubgraph {n : Nat} (G' G : Graph n) : Prop :=
  ∀ u v, G'.adj u v = true → G.adj u v = true

def IsTriangleFree {n : Nat} (G : Graph n) : Prop :=
  ∀ a b c : Fin n, G.adj a b = true → G.adj b c = true → G.adj a c = true → False

def deletedOrderedEdges {n : Nat} (G G' : Graph n) : Nat :=
  sumFin n (fun u => sumFin n (fun v => b2n (G.adj u v && !G'.adj u v)))

/-- **CROWN THEOREM 3C — RUZSA–SZEMERÉDI TRIANGLE REMOVAL LEMMA (`triangle_removal_lemma`):**
    For EVERY `D ≥ 1`, there exists an explicit `H ≥ 1` (`H = (6D)⁷ · (regTower ((6D)⁵) 1)³`)
    such that for EVERY `n : Nat` and EVERY simple graph `G` on `n` vertices:
    if `H · orderedTriangles(G) < n³`, then there exists a triangle-free subgraph `G' ⊆ G`
    deleting at most `n² / D` ordered edges (`D · deletedOrderedEdges G G' ≤ n²`)! -/
theorem triangle_removal_lemma {D : Nat} (hD : 0 < D) :
    ∃ H : Nat, 0 < H ∧ ∀ (n : Nat) (G : Graph n),
      H * orderedTriangles G < n * n * n →
      ∃ G' : Graph n, IsSubgraph G' G ∧ IsTriangleFree G' ∧
        D * deletedOrderedEdges G G' ≤ n * n := by
  let M : Nat := 6 * D
  have hM6 : 6 ≤ M := by dsimp only [M]; omega
  have hMpos : 0 < M := by omega
  let K : Nat := regTower (M ^ 5) 1
  have hKpos : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_regTower _ 1)
  let H : Nat := M * M * M * M * M * M * M * (K * K * K)
  have hHpos : 0 < H := by
    dsimp only [H]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hMpos hMpos) hMpos) hMpos) hMpos) hMpos) hMpos)
                      (Nat.mul_pos (Nat.mul_pos hKpos hKpos) hKpos)
  refine ⟨H, hHpos, fun n G htri => ?_⟩
  obtain ⟨k, hk1, hkK, part, hirreg⟩ := szemeredi_weighted_regularity hMpos G
  letI : ∀ i j : Fin k, Decidable (IsRegPair G M (partPred part i) (partPred part j)) :=
    fun i j => Classical.propDecidable _
  -- Keep edges only between pairs `(i, j)` that are regular, dense (`≥ 2/M`), and non-small (`M * k * |V| ≥ n`):
  let keepPair (i j : Fin k) : Bool :=
    decide (IsRegPair G M (partPred part i) (partPred part j)) &&
    decide (2 * (partSize part i * partSize part j) ≤ M * partEdges G part i j) &&
    decide (n ≤ M * k * partSize part i) &&
    decide (n ≤ M * k * partSize part j)
  have hkeep_symm : ∀ i j : Fin k, keepPair i j = keepPair j i := by
    intro i j; dsimp only [keepPair]
    have h1 : decide (IsRegPair G M (partPred part i) (partPred part j)) =
              decide (IsRegPair G M (partPred part j) (partPred part i)) := by
      by_cases h : IsRegPair G M (partPred part i) (partPred part j)
      · have h' := (isRegPair_symm G M _ _).mp h
        simp [h, h']
      · have h' : ¬ IsRegPair G M (partPred part j) (partPred part i) :=
          fun hx => h ((isRegPair_symm G M _ _).mpr hx)
        simp [h, h']
    have h2 : decide (2 * (partSize part i * partSize part j) ≤ M * partEdges G part i j) =
              decide (2 * (partSize part j * partSize part i) ≤ M * partEdges G part j i) := by
      unfold partEdges
      rw [Nat.mul_comm (partSize part i) (partSize part j), edgeCount_symm G]
    rw [h1, h2]
    cases decide (IsRegPair G M (partPred part j) (partPred part i)) <;>
      cases decide (2 * (partSize part j * partSize part i) ≤ M * partEdges G part j i) <;>
      cases decide (n ≤ M * k * partSize part i) <;>
      cases decide (n ≤ M * k * partSize part j) <;> rfl
  let G' : Graph n := {
    adj := fun u v => G.adj u v && keepPair (part u) (part v)
    symm := fun u v => by rw [G.symm u v, hkeep_symm (part u) (part v)]
    loopless := fun u => by rw [G.loopless u]; rfl
  }
  have hsub : IsSubgraph G' G := fun u v h => (Bool.and_eq_true_iff.mp h).1
  have htf : IsTriangleFree G' := by
    intro a b c hab hbc hac
    have hkab := (Bool.and_eq_true_iff.mp hab).2
    have hkbc := (Bool.and_eq_true_iff.mp hbc).2
    have hkac := (Bool.and_eq_true_iff.mp hac).2
    let i := part a; let j := part b; let l := part c
    have hab1 := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hkab).1).1
    have hbc1 := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hkbc).1).1
    have hac1 := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hkac).1).1
    have hregAB : IsRegPair G M (partPred part i) (partPred part j) := of_decide_eq_true hab1.1
    have hregBC : IsRegPair G M (partPred part j) (partPred part l) := of_decide_eq_true hbc1.1
    have hregAC : IsRegPair G M (partPred part i) (partPred part l) := of_decide_eq_true hac1.1
    have hdAB : 2 * (partSize part i * partSize part j) ≤ M * partEdges G part i j := of_decide_eq_true hab1.2
    have hdBC : 2 * (partSize part j * partSize part l) ≤ M * partEdges G part j l := of_decide_eq_true hbc1.2
    have hdAC : 2 * (partSize part i * partSize part l) ≤ M * partEdges G part i l := of_decide_eq_true hac1.2
    have hszI : n ≤ M * K * partSize part i :=
      Nat.le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hkab).1).2)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M hkK))
    have hszJ : n ≤ M * K * partSize part j :=
      Nat.le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp hkab).2)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M hkK))
    have hszL : n ≤ M * K * partSize part l :=
      Nat.le_trans (of_decide_eq_true (Bool.and_eq_true_iff.mp hkbc).2)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M hkK))
    have hcnt := triangle_counting_lemma hM6 G (partPred part i) (partPred part j) (partPred part l)
      hregAB hregBC hregAC hdAB hdBC hdAC
    have hle_all := triCountSet_le_orderedTriangles G (partPred part i) (partPred part j) (partPred part l)
    have htri_ge : M * M * M * M * orderedTriangles G ≥ partSize part i * partSize part j * partSize part l := by
      have h1 : 1 * (partSize part i * partSize part j * partSize part l) ≤
                (M - 2) * (partSize part i * partSize part j * partSize part l) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 := Nat.mul_le_mul_left (M * M * M * M) hle_all
      change M * M * M * M * triCountSet G (partPred part i) (partPred part j) (partPred part l) ≥
             (M - 2) * (partSize part i * partSize part j * partSize part l) at hcnt
      omega
    have hprod_sz : n * n * n ≤ (M * K) * (M * K) * (M * K) * (partSize part i * partSize part j * partSize part l) := by
      have m1 := Nat.mul_le_mul (Nat.mul_le_mul hszI hszJ) hszL
      have eR : (M * K * partSize part i) * (M * K * partSize part j) * (M * K * partSize part l) =
                (M * K) * (M * K) * (M * K) * (partSize part i * partSize part j * partSize part l) := by ac_rfl
      omega
    have hcomb := Nat.mul_le_mul_left ((M * K) * (M * K) * (M * K)) htri_ge
    have eH : (M * K) * (M * K) * (M * K) * (M * M * M * M * orderedTriangles G) =
              H * orderedTriangles G := by dsimp only [H]; ac_rfl
    omega
  -- Count deleted edges: `M * deletedOrderedEdges G G' ≤ 5 * n * n ≤ 6 * n * n`!
  have hdel_le : M * deletedOrderedEdges G G' ≤ 5 * (n * n) := by
    have hdel_eq : deletedOrderedEdges G G' =
        sumFin k (fun i => sumFin k (fun j =>
          if keepPair i j then 0 else partEdges G part i j)) := by
      unfold deletedOrderedEdges
      have hpart_ed : ∀ (f : Fin k → Fin k → Nat),
          sumFin k (fun i => sumFin k (fun j => if keepPair i j then 0 else partEdges G part i j)) =
          sumFin n (fun u => sumFin n (fun v =>
            b2n (G.adj u v && !keepPair (part u) (part v)))) := by
        intro _
        unfold partEdges edgeCount
        have h1 : ∀ i : Fin k,
            sumFin k (fun j => if keepPair i j then 0 else
              sumFin n (fun u => sumFin n (fun v => b2n (partPred part i u && partPred part j v && G.adj u v)))) =
            sumFin n (fun u => sumFin n (fun v =>
              b2n (partPred part i u && !keepPair i (part v) && G.adj u v))) := by
          intro i
          have hr : ∀ j : Fin k,
              (if keepPair i j then 0 else
                sumFin n (fun u => sumFin n (fun v => b2n (partPred part i u && partPred part j v && G.adj u v)))) =
              sumFin n (fun u => sumFin n (fun v =>
                if keepPair i j then 0 else b2n (partPred part i u && partPred part j v && G.adj u v))) := by
            intro j; cases keepPair i j
            · rfl
            · simp [sumFin_const]
          rw [sumFin_congr hr, sumFin_swap]
          apply sumFin_congr; intro u
          rw [sumFin_swap]
          apply sumFin_congr; intro v
          have hs : sumFin k (fun j => if keepPair i j then 0 else b2n (partPred part i u && partPred part j v && G.adj u v)) =
                    sumFin k (fun j => if j = part v then b2n (partPred part i u && !keepPair i (part v) && G.adj u v) else 0) := by
            apply sumFin_congr; intro j
            unfold partPred
            by_cases hj : j = part v
            · subst hj; simp only [↓reduceIte, beq_self_eq_true, Bool.and_true]
              cases keepPair i (part v) <;> cases (part u == i) <;> cases G.adj u v <;> rfl
            · have hne : (part v == j) = false := beq_eq_false_iff_ne.mpr (Ne.symm hj)
              simp only [hj, hne, Bool.and_false, Bool.false_and, ↓reduceIte]
              cases keepPair i j <;> rfl
          rw [hs, sumFin_single]
        rw [sumFin_congr h1, sumFin_swap]
        apply sumFin_congr; intro u
        rw [sumFin_swap]
        apply sumFin_congr; intro v
        have hs : sumFin k (fun i => b2n (partPred part i u && !keepPair i (part v) && G.adj u v)) =
                  sumFin k (fun i => if i = part u then b2n (G.adj u v && !keepPair (part u) (part v)) else 0) := by
          apply sumFin_congr; intro i
          unfold partPred
          by_cases hi : i = part u
          · subst hi; simp only [↓reduceIte, beq_self_eq_true, Bool.true_and]
            cases keepPair (part u) (part v) <;> cases G.adj u v <;> rfl
          · have hne : (part u == i) = false := beq_eq_false_iff_ne.mpr (Ne.symm hi)
            simp only [hi, hne, Bool.false_and, ↓reduceIte]; rfl
        rw [hs, sumFin_single]
      rw [hpart_ed (fun _ _ => 0)]
      apply sumFin_congr; intro u; apply sumFin_congr; intro v
      dsimp only [G']
      cases G.adj u v <;> cases keepPair (part u) (part v) <;> rfl
    rw [hdel_eq, ← sumFin_mul_left]
    -- Split `M * (if keepPair i j then 0 else partEdges)` into 4 terms: irregular + sparse + small_i + small_j
    have hsplit :
        sumFin k (fun i => M * sumFin k (fun j => if keepPair i j then 0 else partEdges G part i j)) ≤
        sumFin k (fun i => sumFin k (fun j =>
          (if IsRegPair G M (partPred part i) (partPred part j) then 0 else M * (partSize part i * partSize part j)) +
          (if 2 * (partSize part i * partSize part j) ≤ M * partEdges G part i j then 0 else 2 * (partSize part i * partSize part j)) +
          (if n ≤ M * k * partSize part i then 0 else M * (partSize part i * partSize part j)) +
          (if n ≤ M * k * partSize part j then 0 else M * (partSize part i * partSize part j)))) := by
      apply sumFin_le; intro i
      rw [← sumFin_mul_left]
      apply sumFin_le; intro j
      have hed_le := edgeCount_le_prod G (partPred part i) (partPred part j)
      change partEdges G part i j ≤ partSize part i * partSize part j at hed_le
      have hM_ed : M * partEdges G part i j ≤ M * (partSize part i * partSize part j) :=
        Nat.mul_le_mul_left M hed_le
      by_cases h1 : IsRegPair G M (partPred part i) (partPred part j)
      · by_cases h2 : 2 * (partSize part i * partSize part j) ≤ M * partEdges G part i j
        · by_cases h3 : n ≤ M * k * partSize part i
          · by_cases h4 : n ≤ M * k * partSize part j
            · simp [keepPair, h1, h2, h3, h4]
            · have hkp : keepPair i j = false := by simp [keepPair, h4]
              rw [hkp]; simp [h1, h2, h3, h4]; omega
          · have hkp : keepPair i j = false := by simp [keepPair, h3]
            rw [hkp]; simp [h1, h2, h3]; omega
        · have hkp : keepPair i j = false := by simp [keepPair, h2]
          rw [hkp]; simp [h1, h2]; omega
      · have hkp : keepPair i j = false := by simp [keepPair, h1]
        rw [hkp]; simp [h1]; omega
    -- Bound each of the 4 sums!
    have h4sums : ∀ (f1 f2 f3 f4 : Fin k → Fin k → Nat),
        sumFin k (fun i => sumFin k (fun j => f1 i j + f2 i j + f3 i j + f4 i j)) =
        sumFin k (fun i => sumFin k (fun j => f1 i j)) +
        sumFin k (fun i => sumFin k (fun j => f2 i j)) +
        sumFin k (fun i => sumFin k (fun j => f3 i j)) +
        sumFin k (fun i => sumFin k (fun j => f4 i j)) := by
      intro f1 f2 f3 f4
      simp only [sumFin_add]
    rw [h4sums] at hsplit
    -- Term 1: irregular weight * M ≤ n * n
    have ht1 : sumFin k (fun i => sumFin k (fun j =>
        if IsRegPair G M (partPred part i) (partPred part j) then 0 else M * (partSize part i * partSize part j))) ≤ n * n := by
      have heq : sumFin k (fun i => sumFin k (fun j =>
          if IsRegPair G M (partPred part i) (partPred part j) then 0 else M * (partSize part i * partSize part j))) =
          M * irregWeight G M part := by
        unfold irregWeight
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro i
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro j
        split <;> simp
      omega
    -- Term 2: sparse pairs ≤ 2 * n * n
    have ht2 : sumFin k (fun i => sumFin k (fun j =>
        if 2 * (partSize part i * partSize part j) ≤ M * partEdges G part i j then 0
        else 2 * (partSize part i * partSize part j))) ≤ 2 * (n * n) := by
      have hle : sumFin k (fun i => sumFin k (fun j =>
          if 2 * (partSize part i * partSize part j) ≤ M * partEdges G part i j then 0
          else 2 * (partSize part i * partSize part j))) ≤
          sumFin k (fun i => sumFin k (fun j => 2 * (partSize part i * partSize part j))) := by
        apply sumFin_le; intro i; apply sumFin_le; intro j; split <;> omega
      have hsum : sumFin k (fun i => sumFin k (fun j => 2 * (partSize part i * partSize part j))) = 2 * (n * n) := by
        have ha : ∀ i, sumFin k (fun j => 2 * (partSize part i * partSize part j)) = 2 * (partSize part i * n) := by
          intro i; rw [sumFin_mul_left, sumFin_mul_left, sum_partSize]
        rw [sumFin_congr ha, sumFin_mul_left, sumFin_mul_right, sum_partSize]
      omega
    -- Term 3: small `i` parts ≤ n * n
    have ht3 : sumFin k (fun i => sumFin k (fun j =>
        if n ≤ M * k * partSize part i then 0 else M * (partSize part i * partSize part j))) ≤ n * n := by
      have ha : ∀ i : Fin k,
          sumFin k (fun j => if n ≤ M * k * partSize part i then 0 else M * (partSize part i * partSize part j)) =
          if n ≤ M * k * partSize part i then 0 else M * partSize part i * n := by
        intro i; split
        · simp [sumFin_const]
        · have hre : ∀ j, M * (partSize part i * partSize part j) = (M * partSize part i) * partSize part j :=
            fun j => (Nat.mul_assoc ..).symm
          rw [sumFin_congr hre, sumFin_mul_left, sum_partSize]
      rw [sumFin_congr ha]
      have hk_mul : k * sumFin k (fun i => if n ≤ M * k * partSize part i then 0 else M * partSize part i * n) ≤
                    k * (n * n) := by
        rw [← sumFin_mul_left]
        have hle : sumFin k (fun i => k * (if n ≤ M * k * partSize part i then 0 else M * partSize part i * n)) ≤
                   sumFin k (fun _ => n * n) := by
          apply sumFin_le; intro i
          by_cases hs : n ≤ M * k * partSize part i
          · simp [hs]
          · simp only [hs, ↓reduceIte]
            have hlt : M * k * partSize part i ≤ n := by omega
            have hmul := Nat.mul_le_mul_right n hlt
            have eL : k * (M * partSize part i * n) = M * k * partSize part i * n := by ac_rfl
            omega
        rwa [sumFin_const] at hle
      exact Nat.le_of_mul_le_mul_left hk_mul (by omega)
    -- Term 4: small `j` parts ≤ n * n (by symmetry!)
    have ht4 : sumFin k (fun i => sumFin k (fun j =>
        if n ≤ M * k * partSize part j then 0 else M * (partSize part i * partSize part j))) ≤ n * n := by
      rw [sumFin_swap]
      have hcongr : sumFin k (fun j => sumFin k (fun i =>
          if n ≤ M * k * partSize part j then 0 else M * (partSize part i * partSize part j))) =
          sumFin k (fun j => sumFin k (fun i =>
          if n ≤ M * k * partSize part j then 0 else M * (partSize part j * partSize part i))) := by
        apply sumFin_congr; intro j; apply sumFin_congr; intro i
        split
        · rfl
        · rw [Nat.mul_comm (partSize part i) (partSize part j)]
      rw [hcongr]; exact ht3
    omega
  refine ⟨G', hsub, htf, ?_⟩
  dsimp only [M] at hdel_le
  have h1 : 6 * (D * deletedOrderedEdges G G') ≤ 5 * (n * n) := by
    rw [← Nat.mul_assoc]; exact hdel_le
  omega

/-! ### Part 5: 3-Partite AP Graph, Unconditional Roth's Theorem on `ℤ`, & Varnavides (1959) -/

/-- A subset `A ⊆ {0, …, N-1}` is 3-AP-free if `a + c = 2b` forces `a = c`. -/
def Is3APFreeFin {N : Nat} (A : Fin N → Bool) : Prop :=
  ∀ a b c : Fin N, A a = true → A b = true → A c = true → a.val + c.val = 2 * b.val → a = c

/-- Number of strictly increasing nontrivial 3-APs `(a, a+d, a+2d)` (`d ≥ 1`) in `A ⊆ {0, …, N-1}`. -/
def numNontriv3APs {N : Nat} (A : Fin N → Bool) : Nat :=
  sumFin N (fun a => sumFin N (fun d =>
    if h1 : 0 < d.val then
      if h2 : a.val + 2 * d.val < N then
        b2n (A a && A ⟨a.val + d.val, by omega⟩ && A ⟨a.val + 2 * d.val, h2⟩)
      else 0
    else 0))

/-- Construct the Ruzsa–Szemerédi 3-partite graph on `6 * N` vertices for `A ⊆ {0, …, N-1}`:
    - Part X (`0 .. N-1`): `x ∈ [0, N)`
    - Part Y (`N .. 3N-1`): `y = u - N ∈ [0, 2N)`
    - Part Z (`3N .. 6N-1`): `z = u - 3N ∈ [0, 3N)`
    Edges: `(x, y)` iff `y - x ∈ A`, `(y, z)` iff `z - y ∈ A`, `(x, z)` iff `(z - x) = 2a` with `a ∈ A`. -/
def rsAdj {N : Nat} (A : Fin N → Bool) (u v : Fin (6 * N)) : Bool :=
  let memA (k : Nat) : Bool := if h : k < N then A ⟨k, h⟩ else false
  -- X-Y edge:
  if u.val < N && (N ≤ v.val && v.val < 3 * N) then
    let x := u.val; let y := v.val - N
    decide (x ≤ y) && memA (y - x)
  else if v.val < N && (N ≤ u.val && u.val < 3 * N) then
    let x := v.val; let y := u.val - N
    decide (x ≤ y) && memA (y - x)
  -- Y-Z edge:
  else if (N ≤ u.val && u.val < 3 * N) && (3 * N ≤ v.val) then
    let y := u.val - N; let z := v.val - 3 * N
    decide (y ≤ z) && memA (z - y)
  else if (N ≤ v.val && v.val < 3 * N) && (3 * N ≤ u.val) then
    let y := v.val - N; let z := u.val - 3 * N
    decide (y ≤ z) && memA (z - y)
  -- X-Z edge:
  else if u.val < N && (3 * N ≤ v.val) then
    let x := u.val; let z := v.val - 3 * N
    decide (x ≤ z) && decide ((z - x) % 2 = 0) && memA ((z - x) / 2)
  else if v.val < N && (3 * N ≤ u.val) then
    let x := v.val; let z := u.val - 3 * N
    decide (x ≤ z) && decide ((z - x) % 2 = 0) && memA ((z - x) / 2)
  else false

def rsGraph {N : Nat} (A : Fin N → Bool) : Graph (6 * N) where
  adj := rsAdj A
  symm := fun u v => by
    unfold rsAdj
    have htri : ∀ w : Fin (6 * N),
        (w.val < N ∧ ¬ (N ≤ w.val) ∧ w.val < 3 * N ∧ ¬ (3 * N ≤ w.val)) ∨
        (¬ (w.val < N) ∧ N ≤ w.val ∧ w.val < 3 * N ∧ ¬ (3 * N ≤ w.val)) ∨
        (¬ (w.val < N) ∧ N ≤ w.val ∧ ¬ (w.val < 3 * N) ∧ 3 * N ≤ w.val) := by
      intro w
      by_cases h1 : w.val < N
      · left; omega
      · by_cases h2 : w.val < 3 * N
        · right; left; omega
        · right; right; omega
    rcases htri u with ⟨hu1, hu2, hu3, hu4⟩ | ⟨hu1, hu2, hu3, hu4⟩ | ⟨hu1, hu2, hu3, hu4⟩ <;>
    rcases htri v with ⟨hv1, hv2, hv3, hv4⟩ | ⟨hv1, hv2, hv3, hv4⟩ | ⟨hv1, hv2, hv3, hv4⟩ <;>
    simp [hu1, hu2, hu3, hu4, hv1, hv2, hv3, hv4]
  loopless := fun u => by
    unfold rsAdj
    by_cases h1 : u.val < N
    · have h2 : ¬ (N ≤ u.val) := by omega
      have h3 : ¬ (3 * N ≤ u.val) := by omega
      simp [h1, h2, h3]
    · by_cases h2 : u.val < 3 * N
      · have h3 : ¬ (3 * N ≤ u.val) := by omega
        simp [h1, h2, h3]
      · simp [h1, h2]

theorem rsGraph_triv_tri {N : Nat} (A : Fin N → Bool) (x a : Fin N) (ha : A a = true) :
    let uX : Fin (6 * N) := ⟨x.val, by have := x.isLt; omega⟩
    let uY : Fin (6 * N) := ⟨N + (x.val + a.val), by have := x.isLt; have := a.isLt; omega⟩
    let uZ : Fin (6 * N) := ⟨3 * N + (x.val + 2 * a.val), by have := x.isLt; have := a.isLt; omega⟩
    (rsGraph A).adj uX uY = true ∧ (rsGraph A).adj uY uZ = true ∧ (rsGraph A).adj uX uZ = true := by
  intro uX uY uZ
  have hx := x.isLt; have haL := a.isLt
  refine ⟨?_, ?_, ?_⟩
  · unfold rsGraph rsAdj; dsimp only [uX, uY]
    have h1 : x.val < N := hx
    have h3 : N + (x.val + a.val) < 3 * N := by omega
    simp [h1, h3, haL, ha]
  · unfold rsGraph rsAdj; dsimp only [uY, uZ]
    have h1 : ¬ (N + (x.val + a.val) < N) := by omega
    have h2 : ¬ (3 * N + (x.val + 2 * a.val) < N) := by omega
    have h4 : N + (x.val + a.val) < 3 * N := by omega
    simp only [h1, h2, h4, Nat.add_sub_cancel_left, Nat.le_add_right, decide_true, decide_false,
               Bool.false_and, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
    have hle : x.val + a.val ≤ x.val + 2 * a.val := by omega
    have hsub : x.val + 2 * a.val - (x.val + a.val) = a.val := by omega
    simp [hle, hsub, haL, ha]
  · unfold rsGraph rsAdj; dsimp only [uX, uZ]
    have h1 : x.val < N := hx
    have h2 : ¬ (3 * N + (x.val + 2 * a.val) < 3 * N) := by omega
    have h3 : ¬ (3 * N + (x.val + 2 * a.val) < N) := by omega
    have h4 : ¬ (N ≤ x.val) := by omega
    simp [h1, h2, h3, h4, haL, ha]

/-- Any triangle-free subgraph `G' ⊆ rsGraph A` must delete at least `2 * N * |A|` ordered edges
    (because the `N * |A|` trivial triangles `(x, x+a, x+2a)` are pairwise edge-disjoint!). -/
theorem rsGraph_deleted_ge {N : Nat} (A : Fin N → Bool) (G' : Graph (6 * N))
    (htf : IsTriangleFree G') :
    2 * N * setCard A ≤ deletedOrderedEdges (rsGraph A) G' := by
  let delXY (x a : Fin N) : Nat :=
    let uX : Fin (6 * N) := ⟨x.val, by have := x.isLt; omega⟩
    let uY : Fin (6 * N) := ⟨N + (x.val + a.val), by have := x.isLt; have := a.isLt; omega⟩
    b2n ((rsGraph A).adj uX uY && !G'.adj uX uY)
  let delYZ (x a : Fin N) : Nat :=
    let uY : Fin (6 * N) := ⟨N + (x.val + a.val), by have := x.isLt; have := a.isLt; omega⟩
    let uZ : Fin (6 * N) := ⟨3 * N + (x.val + 2 * a.val), by have := x.isLt; have := a.isLt; omega⟩
    b2n ((rsGraph A).adj uY uZ && !G'.adj uY uZ)
  let delXZ (x a : Fin N) : Nat :=
    let uX : Fin (6 * N) := ⟨x.val, by have := x.isLt; omega⟩
    let uZ : Fin (6 * N) := ⟨3 * N + (x.val + 2 * a.val), by have := x.isLt; have := a.isLt; omega⟩
    b2n ((rsGraph A).adj uX uZ && !G'.adj uX uZ)
  -- For each `(x, a)` with `A a = true`, at least 1 of the 3 unordered edges is deleted!
  have h1per : ∀ x a : Fin N, b2n (A a) ≤ delXY x a + delYZ x a + delXZ x a := by
    intro x a
    cases ha : A a
    · simp [b2n]
    · simp only [b2n]
      let uX : Fin (6 * N) := ⟨x.val, by have := x.isLt; omega⟩
      let uY : Fin (6 * N) := ⟨N + (x.val + a.val), by have := x.isLt; have := a.isLt; omega⟩
      let uZ : Fin (6 * N) := ⟨3 * N + (x.val + 2 * a.val), by have := x.isLt; have := a.isLt; omega⟩
      obtain ⟨hxy, hyz, hxz⟩ := rsGraph_triv_tri A x a ha
      change 1 ≤ b2n ((rsGraph A).adj uX uY && !G'.adj uX uY) +
                 b2n ((rsGraph A).adj uY uZ && !G'.adj uY uZ) +
                 b2n ((rsGraph A).adj uX uZ && !G'.adj uX uZ)
      rw [hxy, hyz, hxz]
      cases h1 : G'.adj uX uY
      · simp [b2n]; omega
      · cases h2 : G'.adj uY uZ
        · simp [b2n]
        · cases h3 : G'.adj uX uZ
          · simp [b2n]
          · exact absurd (htf uX uY uZ h1 h2 h3) id
  -- Sum over all `(x, a) : Fin N × Fin N`:
  have hsum_xa : N * setCard A ≤
      sumFin N (fun x => sumFin N (fun a => delXY x a)) +
      sumFin N (fun x => sumFin N (fun a => delYZ x a)) +
      sumFin N (fun x => sumFin N (fun a => delXZ x a)) := by
    have h1 := sumFin_le (fun x : Fin N => sumFin_le (fun a : Fin N => h1per x a))
    simp only [sumFin_add] at h1
    have hL : sumFin N (fun _ => sumFin N (fun a => b2n (A a))) = N * setCard A := by
      unfold setCard; exact sumFin_const N _
    rw [hL] at h1; exact h1
  -- Split `deletedOrderedEdges` into the 6 directed part-pairs `(X,Y), (Y,X), (Y,Z), (Z,Y), (X,Z), (Z,X)`:
  let dEdge (u v : Fin (6 * N)) : Nat := b2n ((rsGraph A).adj u v && !G'.adj u v)
  have hd_symm : ∀ u v, dEdge u v = dEdge v u := fun u v => by
    dsimp only [dEdge]; rw [(rsGraph A).symm u v, G'.symm u v]
  let isX (u : Fin (6 * N)) : Bool := decide (u.val < N)
  let isY (u : Fin (6 * N)) : Bool := decide (N ≤ u.val && u.val < 3 * N)
  let isZ (u : Fin (6 * N)) : Bool := decide (3 * N ≤ u.val)
  let sumDir (p q : Fin (6 * N) → Bool) : Nat :=
    sumFin (6 * N) (fun u => sumFin (6 * N) (fun v => if p u && q v then dEdge u v else 0))
  have hdir_symm : ∀ p q, sumDir p q = sumDir q p := fun p q => by
    dsimp only [sumDir]; rw [sumFin_swap]
    apply sumFin_congr; intro v; apply sumFin_congr; intro u
    rw [Bool.and_comm, hd_symm u v]
  have h6split :
      sumDir isX isY + sumDir isY isX + sumDir isY isZ + sumDir isZ isY + sumDir isX isZ + sumDir isZ isX ≤
      deletedOrderedEdges (rsGraph A) G' := by
    unfold deletedOrderedEdges
    dsimp only [sumDir, dEdge]
    simp only [← sumFin_add]
    apply sumFin_le; intro u; apply sumFin_le; intro v
    have hpart : ∀ w : Fin (6 * N),
        (isX w = true ∧ isY w = false ∧ isZ w = false) ∨
        (isX w = false ∧ isY w = true ∧ isZ w = false) ∨
        (isX w = false ∧ isY w = false ∧ isZ w = true) := by
      intro w; dsimp only [isX, isY, isZ]
      by_cases h1 : w.val < N
      · left; simp [h1]; omega
      · by_cases h2 : w.val < 3 * N
        · right; left; simp [h1, h2]; omega
        · right; right; simp [h1, h2]; omega
    rcases hpart u with ⟨huX, huY, huZ⟩ | ⟨huX, huY, huZ⟩ | ⟨huX, huY, huZ⟩ <;>
    rcases hpart v with ⟨hvX, hvY, hvZ⟩ | ⟨hvX, hvY, hvZ⟩ | ⟨hvX, hvY, hvZ⟩ <;>
    simp [huX, huY, huZ, hvX, hvY, hvZ]
  -- Inject each of the 3 edge families into `sumDir isX isY`, `sumDir isY isZ`, `sumDir isX isZ`!
  have hinj_sum : ∀ {m1 m2 : Nat} (φ : Fin m1 → Fin m2) (f : Fin m2 → Nat),
      (∀ i j, φ i = φ j → i = j) → sumFin m1 (fun i => f (φ i)) ≤ sumFin m2 f := by
    intro m1 m2 φ f hinj
    have haux : ∀ (L : List (Fin m1)), L.Nodup →
        (L.map (fun i => f (φ i))).sum ≤ sumFin m2 (fun y => if y ∈ L.map φ then f y else 0) := by
      intro L hnd; induction L with
      | nil => simp [sumFin_const]
      | cons x xs ih =>
        have hnd' := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.sum_cons]
        have hnot : φ x ∉ xs.map φ := by
          intro hm; obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
          exact hnd'.1 (hinj y x hyx ▸ hy)
        have hstep : sumFin m2 (fun y => if y ∈ φ x :: xs.map φ then f y else 0) =
                     f (φ x) + sumFin m2 (fun y => if y ∈ xs.map φ then f y else 0) := by
          rw [← sumFin_single (φ x) (f (φ x)), ← sumFin_add]
          apply sumFin_congr; intro y
          by_cases hy : y = φ x
          · subst hy; simp [hnot]
          · simp [hy]
        rw [hstep]
        have hih := ih hnd'.2; omega
    have h1 := haux (List.finRange m1) (List.nodup_finRange m1)
    have h2 : sumFin m2 (fun y => if y ∈ (List.finRange m1).map φ then f y else 0) ≤ sumFin m2 f :=
      sumFin_le (fun y => by split <;> omega)
    exact Nat.le_trans h1 h2
  have hXY_le : sumFin N (fun x => sumFin N (fun a => delXY x a)) ≤ sumDir isX isY := by
    have h1 : ∀ x : Fin N, sumFin N (fun a => delXY x a) ≤
        sumFin (6 * N) (fun v => if isX ⟨x.val, by have := x.isLt; omega⟩ && isY v then dEdge ⟨x.val, by have := x.isLt; omega⟩ v else 0) := by
      intro x
      let φ : Fin N → Fin (6 * N) := fun a => ⟨N + (x.val + a.val), by have := x.isLt; have := a.isLt; omega⟩
      have hinj : ∀ a1 a2, φ a1 = φ a2 → a1 = a2 := fun a1 a2 h => by
        have hv : N + (x.val + a1.val) = N + (x.val + a2.val) := congrArg Fin.val h
        exact Fin.ext (by omega)
      apply Nat.le_trans _ (hinj_sum φ _ hinj)
      apply sumFin_le; intro a
      have hx := x.isLt; have ha := a.isLt
      have hX : isX ⟨x.val, by omega⟩ = true := by simp [isX, hx]
      have hY : isY (φ a) = true := by dsimp only [isY, φ]; simp; omega
      simp only [hX, hY, Bool.and_true, ↓reduceIte]; exact Nat.le_refl _
    let ψ : Fin N → Fin (6 * N) := fun x => ⟨x.val, by have := x.isLt; omega⟩
    have hinjψ : ∀ x1 x2, ψ x1 = ψ x2 → x1 = x2 := fun x1 x2 h => Fin.ext (congrArg (Fin.val (n := 6 * N)) h)
    exact Nat.le_trans (sumFin_le h1) (hinj_sum ψ (fun u => sumFin (6 * N) (fun v => if isX u && isY v then dEdge u v else 0)) hinjψ)
  have hXZ_le : sumFin N (fun x => sumFin N (fun a => delXZ x a)) ≤ sumDir isX isZ := by
    have h1 : ∀ x : Fin N, sumFin N (fun a => delXZ x a) ≤
        sumFin (6 * N) (fun v => if isX ⟨x.val, by have := x.isLt; omega⟩ && isZ v then dEdge ⟨x.val, by have := x.isLt; omega⟩ v else 0) := by
      intro x
      let φ : Fin N → Fin (6 * N) := fun a => ⟨3 * N + (x.val + 2 * a.val), by have := x.isLt; have := a.isLt; omega⟩
      have hinj : ∀ a1 a2, φ a1 = φ a2 → a1 = a2 := fun a1 a2 h => by
        have hv : 3 * N + (x.val + 2 * a1.val) = 3 * N + (x.val + 2 * a2.val) := congrArg Fin.val h
        exact Fin.ext (by omega)
      apply Nat.le_trans _ (hinj_sum φ _ hinj)
      apply sumFin_le; intro a
      have hx := x.isLt; have ha := a.isLt
      have hX : isX ⟨x.val, by omega⟩ = true := by simp [isX, hx]
      have hZ : isZ (φ a) = true := by dsimp only [isZ, φ]; simp
      simp only [hX, hZ, Bool.and_true, ↓reduceIte]; exact Nat.le_refl _
    let ψ : Fin N → Fin (6 * N) := fun x => ⟨x.val, by have := x.isLt; omega⟩
    have hinjψ : ∀ x1 x2, ψ x1 = ψ x2 → x1 = x2 := fun x1 x2 h => Fin.ext (congrArg (Fin.val (n := 6 * N)) h)
    exact Nat.le_trans (sumFin_le h1) (hinj_sum ψ (fun u => sumFin (6 * N) (fun v => if isX u && isZ v then dEdge u v else 0)) hinjψ)
  have hYZ_le : sumFin N (fun x => sumFin N (fun a => delYZ x a)) ≤ sumDir isY isZ := by
    -- Re-index `(x, a) ∈ Fin N × Fin N` directly as an injective map into `Fin ((6*N) * (6*N))`!
    let flatF (p : Fin ((6 * N) * (6 * N))) : Nat :=
      if h6 : 0 < 6 * N then
        let u : Fin (6 * N) := ⟨p.val / (6 * N), Nat.div_lt_of_lt_mul p.isLt⟩
        let v : Fin (6 * N) := ⟨p.val % (6 * N), Nat.mod_lt _ h6⟩
        if isY u && isZ v then dEdge u v else 0
      else 0
    by_cases hN0 : N = 0
    · subst hN0; unfold sumFin; simp
    · have h6 : 0 < 6 * N := by omega
      have hflat_eq : sumFin ((6 * N) * (6 * N)) flatF = sumDir isY isZ := by
        rw [sumFin_mul_split]
        apply sumFin_congr; intro u; apply sumFin_congr; intro v
        dsimp only [flatF]; simp only [h6, ↓reduceDIte]
        have hd : (u.val * (6 * N) + v.val) / (6 * N) = u.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ h6, Nat.div_eq_of_lt v.isLt, Nat.zero_add]
        have hm : (u.val * (6 * N) + v.val) % (6 * N) = v.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.isLt]
        have hu : (⟨(pairFin u v).val / (6 * N), Nat.div_lt_of_lt_mul (pairFin u v).isLt⟩ : Fin (6 * N)) = u := Fin.ext hd
        have hv : (⟨(pairFin u v).val % (6 * N), Nat.mod_lt _ h6⟩ : Fin (6 * N)) = v := Fin.ext hm
        rw [hu, hv]
      rw [← hflat_eq]
      let φ : Fin (N * N) → Fin ((6 * N) * (6 * N)) := fun idx =>
        let x : Fin N := ⟨idx.val / N, Nat.div_lt_of_lt_mul idx.isLt⟩
        let a : Fin N := ⟨idx.val % N, Nat.mod_lt _ (by omega)⟩
        pairFin ⟨N + (x.val + a.val), by have := x.isLt; have := a.isLt; omega⟩
                ⟨3 * N + (x.val + 2 * a.val), by have := x.isLt; have := a.isLt; omega⟩
      have hinj : ∀ p q : Fin (N * N), φ p = φ q → p = q := by
        intro p q hpq
        have hv : ((N + (p.val / N + p.val % N)) * (6 * N) + (3 * N + (p.val / N + 2 * (p.val % N)))) =
                  ((N + (q.val / N + q.val % N)) * (6 * N) + (3 * N + (q.val / N + 2 * (q.val % N)))) :=
          congrArg Fin.val hpq
        have hp1 : p.val / N < N := Nat.div_lt_of_lt_mul p.isLt
        have hp2 : p.val % N < N := Nat.mod_lt _ (by omega)
        have hq1 : q.val / N < N := Nat.div_lt_of_lt_mul q.isLt
        have hq2 : q.val % N < N := Nat.mod_lt _ (by omega)
        have hrem1 : 3 * N + (p.val / N + 2 * (p.val % N)) < 6 * N := by omega
        have hrem2 : 3 * N + (q.val / N + 2 * (q.val % N)) < 6 * N := by omega
        have hdiv : N + (p.val / N + p.val % N) = N + (q.val / N + q.val % N) := by
          have d1 : ((N + (p.val / N + p.val % N)) * (6 * N) + (3 * N + (p.val / N + 2 * (p.val % N)))) / (6 * N) =
                    N + (p.val / N + p.val % N) := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ h6, Nat.div_eq_of_lt hrem1, Nat.zero_add]
          have d2 : ((N + (q.val / N + q.val % N)) * (6 * N) + (3 * N + (q.val / N + 2 * (q.val % N)))) / (6 * N) =
                    N + (q.val / N + q.val % N) := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ h6, Nat.div_eq_of_lt hrem2, Nat.zero_add]
          rw [← d1, ← d2, hv]
        have hdiv_mul : (N + (p.val / N + p.val % N)) * (6 * N) = (N + (q.val / N + q.val % N)) * (6 * N) :=
          congrArg (· * (6 * N)) hdiv
        have hmod : 3 * N + (p.val / N + 2 * (p.val % N)) = 3 * N + (q.val / N + 2 * (q.val % N)) := by omega
        have ha : p.val % N = q.val % N := by omega
        have hx : p.val / N = q.val / N := by omega
        apply Fin.ext
        have hdp := Nat.div_add_mod p.val N
        have hdq := Nat.div_add_mod q.val N
        have hmul : N * (p.val / N) = N * (q.val / N) := congrArg (N * ·) hx
        omega
      have hsrc : sumFin N (fun x => sumFin N (fun a => delYZ x a)) =
                  sumFin (N * N) (fun idx => flatF (φ idx)) := by
        rw [sumFin_mul_split]
        apply sumFin_congr; intro x; apply sumFin_congr; intro a
        have hNpos : 0 < N := by omega
        have hxd : (x.val * N + a.val) / N = x.val := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hNpos, Nat.div_eq_of_lt a.isLt, Nat.zero_add]
        have hxm : (x.val * N + a.val) % N = a.val := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
        dsimp only [flatF, φ]
        simp only [h6, ↓reduceDIte]
        have h1 : (pairFin x a).val / N = x.val := hxd
        have h2 : (pairFin x a).val % N = a.val := hxm
        have hrem : 3 * N + (x.val + 2 * a.val) < 6 * N := by have := x.isLt; have := a.isLt; omega
        have hd2 : ((N + (x.val + a.val)) * (6 * N) + (3 * N + (x.val + 2 * a.val))) / (6 * N) =
                   N + (x.val + a.val) := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ h6, Nat.div_eq_of_lt hrem, Nat.zero_add]
        have hm2 : ((N + (x.val + a.val)) * (6 * N) + (3 * N + (x.val + 2 * a.val))) % (6 * N) =
                   3 * N + (x.val + 2 * a.val) := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
        have hY : isY ⟨N + (x.val + a.val), by have := x.isLt; have := a.isLt; omega⟩ = true := by
          dsimp only [isY]; simp; have := x.isLt; have := a.isLt; omega
        have hZ : isZ ⟨3 * N + (x.val + 2 * a.val), by have := x.isLt; have := a.isLt; omega⟩ = true := by
          dsimp only [isZ]; simp
        have hpair_eq : ∀ u v : Fin (6 * N),
            (⟨(pairFin u v).val / (6 * N), Nat.div_lt_of_lt_mul (pairFin u v).isLt⟩ : Fin (6 * N)) = u ∧
            (⟨(pairFin u v).val % (6 * N), Nat.mod_lt _ h6⟩ : Fin (6 * N)) = v := fun u v => by
          constructor <;> apply Fin.ext
          · dsimp only [pairFin]; rw [Nat.add_comm, Nat.add_mul_div_right _ _ h6, Nat.div_eq_of_lt v.isLt, Nat.zero_add]
          · dsimp only [pairFin]; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.isLt]
        have hp := hpair_eq ⟨N + ((pairFin x a).val / N + (pairFin x a).val % N), by have := x.isLt; have := a.isLt; omega⟩
                            ⟨3 * N + ((pairFin x a).val / N + 2 * ((pairFin x a).val % N)), by have := x.isLt; have := a.isLt; omega⟩
        rw [hp.1, hp.2]
        have hx' : (⟨N + ((pairFin x a).val / N + (pairFin x a).val % N), by have := x.isLt; have := a.isLt; omega⟩ : Fin (6 * N)) =
                   ⟨N + (x.val + a.val), by have := x.isLt; have := a.isLt; omega⟩ := Fin.ext (by dsimp only; rw [h1, h2])
        have hz' : (⟨3 * N + ((pairFin x a).val / N + 2 * ((pairFin x a).val % N)), by have := x.isLt; have := a.isLt; omega⟩ : Fin (6 * N)) =
                   ⟨3 * N + (x.val + 2 * a.val), by have := x.isLt; have := a.isLt; omega⟩ := Fin.ext (by dsimp only; rw [h1, h2])
        rw [hx', hz', hY, hZ]; rfl
      rw [hsrc]
      exact hinj_sum φ flatF hinj
  rw [hdir_symm isY isX, hdir_symm isZ isY, hdir_symm isZ isX] at h6split
  have h2mul : 2 * N * setCard A = 2 * (N * setCard A) := Nat.mul_assoc 2 N (setCard A)
  omega

/-- Upper bound on ordered triangles in `rsGraph A` in terms of `numNontriv3APs A`! -/
theorem rsGraph_triangles_le {N : Nat} (A : Fin N → Bool) :
    orderedTriangles (rsGraph A) ≤ 6 * N * setCard A + 12 * N * numNontriv3APs A := by
  let isX (u : Fin (6 * N)) : Bool := decide (u.val < N)
  let isY (u : Fin (6 * N)) : Bool := decide (N ≤ u.val && u.val < 3 * N)
  let isZ (u : Fin (6 * N)) : Bool := decide (3 * N ≤ u.val)
  let triOrd (p q r : Fin (6 * N) → Bool) : Nat :=
    sumFin (6 * N) (fun a => sumFin (6 * N) (fun b => sumFin (6 * N) (fun c =>
      b2n (p a && q b && r c && (rsGraph A).adj a b && (rsGraph A).adj b c && (rsGraph A).adj a c))))
  -- Every triangle in `rsGraph A` has 1 vertex in X, 1 in Y, 1 in Z (6 permutations all equal `triOrd isX isY isZ`)!
  have hno_same : ∀ u v : Fin (6 * N),
      (isX u = true ∧ isX v = true → (rsGraph A).adj u v = false) ∧
      (isY u = true ∧ isY v = true → (rsGraph A).adj u v = false) ∧
      (isZ u = true ∧ isZ v = true → (rsGraph A).adj u v = false) := by
    intro u v
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hu, hv⟩
      have hu1 : u.val < N := of_decide_eq_true hu
      have hv1 : v.val < N := of_decide_eq_true hv
      have hu2 : ¬ (N ≤ u.val) := by omega
      have hv2 : ¬ (N ≤ v.val) := by omega
      have hu3 : ¬ (3 * N ≤ u.val) := by omega
      have hv3 : ¬ (3 * N ≤ v.val) := by omega
      unfold rsGraph rsAdj; simp [hu1, hv1, hu2, hv2, hu3, hv3]
    · rintro ⟨hu, hv⟩
      have hu1 : N ≤ u.val ∧ u.val < 3 * N := by
        have := of_decide_eq_true hu; exact Bool.and_eq_true_iff.mp this |>.imp of_decide_eq_true of_decide_eq_true
      have hv1 : N ≤ v.val ∧ v.val < 3 * N := by
        have := of_decide_eq_true hv; exact Bool.and_eq_true_iff.mp this |>.imp of_decide_eq_true of_decide_eq_true
      have hu0 : ¬ (u.val < N) := by omega
      have hv0 : ¬ (v.val < N) := by omega
      have hu3 : ¬ (3 * N ≤ u.val) := by omega
      have hv3 : ¬ (3 * N ≤ v.val) := by omega
      unfold rsGraph rsAdj; simp [hu0, hv0, hu3, hv3]
    · rintro ⟨hu, hv⟩
      have hu3 : 3 * N ≤ u.val := of_decide_eq_true hu
      have hv3 : 3 * N ≤ v.val := of_decide_eq_true hv
      have hu0 : ¬ (u.val < N) := by omega
      have hv0 : ¬ (v.val < N) := by omega
      have hu2 : ¬ (u.val < 3 * N) := by omega
      have hv2 : ¬ (v.val < 3 * N) := by omega
      unfold rsGraph rsAdj; simp [hu0, hv0, hu2, hv2]
  have hperm1 : triOrd isX isZ isY = triOrd isX isY isZ := by
    dsimp only [triOrd]; apply sumFin_congr; intro a; rw [sumFin_swap]
    apply sumFin_congr; intro b; apply sumFin_congr; intro c
    rw [(rsGraph A).symm b c]
    cases isX a <;> cases isY b <;> cases isZ c <;>
      cases (rsGraph A).adj a b <;> cases (rsGraph A).adj c b <;> cases (rsGraph A).adj a c <;> rfl
  have hperm2 : triOrd isY isX isZ = triOrd isX isY isZ := by
    dsimp only [triOrd]; rw [sumFin_swap]
    apply sumFin_congr; intro a; apply sumFin_congr; intro b; apply sumFin_congr; intro c
    rw [(rsGraph A).symm b a]
    cases isX a <;> cases isY b <;> cases isZ c <;>
      cases (rsGraph A).adj a b <;> cases (rsGraph A).adj b c <;> cases (rsGraph A).adj a c <;> rfl
  have hperm3 : triOrd isY isZ isX = triOrd isX isY isZ := by
    have h : ∀ p q r, triOrd p q r = triOrd p r q := fun p q r => by
      dsimp only [triOrd]; apply sumFin_congr; intro a; rw [sumFin_swap]
      apply sumFin_congr; intro b; apply sumFin_congr; intro c
      rw [(rsGraph A).symm b c]
      cases p a <;> cases q c <;> cases r b <;>
        cases (rsGraph A).adj a c <;> cases (rsGraph A).adj c b <;> cases (rsGraph A).adj a b <;> rfl
    exact (h isY isZ isX).trans hperm2
  have hperm4 : triOrd isZ isX isY = triOrd isX isY isZ := by
    have hsw : ∀ p q r, triOrd p q r = triOrd q p r := fun p q r => by
      dsimp only [triOrd]; rw [sumFin_swap]
      apply sumFin_congr; intro a; apply sumFin_congr; intro b; apply sumFin_congr; intro c
      rw [(rsGraph A).symm b a]
      cases p b <;> cases q a <;> cases r c <;>
        cases (rsGraph A).adj a b <;> cases (rsGraph A).adj b c <;> cases (rsGraph A).adj a c <;> rfl
    exact (hsw isZ isX isY).trans hperm1
  have hperm5 : triOrd isZ isY isX = triOrd isX isY isZ := by
    have hsw : ∀ p q r, triOrd p q r = triOrd p r q := fun p q r => by
      dsimp only [triOrd]; apply sumFin_congr; intro a; rw [sumFin_swap]
      apply sumFin_congr; intro b; apply sumFin_congr; intro c
      rw [(rsGraph A).symm b c]
      cases p a <;> cases q c <;> cases r b <;>
        cases (rsGraph A).adj a c <;> cases (rsGraph A).adj c b <;> cases (rsGraph A).adj a b <;> rfl
    exact (hsw isZ isY isX).trans hperm4
  have h6eq : orderedTriangles (rsGraph A) ≤ 6 * triOrd isX isY isZ := by
    have hsum6 : 6 * triOrd isX isY isZ =
        triOrd isX isY isZ + triOrd isX isZ isY + triOrd isY isX isZ +
        triOrd isY isZ isX + triOrd isZ isX isY + triOrd isZ isY isX := by
      rw [hperm1, hperm2, hperm3, hperm4, hperm5]; omega
    rw [hsum6]
    unfold orderedTriangles; dsimp only [triOrd]
    simp only [← sumFin_add]
    apply sumFin_le; intro a; apply sumFin_le; intro b; apply sumFin_le; intro c
    cases h1 : (rsGraph A).adj a b
    · simp [b2n]
    cases h2 : (rsGraph A).adj b c
    · simp [b2n]
    cases h3 : (rsGraph A).adj a c
    · simp [b2n]
    have hpart : ∀ u : Fin (6 * N),
        (isX u = true ∧ isY u = false ∧ isZ u = false) ∨
        (isX u = false ∧ isY u = true ∧ isZ u = false) ∨
        (isX u = false ∧ isY u = false ∧ isZ u = true) := by
      intro u; dsimp only [isX, isY, isZ]
      by_cases hu1 : u.val < N
      · left; simp [hu1]; omega
      · by_cases hu2 : u.val < 3 * N
        · right; left; simp [hu1, hu2]; omega
        · right; right; simp [hu1, hu2]; omega
    rcases hpart a with ⟨haX, haY, haZ⟩ | ⟨haX, haY, haZ⟩ | ⟨haX, haY, haZ⟩ <;>
    rcases hpart b with ⟨hbX, hbY, hbZ⟩ | ⟨hbX, hbY, hbZ⟩ | ⟨hbX, hbY, hbZ⟩ <;>
    rcases hpart c with ⟨hcX, hcY, hcZ⟩ | ⟨hcX, hcY, hcZ⟩ | ⟨hcX, hcY, hcZ⟩ <;>
    simp [haX, haY, haZ, hbX, hbY, hbZ, hcX, hcY, hcZ, b2n]
    all_goals first
      | (have := (hno_same a b).1 ⟨haX, hbX⟩; rw [h1] at this; exact Bool.noConfusion this)
      | (have := (hno_same a b).2.1 ⟨haY, hbY⟩; rw [h1] at this; exact Bool.noConfusion this)
      | (have := (hno_same a b).2.2 ⟨haZ, hbZ⟩; rw [h1] at this; exact Bool.noConfusion this)
      | (have := (hno_same b c).1 ⟨hbX, hcX⟩; rw [h2] at this; exact Bool.noConfusion this)
      | (have := (hno_same b c).2.1 ⟨hbY, hcY⟩; rw [h2] at this; exact Bool.noConfusion this)
      | (have := (hno_same b c).2.2 ⟨hbZ, hcZ⟩; rw [h2] at this; exact Bool.noConfusion this)
      | (have := (hno_same a c).1 ⟨haX, hcX⟩; rw [h3] at this; exact Bool.noConfusion this)
      | (have := (hno_same a c).2.1 ⟨haY, hcY⟩; rw [h3] at this; exact Bool.noConfusion this)
      | (have := (hno_same a c).2.2 ⟨haZ, hcZ⟩; rw [h3] at this; exact Bool.noConfusion this)
  -- Now bound `triOrd isX isY isZ ≤ N * setCard A + 2 * N * numNontriv3APs A`!
  have hXYZ_le : triOrd isX isY isZ ≤ N * setCard A + 2 * N * numNontriv3APs A := by
    -- Every `(uX, uY, uZ)` triangle in `X × Y × Z` determines `x = uX.val < N`, `a1 = (uY.val - N) - x < N`,
    -- `a2 = (uZ.val - 3N) - (uY.val - N) < N` with `A a1 = true`, `A a2 = true`, `a1 + a2 = 2 * a3` (`A a3 = true`)!
    have hfor_uX : ∀ uX : Fin (6 * N),
        sumFin (6 * N) (fun uY => sumFin (6 * N) (fun uZ =>
          b2n (isX uX && isY uY && isZ uZ && (rsGraph A).adj uX uY && (rsGraph A).adj uY uZ && (rsGraph A).adj uX uZ))) ≤
        if isX uX then setCard A + 2 * numNontriv3APs A else 0 := by
      intro uX
      cases hXu : isX uX
      · simp [b2n, sumFin_const]
      · simp only [↓reduceIte, Bool.true_and]
        have hxN : uX.val < N := of_decide_eq_true hXu
        -- Re-index: for each `uY` in `Y` with `(uX, uY)` edge, `a1 = uY.val - N - uX.val < N`!
        -- Better: bound directly via `sumFin N (fun a1 => sumFin N (fun a2 => ...))`!
        let validPair (a1 a2 : Fin N) : Bool :=
          A a1 && A a2 && decide ((a1.val + a2.val) % 2 = 0) &&
          (if h : (a1.val + a2.val) / 2 < N then A ⟨(a1.val + a2.val) / 2, h⟩ else false)
        have hstep1 :
            sumFin (6 * N) (fun uY => sumFin (6 * N) (fun uZ =>
              b2n (isY uY && isZ uZ && (rsGraph A).adj uX uY && (rsGraph A).adj uY uZ && (rsGraph A).adj uX uZ))) ≤
            sumFin N (fun a1 => sumFin N (fun a2 => b2n (validPair a1 a2))) := by
          -- Map each valid `(uY, uZ)` injectively to `(a1, a2)`!
          -- Simpler: for each `uY`, if `uY` has `isY uY && adj uX uY`, then `uY.val = N + uX.val + a1` for unique `a1 < N`;
          -- and for each `uZ`, `uZ.val = 3*N + uX.val + a1 + a2` for unique `a2 < N`!
          -- Do it cleanly via the 2-step rewrite `sumFin (6*N)` over `uY` = sum over `a1 : Fin N` of the unique `uY = N + x + a1`!
          have hY_only : ∀ uY : Fin (6 * N),
              sumFin (6 * N) (fun uZ =>
                b2n (isY uY && isZ uZ && (rsGraph A).adj uX uY && (rsGraph A).adj uY uZ && (rsGraph A).adj uX uZ)) ≤
              if h : N + uX.val ≤ uY.val ∧ uY.val - N - uX.val < N then
                let a1 : Fin N := ⟨uY.val - N - uX.val, h.2⟩
                sumFin N (fun a2 => b2n (validPair a1 a2))
              else 0 := by
            intro uY
            by_cases hY : isY uY = true ∧ (rsGraph A).adj uX uY = true
            · obtain ⟨hYu, hXY⟩ := hY
              have hYrng : N ≤ uY.val ∧ uY.val < 3 * N :=
                Bool.and_eq_true_iff.mp (of_decide_eq_true hYu) |>.imp of_decide_eq_true of_decide_eq_true
              have hXY_un : uX.val ≤ uY.val - N ∧ ∃ hlt : uY.val - N - uX.val < N,
                  A ⟨uY.val - N - uX.val, hlt⟩ = true := by
                unfold rsGraph rsAdj at hXY
                simp [hxN, hYrng.1, hYrng.2] at hXY
                obtain ⟨hle, hlt, hA⟩ := hXY
                exact ⟨by omega, hlt, hA⟩
              obtain ⟨hXY_le, hXY_lt, hXY_A⟩ := hXY_un
              have hcond : N + uX.val ≤ uY.val ∧ uY.val - N - uX.val < N := ⟨by omega, hXY_lt⟩
              rw [dite_eq_left_of_eq_true (eq_true hcond)]
              let a1 : Fin N := ⟨uY.val - N - uX.val, hcond.2⟩
              have hZ_le :
                  sumFin (6 * N) (fun uZ =>
                    b2n (isY uY && isZ uZ && (rsGraph A).adj uX uY && (rsGraph A).adj uY uZ && (rsGraph A).adj uX uZ)) ≤
                  sumFin (6 * N) (fun uZ =>
                    sumFin N (fun a2 => if uZ.val = 3 * N + (uY.val - N) + a2.val then b2n (validPair a1 a2) else 0)) := by
                apply sumFin_le; intro uZ
                cases hZu : isZ uZ
                · simp [b2n]
                cases hYZ : (rsGraph A).adj uY uZ
                · simp [b2n]
                cases hXZ : (rsGraph A).adj uX uZ
                · simp [b2n]
                have hZ3 : 3 * N ≤ uZ.val := of_decide_eq_true hZu
                have hYZ_un : uY.val - N ≤ uZ.val - 3 * N ∧ ∃ hlt : uZ.val - 3 * N - (uY.val - N) < N,
                    A ⟨uZ.val - 3 * N - (uY.val - N), hlt⟩ = true := by
                  unfold rsGraph rsAdj at hYZ
                  have hn1 : ¬ (uY.val < N) := by omega
                  have hn2 : ¬ (uZ.val < N) := by omega
                  simp [hn1, hn2, hYrng.1, hYrng.2, hZ3] at hYZ
                  obtain ⟨hle, hlt, hA⟩ := hYZ
                  exact ⟨by omega, hlt, hA⟩
                obtain ⟨hYZ_le, hYZ_lt, hYZ_A⟩ := hYZ_un
                have hXZ_un : uX.val ≤ uZ.val - 3 * N ∧ (uZ.val - 3 * N - uX.val) % 2 = 0 ∧
                    ∃ hlt : (uZ.val - 3 * N - uX.val) / 2 < N,
                    A ⟨(uZ.val - 3 * N - uX.val) / 2, hlt⟩ = true := by
                  unfold rsGraph rsAdj at hXZ
                  have hn1 : ¬ (uZ.val < 3 * N) := by omega
                  have hn2 : ¬ (uZ.val < N) := by omega
                  have hn3 : ¬ (N ≤ uX.val) := by omega
                  simp [hxN, hn1, hn2, hn3, hZ3] at hXZ
                  obtain ⟨⟨hle, hev⟩, hlt, hA⟩ := hXZ
                  exact ⟨by omega, hev, hlt, hA⟩
                obtain ⟨hXZ_le, hXZ_ev, hXZ_lt, hXZ_A⟩ := hXZ_un
                let a2 : Fin N := ⟨uZ.val - 3 * N - (uY.val - N), hYZ_lt⟩
                have hsum_eq : a1.val + a2.val = uZ.val - 3 * N - uX.val := by
                  dsimp only [a1, a2]; omega
                have hvp : validPair a1 a2 = true := by
                  dsimp only [validPair]
                  have hAa1 : A a1 = true := hXY_A
                  have hAa2 : A a2 = true := hYZ_A
                  have hev : (a1.val + a2.val) % 2 = 0 := hsum_eq ▸ hXZ_ev
                  have hlt : (a1.val + a2.val) / 2 < N := hsum_eq ▸ hXZ_lt
                  have hAa3 : A ⟨(a1.val + a2.val) / 2, hlt⟩ = true := by
                    have hfin : (⟨(a1.val + a2.val) / 2, hlt⟩ : Fin N) = ⟨(uZ.val - 3 * N - uX.val) / 2, hXZ_lt⟩ :=
                      Fin.ext (congrArg (· / 2) hsum_eq)
                    rw [hfin]; exact hXZ_A
                  simp only [hAa1, hAa2, hev, Bool.and_true, hlt, ↓reduceDIte, hAa3]
                  rfl
                have hmatch : uZ.val = 3 * N + (uY.val - N) + a2.val := by dsimp only [a2]; omega
                have hge := sumFin_ge_single (fun a2' : Fin N =>
                  if uZ.val = 3 * N + (uY.val - N) + a2'.val then b2n (validPair a1 a2') else 0) a2
                have hge_lhs : (if uZ.val = 3 * N + (uY.val - N) + a2.val then b2n (validPair a1 a2) else 0) = 1 := by
                  simp [hmatch, hvp, b2n]
                rw [hge_lhs] at hge
                have hlhs : b2n (isY uY && true && (rsGraph A).adj uX uY && true && true) = 1 := by
                  simp [hYu, hXY, b2n]
                rw [hlhs]; exact hge
              apply Nat.le_trans hZ_le
              rw [sumFin_swap]
              apply sumFin_le; intro a2
              have hltZ : 3 * N + (uY.val - N) + a2.val < 6 * N := by
                have := a2.isLt; omega
              have hcongr : sumFin (6 * N) (fun uZ => if uZ.val = 3 * N + (uY.val - N) + a2.val then b2n (validPair a1 a2) else 0) =
                  sumFin (6 * N) (fun uZ => if uZ = ⟨3 * N + (uY.val - N) + a2.val, hltZ⟩ then b2n (validPair a1 a2) else 0) := by
                apply sumFin_congr; intro uZ
                by_cases h : uZ = ⟨3 * N + (uY.val - N) + a2.val, hltZ⟩
                · subst h; simp
                · have hne : uZ.val ≠ 3 * N + (uY.val - N) + a2.val := fun hv => h (Fin.ext hv)
                  simp [h, hne]
              rw [hcongr, sumFin_single]
              exact Nat.le_refl _
            · have h0 : sumFin (6 * N) (fun uZ =>
                  b2n (isY uY && isZ uZ && (rsGraph A).adj uX uY && (rsGraph A).adj uY uZ && (rsGraph A).adj uX uZ)) = 0 := by
                rw [sumFin_eq_zero_iff]; intro uZ
                cases h1 : isY uY
                · rfl
                · cases h2 : (rsGraph A).adj uX uY
                  · cases isZ uZ <;> rfl
                  · exact absurd ⟨h1, h2⟩ hY
              rw [h0]; exact Nat.zero_le _
          apply Nat.le_trans (sumFin_le hY_only)
          have hY_re :
              sumFin (6 * N) (fun uY =>
                if h : N + uX.val ≤ uY.val ∧ uY.val - N - uX.val < N then
                  sumFin N (fun a2 => b2n (validPair ⟨uY.val - N - uX.val, h.2⟩ a2))
                else 0) ≤
              sumFin (6 * N) (fun uY =>
                sumFin N (fun a1 => if uY.val = N + uX.val + a1.val then sumFin N (fun a2 => b2n (validPair a1 a2)) else 0)) := by
            apply sumFin_le; intro uY
            by_cases h : N + uX.val ≤ uY.val ∧ uY.val - N - uX.val < N
            · rw [dite_eq_left_of_eq_true (eq_true h)]
              let a1 : Fin N := ⟨uY.val - N - uX.val, h.2⟩
              have hge := sumFin_ge_single (fun a1' : Fin N =>
                if uY.val = N + uX.val + a1'.val then sumFin N (fun a2 => b2n (validPair a1' a2)) else 0) a1
              have hm : uY.val = N + uX.val + a1.val := by dsimp only [a1]; omega
              have hge_lhs : (if uY.val = N + uX.val + a1.val then sumFin N (fun a2 => b2n (validPair a1 a2)) else 0) =
                             sumFin N (fun a2 => b2n (validPair a1 a2)) := by simp [hm]
              rw [hge_lhs] at hge
              exact hge
            · rw [dite_eq_right_of_eq_false (eq_false h)]; exact Nat.zero_le _
          apply Nat.le_trans hY_re
          rw [sumFin_swap]
          apply sumFin_le; intro a1
          have hltY : N + uX.val + a1.val < 6 * N := by have := a1.isLt; omega
          have hcongr : sumFin (6 * N) (fun uY => if uY.val = N + uX.val + a1.val then sumFin N (fun a2 => b2n (validPair a1 a2)) else 0) =
              sumFin (6 * N) (fun uY => if uY = ⟨N + uX.val + a1.val, hltY⟩ then sumFin N (fun a2 => b2n (validPair a1 a2)) else 0) := by
            apply sumFin_congr; intro uY
            by_cases h : uY = ⟨N + uX.val + a1.val, hltY⟩
            · subst h; simp
            · have hne : uY.val ≠ N + uX.val + a1.val := fun hv => h (Fin.ext hv)
              simp [h, hne]
          rw [hcongr, sumFin_single]
          exact Nat.le_refl _
        -- Now split `validPair a1 a2` into: `a1 = a2` (`≤ |A|`), `a1 < a2` (`≤ numNontriv3APs A`), `a2 < a1` (`≤ numNontriv3APs A`)!
        have hstep2 : sumFin N (fun a1 => sumFin N (fun a2 => b2n (validPair a1 a2))) ≤
                      setCard A + 2 * numNontriv3APs A := by
          have h3split :
              sumFin N (fun a1 => sumFin N (fun a2 => b2n (validPair a1 a2))) ≤
              sumFin N (fun a1 => sumFin N (fun a2 => if a1 = a2 then b2n (validPair a1 a2) else 0)) +
              sumFin N (fun a1 => sumFin N (fun a2 => if a1.val < a2.val then b2n (validPair a1 a2) else 0)) +
              sumFin N (fun a1 => sumFin N (fun a2 => if a2.val < a1.val then b2n (validPair a1 a2) else 0)) := by
            simp only [← sumFin_add]
            apply sumFin_le; intro a1; apply sumFin_le; intro a2
            by_cases he : a1 = a2
            · simp [he]
            · by_cases hlt : a1.val < a2.val
              · simp [he, hlt]
              · have hgt : a2.val < a1.val := by
                  have hne : a1.val ≠ a2.val := fun hv => he (Fin.ext hv)
                  omega
                simp [he, hlt, hgt]
          have hdiag : sumFin N (fun a1 => sumFin N (fun a2 => if a1 = a2 then b2n (validPair a1 a2) else 0)) ≤ setCard A := by
            unfold setCard; apply sumFin_le; intro a1
            have hcongr : sumFin N (fun a2 => if a1 = a2 then b2n (validPair a1 a2) else 0) =
                          sumFin N (fun a2 => if a2 = a1 then b2n (validPair a1 a1) else 0) := by
              apply sumFin_congr; intro a2
              by_cases h : a2 = a1
              · subst h; simp
              · have h' : a1 ≠ a2 := Ne.symm h; simp [h, h']
            rw [hcongr, sumFin_single]
            dsimp only [validPair]
            cases A a1
            · simp [b2n]
            · have hle1 : ∀ b : Bool, b2n b ≤ 1 := fun b => by cases b <;> decide
              exact hle1 _
          have hlt_le : sumFin N (fun a1 => sumFin N (fun a2 => if a1.val < a2.val then b2n (validPair a1 a2) else 0)) ≤
                        numNontriv3APs A := by
            unfold numNontriv3APs
            apply sumFin_le; intro a1
            have hre : sumFin N (fun a2 => if a1.val < a2.val then b2n (validPair a1 a2) else 0) ≤
                       sumFin N (fun a2 => sumFin N (fun d =>
                         if a2.val = a1.val + 2 * d.val then
                           (if h1 : 0 < d.val then if h2 : a1.val + 2 * d.val < N then
                              b2n (A a1 && A ⟨a1.val + d.val, by omega⟩ && A ⟨a1.val + 2 * d.val, h2⟩)
                            else 0 else 0)
                         else 0)) := by
              apply sumFin_le; intro a2
              by_cases hlt : a1.val < a2.val
              · simp only [hlt, ↓reduceIte]
                cases hvp : validPair a1 a2
                · simp [b2n]
                · have hb1 : b2n true = 1 := rfl
                  rw [hb1]
                  dsimp only [validPair] at hvp
                  have h1 := Bool.and_eq_true_iff.mp hvp
                  have h11 := Bool.and_eq_true_iff.mp h1.1
                  have h111 := Bool.and_eq_true_iff.mp h11.1
                  have hev : (a1.val + a2.val) % 2 = 0 := of_decide_eq_true h11.2
                  have hd_val : 0 < (a2.val - a1.val) / 2 := by omega
                  have hd_lt : (a2.val - a1.val) / 2 < N := by have := a2.isLt; omega
                  let d : Fin N := ⟨(a2.val - a1.val) / 2, hd_lt⟩
                  have h2d : a2.val = a1.val + 2 * d.val := by dsimp only [d]; omega
                  have hmid_lt : (a1.val + a2.val) / 2 < N := by have := a1.isLt; have := a2.isLt; omega
                  have hAa3 : A ⟨(a1.val + a2.val) / 2, hmid_lt⟩ = true := by
                    have h2 := h1.2; simp only [hmid_lt, ↓reduceDIte] at h2; exact h2
                  have hmid_eq : (⟨a1.val + d.val, by have := a2.isLt; omega⟩ : Fin N) = ⟨(a1.val + a2.val) / 2, hmid_lt⟩ :=
                    Fin.ext (by dsimp only [d]; omega)
                  have hend_eq : (⟨a1.val + 2 * d.val, by rw [← h2d]; exact a2.isLt⟩ : Fin N) = a2 :=
                    Fin.ext h2d.symm
                  have hge := sumFin_ge_single (fun d' : Fin N =>
                    if a2.val = a1.val + 2 * d'.val then
                      (if h1 : 0 < d'.val then if h2 : a1.val + 2 * d'.val < N then
                         b2n (A a1 && A ⟨a1.val + d'.val, by omega⟩ && A ⟨a1.val + 2 * d'.val, h2⟩)
                       else 0 else 0)
                    else 0) d
                  have hlt2 : a1.val + 2 * d.val < N := by rw [← h2d]; exact a2.isLt
                  have hdpos : 0 < d.val := hd_val
                  have hge_lhs :
                      (if a2.val = a1.val + 2 * d.val then
                        (if h1 : 0 < d.val then if h2 : a1.val + 2 * d.val < N then
                           b2n (A a1 && A ⟨a1.val + d.val, by omega⟩ && A ⟨a1.val + 2 * d.val, h2⟩)
                         else 0 else 0)
                      else 0) = 1 := by
                    rw [ite_eq_left_of_eq_true _ _ (eq_true h2d), dite_eq_left_of_eq_true (eq_true hdpos), dite_eq_left_of_eq_true (eq_true hlt2)]
                    have hm : A ⟨a1.val + d.val, by omega⟩ = true := by rw [hmid_eq]; exact hAa3
                    have he : A ⟨a1.val + 2 * d.val, hlt2⟩ = true := by rw [hend_eq]; exact h111.2
                    rw [h111.1, hm, he]; rfl
                  rw [hge_lhs] at hge
                  exact hge
              · simp only [hlt, ↓reduceIte]; exact Nat.zero_le _
            apply Nat.le_trans hre
            rw [sumFin_swap]
            apply sumFin_le; intro d
            by_cases hltN : a1.val + 2 * d.val < N
            · have hcongr : sumFin N (fun a2 => if a2.val = a1.val + 2 * d.val then
                  (if h1 : 0 < d.val then if h2 : a1.val + 2 * d.val < N then
                     b2n (A a1 && A ⟨a1.val + d.val, by omega⟩ && A ⟨a1.val + 2 * d.val, h2⟩)
                   else 0 else 0) else 0) =
                  sumFin N (fun a2 => if a2 = ⟨a1.val + 2 * d.val, hltN⟩ then
                  (if h1 : 0 < d.val then if h2 : a1.val + 2 * d.val < N then
                     b2n (A a1 && A ⟨a1.val + d.val, by omega⟩ && A ⟨a1.val + 2 * d.val, h2⟩)
                   else 0 else 0) else 0) := by
                apply sumFin_congr; intro a2
                by_cases h : a2 = ⟨a1.val + 2 * d.val, hltN⟩
                · subst h; simp
                · have hne : a2.val ≠ a1.val + 2 * d.val := fun hv => h (Fin.ext hv)
                  simp [h, hne]
              rw [hcongr, sumFin_single]; exact Nat.le_refl _
            · have h0 : sumFin N (fun a2 => if a2.val = a1.val + 2 * d.val then
                  (if h1 : 0 < d.val then if h2 : a1.val + 2 * d.val < N then
                     b2n (A a1 && A ⟨a1.val + d.val, by omega⟩ && A ⟨a1.val + 2 * d.val, h2⟩)
                   else 0 else 0) else 0) = 0 := by
                rw [sumFin_eq_zero_iff]; intro a2
                have hne : a2.val ≠ a1.val + 2 * d.val := by have := a2.isLt; omega
                simp [hne]
              rw [h0]; exact Nat.zero_le _
          have hgt_le : sumFin N (fun a1 => sumFin N (fun a2 => if a2.val < a1.val then b2n (validPair a1 a2) else 0)) ≤
                        numNontriv3APs A := by
            rw [sumFin_swap]
            have hsym : ∀ a1 a2 : Fin N, validPair a2 a1 = validPair a1 a2 := fun a1 a2 => by
              dsimp only [validPair]
              rw [Nat.add_comm a2.val a1.val, Bool.and_comm (A a2) (A a1)]
            have hcongr : sumFin N (fun a2 => sumFin N (fun a1 => if a2.val < a1.val then b2n (validPair a1 a2) else 0)) =
                          sumFin N (fun a1 => sumFin N (fun a2 => if a1.val < a2.val then b2n (validPair a1 a2) else 0)) := by
              apply sumFin_congr; intro a1; apply sumFin_congr; intro a2
              rw [hsym a2 a1]
            rw [hcongr]; exact hlt_le
          omega
        exact Nat.le_trans hstep1 hstep2
    have hsumX := sumFin_le hfor_uX
    have hcountX : sumFin (6 * N) (fun uX => if isX uX then setCard A + 2 * numNontriv3APs A else 0) =
                   N * (setCard A + 2 * numNontriv3APs A) := by
      have hsplit : 6 * N = N + 5 * N := by omega
      have hstep : ∀ (m1 m2 : Nat) (hm : m1 = m2) (f1 : Fin m1 → Nat) (f2 : Fin m2 → Nat),
          (∀ x : Fin m1, f1 x = f2 ⟨x.val, hm ▸ x.isLt⟩) → sumFin m1 f1 = sumFin m2 f2 := by
        intro m1 m2 hm; subst hm; intro f1 f2 h; exact sumFin_congr h
      rw [hstep _ _ hsplit _ (fun u => if decide (u.val < N) then setCard A + 2 * numNontriv3APs A else 0) (fun _ => rfl)]
      rw [sumFin_add_split]
      have hL : sumFin N (fun i => if decide (i.val < N) then setCard A + 2 * numNontriv3APs A else 0) =
                N * (setCard A + 2 * numNontriv3APs A) := by
        have hc : ∀ i : Fin N, (if decide (i.val < N) then setCard A + 2 * numNontriv3APs A else 0) =
            setCard A + 2 * numNontriv3APs A := fun i => by simp [i.isLt]
        rw [sumFin_congr hc, sumFin_const]
      have hR : sumFin (5 * N) (fun j => if decide (N + j.val < N) then setCard A + 2 * numNontriv3APs A else 0) = 0 := by
        rw [sumFin_eq_zero_iff]; intro j
        have hnot : ¬ (N + j.val < N) := by omega
        simp [hnot]
      rw [hL, hR, Nat.add_zero]
    rw [hcountX, Nat.mul_add] at hsumX
    have hcomm : N * (2 * numNontriv3APs A) = 2 * N * numNontriv3APs A := by ac_rfl
    change triOrd isX isY isZ ≤ N * setCard A + N * (2 * numNontriv3APs A) at hsumX
    omega
  have h6mul : 6 * (N * setCard A + 2 * N * numNontriv3APs A) =
               6 * N * setCard A + 12 * N * numNontriv3APs A := by
    rw [Nat.mul_add]; congr 1 <;> ac_rfl
  omega

/-- If `A` is 3-AP-free, `numNontriv3APs A = 0`! -/
theorem numNontriv3APs_eq_zero_of_free {N : Nat} (A : Fin N → Bool) (hfree : Is3APFreeFin A) :
    numNontriv3APs A = 0 := by
  unfold numNontriv3APs
  rw [sumFin_eq_zero_iff]; intro a
  rw [sumFin_eq_zero_iff]; intro d
  by_cases h1 : 0 < d.val
  · by_cases h2 : a.val + 2 * d.val < N
    · simp only [h1, h2, ↓reduceDIte]
      cases ha : A a
      · rfl
      cases hm : A ⟨a.val + d.val, by omega⟩
      · rfl
      cases hc : A ⟨a.val + 2 * d.val, h2⟩
      · rfl
      · exfalso
        have heq := hfree a ⟨a.val + d.val, by omega⟩ ⟨a.val + 2 * d.val, h2⟩ ha hm hc (by simp; omega)
        have hv : a.val = a.val + 2 * d.val := congrArg Fin.val heq
        omega
    · simp [h1, h2]
  · simp [h1]

/-- **CROWN THEOREM 3D — UNCONDITIONAL ROTH'S THEOREM ON THE INTEGERS `ℤ` (`roth_theorem_integers_unconditional`):**
    For EVERY `D ≥ 1`, there exists an explicit threshold `N₀ ≥ 1` such that for EVERY `N ≥ N₀`
    and EVERY 3-AP-free subset `A ⊆ {0, …, N-1}`:
      `D · |A| ≤ N` (i.e. `r₃(N) / N → 0`)! -/
theorem roth_theorem_integers_unconditional {D : Nat} (hD : 0 < D) :
    ∃ N0 : Nat, 0 < N0 ∧ ∀ (N : Nat), N0 ≤ N → ∀ (A : Fin N → Bool),
      Is3APFreeFin A → D * setCard A ≤ N := by
  obtain ⟨H, hHpos, hrem⟩ := triangle_removal_lemma (D := 18 * D) (by omega)
  refine ⟨H + 1, by omega, fun N hN A hfree => ?_⟩
  have hcard_le : setCard A ≤ N := by
    unfold setCard
    have h1 : sumFin N (fun v => b2n (A v)) ≤ sumFin N (fun _ => 1) :=
      sumFin_le (fun v => by cases A v <;> decide)
    rw [sumFin_const, Nat.mul_one] at h1; exact h1
  have hnt0 : numNontriv3APs A = 0 := numNontriv3APs_eq_zero_of_free A hfree
  have htri_le : orderedTriangles (rsGraph A) ≤ 6 * N * N := by
    have h1 := rsGraph_triangles_le A
    rw [hnt0, Nat.mul_zero, Nat.add_zero] at h1
    have h2 : 6 * N * setCard A ≤ 6 * N * N := Nat.mul_le_mul_left (6 * N) hcard_le
    omega
  have htri_lt : H * orderedTriangles (rsGraph A) < (6 * N) * (6 * N) * (6 * N) := by
    have h1 : H * orderedTriangles (rsGraph A) ≤ H * (6 * N * N) := Nat.mul_le_mul_left H htri_le
    have hN2pos : 0 < N * N := Nat.mul_pos (by omega) (by omega)
    have h2 : H * (6 * N * N) < (6 * N) * (6 * N) * (6 * N) := by
      have eL : H * (6 * N * N) = (6 * H) * (N * N) := by ac_rfl
      have eR : (6 * N) * (6 * N) * (6 * N) = (216 * N) * (N * N) := by ac_rfl
      rw [eL, eR]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hN2pos
    exact Nat.lt_of_le_of_lt h1 h2
  obtain ⟨G', _, htf, hdel⟩ := hrem (6 * N) (rsGraph A) htri_lt
  have hdel_ge := rsGraph_deleted_ge A G' htf
  have hcomb : 18 * D * (2 * N * setCard A) ≤ (6 * N) * (6 * N) :=
    Nat.le_trans (Nat.mul_le_mul_left (18 * D) hdel_ge) hdel
  have eL : 18 * D * (2 * N * setCard A) = (36 * N) * (D * setCard A) := by ac_rfl
  have eR : (6 * N) * (6 * N) = (36 * N) * N := by ac_rfl
  rw [eL, eR] at hcomb
  exact Nat.le_of_mul_le_mul_left hcomb (by omega)

/-- **CROWN THEOREM 3E — UNCONDITIONAL VARNAVIDES (1959) SUPERSATURATION ON `ℤ` (`varnavides_integers_unconditional`):**
    For EVERY `D ≥ 1`, there exist explicit constants `C ≥ 1` and `N₁ ≥ 1` such that for
    EVERY `N ≥ N₁` and EVERY subset `A ⊆ {0, …, N-1}` with `D · |A| ≥ N`:
      `C · numNontriv3APs(A) ≥ N²`! -/
theorem varnavides_integers_unconditional {D : Nat} (hD : 0 < D) :
    ∃ C N1 : Nat, 0 < C ∧ 0 < N1 ∧ ∀ (N : Nat), N1 ≤ N → ∀ (A : Fin N → Bool),
      N ≤ D * setCard A → N * N ≤ C * numNontriv3APs A := by
  obtain ⟨H, hHpos, hrem⟩ := triangle_removal_lemma (D := 18 * D + 1) (by omega)
  refine ⟨2 * H, H, by omega, hHpos, fun N hN A hdens => ?_⟩
  have hcard_le : setCard A ≤ N := by
    unfold setCard
    have h1 : sumFin N (fun v => b2n (A v)) ≤ sumFin N (fun _ => 1) :=
      sumFin_le (fun v => by cases A v <;> decide)
    rw [sumFin_const, Nat.mul_one] at h1; exact h1
  have hApos : 0 < setCard A := by
    by_cases h0 : setCard A = 0
    · rw [h0, Nat.mul_zero] at hdens; omega
    · omega
  -- Prove `H * orderedTriangles (rsGraph A) ≥ (6 * N)^3` by contrapositive of Triangle Removal!
  have htri_ge : (6 * N) * (6 * N) * (6 * N) ≤ H * orderedTriangles (rsGraph A) := by
    by_cases hlt : H * orderedTriangles (rsGraph A) < (6 * N) * (6 * N) * (6 * N)
    · exfalso
      obtain ⟨G', _, htf, hdel⟩ := hrem (6 * N) (rsGraph A) hlt
      have hdel_ge := rsGraph_deleted_ge A G' htf
      have h1 : (18 * D + 1) * (2 * N * setCard A) ≤ (6 * N) * (6 * N) :=
        Nat.le_trans (Nat.mul_le_mul_left (18 * D + 1) hdel_ge) hdel
      have h2 : (18 * D + 1) * (2 * N * setCard A) =
                36 * N * (D * setCard A) + 2 * N * setCard A := by
        rw [Nat.add_mul, Nat.one_mul]; congr 1; ac_rfl
      have h3 : (6 * N) * (6 * N) = 36 * N * N := by ac_rfl
      have h4 : 36 * N * N ≤ 36 * N * (D * setCard A) := Nat.mul_le_mul_left (36 * N) hdens
      have h5 : 0 < 2 * N * setCard A := Nat.mul_pos (by omega) hApos
      omega
    · omega
  have htri_le := rsGraph_triangles_le A
  have hcomb : (6 * N) * (6 * N) * (6 * N) ≤ H * (6 * N * setCard A + 12 * N * numNontriv3APs A) :=
    Nat.le_trans htri_ge (Nat.mul_le_mul_left H htri_le)
  have h6N_pos : 0 < 6 * N := by omega
  have hfactor : (6 * N) * (36 * N * N) ≤ (6 * N) * (H * setCard A + 2 * H * numNontriv3APs A) := by
    have eL : (6 * N) * (36 * N * N) = (6 * N) * (6 * N) * (6 * N) := by ac_rfl
    have eR : (6 * N) * (H * setCard A + 2 * H * numNontriv3APs A) =
              H * (6 * N * setCard A + 12 * N * numNontriv3APs A) := by
      rw [Nat.mul_add, Nat.mul_add]; congr 1 <;> ac_rfl
    rw [eL, eR]; exact hcomb
  have hred : 36 * N * N ≤ H * setCard A + 2 * H * numNontriv3APs A :=
    Nat.le_of_mul_le_mul_left hfactor h6N_pos
  have hHN : H * setCard A ≤ N * N := Nat.mul_le_mul hN hcard_le
  have h36 : 36 * N * N = 36 * (N * N) := Nat.mul_assoc ..
  omega

end SevenPillars.RegularityRoth
