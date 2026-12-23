/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

MODULE 2 (`F01 / F09 / B01 / M18`):
UNCONDITIONAL ZERO-MATHLIB PROOF OF CROOT–LEV–PACH (2017, ANNALS OF MATHEMATICS)
EXPONENTIAL DECAY FOR 3-AP-FREE SUBSETS OF `(ℤ/4ℤ)^n` (`∀ n : Nat`)

Proves unconditionally inside pure zero-Mathlib Lean 4.36.0 (zero `Real`, zero floats):
1. Constructive `𝔽₂` Gaussian elimination (`f2_homogeneous_nontrivial_sol`): any homogeneous
   `𝔽₂`-linear system with strictly fewer equations than unknowns admits a nonzero solution.
2. Complete `𝔽₂[x₁,...,x_n]/(x_i² - x_i)` multilinear polynomial algebra:
   - Exact multilinear uniqueness (`poly_eval_nonzero_of_coeff_nonzero`);
   - Exact monomial XOR expansion (`monEval_vAdd_expand`);
   - Exact bilinear rank bound (`identity_submatrix_card_le_two_monsLe`): for every degree-`≤ d`
     polynomial `P`, any `F ⊆ 𝔽₂^n` on which `P(u ⊕ w ⊕ v)` is the identity matrix satisfies
     `|F| ≤ 2 · M(n, d/2)` where `M(n, r) = #{e ∈ 𝔽₂^n : wt(e) ≤ r}`.
3. Exact 2-adic carry decomposition of 3-APs in `(ℤ/4ℤ)^n`:
   `x + z = 2y (mod 4) ↔ x₀ = z₀ ∧ x₁ ⊕ z₁ ⊕ x₀ = y₀`.
4. **Croot–Lev–Pach Exact Binomial Bound (`croot_lev_pach_z4_binomial`):**
   For EVERY `n : Nat` and EVERY 3-AP-free `A ⊆ (ℤ/4ℤ)^n`:
     `|A| ≤ 3 · 2^n · #{e ∈ 𝔽₂^n : wt(e) ≤ n/3}`.
5. **Exact Pure-Integer Exponential Decay (`croot_lev_pach_z4_exponential`):**
   For EVERY `n : Nat` and EVERY 3-AP-free `A ⊆ (ℤ/4ℤ)^n`:
     `|A|³ ≤ 27 · 54^n`  (i.e. `|A| ≤ 3 · (54^{1/3})^n ≈ 3 · 3.77976^n < 3 · 3.78^n`,
     strictly exponentially below `|(ℤ/4ℤ)^n| = 4^n` since `54 < 64 = 4³`!).

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

namespace SevenPillars.CrootLevPachZ4

/-! ### Part 1: Constructive `𝔽₂` Linear Algebra & Gaussian Elimination -/

def xorFold (L : List Bool) : Bool :=
  L.foldl xor false

theorem xorFold_nil : xorFold [] = false := rfl

theorem xorFold_cons (b : Bool) (L : List Bool) :
    xorFold (b :: L) = xor b (xorFold L) := by
  have aux : ∀ (acc : Bool) (xs : List Bool),
      xs.foldl xor acc = xor acc (xs.foldl xor false) := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [ih (xor acc x), ih (xor false x), Bool.false_xor, Bool.xor_assoc]
  unfold xorFold
  simp only [List.foldl_cons, Bool.false_xor]
  exact aux b L

theorem xorFold_append (L1 L2 : List Bool) :
    xorFold (L1 ++ L2) = xor (xorFold L1) (xorFold L2) := by
  induction L1 with
  | nil => simp [xorFold_nil]
  | cons x xs ih =>
    simp only [List.cons_append, xorFold_cons, ih, Bool.xor_assoc]

theorem xorFold_map_false {α : Type} (L : List α) :
    xorFold (L.map (fun _ => false)) = false := by
  induction L with
  | nil => rfl
  | cons _ xs ih => simp [xorFold_cons, ih]

theorem xorFold_map_xor {α : Type} (L : List α) (f g : α → Bool) :
    xorFold (L.map (fun x => xor (f x) (g x))) =
    xor (xorFold (L.map f)) (xorFold (L.map g)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, xorFold_cons, ih]
    cases f x <;> cases g x <;> cases xorFold (xs.map f) <;> cases xorFold (xs.map g) <;> rfl

theorem xorFold_map_and_left {α : Type} (c : Bool) (L : List α) (f : α → Bool) :
    xorFold (L.map (fun x => c && f x)) = (c && xorFold (L.map f)) := by
  cases c
  · simp [xorFold_map_false]
  · simp

theorem xorFold_map_and_right {α : Type} (L : List α) (f : α → Bool) (c : Bool) :
    xorFold (L.map (fun x => f x && c)) = (xorFold (L.map f) && c) := by
  have h : L.map (fun x => f x && c) = L.map (fun x => c && f x) := by
    apply List.map_congr_left; intro x _; exact Bool.and_comm ..
  rw [h, xorFold_map_and_left, Bool.and_comm]

theorem xorFold_swap {α β : Type} (L1 : List α) (L2 : List β) (f : α → β → Bool) :
    xorFold (L1.map (fun a => xorFold (L2.map (fun b => f a b)))) =
    xorFold (L2.map (fun b => xorFold (L1.map (fun a => f a b)))) := by
  induction L1 with
  | nil =>
    simp only [List.map_nil, xorFold_nil]
    symm
    exact xorFold_map_false L2
  | cons a as ih =>
    simp only [List.map_cons, xorFold_cons, ih]
    rw [← xorFold_map_xor]

theorem xorFold_map_congr {α : Type} {L : List α} {f g : α → Bool}
    (h : ∀ x ∈ L, f x = g x) :
    xorFold (L.map f) = xorFold (L.map g) := by
  rw [List.map_congr_left h]

theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {L : List α} (hnd : L.Nodup) : (L.map f).Nodup :=
  List.Pairwise.map f (fun a b hne heq => hne (hinj a b heq)) hnd

theorem nodup_getElem_inj {α : Type} :
    ∀ {L : List α}, L.Nodup → ∀ {i j : Nat} (hi : i < L.length) (hj : j < L.length),
      L[i]'hi = L[j]'hj → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | x :: xs, hnd, i, j, hi, hj, heq => by
    have hnd' := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        change x = xs[j']'hj' at heq
        have hxmem : x ∈ xs := heq ▸ List.getElem_mem hj'
        exact hnd'.1 hxmem
    | succ i' =>
      cases j with
      | zero =>
        exfalso
        have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
        change xs[i']'hi' = x at heq
        have hxmem : x ∈ xs := heq.symm ▸ List.getElem_mem hi'
        exact hnd'.1 hxmem
      | succ j' =>
        exact congrArg Nat.succ (nodup_getElem_inj hnd'.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

/-- Exact `List.erase` decomposition for `xorFold` on a `Nodup` list. -/
theorem xorFold_erase {α : Type} [DecidableEq α] (a : α) (f : α → Bool) :
    ∀ (M : List α), M.Nodup → a ∈ M →
      xorFold (M.map f) = xor (f a) (xorFold ((M.erase a).map f))
  | [], _, hm => absurd hm (by simp)
  | y :: ys, hndM, hm => by
    have hndM' := List.nodup_cons.mp hndM
    by_cases hya : y = a
    · subst hya
      simp [List.erase_cons_head, xorFold_cons]
    · have hay : a ∈ ys := by
        cases List.mem_cons.mp hm with
        | inl h => exact absurd h.symm hya
        | inr h => exact h
      have hbeq : (y == a) = false := beq_eq_false_iff_ne.mpr hya
      have her : (y :: ys).erase a = y :: ys.erase a := List.erase_cons_tail (by simp [hbeq])
      rw [her]
      simp only [List.map_cons, xorFold_cons]
      rw [xorFold_erase a f ys hndM'.2 hay]
      cases f y <;> cases f a <;> cases xorFold ((ys.erase a).map f) <;> rfl

/-- Permutation invariance of `xorFold` over `Nodup` lists with identical membership. -/
theorem xorFold_perm {α : Type} [DecidableEq α] :
    ∀ (L1 L2 : List α), L1.Nodup → L2.Nodup → (∀ x, x ∈ L1 ↔ x ∈ L2) →
      ∀ f : α → Bool, xorFold (L1.map f) = xorFold (L2.map f)
  | [], L2, _, _, hiff, _ => by
    cases L2 with
    | nil => rfl
    | cons y _ => exact absurd ((hiff y).mpr (List.mem_cons_self ..)) (by simp)
  | a :: as, L2, hnd1, hnd2, hiff, f => by
    have hnd1' := List.nodup_cons.mp hnd1
    have ha2 : a ∈ L2 := (hiff a).mp (List.mem_cons_self ..)
    let L2' := L2.erase a
    have hnd2' : L2'.Nodup := hnd2.erase a
    have hiff' : ∀ x, x ∈ as ↔ x ∈ L2' := fun x => by
      constructor
      · intro hx
        have hne : x ≠ a := fun heq => hnd1'.1 (heq ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr ((hiff x).mp (List.mem_cons_of_mem a hx))
      · intro hx
        have hne : x ≠ a := fun heq => by
          subst heq
          exact (List.Nodup.mem_erase_iff hnd2).mp hx |>.1 rfl
        have hmem2 : x ∈ L2 := List.mem_of_mem_erase hx
        cases List.mem_cons.mp ((hiff x).mpr hmem2) with
        | inl h => exact absurd h hne
        | inr h => exact h
    rw [xorFold_erase a f L2 hnd2 ha2, List.map_cons, xorFold_cons,
        xorFold_perm as L2' hnd1'.2 hnd2' hiff' f]

/-- `xorFold` of an indicator with a single hit in a `Nodup` list equals `v`. -/
theorem xorFold_single_eq {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    {a : α} (ha : a ∈ L) (v : Bool) :
    xorFold (L.map (fun x => if x = a then v else false)) = v := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.map_cons, xorFold_cons]
    by_cases hxa : x = a
    · subst hxa
      have hall : ∀ y ∈ xs, (if y = x then v else false) = false := fun y hy => by
        have hne : y ≠ x := fun heq => hnd'.1 (heq ▸ hy)
        simp [hne]
      rw [xorFold_map_congr hall, xorFold_map_false]
      simp
    · have ha' : a ∈ xs := by
        cases List.mem_cons.mp ha with
        | inl h => exact absurd h.symm hxa
        | inr h => exact h
      simp only [hxa, ↓reduceIte, Bool.false_xor]
      exact ih hnd'.2 ha'

/-- Constructive `𝔽₂` dot product on `Fin m → Bool`. -/
def f2Dot {m : Nat} (u v : Fin m → Bool) : Bool :=
  xorFold ((List.finRange m).map (fun i => u i && v i))

/-- **CONSTRUCTIVE `𝔽₂` GAUSSIAN ELIMINATION (`f2_homogeneous_nontrivial_sol`):**
    Any homogeneous system of `r` linear equations in `m` unknowns over `𝔽₂` with `r < m`
    admits a NONZERO solution `c : Fin m → Bool` (`∃ i, c i = true`)! -/
theorem f2_homogeneous_nontrivial_sol :
    ∀ (r m : Nat), r < m →
    ∀ (rows : Fin r → Fin m → Bool),
      ∃ c : Fin m → Bool, (∃ i : Fin m, c i = true) ∧ ∀ j : Fin r, f2Dot (rows j) c = false := by
  intro r
  induction r with
  | zero =>
    intro m hm _
    refine ⟨fun i => i.val == 0, ⟨⟨0, hm⟩, rfl⟩, fun j => absurd j.isLt (Nat.not_lt_zero _)⟩
  | succ r ih =>
    intro m hm rows
    let lastIdx : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
    let rowLast : Fin m → Bool := rows lastIdx
    by_cases hallZero : ∀ i : Fin m, rowLast i = false
    · obtain ⟨c, hnz, hsol⟩ := ih m (Nat.lt_of_succ_lt hm) (fun j => rows ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      refine ⟨c, hnz, fun j => ?_⟩
      by_cases hjr : j.val < r
      · exact hsol ⟨j.val, hjr⟩
      · have heq : j = lastIdx := Fin.ext (by have := j.isLt; dsimp only [lastIdx]; omega)
        rw [heq]
        unfold f2Dot
        have h : ∀ i ∈ List.finRange m, (rowLast i && c i) = false :=
          fun i _ => by rw [hallZero i]; rfl
        rw [xorFold_map_congr h, xorFold_map_false]
    · have hexPivot : ∃ p : Fin m, rowLast p = true := by
        have scan : ∀ (k : Nat) (hk : k ≤ m),
            (∃ i : Fin m, i.val < k ∧ rowLast i = true) ∨ (∀ i : Fin m, i.val < k → rowLast i = false) := by
          intro k hk
          induction k with
          | zero => right; intro i hi; omega
          | succ k ihk =>
            cases hval : rowLast ⟨k, hk⟩
            · cases ihk (Nat.le_of_succ_le hk) with
              | inl h => exact Or.inl (let ⟨i, hi, ht⟩ := h; ⟨i, by omega, ht⟩)
              | inr hf =>
                right; intro i hi
                by_cases hik : i.val < k
                · exact hf i hik
                · have heq : i = ⟨k, hk⟩ := Fin.ext (show i.val = k by omega)
                  rw [heq]; exact hval
            · exact Or.inl ⟨⟨k, hk⟩, Nat.lt_succ_self k, hval⟩
        cases scan m (Nat.le_refl m) with
        | inl h => exact let ⟨p, _, hp⟩ := h; ⟨p, hp⟩
        | inr hf => exact absurd (fun i => hf i i.isLt) hallZero
      obtain ⟨p, hp⟩ := hexPivot
      cases m with
      | zero => omega
      | succ m' =>
        let skipP : Fin m' → Fin (m' + 1) := fun i =>
          if h : i.val < p.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        have hskip_ne : ∀ i : Fin m', skipP i ≠ p := fun i => by
          dsimp only [skipP]
          by_cases h : i.val < p.val
          · simp only [h, ↓reduceDIte]
            intro heq; have hv : i.val = p.val := congrArg Fin.val heq; omega
          · simp only [h, ↓reduceDIte]
            intro heq; have hv : i.val + 1 = p.val := congrArg Fin.val heq; omega
        have hskip_inj : ∀ i j : Fin m', skipP i = skipP j → i = j := fun i j heq => by
          dsimp only [skipP] at heq
          by_cases hi : i.val < p.val <;> by_cases hj : j.val < p.val
          · simp only [hi, hj, ↓reduceDIte] at heq
            exact Fin.ext (show i.val = j.val from congrArg (Fin.val (n := m' + 1)) heq)
          · simp only [hi, hj, ↓reduceDIte] at heq
            have hv : i.val = j.val + 1 := congrArg Fin.val heq; omega
          · simp only [hi, hj, ↓reduceDIte] at heq
            have hv : i.val + 1 = j.val := congrArg Fin.val heq; omega
          · simp only [hi, hj, ↓reduceDIte] at heq
            have hv : i.val + 1 = j.val + 1 := congrArg Fin.val heq
            exact Fin.ext (by omega)
        let rows' : Fin r → Fin m' → Bool := fun j i =>
          let rj := rows ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
          xor (rj (skipP i)) (rj p && rowLast (skipP i))
        obtain ⟨d, ⟨i0, hi0⟩, hdsol⟩ := ih m' (by omega) rows'
        let cP : Bool := xorFold ((List.finRange m').map (fun i => rowLast (skipP i) && d i))
        let c : Fin (m' + 1) → Bool := fun x =>
          if hlt : x.val < p.val then d ⟨x.val, by have := p.isLt; omega⟩
          else if heq : x.val = p.val then cP
          else d ⟨x.val - 1, by have := x.isLt; omega⟩
        have hc_p : c p = cP := by
          dsimp only [c]
          simp [Nat.lt_irrefl]
        have hc_skip : ∀ i : Fin m', c (skipP i) = d i := fun i => by
          dsimp only [c, skipP]
          by_cases hlt : i.val < p.val
          · simp [hlt]
          · have h1 : ¬ (i.val + 1 < p.val) := by omega
            have h2 : ¬ (i.val + 1 = p.val) := by omega
            simp [hlt, h1, h2]
        have hdot_split : ∀ row : Fin (m' + 1) → Bool,
            f2Dot row c = xor (row p && cP) (xorFold ((List.finRange m').map (fun i => row (skipP i) && d i))) := by
          intro row
          unfold f2Dot
          have hndA : (List.finRange (m' + 1)).Nodup := List.nodup_finRange (m' + 1)
          have hndB : (p :: (List.finRange m').map skipP).Nodup := by
            rw [List.nodup_cons]
            refine ⟨?_, ?_⟩
            · intro hmem
              obtain ⟨i, _, hi⟩ := List.mem_map.mp hmem
              exact hskip_ne i hi
            · exact nodup_map_inj hskip_inj (List.nodup_finRange m')
          have hiffAB : ∀ x : Fin (m' + 1), x ∈ List.finRange (m' + 1) ↔ x ∈ p :: (List.finRange m').map skipP := by
            intro x
            constructor
            · intro _
              by_cases hxp : x = p
              · subst hxp; exact List.mem_cons_self ..
              · apply List.mem_cons_of_mem
                apply List.mem_map.mpr
                by_cases hlt : x.val < p.val
                · refine ⟨⟨x.val, by have := p.isLt; omega⟩, List.mem_finRange _, ?_⟩
                  dsimp only [skipP]; simp [hlt]
                · refine ⟨⟨x.val - 1, by have := x.isLt; omega⟩, List.mem_finRange _, ?_⟩
                  dsimp only [skipP]
                  have hne : x.val ≠ p.val := fun hv => hxp (Fin.ext hv)
                  have hlt2 : ¬ (x.val - 1 < p.val) := by omega
                  simp only [hlt2, ↓reduceDIte]
                  exact Fin.ext (show x.val - 1 + 1 = x.val by omega)
            · intro _; exact List.mem_finRange x
          rw [xorFold_perm _ _ hndA hndB hiffAB (fun x => row x && c x)]
          simp only [List.map_cons, xorFold_cons, hc_p, List.map_map]
          congr 1
          apply xorFold_map_congr
          intro i _
          dsimp only [Function.comp]
          rw [hc_skip i]
        refine ⟨c, ⟨skipP i0, by rw [hc_skip i0]; exact hi0⟩, fun j => ?_⟩
        rw [hdot_split (rows j)]
        by_cases hjr : j.val < r
        · have hj := hdsol ⟨j.val, hjr⟩
          unfold f2Dot at hj
          dsimp only [rows'] at hj
          have hre : ∀ i ∈ List.finRange m',
              (xor (rows ⟨j.val, Nat.lt_succ_of_lt hjr⟩ (skipP i))
                   (rows ⟨j.val, Nat.lt_succ_of_lt hjr⟩ p && rowLast (skipP i)) && d i) =
              xor (rows j (skipP i) && d i) (rows j p && (rowLast (skipP i) && d i)) := by
            intro i _
            have hjeq : (⟨j.val, Nat.lt_succ_of_lt hjr⟩ : Fin (r + 1)) = j := Fin.ext rfl
            rw [hjeq]
            cases rows j (skipP i) <;> cases rows j p <;> cases rowLast (skipP i) <;> cases d i <;> rfl
          rw [xorFold_map_congr hre, xorFold_map_xor, xorFold_map_and_left] at hj
          change xor (rows j p && cP) _ = false
          rw [Bool.xor_comm]
          exact hj
        · have heq : j = lastIdx := Fin.ext (by have := j.isLt; dsimp only [lastIdx]; omega)
          rw [heq]
          change xor (rowLast p && cP) cP = false
          rw [hp, Bool.true_and, Bool.xor_self]

/-! ### Part 2: `𝔽₂^n` Vectors, Multilinear Polynomials & Bilinear Rank Bound -/

abbrev Vec2 (n : Nat) := Fin n → Bool

def vZero (n : Nat) : Vec2 n := fun _ => false
def vAdd {n : Nat} (x y : Vec2 n) : Vec2 n := fun i => xor (x i) (y i)

theorem vAdd_assoc {n : Nat} (x y z : Vec2 n) : vAdd (vAdd x y) z = vAdd x (vAdd y z) := by
  funext i; unfold vAdd; exact Bool.xor_assoc ..

theorem vAdd_self {n : Nat} (x : Vec2 n) : vAdd x x = vZero n := by
  funext i; unfold vAdd vZero; exact Bool.xor_self _

theorem vZero_add {n : Nat} (x : Vec2 n) : vAdd (vZero n) x = x := by
  funext i; unfold vAdd vZero; exact Bool.false_xor _

def consVec {n : Nat} (b : Bool) (v : Vec2 n) : Vec2 (n + 1) :=
  fun i => if h : i.val = 0 then b else v ⟨i.val - 1, by have := i.isLt; omega⟩

def tailVec {n : Nat} (v : Vec2 (n + 1)) : Vec2 n :=
  fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem consVec_eta {n : Nat} (v : Vec2 (n + 1)) :
    consVec (v ⟨0, Nat.zero_lt_succ n⟩) (tailVec v) = v := by
  funext i
  dsimp only [consVec, tailVec]
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext h0.symm
  · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext (show i.val - 1 + 1 = i.val by omega)

theorem consVec_inj {n : Nat} {b1 b2 : Bool} {v1 v2 : Vec2 n}
    (h : consVec b1 v1 = consVec b2 v2) : b1 = b2 ∧ v1 = v2 := by
  constructor
  · have h0 := congrFun h ⟨0, Nat.zero_lt_succ n⟩
    simp [consVec] at h0; exact h0
  · funext i
    have hi := congrFun h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    simp [consVec] at hi; exact hi

def allVecs : (n : Nat) → List (Vec2 n)
  | 0 => [vZero 0]
  | n + 1 => (allVecs n).map (consVec false) ++ (allVecs n).map (consVec true)

theorem allVecs_length (n : Nat) : (allVecs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allVecs, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem allVecs_mem (n : Nat) (v : Vec2 n) : v ∈ allVecs n := by
  induction n with
  | zero =>
    have h : v = vZero 0 := funext (fun i => absurd i.isLt (Nat.not_lt_zero _))
    rw [h]; simp [allVecs]
  | succ n ih =>
    rw [← consVec_eta v]
    simp only [allVecs, List.mem_append, List.mem_map]
    cases v ⟨0, Nat.zero_lt_succ n⟩
    · exact Or.inl ⟨tailVec v, ih (tailVec v), rfl⟩
    · exact Or.inr ⟨tailVec v, ih (tailVec v), rfl⟩

theorem allVecs_nodup (n : Nat) : (allVecs n).Nodup := by
  induction n with
  | zero => simp [allVecs]
  | succ n ih =>
    simp only [allVecs]
    rw [List.nodup_append]
    refine ⟨nodup_map_inj (fun _ _ h => (consVec_inj h).2) ih,
            nodup_map_inj (fun _ _ h => (consVec_inj h).2) ih, ?_⟩
    intro x hx1 y hy2 heq
    obtain ⟨v1, _, rfl⟩ := List.mem_map.mp hx1
    obtain ⟨v2, _, rfl⟩ := List.mem_map.mp hy2
    exact Bool.false_ne_true (consVec_inj heq).1

def vecEq {n : Nat} (x y : Vec2 n) : Bool :=
  (List.finRange n).all (fun i => x i == y i)

theorem vecEq_iff {n : Nat} (x y : Vec2 n) : vecEq x y = true ↔ x = y := by
  unfold vecEq
  rw [List.all_eq_true]
  constructor
  · intro h; funext i; exact beq_iff_eq.mp (h i (List.mem_finRange i))
  · intro h i _; subst h; exact beq_self_eq_true _

instance instDecEqVec2 (n : Nat) : DecidableEq (Vec2 n) := fun x y =>
  if h : vecEq x y = true then isTrue ((vecEq_iff x y).mp h)
  else isFalse (fun heq => h ((vecEq_iff x y).mpr heq))

def wt (n : Nat) (e : Vec2 n) : Nat :=
  (List.finRange n).countP (fun i => e i)

theorem wt_consVec (n : Nat) (b : Bool) (v : Vec2 n) :
    wt (n + 1) (consVec b v) = (if b then 1 else 0) + wt n v := by
  unfold wt
  rw [List.finRange_succ, List.countP_cons, List.countP_map]
  have h0 : consVec b v 0 = b := by simp [consVec]
  rw [h0]
  have h1 : (List.finRange n).countP ((fun i => consVec b v i) ∘ Fin.succ) =
      (List.finRange n).countP (fun i => v i) := by
    congr 1
  rw [h1]
  cases b <;> omega

def subMask (n : Nat) (e1 e2 : Vec2 n) : Bool :=
  (List.finRange n).all (fun i => !e1 i || e2 i)

def monEval (n : Nat) (e x : Vec2 n) : Bool :=
  subMask n e x

theorem subMask_iff {n : Nat} (e x : Vec2 n) :
    subMask n e x = true ↔ ∀ i : Fin n, e i = true → x i = true := by
  unfold subMask
  rw [List.all_eq_true]
  constructor
  · intro h i hei
    have hi := h i (List.mem_finRange i)
    rw [hei] at hi; simpa using hi
  · intro h i _
    cases hei : e i
    · rfl
    · simp [h i hei]

theorem subMask_refl (n : Nat) (e : Vec2 n) : subMask n e e = true :=
  (subMask_iff e e).mpr (fun _ h => h)

theorem wt_lt_of_subMask_ne {n : Nat} {e1 e2 : Vec2 n}
    (hsub : subMask n e1 e2 = true) (hne : e1 ≠ e2) : wt n e1 < wt n e2 := by
  have himp := (subMask_iff e1 e2).mp hsub
  have hex : ∃ i : Fin n, e1 i = false ∧ e2 i = true := by
    by_cases hall : ∀ i : Fin n, e2 i = true → e1 i = true
    · exfalso; apply hne; funext i
      cases h1 : e1 i <;> cases h2 : e2 i
      · rfl
      · exact absurd (hall i h2) (by rw [h1]; decide)
      · exact absurd (himp i h1) (by rw [h2]; decide)
      · rfl
    · have scan : ∀ (L : List (Fin n)), (∃ i ∈ L, e1 i = false ∧ e2 i = true) ∨
          (∀ i ∈ L, e2 i = true → e1 i = true) := by
        intro L
        induction L with
        | nil => right; intro _ h; simp at h
        | cons x xs ih =>
          cases h1 : e1 x <;> cases h2 : e2 x
          · cases ih with
            | inl h => exact Or.inl (let ⟨i, hi, hp⟩ := h; ⟨i, List.mem_cons_of_mem x hi, hp⟩)
            | inr h => right; intro i hi h2i; cases List.mem_cons.mp hi with
              | inl heq => subst heq; rw [h2] at h2i; exact absurd h2i Bool.false_ne_true
              | inr hmem => exact h i hmem h2i
          · exact Or.inl ⟨x, List.mem_cons_self .., h1, h2⟩
          · cases ih with
            | inl h => exact Or.inl (let ⟨i, hi, hp⟩ := h; ⟨i, List.mem_cons_of_mem x hi, hp⟩)
            | inr h => right; intro i hi h2i; cases List.mem_cons.mp hi with
              | inl heq => subst heq; exact h1
              | inr hmem => exact h i hmem h2i
          · cases ih with
            | inl h => exact Or.inl (let ⟨i, hi, hp⟩ := h; ⟨i, List.mem_cons_of_mem x hi, hp⟩)
            | inr h => right; intro i hi h2i; cases List.mem_cons.mp hi with
              | inl heq => subst heq; exact h1
              | inr hmem => exact h i hmem h2i
      cases scan (List.finRange n) with
      | inl h => exact let ⟨i, _, hp⟩ := h; ⟨i, hp⟩
      | inr h => exact absurd (fun i => h i (List.mem_finRange i)) hall
  obtain ⟨i0, hi01, hi02⟩ := hex
  have aux : ∀ (L : List (Fin n)),
      (∀ i ∈ L, e1 i = true → e2 i = true) →
      L.countP (fun i => e1 i) ≤ L.countP (fun i => e2 i) ∧
      (i0 ∈ L → L.countP (fun i => e1 i) < L.countP (fun i => e2 i)) := by
    intro L hL
    induction L with
    | nil => exact ⟨Nat.le_refl 0, fun h => by simp at h⟩
    | cons x xs ih =>
      have ⟨hle, hlt⟩ := ih (fun i hi => hL i (List.mem_cons_of_mem x hi))
      have hx := hL x (List.mem_cons_self ..)
      simp only [List.countP_cons]
      constructor
      · cases h1 : e1 x <;> cases h2 : e2 x
        · simp [hle]
        · simp; omega
        · exact absurd (hx h1) (by rw [h2]; decide)
        · simp [hle]
      · intro hmem
        cases List.mem_cons.mp hmem with
        | inl heq => subst heq; rw [hi01, hi02]; simp; omega
        | inr hmem' =>
          have hlt' := hlt hmem'
          cases h1 : e1 x <;> cases h2 : e2 x
          · simp [hlt']
          · simp; omega
          · exact absurd (hx h1) (by rw [h2]; decide)
          · simp; omega
  exact (aux (List.finRange n) (fun i _ => himp i)).2 (List.mem_finRange i0)

def monsLe (n d : Nat) : List (Vec2 n) :=
  (allVecs n).filter (fun e => decide (wt n e ≤ d))

def polyEval {n : Nat} (mons : List (Vec2 n)) (coeffs : Fin mons.length → Bool) (x : Vec2 n) : Bool :=
  xorFold ((List.finRange mons.length).map (fun j => coeffs j && monEval n (mons[j.val]'j.isLt) x))

/-- **MULTILINEAR POLYNOMIAL UNIQUENESS ON `𝔽₂^n`:** -/
theorem poly_eval_nonzero_of_coeff_nonzero {n : Nat} (mons : List (Vec2 n)) (hnd : mons.Nodup)
    (coeffs : Fin mons.length → Bool) (hnz : ∃ j : Fin mons.length, coeffs j = true) :
    ∃ x : Vec2 n, polyEval mons coeffs x = true := by
  have hmin : ∀ (k : Nat), (∃ j : Fin mons.length, coeffs j = true ∧ wt n (mons[j.val]'j.isLt) ≤ k) →
      ∃ j0 : Fin mons.length, coeffs j0 = true ∧
        ∀ j : Fin mons.length, coeffs j = true → wt n (mons[j0.val]'j0.isLt) ≤ wt n (mons[j.val]'j.isLt) := by
    intro k
    induction k with
    | zero =>
      intro ⟨j0, hj0, hwt0⟩
      exact ⟨j0, hj0, fun j _ => by omega⟩
    | succ k ih =>
      intro ⟨j1, hj1, hwt1⟩
      by_cases hex : ∃ j : Fin mons.length, coeffs j = true ∧ wt n (mons[j.val]'j.isLt) ≤ k
      · exact ih hex
      · refine ⟨j1, hj1, fun j hj => ?_⟩
        by_cases hle : wt n (mons[j.val]'j.isLt) ≤ k
        · exact absurd ⟨j, hj, hle⟩ hex
        · omega
  obtain ⟨j1, hj1⟩ := hnz
  obtain ⟨j0, hj0, hmin_j0⟩ := hmin (wt n (mons[j1.val]'j1.isLt)) ⟨j1, hj1, Nat.le_refl _⟩
  let e0 := mons[j0.val]'j0.isLt
  refine ⟨e0, ?_⟩
  unfold polyEval
  have hsingle : ∀ j ∈ List.finRange mons.length,
      (coeffs j && monEval n (mons[j.val]'j.isLt) e0) = (if j = j0 then true else false) := by
    intro j _
    by_cases hjj0 : j = j0
    · subst hjj0
      simp [hj0, monEval, subMask_refl, e0]
    · simp only [hjj0, ↓reduceIte]
      cases hcj : coeffs j
      · rfl
      · simp only [Bool.true_and]
        cases hsub : monEval n (mons[j.val]'j.isLt) e0
        · rfl
        · exfalso
          have hne : (mons[j.val]'j.isLt) ≠ e0 := fun heq =>
            hjj0 (Fin.ext (nodup_getElem_inj hnd j.isLt j0.isLt heq))
          have hlt := wt_lt_of_subMask_ne hsub hne
          have hle := hmin_j0 j hcj
          dsimp only [e0] at hlt
          omega
  rw [xorFold_map_congr hsingle, xorFold_single_eq (List.nodup_finRange _) (List.mem_finRange j0) true]

/-- Exact binomial expansion of a monomial on an XOR sum over `𝔽₂`. -/
theorem monEval_vAdd_expand (n : Nat) (e x y : Vec2 n) :
    monEval n e (vAdd x y) =
    xorFold ((allVecs n).map (fun s => subMask n s e && (monEval n s x && monEval n (vAdd e s) y))) := by
  induction n with
  | zero =>
    simp [monEval, subMask, allVecs, xorFold_cons, xorFold_nil]
  | succ n ih =>
    let e0 := e ⟨0, Nat.zero_lt_succ n⟩; let et := tailVec e
    let x0 := x ⟨0, Nat.zero_lt_succ n⟩; let xt := tailVec x
    let y0 := y ⟨0, Nat.zero_lt_succ n⟩; let yt := tailVec y
    have hmon_cons : ∀ (a b : Bool) (u v : Vec2 n),
        monEval (n + 1) (consVec a u) (consVec b v) = ((!a || b) && monEval n u v) := by
      intro a b u v
      unfold monEval subMask
      rw [List.finRange_succ, List.all_cons, List.all_map]
      have h0 : consVec a u 0 = a := by simp [consVec]
      have h1 : consVec b v 0 = b := by simp [consVec]
      rw [h0, h1]
      congr 1
    have hvAdd_cons : ∀ (a b : Bool) (u v : Vec2 n),
        vAdd (consVec a u) (consVec b v) = consVec (xor a b) (vAdd u v) := by
      intro a b u v; funext i
      dsimp only [vAdd, consVec]
      split <;> rfl
    rw [← consVec_eta e, ← consVec_eta x, ← consVec_eta y]
    change monEval (n + 1) (consVec e0 et) (vAdd (consVec x0 xt) (consVec y0 yt)) =
      xorFold ((allVecs (n + 1)).map (fun s =>
        subMask (n + 1) s (consVec e0 et) &&
        (monEval (n + 1) s (consVec x0 xt) &&
         monEval (n + 1) (vAdd (consVec e0 et) s) (consVec y0 yt))))
    rw [hvAdd_cons x0 y0 xt yt, hmon_cons e0 (xor x0 y0) et (vAdd xt yt)]
    simp only [allVecs, List.map_append, xorFold_append, List.map_map]
    have hterm : ∀ (b : Bool) (s : Vec2 n),
        (subMask (n + 1) (consVec b s) (consVec e0 et) &&
         (monEval (n + 1) (consVec b s) (consVec x0 xt) &&
          monEval (n + 1) (vAdd (consVec e0 et) (consVec b s)) (consVec y0 yt))) =
        (((!b || e0) && ((!b || x0) && (!(xor e0 b) || y0))) &&
         (subMask n s et && (monEval n s xt && monEval n (vAdd et s) yt))) := by
      intro b s
      rw [hvAdd_cons e0 b et s]
      have hsm : subMask (n + 1) (consVec b s) (consVec e0 et) = ((!b || e0) && subMask n s et) :=
        hmon_cons b e0 s et
      rw [hsm, hmon_cons b x0 s xt, hmon_cons (xor e0 b) y0 (vAdd et s) yt]
      cases b <;> cases e0 <;> cases x0 <;> cases y0 <;>
        cases subMask n s et <;> cases monEval n s xt <;> cases monEval n (vAdd et s) yt <;> rfl
    have hfalse := xorFold_map_congr (L := allVecs n) (fun s _ => hterm false s)
    have htrue := xorFold_map_congr (L := allVecs n) (fun s _ => hterm true s)
    simp only [Function.comp_def]
    rw [hfalse, htrue, xorFold_map_and_left, xorFold_map_and_left, ← ih et xt yt]
    cases e0 <;> cases x0 <;> cases y0 <;> cases monEval n et (vAdd xt yt) <;> rfl

theorem wt_add_vAdd_of_subMask {n : Nat} {s e : Vec2 n} (hsub : subMask n s e = true) :
    wt n s + wt n (vAdd e s) = wt n e := by
  have himp := (subMask_iff s e).mp hsub
  have aux : ∀ (L : List (Fin n)), (∀ i ∈ L, s i = true → e i = true) →
      L.countP (fun i => s i) + L.countP (fun i => xor (e i) (s i)) = L.countP (fun i => e i) := by
    intro L hL
    induction L with
    | nil => rfl
    | cons x xs ih =>
      have hx := hL x (List.mem_cons_self ..)
      have hxs := ih (fun i hi => hL i (List.mem_cons_of_mem x hi))
      simp only [List.countP_cons]
      cases hs : s x <;> cases he : e x
      · simp [hxs]
      · simp; omega
      · exact absurd (hx hs) (by rw [he]; decide)
      · simp; omega
  exact aux (List.finRange n) (fun i _ => himp i)

/-- **BILINEAR RANK BOUND FOR `P(u ⊕ w ⊕ v)` ON AN IDENTITY SUBMATRIX (`F ⊆ 𝔽₂^n`):** -/
theorem identity_submatrix_card_le_two_monsLe {n d : Nat}
    (coeffs : Fin (monsLe n d).length → Bool) (v : Vec2 n)
    (F : List (Vec2 n)) (hFnd : F.Nodup)
    (hdiag : ∀ u ∈ F, polyEval (monsLe n d) coeffs (vAdd (vAdd u u) v) = true)
    (hoff : ∀ u ∈ F, ∀ w ∈ F, u ≠ w → polyEval (monsLe n d) coeffs (vAdd (vAdd u w) v) = false) :
    F.length ≤ 2 * (monsLe n (d / 2)).length := by
  let M := monsLe n (d / 2)
  let R := M.length + M.length
  by_cases hle : F.length ≤ R
  · dsimp only [R, M] at hle; omega
  · exfalso
    have hlt : R < F.length := by omega
    let U : Fin R → Fin F.length → Bool := fun r j =>
      let u := F[j.val]'j.isLt
      if h : r.val < M.length then
        monEval n (M[r.val]'h) u
      else
        let t := M[r.val - M.length]'(by have := r.isLt; dsimp only [R] at this; omega)
        xorFold ((List.finRange (monsLe n d).length).map (fun idx =>
          let e := (monsLe n d)[idx.val]'idx.isLt
          let s := vAdd e t
          coeffs idx && (subMask n s e && (decide (d / 2 < wt n s) && monEval n s u))))
    let V : Fin R → Vec2 n → Bool := fun r w =>
      let wv := vAdd w v
      if h : r.val < M.length then
        let s := M[r.val]'h
        xorFold ((List.finRange (monsLe n d).length).map (fun idx =>
          let e := (monsLe n d)[idx.val]'idx.isLt
          coeffs idx && (subMask n s e && monEval n (vAdd e s) wv)))
      else
        monEval n (M[r.val - M.length]'(by have := r.isLt; dsimp only [R] at this; omega)) wv
    have hfactor : ∀ (j : Fin F.length) (w : Vec2 n),
        polyEval (monsLe n d) coeffs (vAdd (vAdd (F[j.val]'j.isLt) w) v) =
        xorFold ((List.finRange R).map (fun r => U r j && V r w)) := by
      intro j w
      let u := F[j.val]'j.isLt
      let wv := vAdd w v
      have huvw : vAdd (vAdd u w) v = vAdd u wv := vAdd_assoc u w v
      change polyEval (monsLe n d) coeffs (vAdd (vAdd u w) v) = _
      rw [huvw]
      unfold polyEval
      have hterm : ∀ idx : Fin (monsLe n d).length,
          (coeffs idx && monEval n ((monsLe n d)[idx.val]'idx.isLt) (vAdd u wv)) =
          xor (xorFold (M.map (fun s =>
                let e := (monsLe n d)[idx.val]'idx.isLt
                monEval n s u && (coeffs idx && (subMask n s e && monEval n (vAdd e s) wv)))))
              (xorFold (M.map (fun t =>
                let e := (monsLe n d)[idx.val]'idx.isLt
                let s := vAdd e t
                (coeffs idx && (subMask n s e && (decide (d / 2 < wt n s) && monEval n s u))) &&
                monEval n t wv))) := by
        intro idx
        let e := (monsLe n d)[idx.val]'idx.isLt
        have he_wt : wt n e ≤ d := by
          have hmem : e ∈ monsLe n d := List.getElem_mem idx.isLt
          exact of_decide_eq_true (List.mem_filter.mp hmem).2
        rw [monEval_vAdd_expand n e u wv, ← xorFold_map_and_left]
        let f : Vec2 n → Bool := fun s =>
          coeffs idx && (subMask n s e && (monEval n s u && monEval n (vAdd e s) wv))
        have hsplit_all : ∀ (L : List (Vec2 n)) (p : Vec2 n → Bool),
            xorFold (L.map f) =
            xor (xorFold ((L.filter p).map f)) (xorFold ((L.filter (fun s => !p s)).map f)) := by
          intro L p
          induction L with
          | nil => rfl
          | cons a as ih =>
            simp only [List.map_cons, List.filter_cons, xorFold_cons]
            cases hp : p a
            · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, List.map_cons, xorFold_cons, ih]
              cases f a <;> cases xorFold ((as.filter p).map f) <;>
                cases xorFold ((as.filter (fun s => !p s)).map f) <;> rfl
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, xorFold_cons, ih]
              cases f a <;> cases xorFold ((as.filter p).map f) <;>
                cases xorFold ((as.filter (fun s => !p s)).map f) <;> rfl
        change xorFold ((allVecs n).map f) = _
        rw [hsplit_all (allVecs n) (fun s => decide (wt n s ≤ d / 2))]
        congr 1
        · apply xorFold_map_congr
          intro s _
          dsimp only [f]
          cases coeffs idx <;> cases subMask n s e <;> cases monEval n s u <;> cases monEval n (vAdd e s) wv <;> rfl
        · have hfilt_mask : ∀ (L : List (Vec2 n)) (p g : Vec2 n → Bool),
              xorFold ((L.filter p).map g) = xorFold (L.map (fun s => p s && g s)) := by
            intro L p g
            induction L with
            | nil => rfl
            | cons a as ih =>
              simp only [List.filter_cons, List.map_cons, xorFold_cons]
              cases p a <;> simp [xorFold_cons, ih]
          rw [hfilt_mask]
          have hinv_xor : ∀ g : Vec2 n → Bool,
              xorFold ((allVecs n).map g) = xorFold ((allVecs n).map (fun t => g (vAdd e t))) := by
            intro g
            have hnd2 : ((allVecs n).map (vAdd e)).Nodup := nodup_map_inj (fun a b hab => by
              have := congrArg (vAdd e) hab
              rwa [← vAdd_assoc, ← vAdd_assoc, vAdd_self, vZero_add, vZero_add] at this) (allVecs_nodup n)
            have hiff2 : ∀ x, x ∈ allVecs n ↔ x ∈ (allVecs n).map (vAdd e) := fun x => by
              constructor
              · intro _
                exact List.mem_map.mpr ⟨vAdd e x, allVecs_mem n _, by
                  rw [← vAdd_assoc, vAdd_self, vZero_add]⟩
              · intro _; exact allVecs_mem n x
            rw [xorFold_perm _ _ (allVecs_nodup n) hnd2 hiff2 g, List.map_map]
            rfl
          rw [hinv_xor]
          change xorFold ((allVecs n).map (fun t => !decide (wt n (vAdd e t) ≤ d / 2) && f (vAdd e t))) =
            xorFold (((allVecs n).filter (fun t => decide (wt n t ≤ d / 2))).map _)
          rw [hfilt_mask (allVecs n) (fun t => decide (wt n t ≤ d / 2))]
          apply xorFold_map_congr
          intro t _
          have hees : vAdd e (vAdd e t) = t := by rw [← vAdd_assoc, vAdd_self, vZero_add]
          dsimp only [f]
          rw [hees]
          cases hsub : subMask n (vAdd e t) e
          · simp
          · have hsum := wt_add_vAdd_of_subMask hsub
            rw [hees] at hsum
            by_cases hbig : d / 2 < wt n (vAdd e t)
            · have ht_le : wt n t ≤ d / 2 := by omega
              have hnot_le : ¬ (wt n (vAdd e t) ≤ d / 2) := by omega
              dsimp only [e] at hbig
              simp only [decide_eq_true ht_le, decide_eq_false hnot_le, decide_eq_true hbig,
                         Bool.not_false, Bool.true_and]
              cases coeffs idx <;> cases monEval n (vAdd e t) u <;> cases monEval n t wv <;> rfl
            · have hle_s : wt n (vAdd e t) ≤ d / 2 := by omega
              dsimp only [e] at hbig
              simp only [decide_eq_true hle_s, decide_eq_false hbig, Bool.not_true,
                         Bool.false_and, Bool.and_false]
      rw [xorFold_map_congr (fun idx _ => hterm idx), xorFold_map_xor]
      have hfinR : ∀ (g : Fin R → Bool),
          xorFold ((List.finRange R).map g) =
          xor (xorFold ((List.finRange M.length).map (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩)))
              (xorFold ((List.finRange M.length).map (fun i => g ⟨M.length + i.val, Nat.add_lt_add_left i.isLt _⟩))) := by
        intro g
        have aux : ∀ (k : Nat) (hk : k ≤ M.length),
            xorFold ((List.finRange (M.length + k)).map (fun r => g ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.add_le_add_left hk _)⟩)) =
            xor (xorFold ((List.finRange M.length).map (fun i => g ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩)))
                (xorFold ((List.finRange k).map (fun i => g ⟨M.length + i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (Nat.add_le_add_left hk _)⟩))) := by
          intro k hk
          induction k with
          | zero =>
            simp only [Nat.add_zero, List.finRange_zero, List.map_nil, xorFold_nil, Bool.xor_false]
          | succ k ihk =>
            have hidx_eq : M.length + (k + 1) = (M.length + k) + 1 := by omega
            have hstep : ∀ (a b : Nat) (hab : a = b) (h : Fin a → Bool) (h' : Fin b → Bool),
                (∀ (x : Fin a), h x = h' ⟨x.val, hab ▸ x.isLt⟩) →
                xorFold ((List.finRange a).map h) = xorFold ((List.finRange b).map h') := by
              intro a b hab; subst hab; intro h h' heq
              exact xorFold_map_congr (fun x _ => heq x)
            rw [hstep _ _ hidx_eq _ (fun r => g ⟨r.val, by have := r.isLt; omega⟩) (fun _ => rfl)]
            rw [List.finRange_succ_last, List.map_append, List.map_singleton,
                xorFold_append, xorFold_cons, xorFold_nil, Bool.xor_false, List.map_map]
            change xor (xorFold ((List.finRange (M.length + k)).map (fun r => g ⟨r.val, _⟩))) _ = _
            rw [ihk (Nat.le_of_succ_le hk)]
            rw [List.finRange_succ_last, List.map_append, List.map_singleton, xorFold_append,
                xorFold_cons, xorFold_nil, Bool.xor_false, List.map_map, Bool.xor_assoc]
            rfl
        exact aux M.length (Nat.le_refl M.length)
      rw [hfinR]
      have hmap_fin : ∀ {α : Type} (L : List α) (φ : α → Bool),
          L.map φ = (List.finRange L.length).map (fun i => φ (L[i.val]'i.isLt)) := by
        intro α L φ
        induction L with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.length_cons, List.finRange_succ, List.map_cons, List.map_map]
          congr 1
      congr 1
      · rw [xorFold_swap, hmap_fin M]
        apply xorFold_map_congr
        intro i _
        dsimp only [U, V]
        simp only [i.isLt, ↓reduceDIte, xorFold_map_and_left]
        rfl
      · rw [xorFold_swap, hmap_fin M]
        apply xorFold_map_congr
        intro i _
        dsimp only [U, V]
        have hnot : ¬ (M.length + i.val < M.length) := by omega
        simp only [hnot, ↓reduceDIte]
        have hsub : M.length + i.val - M.length = i.val := Nat.add_sub_cancel_left _ _
        simp only [hsub, xorFold_map_and_right]
        rfl
    obtain ⟨c, ⟨j0, hj0⟩, hcU⟩ := f2_homogeneous_nontrivial_sol R F.length hlt U
    let w0 := F[j0.val]'j0.isLt
    have hway1 : xorFold ((List.finRange F.length).map (fun j =>
        c j && polyEval (monsLe n d) coeffs (vAdd (vAdd (F[j.val]'j.isLt) w0) v))) = true := by
      have hsingle : ∀ j ∈ List.finRange F.length,
          (c j && polyEval (monsLe n d) coeffs (vAdd (vAdd (F[j.val]'j.isLt) w0) v)) =
          (if j = j0 then true else false) := by
        intro j _
        by_cases hjj0 : j = j0
        · subst hjj0
          simp only [↓reduceIte, hj0, Bool.true_and]
          exact hdiag w0 (List.getElem_mem j.isLt)
        · simp only [hjj0, ↓reduceIte]
          have hne : (F[j.val]'j.isLt) ≠ w0 := fun heq =>
            hjj0 (Fin.ext (nodup_getElem_inj hFnd j.isLt j0.isLt heq))
          rw [hoff _ (List.getElem_mem j.isLt) w0 (List.getElem_mem j0.isLt) hne, Bool.and_false]
      rw [xorFold_map_congr hsingle, xorFold_single_eq (List.nodup_finRange _) (List.mem_finRange j0) true]
    have hway2 : xorFold ((List.finRange F.length).map (fun j =>
        c j && polyEval (monsLe n d) coeffs (vAdd (vAdd (F[j.val]'j.isLt) w0) v))) = false := by
      have hre : ∀ j ∈ List.finRange F.length,
          (c j && polyEval (monsLe n d) coeffs (vAdd (vAdd (F[j.val]'j.isLt) w0) v)) =
          xorFold ((List.finRange R).map (fun r => (U r j && c j) && V r w0)) := by
        intro j _
        rw [hfactor j w0, ← xorFold_map_and_left]
        apply xorFold_map_congr
        intro r _
        cases c j <;> cases U r j <;> cases V r w0 <;> rfl
      rw [xorFold_map_congr hre, xorFold_swap]
      have hall0 : ∀ r ∈ List.finRange R,
          xorFold ((List.finRange F.length).map (fun j => (U r j && c j) && V r w0)) = false := by
        intro r _
        rw [xorFold_map_and_right]
        have hr0 : xorFold ((List.finRange F.length).map (fun j => U r j && c j)) = false := hcU r
        rw [hr0, Bool.false_and]
      rw [xorFold_map_congr hall0, xorFold_map_false]
    rw [hway2] at hway1
    exact Bool.false_ne_true hway1

/-! ### Part 3: Exact 2-Adic Decomposition of `(ℤ/4ℤ)^n` & Croot–Lev–Pach Binomial Theorem -/

abbrev Z4Vec (n : Nat) := Vec2 n × Vec2 n

def z4Add {n : Nat} (x y : Z4Vec n) : Z4Vec n :=
  (fun i => xor (x.1 i) (y.1 i),
   fun i => xor (xor (x.2 i) (y.2 i)) (x.1 i && y.1 i))

def z4Double {n : Nat} (y : Z4Vec n) : Z4Vec n :=
  (vZero n, y.1)

theorem z4Double_eq_add_self {n : Nat} (y : Z4Vec n) : z4Double y = z4Add y y := by
  apply Prod.ext
  · funext i; simp [z4Double, z4Add, vZero]
  · funext i; simp [z4Double, z4Add]

/-- **EXACT 2-ADIC 3-AP CHARACTERIZATION IN `(ℤ/4ℤ)^n`:** -/
theorem z4_three_ap_iff {n : Nat} (x y z : Z4Vec n) :
    z4Add x z = z4Double y ↔ (x.1 = z.1 ∧ vAdd (vAdd x.2 z.2) x.1 = y.1) := by
  constructor
  · intro h
    have h1 : ∀ i, xor (x.1 i) (z.1 i) = false := fun i => congrFun (congrArg Prod.fst h) i
    have h2 : ∀ i, xor (xor (x.2 i) (z.2 i)) (x.1 i && z.1 i) = y.1 i :=
      fun i => congrFun (congrArg Prod.snd h) i
    have hxz : x.1 = z.1 := by
      funext i; have hi := h1 i
      cases hx : x.1 i <;> cases hz : z.1 i <;> simp_all
    refine ⟨hxz, ?_⟩
    funext i
    have hi := h2 i
    rw [← hxz] at hi
    unfold vAdd
    simpa [Bool.and_self] using hi
  · rintro ⟨hxz, hy⟩
    apply Prod.ext
    · funext i; dsimp only [z4Add, z4Double, vZero]; rw [hxz]; simp
    · funext i
      have hi := congrFun hy i
      unfold vAdd at hi
      dsimp only [z4Add, z4Double]
      have hxzi : x.1 i = z.1 i := congrFun hxz i
      rw [← hxzi, Bool.and_self]
      exact hi

def Is3APFreeZ4 {n : Nat} (A : List (Z4Vec n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, z4Add x z = z4Double y → x = z

/-- Exact symmetry `M(n, n - d - 1) = 2^n - M(n, d)` for `d < n`. -/
theorem monsLe_complement_sum (n d : Nat) (hd : d < n) :
    (monsLe n d).length + (monsLe n (n - d - 1)).length = 2 ^ n := by
  have hwt_not : ∀ e : Vec2 n, wt n (fun i => !e i) + wt n e = n := by
    intro e
    have aux : ∀ (L : List (Fin n)),
        L.countP (fun i => !e i) + L.countP (fun i => e i) = L.length := by
      intro L
      induction L with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.countP_cons, List.length_cons]
        cases e x <;> simp <;> omega
    have h := aux (List.finRange n)
    rwa [List.length_finRange] at h
  have hpart : ∀ {α : Type} (L : List α) (p : α → Bool),
      (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
    intro α L p
    induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p x <;> simp <;> omega
  have h1 := hpart (allVecs n) (fun e => decide (wt n e ≤ d))
  rw [allVecs_length n] at h1
  let flip : Vec2 n → Vec2 n := fun e i => !e i
  have hflip_inv : ∀ e, flip (flip e) = e := fun e => funext (fun i => Bool.not_not (e i))
  have hflip_inj : ∀ e1 e2, flip e1 = flip e2 → e1 = e2 := fun e1 e2 h => by
    rw [← hflip_inv e1, ← hflip_inv e2, h]
  have hlen_perm : ∀ {α : Type} [DecidableEq α] (L1 L2 : List α),
      L1.Nodup → L2.Nodup → (∀ x, x ∈ L1 ↔ x ∈ L2) → L1.length = L2.length := by
    intro α _ L1
    induction L1 with
    | nil =>
      intro L2 _ _ hiff
      cases L2 with
      | nil => rfl
      | cons y _ => exact absurd ((hiff y).mpr (List.mem_cons_self ..)) (by simp)
    | cons a as iha =>
      intro L2 hnd1 hnd2 hiff
      have hnd1' := List.nodup_cons.mp hnd1
      have ha2 : a ∈ L2 := (hiff a).mp (List.mem_cons_self ..)
      let L2' := L2.erase a
      have hiff' : ∀ x, x ∈ as ↔ x ∈ L2' := fun x => by
        constructor
        · intro hx
          have hne : x ≠ a := fun heq => hnd1'.1 (heq ▸ hx)
          exact (List.mem_erase_of_ne hne).mpr ((hiff x).mp (List.mem_cons_of_mem a hx))
        · intro hx
          have hne : x ≠ a := fun heq => by
            subst heq; exact (List.Nodup.mem_erase_iff hnd2).mp hx |>.1 rfl
          cases List.mem_cons.mp ((hiff x).mpr (List.mem_of_mem_erase hx)) with
          | inl he => exact absurd he hne
          | inr hm => exact hm
      have hlen2 : L2.length = L2'.length + 1 := by
        have hpos : 0 < L2.length := List.length_pos_of_mem ha2
        have := List.length_erase_of_mem ha2
        dsimp only [L2']; omega
      simp only [List.length_cons, hlen2, iha L2' hnd1'.2 (hnd2.erase a) hiff']
  have hcomp_eq : ((allVecs n).filter (fun e => !decide (wt n e ≤ d))).length =
      (monsLe n (n - d - 1)).length := by
    have hmap_len : (((allVecs n).filter (fun e => !decide (wt n e ≤ d))).map flip).length =
        ((allVecs n).filter (fun e => !decide (wt n e ≤ d))).length := List.length_map _
    rw [← hmap_len]
    apply hlen_perm
    · exact nodup_map_inj hflip_inj ((allVecs_nodup n).filter _)
    · exact (allVecs_nodup n).filter _
    · intro x
      simp only [monsLe, List.mem_map, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
                 decide_eq_true_eq]
      constructor
      · rintro ⟨e, ⟨_, hgt⟩, rfl⟩
        refine ⟨allVecs_mem n _, ?_⟩
        have hsum : wt n (flip e) + wt n e = n := hwt_not e
        omega
      · rintro ⟨_, hle⟩
        refine ⟨flip x, ⟨allVecs_mem n _, ?_⟩, hflip_inv x⟩
        have hsum : wt n (flip x) + wt n x = n := hwt_not x
        omega
  unfold monsLe at hcomp_eq ⊢
  omega

/-- **CROWN THEOREM 2A — CROOT–LEV–PACH (2017, *ANNALS OF MATHEMATICS*) EXACT BINOMIAL BOUND:**
    For EVERY `n : Nat` and EVERY `Nodup` 3-AP-free subset `A ⊆ (ℤ/4ℤ)^n`:
      `|A| ≤ 3 · 2^n · #{e ∈ 𝔽₂^n : wt(e) ≤ n/3}`! -/
theorem croot_lev_pach_z4_binomial (n : Nat) (A : List (Z4Vec n))
    (hnd : A.Nodup) (hfree : Is3APFreeZ4 A) :
    A.length ≤ 3 * 2 ^ n * (monsLe n (n / 3)).length := by
  by_cases hn0 : n = 0
  · subst hn0
    have hA1 : A.length ≤ 1 := by
      cases A with
      | nil => simp
      | cons a as =>
        cases as with
        | nil => simp
        | cons b bs =>
          exfalso
          have hnd' := List.nodup_cons.mp hnd
          have hab : a = b := by
            apply Prod.ext <;> funext i <;> exact absurd i.isLt (Nat.not_lt_zero _)
          exact hnd'.1 (hab ▸ List.mem_cons_self ..)
    have hM0 : (monsLe 0 0).length = 1 := by decide
    rw [hM0]; omega
  · let d : Nat := 2 * n / 3
    have hd_lt : d < n := by dsimp only [d]; omega
    have hd2_le : d / 2 ≤ n / 3 := by dsimp only [d]; omega
    have hcomp_le : n - d - 1 ≤ n / 3 := by dsimp only [d]; omega
    let inS : Vec2 n → Bool := fun v => A.any (fun a => a.1 == v)
    let isGood : Vec2 n → Prop := fun v =>
      inS v = true ∧ ∃ coeffs : Fin (monsLe n d).length → Bool,
        (∀ z : Vec2 n, inS z = false → polyEval (monsLe n d) coeffs z = false) ∧
        polyEval (monsLe n d) coeffs v = true
    letI : DecidablePred isGood := fun v => Classical.propDecidable (isGood v)
    let Sgood : List (Vec2 n) := (allVecs n).filter (fun v => decide (isGood v))
    let Sbad : List (Vec2 n) := (allVecs n).filter (fun v => inS v && !decide (isGood v))
    have hSbad_le : Sbad.length ≤ (monsLe n (n - d - 1)).length := by
      by_cases hle : Sbad.length ≤ (monsLe n (n - d - 1)).length
      · exact hle
      · exfalso
        let compT : List (Vec2 n) := (allVecs n).filter (fun v => !(inS v && !decide (isGood v)))
        have hsum_len : Sbad.length + compT.length = 2 ^ n := by
          have aux : ∀ (L : List (Vec2 n)) (p : Vec2 n → Bool),
              (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
            intro L p
            induction L with
            | nil => rfl
            | cons x xs ih =>
              simp only [List.filter_cons, List.length_cons]
              cases p x <;> simp <;> omega
          have h := aux (allVecs n) (fun v => inS v && !decide (isGood v))
          rwa [allVecs_length n] at h
        have hcomp_sum := monsLe_complement_sum n d hd_lt
        have hlt_eqs : compT.length < (monsLe n d).length := by omega
        let rows : Fin compT.length → Fin (monsLe n d).length → Bool := fun j idx =>
          monEval n ((monsLe n d)[idx.val]'idx.isLt) (compT[j.val]'j.isLt)
        obtain ⟨coeffs, hnz, hsol⟩ := f2_homogeneous_nontrivial_sol compT.length (monsLe n d).length hlt_eqs rows
        obtain ⟨v0, hv0⟩ := poly_eval_nonzero_of_coeff_nonzero (monsLe n d) ((allVecs_nodup n).filter _) coeffs hnz
        have hvan : ∀ z ∈ compT, polyEval (monsLe n d) coeffs z = false := by
          intro z hz
          obtain ⟨j, hj⟩ := List.getElem_of_mem hz
          have h0 := hsol ⟨j, hj.1⟩
          unfold f2Dot at h0
          unfold polyEval
          rw [← h0]
          apply xorFold_map_congr
          intro idx _
          dsimp only [rows]
          rw [hj.2, Bool.and_comm]
        have hv0_not_comp : v0 ∉ compT := fun hmem => by
          have := hvan v0 hmem; rw [hv0] at this; exact Bool.noConfusion this
        have hv0_bad : inS v0 = true ∧ ¬ isGood v0 := by
          have hnot : (inS v0 && !decide (isGood v0)) = true := by
            cases hb : (inS v0 && !decide (isGood v0))
            · exfalso; apply hv0_not_comp
              exact List.mem_filter.mpr ⟨allVecs_mem n v0, by simp [hb]⟩
            · rfl
          have h1 := Bool.and_eq_true_iff.mp hnot
          have h2 : decide (isGood v0) = false := by
            cases hdec : decide (isGood v0)
            · rfl
            · rw [hdec] at h1; exact Bool.noConfusion h1.2
          exact ⟨h1.1, of_decide_eq_false h2⟩
        apply hv0_bad.2
        refine ⟨hv0_bad.1, coeffs, ?_, hv0⟩
        intro z hzn
        apply hvan z
        exact List.mem_filter.mpr ⟨allVecs_mem n z, by simp [hzn]⟩
    let fiber (v : Vec2 n) : List (Vec2 n) := (A.filter (fun a => a.1 == v)).map Prod.snd
    have hfiber_nodup : ∀ v : Vec2 n, (fiber v).Nodup := by
      intro v
      have aux : ∀ (L : List (Z4Vec n)), L.Nodup → (∀ a ∈ L, a.1 = v) → (L.map Prod.snd).Nodup := by
        intro L hL hLv
        induction L with
        | nil => simp
        | cons x xs ih =>
          have hL' := List.nodup_cons.mp hL
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hL'.2 (fun a ha => hLv a (List.mem_cons_of_mem x ha))⟩
          intro hmem
          obtain ⟨y, hy, hy2⟩ := List.mem_map.mp hmem
          have hxy : x = y := Prod.ext ((hLv x (List.mem_cons_self ..)).trans (hLv y (List.mem_cons_of_mem x hy)).symm) hy2.symm
          exact hL'.1 (hxy ▸ hy)
      exact aux _ (hnd.filter _) (fun a ha => beq_iff_eq.mp (List.mem_filter.mp ha).2)
    have hfiber_good_le : ∀ v ∈ Sgood, (fiber v).length ≤ 2 * (monsLe n (d / 2)).length := by
      intro v hv
      have hgood : isGood v := of_decide_eq_true (List.mem_filter.mp hv).2
      obtain ⟨_, coeffs, hvan, hpos⟩ := hgood
      apply identity_submatrix_card_le_two_monsLe coeffs v (fiber v) (hfiber_nodup v)
      · intro u _
        rw [vAdd_self, vZero_add]
        exact hpos
      · intro u hu w hw hne
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
        have haA : a ∈ A := (List.mem_filter.mp ha).1
        have ha1 : a.1 = v := beq_iff_eq.mp (List.mem_filter.mp ha).2
        have hbA : b ∈ A := (List.mem_filter.mp hb).1
        have hb1 : b.1 = v := beq_iff_eq.mp (List.mem_filter.mp hb).2
        apply hvan
        cases hchk : inS (vAdd (vAdd a.2 b.2) v)
        · rfl
        · exfalso
          obtain ⟨y, hyA, hy1⟩ := List.any_eq_true.mp hchk
          have hy1' : y.1 = vAdd (vAdd a.2 b.2) v := beq_iff_eq.mp hy1
          have hap : z4Add a b = z4Double y := (z4_three_ap_iff a y b).mpr ⟨ha1.trans hb1.symm, by
            rw [ha1, hy1']⟩
          have hab : a = b := hfree a haA y hyA b hbA hap
          exact hne (congrArg Prod.snd hab)
    have hfiber_triv : ∀ v : Vec2 n, (fiber v).length ≤ 2 ^ n := by
      intro v
      have hsub_len : ∀ {α : Type} [DecidableEq α] (L1 L2 : List α),
          L1.Nodup → (∀ x ∈ L1, x ∈ L2) → L1.length ≤ L2.length := by
        intro α _ L1
        induction L1 with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons x xs ih =>
          intro L2 hnd1 hsub
          have hnd1' := List.nodup_cons.mp hnd1
          have hx2 : x ∈ L2 := hsub x (List.mem_cons_self ..)
          have hsub' : ∀ y ∈ xs, y ∈ L2.erase x := fun y hy => by
            have hne : y ≠ x := fun heq => hnd1'.1 (heq ▸ hy)
            exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem x hy))
          have hle := ih (L2.erase x) hnd1'.2 hsub'
          have hpos : 0 < L2.length := List.length_pos_of_mem hx2
          have hlen2 := List.length_erase_of_mem hx2
          simp only [List.length_cons]; omega
      rw [← allVecs_length n]
      exact hsub_len (fiber v) (allVecs n) (hfiber_nodup v) (fun u _ => allVecs_mem n u)
    have hsum_fibers : ((allVecs n).map (fun v => (fiber v).length)).sum = A.length := by
      have aux : ∀ (Vs : List (Vec2 n)) (L : List (Z4Vec n)),
          Vs.Nodup → (∀ a ∈ L, a.1 ∈ Vs) →
          (Vs.map (fun v => (L.filter (fun a => a.1 == v)).length)).sum = L.length := by
        intro Vs L hVnd hmem
        induction L with
        | nil =>
          have h0 : ∀ (M : List (Vec2 n)), (M.map (fun _ => 0)).sum = 0 := by
            intro M; induction M with | nil => rfl | cons _ ms ihm => simp [ihm]
          simpa using h0 Vs
        | cons a as ih =>
          have hmem_as : ∀ x ∈ as, x.1 ∈ Vs := fun x hx => hmem x (List.mem_cons_of_mem a hx)
          have haV : a.1 ∈ Vs := hmem a (List.mem_cons_self ..)
          have hstep : ∀ (M : List (Vec2 n)), M.Nodup →
              (M.map (fun v => ((a :: as).filter (fun x => x.1 == v)).length)).sum =
              (if a.1 ∈ M then 1 else 0) + (M.map (fun v => (as.filter (fun x => x.1 == v)).length)).sum := by
            intro M hMnd
            induction M with
            | nil => simp
            | cons v vs ihv =>
              have hMnd' := List.nodup_cons.mp hMnd
              rw [List.map_cons, List.sum_cons, ihv hMnd'.2, List.filter_cons,
                  List.map_cons, List.sum_cons]
              by_cases hav : a.1 = v
              · subst hav
                have hnot : a.1 ∉ vs := hMnd'.1
                simp [hnot]; omega
              · have hbeq : (a.1 == v) = false := beq_eq_false_iff_ne.mpr hav
                simp only [hbeq, Bool.false_eq_true, List.mem_cons, hav, false_or, ↓reduceIte]
                omega
          rw [hstep Vs hVnd, ih hmem_as]
          simp [haV]; omega
      have hcongr : (allVecs n).map (fun v => (fiber v).length) =
          (allVecs n).map (fun v => (A.filter (fun a => a.1 == v)).length) :=
        List.map_congr_left (fun v _ => List.length_map _)
      rw [hcongr]
      exact aux (allVecs n) A (allVecs_nodup n) (fun a _ => allVecs_mem n a.1)
    have hsum_bound : ∀ (B1 B2 : Nat) (Vs : List (Vec2 n)),
        (∀ v ∈ Vs, isGood v → (fiber v).length ≤ B1) →
        (∀ v ∈ Vs, (fiber v).length ≤ B2) →
        (Vs.map (fun v => (fiber v).length)).sum ≤
          (Vs.filter (fun v => decide (isGood v))).length * B1 +
          (Vs.filter (fun v => inS v && !decide (isGood v))).length * B2 := by
      intro B1 B2 Vs hgoodB htrivB
      induction Vs with
      | nil => simp
      | cons v vs ih =>
        have hih := ih (fun u hu => hgoodB u (List.mem_cons_of_mem v hu))
                       (fun u hu => htrivB u (List.mem_cons_of_mem v hu))
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases hg : isGood v
        · have hfg := hgoodB v (List.mem_cons_self ..) hg
          simp only [decide_eq_true hg, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                     List.length_cons, Nat.succ_mul]
          omega
        · by_cases hs : inS v = true
          · have hft := htrivB v (List.mem_cons_self ..)
            simp only [decide_eq_false hg, hs, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
                       List.length_cons, Nat.succ_mul]
            omega
          · have h0 : (fiber v).length = 0 := by
              rw [List.length_eq_zero_iff]
              unfold fiber
              have hemp : A.filter (fun a => a.1 == v) = [] := by
                apply List.filter_eq_nil_iff.mpr
                intro a ha
                cases hbv : (a.1 == v)
                · simp
                · exfalso
                  exact hs (List.any_eq_true.mpr ⟨a, ha, hbv⟩)
              rw [hemp]; rfl
            have hsf : inS v = false := Bool.eq_false_iff.mpr hs
            simp only [decide_eq_false hg, hsf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h0]
            omega
    have hmain := hsum_bound (2 * (monsLe n (d / 2)).length) (2 ^ n) (allVecs n)
      (fun v hv hg => hfiber_good_le v (List.mem_filter.mpr ⟨hv, decide_eq_true hg⟩))
      (fun v _ => hfiber_triv v)
    rw [hsum_fibers] at hmain
    have hSgood_le : Sgood.length ≤ 2 ^ n := by
      rw [← allVecs_length n]; exact List.length_filter_le ..
    have hmons_mono : ∀ r1 r2 : Nat, r1 ≤ r2 → (monsLe n r1).length ≤ (monsLe n r2).length := by
      intro r1 r2 h12
      have aux : ∀ (L : List (Vec2 n)),
          (L.filter (fun e => decide (wt n e ≤ r1))).length ≤
          (L.filter (fun e => decide (wt n e ≤ r2))).length := by
        intro L
        induction L with
        | nil => simp
        | cons x xs ih =>
          simp only [List.filter_cons]
          by_cases hx1 : wt n x ≤ r1
          · have hx2 : wt n x ≤ r2 := Nat.le_trans hx1 h12
            simp [hx1, hx2]; omega
          · by_cases hx2 : wt n x ≤ r2
            · simp [hx1, hx2]; omega
            · simp [hx1, hx2]; exact ih
      exact aux (allVecs n)
    have hM1 : (monsLe n (d / 2)).length ≤ (monsLe n (n / 3)).length := hmons_mono _ _ hd2_le
    have hM2 : (monsLe n (n - d - 1)).length ≤ (monsLe n (n / 3)).length := hmons_mono _ _ hcomp_le
    have hterm1 : Sgood.length * (2 * (monsLe n (d / 2)).length) ≤
        2 ^ n * (2 * (monsLe n (n / 3)).length) :=
      Nat.mul_le_mul hSgood_le (Nat.mul_le_mul_left 2 hM1)
    have hterm2 : Sbad.length * 2 ^ n ≤ (monsLe n (n / 3)).length * 2 ^ n :=
      Nat.mul_le_mul_right (2 ^ n) (Nat.le_trans hSbad_le hM2)
    have hcomb : 2 ^ n * (2 * (monsLe n (n / 3)).length) + (monsLe n (n / 3)).length * 2 ^ n =
        3 * 2 ^ n * (monsLe n (n / 3)).length := by
      have h1 : 2 ^ n * (2 * (monsLe n (n / 3)).length) = 2 * (2 ^ n * (monsLe n (n / 3)).length) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]
      have h2 : (monsLe n (n / 3)).length * 2 ^ n = 2 ^ n * (monsLe n (n / 3)).length := Nat.mul_comm ..
      rw [h1, h2]
      have h3 : 3 * 2 ^ n * (monsLe n (n / 3)).length = 3 * (2 ^ n * (monsLe n (n / 3)).length) := Nat.mul_assoc ..
      rw [h3]; omega
    change A.length ≤ Sgood.length * (2 * (monsLe n (d / 2)).length) + Sbad.length * 2 ^ n at hmain
    omega

/-! ### Part 4: Pure-Integer Chernoff Bound & Exact Exponential Decay `|A|³ ≤ 27 · 54^n` -/

theorem sum_pow2_complement_wt_eq_pow3 (n : Nat) :
    ((allVecs n).map (fun e => 2 ^ (n - wt n e))).sum = 3 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [allVecs, List.map_append, List.sum_append, List.map_map]
    have h0 : ∀ v ∈ allVecs n, 2 ^ (n + 1 - wt (n + 1) (consVec false v)) = 2 * 2 ^ (n - wt n v) := by
      intro v _
      rw [wt_consVec n false v]
      have hwt_le : wt n v ≤ n := by
        unfold wt; have := List.countP_le_length (p := fun i => v i) (l := List.finRange n)
        rwa [List.length_finRange] at this
      have hsub : n + 1 - (0 + wt n v) = (n - wt n v) + 1 := by omega
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsub, Nat.pow_succ, Nat.mul_comm]
    have h1 : ∀ v ∈ allVecs n, 2 ^ (n + 1 - wt (n + 1) (consVec true v)) = 2 ^ (n - wt n v) := by
      intro v _
      rw [wt_consVec n true v]
      simp only [↓reduceIte]
      congr 1; omega
    have hmap_mul : ∀ (L : List (Vec2 n)) (f : Vec2 n → Nat),
        (L.map (fun v => 2 * f v)).sum = 2 * (L.map f).sum := by
      intro L f
      induction L with
      | nil => simp
      | cons x xs ihl => simp [ihl, Nat.mul_add]
    have hl : (allVecs n).map (fun v => 2 ^ (n + 1 - wt (n + 1) (consVec false v))) =
        (allVecs n).map (fun v => 2 * 2 ^ (n - wt n v)) := List.map_congr_left h0
    have hr : (allVecs n).map (fun v => 2 ^ (n + 1 - wt (n + 1) (consVec true v))) =
        (allVecs n).map (fun v => 2 ^ (n - wt n v)) := List.map_congr_left h1
    change ((allVecs n).map (fun v => 2 ^ (n + 1 - wt (n + 1) (consVec false v)))).sum +
           ((allVecs n).map (fun v => 2 ^ (n + 1 - wt (n + 1) (consVec true v)))).sum = 3 ^ (n + 1)
    rw [hl, hr, hmap_mul, ih, Nat.pow_succ]
    omega

theorem monsLe_third_cube_bound (n : Nat) :
    (monsLe n (n / 3)).length ^ 3 * 4 ^ n ≤ 27 ^ n := by
  have hwt_le : ∀ e : Vec2 n, wt n e ≤ n := fun e => by
    unfold wt; have := List.countP_le_length (p := fun i => e i) (l := List.finRange n)
    rwa [List.length_finRange] at this
  have hsum_ge : ∀ (L : List (Vec2 n)),
      (∀ e ∈ L, wt n e ≤ n / 3) →
      L.length ^ 3 * 4 ^ n ≤ (L.map (fun e => 2 ^ (n - wt n e))).sum ^ 3 := by
    intro L hL
    have htriple : ∀ (A B C : List (Vec2 n)),
        (∀ e ∈ A, wt n e ≤ n / 3) → (∀ e ∈ B, wt n e ≤ n / 3) → (∀ e ∈ C, wt n e ≤ n / 3) →
        A.length * B.length * C.length * 4 ^ n ≤
        (A.map (fun e => 2 ^ (n - wt n e))).sum *
        (B.map (fun e => 2 ^ (n - wt n e))).sum *
        (C.map (fun e => 2 ^ (n - wt n e))).sum := by
      intro A
      induction A with
      | nil => intro B C _ _ _; simp
      | cons a as iha =>
        intro B C hA hB hC
        have ha := hA a (List.mem_cons_self ..)
        have h1 := iha B C (fun e he => hA e (List.mem_cons_of_mem a he)) hB hC
        have hstepB : ∀ (B' C' : List (Vec2 n)),
            (∀ e ∈ B', wt n e ≤ n / 3) → (∀ e ∈ C', wt n e ≤ n / 3) →
            B'.length * C'.length * 4 ^ n ≤
            2 ^ (n - wt n a) *
            (B'.map (fun e => 2 ^ (n - wt n e))).sum *
            (C'.map (fun e => 2 ^ (n - wt n e))).sum := by
          intro B'
          induction B' with
          | nil => intro C' _ _; simp
          | cons b bs ihb =>
            intro C' hB' hC'
            have hb := hB' b (List.mem_cons_self ..)
            have hb_rest := ihb C' (fun e he => hB' e (List.mem_cons_of_mem b he)) hC'
            have hstepC : ∀ (C'' : List (Vec2 n)),
                (∀ e ∈ C'', wt n e ≤ n / 3) →
                C''.length * 4 ^ n ≤
                2 ^ (n - wt n a) * 2 ^ (n - wt n b) * (C''.map (fun e => 2 ^ (n - wt n e))).sum := by
              intro C''
              induction C'' with
              | nil => intro _; simp
              | cons c cs ihc =>
                intro hC''
                have hc := hC'' c (List.mem_cons_self ..)
                have hc_rest := ihc (fun e he => hC'' e (List.mem_cons_of_mem c he))
                have hpoint : 4 ^ n ≤ 2 ^ (n - wt n a) * 2 ^ (n - wt n b) * 2 ^ (n - wt n c) := by
                  rw [← Nat.pow_add, ← Nat.pow_add, show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
                  have hexp : 2 * n ≤ n - wt n a + (n - wt n b) + (n - wt n c) := by
                    have := hwt_le a; have := hwt_le b; have := hwt_le c; omega
                  exact Nat.pow_le_pow_right (by decide) hexp
                simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul, Nat.mul_add]
                omega
            have hC_b := hstepC C' hC'
            simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul, Nat.mul_add, Nat.add_mul]
            omega
        have hBC := hstepB B C hB hC
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul, Nat.add_mul]
        omega
    have h3 := htriple L L L hL hL hL
    have hp3 : ∀ x : Nat, x ^ 3 = x * x * x := fun x => by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hp3 L.length, hp3 _]
    exact h3
  have hfilt_le : ((monsLe n (n / 3)).map (fun e => 2 ^ (n - wt n e))).sum ≤
      ((allVecs n).map (fun e => 2 ^ (n - wt n e))).sum := by
    have aux : ∀ (L : List (Vec2 n)) (p : Vec2 n → Bool),
        ((L.filter p).map (fun e => 2 ^ (n - wt n e))).sum ≤
        (L.map (fun e => 2 ^ (n - wt n e))).sum := by
      intro L p
      induction L with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases hp : p x
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_trans ih (Nat.le_add_left _ _)
        · simp only [↓reduceIte, List.map_cons, List.sum_cons]; omega
    exact aux (allVecs n) _
  have h1 := hsum_ge (monsLe n (n / 3)) (fun e he => of_decide_eq_true (List.mem_filter.mp he).2)
  rw [sum_pow2_complement_wt_eq_pow3 n] at hfilt_le
  have hcube_le : ((monsLe n (n / 3)).map (fun e => 2 ^ (n - wt n e))).sum ^ 3 ≤ (3 ^ n) ^ 3 :=
    Nat.pow_le_pow_left hfilt_le 3
  have h27 : (3 ^ n) ^ 3 = 27 ^ n := by
    rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  rw [h27] at hcube_le
  exact Nat.le_trans h1 hcube_le

/-- **CROWN THEOREM 2B — CROOT–LEV–PACH (2017, *ANNALS OF MATHEMATICS*) UNCONDITIONAL
    EXPONENTIAL DECAY ON `(ℤ/4ℤ)^n` (`∀ n : Nat`, ZERO MATHLIB, ZERO FLOATS!):**
    For EVERY dimension `n : Nat` and EVERY `Nodup` 3-AP-free subset `A ⊆ (ℤ/4ℤ)^n`:
      `|A|³ ≤ 27 · 54^n`  (and `54 < 4³ = 64`, i.e., `|A| ≤ 3 · 3.7798^n`)! -/
theorem croot_lev_pach_z4_exponential (n : Nat) (A : List (Z4Vec n))
    (hnd : A.Nodup) (hfree : Is3APFreeZ4 A) :
    A.length ^ 3 ≤ 27 * 54 ^ n ∧ 54 < 4 ^ 3 := by
  refine ⟨?_, by decide⟩
  have hbin := croot_lev_pach_z4_binomial n A hnd hfree
  have hcube : A.length ^ 3 ≤ (3 * 2 ^ n * (monsLe n (n / 3)).length) ^ 3 :=
    Nat.pow_le_pow_left hbin 3
  have hmul_pow : ∀ a b : Nat, (a * b) ^ 3 = a ^ 3 * b ^ 3 := fun a b => by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have h1 : a * b * (a * b) = (a * a) * (b * b) := by
      calc a * b * (a * b) = a * (b * (a * b)) := Nat.mul_assoc ..
        _ = a * ((b * a) * b) := by rw [Nat.mul_assoc b a b]
        _ = a * ((a * b) * b) := by rw [Nat.mul_comm b a]
        _ = a * (a * (b * b)) := by rw [Nat.mul_assoc a b b]
        _ = (a * a) * (b * b) := (Nat.mul_assoc ..).symm
    rw [h1]
    calc (a * a) * (b * b) * (a * b)
        = (a * a) * ((b * b) * (a * b)) := Nat.mul_assoc ..
      _ = (a * a) * (((b * b) * a) * b) := by rw [Nat.mul_assoc (b * b) a b]
      _ = (a * a) * ((a * (b * b)) * b) := by rw [Nat.mul_comm (b * b) a]
      _ = (a * a) * (a * ((b * b) * b)) := by rw [Nat.mul_assoc a (b * b) b]
      _ = (a * a * a) * (b * b * b) := (Nat.mul_assoc ..).symm
  rw [hmul_pow, hmul_pow] at hcube
  have hch := monsLe_third_cube_bound n
  have h4pos : 0 < 4 ^ n := Nat.pow_pos (by decide)
  have hscaled : A.length ^ 3 * 4 ^ n ≤ 27 * 54 ^ n * 4 ^ n := by
    have h1 : A.length ^ 3 * 4 ^ n ≤ 3 ^ 3 * (2 ^ n) ^ 3 * ((monsLe n (n / 3)).length ^ 3 * 4 ^ n) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right (4 ^ n) hcube
    have h2 : 3 ^ 3 * (2 ^ n) ^ 3 * ((monsLe n (n / 3)).length ^ 3 * 4 ^ n) ≤
        3 ^ 3 * (2 ^ n) ^ 3 * 27 ^ n :=
      Nat.mul_le_mul_left _ hch
    have h3 : 3 ^ 3 * (2 ^ n) ^ 3 * 27 ^ n = 27 * 54 ^ n * 4 ^ n := by
      have h2pow : (2 ^ n) ^ 3 = 8 ^ n := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
      have h8_27 : 8 ^ n * 27 ^ n = 216 ^ n := by rw [← Nat.mul_pow]
      have h54_4 : 54 ^ n * 4 ^ n = 216 ^ n := by rw [← Nat.mul_pow]
      have h33 : 3 ^ 3 = 27 := rfl
      rw [h33, h2pow, Nat.mul_assoc, h8_27, Nat.mul_assoc, h54_4]
    exact Nat.le_trans h1 (h3 ▸ h2)
  exact Nat.le_of_mul_le_mul_right hscaled h4pos

end SevenPillars.CrootLevPachZ4
