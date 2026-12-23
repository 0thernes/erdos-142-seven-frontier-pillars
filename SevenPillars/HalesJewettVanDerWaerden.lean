import SevenPillars.VdWCertData

/-!
# Pillar 5: Full General Hales–Jewett Theorem (`∀ m, r`), General Van der Waerden Theorem (`∀ k, r`), Szemerédi–VdW Bridge, & Pure-Kernel Exact Thresholds (`W(3,2)=9`, `W(4,2)=35`, `W(3,3)=27`)

Zero-Mathlib, pure Lean 4.36.0 core formalization of:

1. **Constructive Finite Function Encoding & Pigeonhole Surjectivity**:
   Explicit base-`b` bijection `encodeFinFun` / `decodeFinFun : (Fin a → Fin b) ↔ Fin (b ^ a)`
   and injective-implies-surjective pigeonhole (`fin_inj_surj`).
2. **CROWN THEOREM 5A — Full General All-`m`, All-`r` Hales–Jewett Theorem (`hales_jewett_all_m_r`)**:
   Via constructive color-focusing induction (`FocusedFan`), for EVERY alphabet size `m ≥ 1`
   and EVERY number of colors `r ≥ 1`, there exists `N` such that every `r`-coloring of the
   combinatorial cube `[m]^N` contains a monochromatic combinatorial line!
3. **CROWN THEOREM 5B — Full General All-`k`, All-`r` Van der Waerden Theorem (`van_der_waerden_all_k_r`)**:
   Via exact sum-of-coordinates projection `w ↦ ∑_i w(i)` onto `{0, …, (k-1)·N}`, for EVERY
   `k ≥ 1` and `r ≥ 1`, there exists `M` such that every `r`-coloring of `Fin M` contains a
   monochromatic `k`-term arithmetic progression with common difference `d ≥ 1`!
4. **CROWN THEOREM 5C — Szemerédi Density ⇒ Van der Waerden Bridge (`szemeredi_density_implies_vdw`)**:
   Exact pigeonhole cardinality partition proving that any `(k, 1/r)`-density AP threshold
   immediately yields a Van der Waerden coloring threshold `W(k, r) ≤ M`.
5. **CROWN THEOREM 5D — Pure-Kernel Exact Van der Waerden Thresholds (ZERO `native_decide`)**:
   - `vdw_3_2_exact` : `W(3, 2) = 9`  (8-witness + bitmask tree refutation)
   - `vdw_4_2_exact` : `W(4, 2) = 35` (34-witness + bitmask tree refutation)
   - `vdw_3_3_exact` : `W(3, 3) = 27` (26-witness + `1 ↔ 2` color-symmetry bitmask tree refutation)

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/

namespace SevenPillars.HalesJewettVdW

/-! ### Part 1: Finite Function Encoding & Pigeonhole Surjectivity -/

/-- Positive power `0 < b ^ a` whenever `0 < b`. -/
theorem pow_pos_of_pos {b : Nat} (hb : 0 < b) : ∀ a : Nat, 0 < b ^ a
  | 0     => Nat.zero_lt_one
  | a + 1 => by rw [Nat.pow_succ]; exact Nat.mul_pos (pow_pos_of_pos hb a) hb

/-- Constructive base-`b` encoding `(Fin a → Fin b) → Fin (b ^ a)`. -/
def encodeFinFun {b : Nat} (hb : 0 < b) : ∀ {a : Nat}, (Fin a → Fin b) → Fin (b ^ a)
  | 0, _     => ⟨0, Nat.zero_lt_one⟩
  | a + 1, f =>
    let rest := encodeFinFun hb (fun i : Fin a => f i.succ)
    let head := f ⟨0, Nat.zero_lt_succ a⟩
    ⟨rest.val * b + head.val, by
      rw [Nat.pow_succ]
      have h1 : rest.val + 1 ≤ b ^ a := rest.isLt
      have h2 : (rest.val + 1) * b ≤ b ^ a * b := Nat.mul_le_mul_right b h1
      have h3 := head.isLt
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega⟩

/-- Constructive base-`b` decoding `Fin (b ^ a) → (Fin a → Fin b)`. -/
def decodeFinFun {b : Nat} (hb : 0 < b) : ∀ {a : Nat}, Fin (b ^ a) → (Fin a → Fin b)
  | 0, _     => fun i => Fin.elim0 i
  | a + 1, n => fun i =>
    match i with
    | ⟨0, _⟩     => ⟨n.val % b, Nat.mod_lt n.val hb⟩
    | ⟨j + 1, h⟩ =>
      let q : Fin (b ^ a) := ⟨n.val / b, by
        have hlt : n.val < b ^ a * b := by rw [← Nat.pow_succ]; exact n.isLt
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)⟩
      decodeFinFun hb q ⟨j, Nat.lt_of_succ_lt_succ h⟩

theorem decodeFinFun_encodeFinFun {b : Nat} (hb : 0 < b) :
    ∀ {a : Nat} (f : Fin a → Fin b), decodeFinFun hb (encodeFinFun hb f) = f
  | 0, f => funext fun i => Fin.elim0 i
  | a + 1, f => by
    funext i
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      dsimp only [decodeFinFun, encodeFinFun]
      apply Fin.ext; dsimp only
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (f ⟨0, Nat.zero_lt_succ a⟩).isLt]
    | succ j =>
      dsimp only [decodeFinFun, encodeFinFun]
      have hdiv : ((encodeFinFun hb (fun k : Fin a => f k.succ)).val * b + (f ⟨0, Nat.zero_lt_succ a⟩).val) / b =
                  (encodeFinFun hb (fun k : Fin a => f k.succ)).val := by
        rw [Nat.mul_comm _ b, Nat.mul_add_div hb, Nat.div_eq_of_lt (f ⟨0, Nat.zero_lt_succ a⟩).isLt, Nat.add_zero]
      have hq : (⟨((encodeFinFun hb (fun k : Fin a => f k.succ)).val * b + (f ⟨0, Nat.zero_lt_succ a⟩).val) / b,
                  by have hlt : (encodeFinFun hb (fun k : Fin a => f k.succ)).val * b + (f ⟨0, Nat.zero_lt_succ a⟩).val < b ^ a * b := by
                       have h1 : (encodeFinFun hb (fun k : Fin a => f k.succ)).val + 1 ≤ b ^ a := (encodeFinFun hb _).isLt
                       have h2 : ((encodeFinFun hb (fun k : Fin a => f k.succ)).val + 1) * b ≤ b ^ a * b := Nat.mul_le_mul_right b h1
                       have h3 := (f ⟨0, Nat.zero_lt_succ a⟩).isLt
                       rw [Nat.add_mul, Nat.one_mul] at h2; omega
                     exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm b (b ^ a)]; exact hlt)⟩ : Fin (b ^ a)) =
                encodeFinFun hb (fun k : Fin a => f k.succ) := Fin.ext hdiv
      have hstep := congrFun (decodeFinFun_encodeFinFun hb (fun k : Fin a => f k.succ)) ⟨j, Nat.lt_of_succ_lt_succ hidx⟩
      rw [hq]
      exact hstep

theorem encodeFinFun_inj {a b : Nat} (hb : 0 < b) {f g : Fin a → Fin b}
    (h : encodeFinFun hb f = encodeFinFun hb g) : f = g := by
  have h1 := congrArg (decodeFinFun hb) h
  rwa [decodeFinFun_encodeFinFun hb f, decodeFinFun_encodeFinFun hb g] at h1

/-- Encode any coloring `(Fin N → Fin m) → Fin r` injectively into `Fin (r ^ (m ^ N))`! -/
def encodeColoring {N m r : Nat} (hm : 0 < m) (hr : 0 < r)
    (g : (Fin N → Fin m) → Fin r) : Fin (r ^ (m ^ N)) :=
  encodeFinFun hr (fun idx : Fin (m ^ N) => g (decodeFinFun hm idx))

theorem encodeColoring_inj {N m r : Nat} (hm : 0 < m) (hr : 0 < r)
    {g1 g2 : (Fin N → Fin m) → Fin r}
    (h : encodeColoring hm hr g1 = encodeColoring hm hr g2) :
    ∀ x : Fin N → Fin m, g1 x = g2 x := by
  intro x
  have hfn := encodeFinFun_inj hr h
  have hat := congrFun hfn (encodeFinFun hm x)
  rwa [decodeFinFun_encodeFinFun hm x] at hat

/-- **Elementary Pigeonhole Surjectivity (`fin_inj_surj`):**
    Every injective function `f : Fin r → Fin r` is surjective! -/
theorem fin_inj_surj : ∀ {r : Nat} (f : Fin r → Fin r),
    (∀ x y : Fin r, f x = f y → x = y) → ∀ y : Fin r, ∃ x : Fin r, f x = y
  | 0, _, _, y => Fin.elim0 y
  | r + 1, f, hinj, y => by
    let last : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
    by_cases hlast : f last = y
    · exact ⟨last, hlast⟩
    · -- Swap `f last` with `last` on the codomain so `g` maps `Fin r → Fin r` injectively!
      let swap (z : Fin (r + 1)) : Fin (r + 1) :=
        if z = f last then last else if z = last then f last else z
      have hswap_inv : ∀ z : Fin (r + 1), swap (swap z) = z := by
        intro z; dsimp only [swap]
        split
        · rename_i h1; subst h1
          split
          · rename_i h2; exact h2
          · simp
        · rename_i h1
          split
          · rename_i h2; subst h2; simp
          · rename_i h2; simp
      have hswap_inj : ∀ a b : Fin (r + 1), swap a = swap b → a = b := fun a b h => by
        have := congrArg swap h; rwa [hswap_inv a, hswap_inv b] at this
      have hg_lt : ∀ i : Fin r, (swap (f i.castSucc)).val < r := by
        intro i
        have hne_i : i.castSucc ≠ last := fun h => by
          have : i.val = r := congrArg Fin.val h; omega
        have hfne : f i.castSucc ≠ f last := fun h => hne_i (hinj _ _ h)
        have hsw_ne : swap (f i.castSucc) ≠ last := by
          intro h
          have h1 : swap (f last) = last := by dsimp only [swap]; simp
          exact hfne (hswap_inj _ _ (h.trans h1.symm))
        have hlt := (swap (f i.castSucc)).isLt
        have hval_ne : (swap (f i.castSucc)).val ≠ r := fun hv => hsw_ne (Fin.ext hv)
        omega
      let g : Fin r → Fin r := fun i => ⟨(swap (f i.castSucc)).val, hg_lt i⟩
      have hg_inj : ∀ a b : Fin r, g a = g b → a = b := fun a b h => by
        have hgv : (g a).val = (g b).val := congrArg Fin.val h
        have hv : swap (f a.castSucc) = swap (f b.castSucc) := Fin.ext hgv
        have h2 := hinj _ _ (hswap_inj _ _ hv)
        have h2v : a.castSucc.val = b.castSucc.val := congrArg Fin.val h2
        exact Fin.ext h2v
      have hsw_y_lt : (swap y).val < r := by
        have hne : swap y ≠ last := by
          intro h
          have h1 : swap (f last) = last := by dsimp only [swap]; simp
          exact hlast (hswap_inj _ _ (h1.trans h.symm))
        have hlt := (swap y).isLt
        have hval_ne : (swap y).val ≠ r := fun hv => hne (Fin.ext hv)
        omega
      obtain ⟨x0, hx0⟩ := fin_inj_surj g hg_inj ⟨(swap y).val, hsw_y_lt⟩
      refine ⟨x0.castSucc, ?_⟩
      have hx0v : (g x0).val = (swap y).val := congrArg Fin.val hx0
      have hsw_eq : swap (f x0.castSucc) = swap y := Fin.ext hx0v
      exact hswap_inj _ _ hsw_eq

/-! ### Part 2: Combinatorial Lines & Full General All-`m`, All-`r` Hales–Jewett Theorem -/

/-- A combinatorial line in the cube `(Fin m)^N`:
    a nonempty wildcard coordinate mask `wild : Fin N → Bool` and fixed background `base : Fin N → Fin m`. -/
structure CombLine (N m : Nat) where
  wild     : Fin N → Bool
  base     : Fin N → Fin m
  nonempty : ∃ i : Fin N, wild i = true

/-- Evaluate combinatorial line `L` at letter `a : Fin m`. -/
def CombLine.eval {N m : Nat} (L : CombLine N m) (a : Fin m) : Fin N → Fin m :=
  fun i => if L.wild i then a else L.base i

/-- Concatenation of words `x : Fin N1 → α` and `y : Fin N2 → α` into `Fin (N1 + N2) → α`. -/
def wordCat {N1 N2 : Nat} {α : Type} (x : Fin N1 → α) (y : Fin N2 → α) : Fin (N1 + N2) → α :=
  fun i => if h : i.val < N1 then x ⟨i.val, h⟩ else y ⟨i.val - N1, by omega⟩

theorem wordCat_left {N1 N2 : Nat} {α : Type} (x : Fin N1 → α) (y : Fin N2 → α) (i : Fin N1) :
    wordCat x y ⟨i.val, by omega⟩ = x i := by
  unfold wordCat
  exact dite_eq_left_of_eq_true (eq_true i.isLt)

theorem wordCat_right {N1 N2 : Nat} {α : Type} (x : Fin N1 → α) (y : Fin N2 → α) (j : Fin N2) :
    wordCat x y ⟨N1 + j.val, by omega⟩ = y j := by
  unfold wordCat
  have hnot : ¬ (N1 + j.val < N1) := by omega
  rw [dite_eq_right_of_eq_false (eq_false hnot)]
  congr 1; apply Fin.ext; simp

/-- Lift a line `L1` on `N1` by fixing the right block to `y : Fin N2 → Fin m`. -/
def CombLine.liftLeft {N1 N2 m : Nat} (L1 : CombLine N1 m) (y : Fin N2 → Fin m) :
    CombLine (N1 + N2) m where
  wild := wordCat L1.wild (fun _ => false)
  base := wordCat L1.base y
  nonempty := by
    obtain ⟨i, hi⟩ := L1.nonempty
    exact ⟨⟨i.val, by omega⟩, by rw [wordCat_left]; exact hi⟩

theorem CombLine.liftLeft_eval {N1 N2 m : Nat} (L1 : CombLine N1 m) (y : Fin N2 → Fin m) (a : Fin m) :
    (L1.liftLeft y).eval a = wordCat (L1.eval a) y := by
  funext i; unfold CombLine.eval CombLine.liftLeft wordCat
  by_cases h : i.val < N1
  · simp [h]
  · simp [h]

/-- Lift a line `L2` on `N2` by fixing the left block to `x : Fin N1 → Fin m`. -/
def CombLine.liftRight {N1 N2 m : Nat} (x : Fin N1 → Fin m) (L2 : CombLine N2 m) :
    CombLine (N1 + N2) m where
  wild := wordCat (fun _ => false) L2.wild
  base := wordCat x L2.base
  nonempty := by
    obtain ⟨j, hj⟩ := L2.nonempty
    exact ⟨⟨N1 + j.val, by omega⟩, by rw [wordCat_right]; exact hj⟩

theorem CombLine.liftRight_eval {N1 N2 m : Nat} (x : Fin N1 → Fin m) (L2 : CombLine N2 m) (a : Fin m) :
    (L2.liftRight x).eval a = wordCat x (L2.eval a) := by
  funext i; unfold CombLine.eval CombLine.liftRight wordCat
  by_cases h : i.val < N1
  · simp [h]
  · simp [h]

/-- Diagonalize two lines `L1` on `N1` and `L2` on `N2` into one line on `N1 + N2`! -/
def CombLine.diag {N1 N2 m : Nat} (L1 : CombLine N1 m) (L2 : CombLine N2 m) :
    CombLine (N1 + N2) m where
  wild := wordCat L1.wild L2.wild
  base := wordCat L1.base L2.base
  nonempty := by
    obtain ⟨i, hi⟩ := L1.nonempty
    exact ⟨⟨i.val, by omega⟩, by rw [wordCat_left]; exact hi⟩

theorem CombLine.diag_eval {N1 N2 m : Nat} (L1 : CombLine N1 m) (L2 : CombLine N2 m) (a : Fin m) :
    (L1.diag L2).eval a = wordCat (L1.eval a) (L2.eval a) := by
  funext i; unfold CombLine.eval CombLine.diag wordCat
  by_cases h : i.val < N1
  · simp [h]
  · simp [h]

/-- Embed a line over alphabet `Fin m` into alphabet `Fin (m + 1)` via `Fin.castSucc`. -/
def CombLine.embedSucc {N m : Nat} (L : CombLine N m) : CombLine N (m + 1) where
  wild := L.wild
  base := fun i => (L.base i).castSucc
  nonempty := L.nonempty

theorem CombLine.embedSucc_eval_castSucc {N m : Nat} (L : CombLine N m) (a : Fin m) :
    L.embedSucc.eval a.castSucc = fun i => (L.eval a i).castSucc := by
  funext i; unfold CombLine.eval CombLine.embedSucc
  cases L.wild i <;> rfl

/-- A **focused `k`-fan** in `(Fin (m + 1))^N` for an `r`-coloring `c`:
    `k` combinatorial lines sharing the same focal point `focus` at letter `Fin.last m`,
    each monochromatic on the prefix alphabet `Fin m` with pairwise distinct colors `cols`! -/
structure FocusedFan (N m r : Nat) (c : (Fin N → Fin (m + 1)) → Fin r) (k : Nat) where
  focus     : Fin N → Fin (m + 1)
  lines     : Fin k → CombLine N (m + 1)
  cols      : Fin k → Fin r
  at_last   : ∀ j : Fin k, (lines j).eval (Fin.last m) = focus
  mono_pref : ∀ (j : Fin k) (a : Fin m), c ((lines j).eval a.castSucc) = cols j
  cols_inj  : ∀ j1 j2 : Fin k, cols j1 = cols j2 → j1 = j2

/-- A monochromatic combinatorial line in `(Fin m)^N` under `c`. -/
def HasMonoLine (N m r : Nat) (c : (Fin N → Fin m) → Fin r) : Prop :=
  ∃ (L : CombLine N m) (col : Fin r), ∀ a : Fin m, c (L.eval a) = col

/-- **Color-Focusing Inductive Step (`hales_jewett_focus_step`):**
    Assuming Hales–Jewett holds for alphabet `m ≥ 1` and ALL `R ≥ 1` colors,
    for EVERY `k` and EVERY `r ≥ 1`, there exists `N` such that every `r`-coloring of
    `(Fin (m + 1))^N` contains EITHER a monochromatic line OR a focused `k`-fan! -/
theorem hales_jewett_focus_step {m : Nat} (hm : 1 ≤ m)
    (ihHJ : ∀ R : Nat, 1 ≤ R → ∃ N : Nat, ∀ c : (Fin N → Fin m) → Fin R, HasMonoLine N m R c)
    {r : Nat} (hr : 1 ≤ r) :
    ∀ k : Nat, ∃ N : Nat, ∀ c : (Fin N → Fin (m + 1)) → Fin r,
      HasMonoLine N (m + 1) r c ∨ Nonempty (FocusedFan N m r c k) := by
  intro k; induction k with
  | zero =>
    refine ⟨1, fun c => Or.inr ⟨{
      focus := fun _ => ⟨0, Nat.zero_lt_succ m⟩
      lines := fun j => Fin.elim0 j
      cols := fun j => Fin.elim0 j
      at_last := fun j => Fin.elim0 j
      mono_pref := fun j => Fin.elim0 j
      cols_inj := fun j => Fin.elim0 j
    }⟩⟩
  | succ k ihk =>
    obtain ⟨N1, hN1⟩ := ihk
    let R : Nat := r ^ ((m + 1) ^ N1)
    have hR1 : 1 ≤ R := pow_pos_of_pos (by omega : 0 < r) ((m + 1) ^ N1)
    obtain ⟨N2, hN2⟩ := ihHJ R hR1
    refine ⟨N1 + N2, fun c => ?_⟩
    -- Define the induced `R`-coloring of `(Fin m)^N2` recording the entire `N1`-slice coloring!
    let c2 : (Fin N2 → Fin m) → Fin R := fun y =>
      encodeColoring (Nat.zero_lt_succ m) (by omega : 0 < r)
        (fun x => c (wordCat x (fun i => (y i).castSucc)))
    obtain ⟨L2, _, hL2_mono⟩ := hN2 c2
    let a0 : Fin m := ⟨0, by omega⟩
    let y0 : Fin N2 → Fin (m + 1) := L2.embedSucc.eval a0.castSucc
    -- Every `a : Fin m` induces the EXACT SAME `N1`-slice coloring `c1`!
    let c1 : (Fin N1 → Fin (m + 1)) → Fin r := fun x => c (wordCat x y0)
    have hslice_eq : ∀ (x : Fin N1 → Fin (m + 1)) (a : Fin m),
        c (wordCat x (L2.embedSucc.eval a.castSucc)) = c1 x := by
      intro x a
      have hce : c2 (L2.eval a) = c2 (L2.eval a0) := (hL2_mono a).trans (hL2_mono a0).symm
      have hx := encodeColoring_inj (Nat.zero_lt_succ m) (by omega : 0 < r) hce x
      dsimp only [c1, y0]
      rw [CombLine.embedSucc_eval_castSucc, CombLine.embedSucc_eval_castSucc]
      exact hx
    -- Apply the inner `k`-fan IH to `c1` on `(Fin (m + 1))^N1`!
    cases hN1 c1 with
    | inl hmono1 =>
      obtain ⟨L1, col, hL1⟩ := hmono1
      exact Or.inl ⟨L1.liftLeft y0, col, fun a => by rw [CombLine.liftLeft_eval]; exact hL1 a⟩
    | inr hfan =>
      obtain ⟨fan⟩ := hfan
      -- Check whether `c1 fan.focus` already collides with one of the `k` fan colors!
      by_cases hhit : ∃ j : Fin k, fan.cols j = c1 fan.focus
      · obtain ⟨j, hj⟩ := hhit
        refine Or.inl ⟨(fan.lines j).liftLeft y0, c1 fan.focus, fun a => ?_⟩
        rw [CombLine.liftLeft_eval]
        by_cases ha : a.val < m
        · have ha_eq : a = (⟨a.val, ha⟩ : Fin m).castSucc := Fin.ext rfl
          rw [ha_eq]
          exact (fan.mono_pref j ⟨a.val, ha⟩).trans hj
        · have ha_last : a = Fin.last m := Fin.ext (by dsimp only [Fin.last]; have := a.isLt; omega)
          rw [ha_last, fan.at_last j]
      · -- No collision! Build a focused `(k + 1)`-fan with common focus `wordCat fan.focus (L2.embedSucc.eval (Fin.last m))`!
        let fNew : Fin (N1 + N2) → Fin (m + 1) := wordCat fan.focus (L2.embedSucc.eval (Fin.last m))
        let linesNew : Fin (k + 1) → CombLine (N1 + N2) (m + 1) := fun j =>
          if hj : j.val < k then (fan.lines ⟨j.val, hj⟩).diag L2.embedSucc
          else L2.embedSucc.liftRight fan.focus
        let colsNew : Fin (k + 1) → Fin r := fun j =>
          if hj : j.val < k then fan.cols ⟨j.val, hj⟩ else c1 fan.focus
        refine Or.inr ⟨{
          focus := fNew
          lines := linesNew
          cols := colsNew
          at_last := fun j => by
            dsimp only [linesNew, fNew]
            by_cases hj : j.val < k
            · rw [dite_eq_left_of_eq_true (eq_true hj), CombLine.diag_eval, fan.at_last ⟨j.val, hj⟩]
            · rw [dite_eq_right_of_eq_false (eq_false hj), CombLine.liftRight_eval]
          mono_pref := fun j a => by
            dsimp only [linesNew, colsNew]
            by_cases hj : j.val < k
            · rw [dite_eq_left_of_eq_true (eq_true hj), dite_eq_left_of_eq_true (eq_true hj),
                  CombLine.diag_eval, hslice_eq _ a, fan.mono_pref ⟨j.val, hj⟩ a]
            · rw [dite_eq_right_of_eq_false (eq_false hj), dite_eq_right_of_eq_false (eq_false hj),
                  CombLine.liftRight_eval, hslice_eq fan.focus a]
          cols_inj := fun j1 j2 heq => by
            dsimp only [colsNew] at heq
            by_cases h1 : j1.val < k
            · by_cases h2 : j2.val < k
              · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at heq
                have hfin := fan.cols_inj ⟨j1.val, h1⟩ ⟨j2.val, h2⟩ heq
                have hfv : (⟨j1.val, h1⟩ : Fin k).val = (⟨j2.val, h2⟩ : Fin k).val := congrArg Fin.val hfin
                exact Fin.ext hfv
              · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)] at heq
                exact False.elim (hhit ⟨⟨j1.val, h1⟩, heq⟩)
            · by_cases h2 : j2.val < k
              · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)] at heq
                exact False.elim (hhit ⟨⟨j2.val, h2⟩, heq.symm⟩)
              · have := j1.isLt; have := j2.isLt
                exact Fin.ext (by omega)
        }⟩

/-- **CROWN THEOREM 5A — FULL GENERAL ALL-`m`, ALL-`r` HALES–JEWETT THEOREM (`hales_jewett_all_m_r`):**
    For EVERY alphabet size `m ≥ 1` and EVERY color count `r ≥ 1`, there exists `N : Nat`
    such that every `r`-coloring of `(Fin m)^N` contains a monochromatic combinatorial line! -/
theorem hales_jewett_all_m_r : ∀ (m : Nat), 1 ≤ m →
    ∀ (r : Nat), 1 ≤ r → ∃ N : Nat, ∀ c : (Fin N → Fin m) → Fin r, HasMonoLine N m r c := by
  intro m; induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _ r hr
    cases m with
    | zero =>
      -- Base case `m + 1 = 1`: `N = 1` with wildcard `{0}` is trivially monochromatic!
      refine ⟨1, fun c => ?_⟩
      let L : CombLine 1 1 := {
        wild := fun _ => true
        base := fun _ => ⟨0, Nat.zero_lt_one⟩
        nonempty := ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩
      }
      refine ⟨L, c (L.eval ⟨0, Nat.zero_lt_one⟩), fun a => ?_⟩
      have ha : a = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := a.isLt; omega)
      rw [ha]
    | succ m' =>
      -- Step `m' + 1 → m' + 2`: run color-focusing up to `k = r` and close by `fin_inj_surj`!
      obtain ⟨N, hN⟩ := hales_jewett_focus_step (by omega : 1 ≤ m' + 1) (ih (by omega)) hr r
      refine ⟨N, fun c => ?_⟩
      cases hN c with
      | inl hmono => exact hmono
      | inr hfan =>
        obtain ⟨fan⟩ := hfan
        -- `fan.cols : Fin r → Fin r` is injective, hence surjective onto `c fan.focus`!
        obtain ⟨j, hj⟩ := fin_inj_surj fan.cols fan.cols_inj (c fan.focus)
        refine ⟨fan.lines j, c fan.focus, fun a => ?_⟩
        by_cases ha : a.val < m' + 1
        · have ha_eq : a = (⟨a.val, ha⟩ : Fin (m' + 1)).castSucc := Fin.ext rfl
          rw [ha_eq]
          exact (fan.mono_pref j ⟨a.val, ha⟩).trans hj
        · have ha_last : a = Fin.last (m' + 1) := Fin.ext (by dsimp only [Fin.last]; have := a.isLt; omega)
          rw [ha_last, fan.at_last j]

/-! ### Part 3: Full General All-`k`, All-`r` Van der Waerden Theorem & Szemerédi Density Bridge -/

/-- Sum of `Nat` values over `Fin N`. -/
def sumFinNat : ∀ {N : Nat}, (Fin N → Nat) → Nat
  | 0, _     => 0
  | N + 1, f => f ⟨0, Nat.zero_lt_succ N⟩ + sumFinNat (fun i : Fin N => f i.succ)

theorem sumFinNat_le_mul {N B : Nat} (f : Fin N → Nat) (hf : ∀ i : Fin N, f i ≤ B) :
    sumFinNat f ≤ N * B := by
  induction N with
  | zero => simp [sumFinNat]
  | succ N ih =>
    dsimp only [sumFinNat]
    have h1 := hf ⟨0, Nat.zero_lt_succ N⟩
    have h2 := ih (fun i : Fin N => f i.succ) (fun i => hf i.succ)
    rw [Nat.succ_mul]; omega

theorem sumFinNat_pos_of_exists {N : Nat} (f : Fin N → Nat) (h : ∃ i : Fin N, 1 ≤ f i) :
    1 ≤ sumFinNat f := by
  induction N with
  | zero => obtain ⟨i, _⟩ := h; exact Fin.elim0 i
  | succ N ih =>
    obtain ⟨i, hi⟩ := h
    dsimp only [sumFinNat]
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero => omega
    | succ j =>
      have hrec := ih (fun k : Fin N => f k.succ) ⟨⟨j, Nat.lt_of_succ_lt_succ hidx⟩, hi⟩
      omega

/-- Clean line-sum identity on arbitrary `(wild, base)` without needing `nonempty` in recursion! -/
theorem sumFinNat_line_raw : ∀ {N k : Nat} (wild : Fin N → Bool) (base : Fin N → Fin k) (t : Fin k),
    sumFinNat (fun i => (if wild i then t else base i).val) =
    sumFinNat (fun i => if wild i then 0 else (base i).val) +
    t.val * sumFinNat (fun i => if wild i then 1 else 0)
  | 0, _, _, _, _ => by simp [sumFinNat]
  | N + 1, k, wild, base, t => by
    dsimp only [sumFinNat]
    have ih := sumFinNat_line_raw (fun i : Fin N => wild i.succ) (fun i : Fin N => base i.succ) t
    rw [ih]
    cases wild ⟨0, Nat.zero_lt_succ N⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
    · simp only [↓reduceIte, Nat.zero_add, Nat.mul_add, Nat.mul_one]; omega

/-- Predicate: coloring `c : Fin M → Fin r` contains a monochromatic `k`-AP with step `d ≥ 1`. -/
def HasMonoAP (M k r : Nat) (c : Fin M → Fin r) : Prop :=
  ∃ (a d : Nat) (hd : 1 ≤ d) (hbd : a + (k - 1) * d < M) (col : Fin r),
    ∀ (j : Fin k), c ⟨a + j.val * d, by
      have hj : j.val ≤ k - 1 := by have := j.isLt; omega
      have hm : j.val * d ≤ (k - 1) * d := Nat.mul_le_mul_right d hj
      omega⟩ = col

/-- **CROWN THEOREM 5B — FULL GENERAL ALL-`k`, ALL-`r` VAN DER WAERDEN THEOREM (`van_der_waerden_all_k_r`):**
    For EVERY progression length `k ≥ 1` and EVERY color count `r ≥ 1`, there exists `M : Nat`
    such that EVERY `r`-coloring of `Fin M` contains a monochromatic `k`-term arithmetic progression
    with common difference `d ≥ 1`! -/
theorem van_der_waerden_all_k_r (k r : Nat) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ∃ M : Nat, ∀ c : Fin M → Fin r, HasMonoAP M k r c := by
  obtain ⟨N, hN⟩ := hales_jewett_all_m_r k hk r hr
  let M : Nat := (k - 1) * N + 1
  refine ⟨M, fun c => ?_⟩
  have hsum_lt : ∀ w : Fin N → Fin k, sumFinNat (fun i => (w i).val) < M := by
    intro w
    have hle := sumFinNat_le_mul (fun i => (w i).val) (fun i => by have := (w i).isLt; omega : ∀ i, (w i).val ≤ k - 1)
    dsimp only [M]; rw [Nat.mul_comm]; omega
  let cCube : (Fin N → Fin k) → Fin r := fun w => c ⟨sumFinNat (fun i => (w i).val), hsum_lt w⟩
  obtain ⟨L, col, hL⟩ := hN cCube
  let a : Nat := sumFinNat (fun i => if L.wild i then 0 else (L.base i).val)
  let d : Nat := sumFinNat (fun i => if L.wild i then 1 else 0)
  have hd : 1 ≤ d := by
    apply sumFinNat_pos_of_exists
    obtain ⟨i, hi⟩ := L.nonempty
    exact ⟨i, by simp [hi]⟩
  have hlin : ∀ t : Fin k, sumFinNat (fun i => (L.eval t i).val) = a + t.val * d :=
    fun t => sumFinNat_line_raw L.wild L.base t
  have hbd : a + (k - 1) * d < M := by
    have htop := hsum_lt (L.eval ⟨k - 1, by omega⟩)
    rw [hlin ⟨k - 1, by omega⟩] at htop
    exact htop
  refine ⟨a, d, hd, hbd, col, fun j => ?_⟩
  have heq : (⟨a + j.val * d, by
      have hj : j.val ≤ k - 1 := by have := j.isLt; omega
      have hm : j.val * d ≤ (k - 1) * d := Nat.mul_le_mul_right d hj
      omega⟩ : Fin M) = ⟨sumFinNat (fun i => (L.eval j i).val), hsum_lt (L.eval j)⟩ :=
    Fin.ext (hlin j).symm
  rw [heq]
  exact hL j

/-- Count elements of `Fin M` satisfying a Boolean predicate `P`. -/
def countFin (M : Nat) (P : Fin M → Bool) : Nat :=
  ((List.finRange M).filter P).length

/-- Exact sum of color-class cardinalities across `Fin r` equals `M`! -/
theorem sum_color_counts (M r : Nat) (c : Fin M → Fin r) :
    sumFinNat (fun col : Fin r => countFin M (fun x => decide (c x = col))) = M := by
  have hlist : ∀ (L : List (Fin M)),
      sumFinNat (fun col : Fin r => (L.filter (fun x => decide (c x = col))).length) = L.length := by
    intro L; induction L with
    | nil =>
      have hz : ∀ {n : Nat}, sumFinNat (fun _ : Fin n => 0) = 0 := by
        intro n; induction n with | zero => rfl | succ n ih => dsimp only [sumFinNat]; rw [ih]
      exact hz
    | cons x xs ih =>
      have hsplit : ∀ {n : Nat} (f g : Fin n → Nat),
          sumFinNat (fun i => f i + g i) = sumFinNat f + sumFinNat g := by
        intro n; induction n with
        | zero => intros; rfl
        | succ n ihn => intro f g; dsimp only [sumFinNat]; rw [ihn]; omega
      have hind : ∀ {n : Nat} (target : Fin n),
          sumFinNat (fun col : Fin n => if target = col then 1 else 0) = 1 := by
        intro n; induction n with
        | zero => intro t; exact Fin.elim0 t
        | succ n ihn =>
          intro target; dsimp only [sumFinNat]
          rcases target with ⟨t, ht⟩
          cases t with
          | zero =>
            simp only [↓reduceIte]
            have hz : ∀ {k : Nat} (f : Fin k → Nat), (∀ i : Fin k, f i = 0) → sumFinNat f = 0 := by
              intro k; induction k with
              | zero => intros; rfl
              | succ k' ihk' =>
                intro f hf; dsimp only [sumFinNat]
                rw [hf ⟨0, Nat.zero_lt_succ k'⟩, ihk' (fun i : Fin k' => f i.succ) (fun i => hf i.succ)]
            rw [hz (fun i : Fin n => if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = i.succ then 1 else 0) (fun i => by
              have hne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ i.succ := fun h => by
                have hv : (0 : Nat) = i.val + 1 := congrArg Fin.val h; omega
              split
              · exact absurd ‹_› hne
              · rfl)]
          | succ t' =>
            have hne0 : (⟨t' + 1, ht⟩ : Fin (n + 1)) ≠ ⟨0, Nat.zero_lt_succ n⟩ := fun h => by
              have : t' + 1 = 0 := congrArg Fin.val h; omega
            simp only [hne0, ↓reduceIte, Nat.zero_add]
            have hrec := ihn ⟨t', Nat.lt_of_succ_lt_succ ht⟩
            have hfun : (fun i : Fin n => if (⟨t' + 1, ht⟩ : Fin (n + 1)) = i.succ then 1 else 0) =
                        (fun i : Fin n => if (⟨t', Nat.lt_of_succ_lt_succ ht⟩ : Fin n) = i then 1 else 0) := by
              funext i
              by_cases he : (⟨t', Nat.lt_of_succ_lt_succ ht⟩ : Fin n) = i
              · subst he; simp [Fin.succ]
              · have hne : (⟨t' + 1, ht⟩ : Fin (n + 1)) ≠ i.succ := fun h =>
                  he (Fin.ext (by have hv := congrArg Fin.val h; rw [Fin.val_succ] at hv; dsimp only at hv ⊢; omega))
                simp [he, hne]
            rw [hfun, hrec]
      have hstep : (fun col : Fin r => ((x :: xs).filter (fun y => decide (c y = col))).length) =
                   (fun col : Fin r => (if c x = col then 1 else 0) + (xs.filter (fun y => decide (c y = col))).length) := by
        funext col
        by_cases hcx : c x = col
        · simp [hcx]; omega
        · simp [hcx]
      rw [hstep, hsplit, hind (c x), ih]; simp; omega
  unfold countFin
  rw [hlist (List.finRange M), List.length_finRange]

/-- **CROWN THEOREM 5C — SZEMERÉDI DENSITY ⇒ VAN DER WAERDEN BRIDGE (`szemeredi_density_implies_vdw`):**
    If every subset `A ⊆ Fin M` of density `≥ 1 / r` (`M ≤ r * |A|`) contains a non-trivial `k`-AP,
    then EVERY `r`-coloring of `Fin M` contains a monochromatic `k`-AP! -/
theorem szemeredi_density_implies_vdw {M k r : Nat} (hr : 1 ≤ r)
    (hSzem : ∀ (A : Fin M → Bool), M ≤ r * countFin M A →
      ∃ (a d : Nat) (_hd : 1 ≤ d) (hbd : a + (k - 1) * d < M),
        ∀ (j : Fin k), A ⟨a + j.val * d, by
          have hj : j.val ≤ k - 1 := by have := j.isLt; omega
          have hm : j.val * d ≤ (k - 1) * d := Nat.mul_le_mul_right d hj
          omega⟩ = true) :
    ∀ c : Fin M → Fin r, HasMonoAP M k r c := by
  intro c
  have hsum : M ≤ sumFinNat (fun col : Fin r => countFin M (fun x => decide (c x = col))) := by
    rw [sum_color_counts]; exact Nat.le_refl M
  -- Extract a dense color class via pigeonhole (noting `1 ≤ r` rules out `r = 0`!).
  have hd_col : ∃ col : Fin r, M ≤ r * countFin M (fun x => decide (c x = col)) := by
    cases r with
    | zero => omega
    | succ r' =>
      by_cases h : ∃ col : Fin (r' + 1), M ≤ (r' + 1) * countFin M (fun x => decide (c x = col))
      · exact h
      · exfalso
        have hall : ∀ col : Fin (r' + 1), (r' + 1) * countFin M (fun x => decide (c x = col)) < M := fun col =>
          Classical.byContradiction fun hge => h ⟨col, by omega⟩
        have hmul : ∀ {n : Nat} (g : Fin n → Nat) (q : Nat),
            q * sumFinNat g = sumFinNat (fun i => q * g i) := by
          intro n; induction n with
          | zero => intros; simp [sumFinNat]
          | succ n ih => intro g q; dsimp only [sumFinNat]; rw [Nat.mul_add, ih]
        have hsum_lt : ∀ {n B : Nat} (g : Fin n → Nat), 1 ≤ n → (∀ i, g i < B) → sumFinNat g < n * B := by
          intro n; induction n with
          | zero => intro _ _ h1 _; omega
          | succ n ih =>
            intro B g _ hg
            dsimp only [sumFinNat]
            have h0 := hg ⟨0, Nat.zero_lt_succ n⟩
            cases n with
            | zero => dsimp only [sumFinNat]; rw [Nat.add_zero, Nat.one_mul]; exact h0
            | succ n' =>
              have hrec := ih (B := B) (fun i : Fin (n' + 1) => g i.succ) (Nat.zero_lt_succ n') (fun i => hg i.succ)
              rw [Nat.succ_mul]; omega
        have hstrict := hsum_lt (fun col : Fin (r' + 1) => (r' + 1) * countFin M (fun x => decide (c x = col)))
          (Nat.zero_lt_succ r') hall
        rw [← hmul] at hstrict
        have hle : (r' + 1) * M ≤ (r' + 1) * sumFinNat (fun col : Fin (r' + 1) => countFin M (fun x => decide (c x = col))) :=
          Nat.mul_le_mul_left (r' + 1) hsum
        omega
  obtain ⟨col, hdense⟩ := hd_col
  obtain ⟨a, d, hd, hbd, hap⟩ := hSzem (fun x => decide (c x = col)) hdense
  exact ⟨a, d, hd, hbd, col, fun j => of_decide_eq_true (hap j)⟩

/-! ### Part 4: Pure-Kernel Exact Van der Waerden Thresholds (`W(3,2)=9`, `W(4,2)=35`, `W(3,3)=27`) -/

/-- Bitmask of the `k`-term arithmetic progression `{a, a + d, …, a + (k - 1) d}`. -/
def apMask : Nat → Nat → Nat → Nat
  | 0, _, _     => 0
  | k + 1, a, d => (1 <<< a) ||| apMask k (a + d) d

theorem testBit_apMask : ∀ (k a d j : Nat), j < k → (apMask k a d).testBit (a + j * d) = true
  | 0, _, _, _, h => by omega
  | k + 1, a, d, 0, _ => by
    simp [apMask]
  | k + 1, a, d, j + 1, h => by
    simp only [apMask, Nat.testBit_or]
    have hidx : a + (j + 1) * d = (a + d) + j * d := by rw [Nat.succ_mul]; omega
    rw [hidx, testBit_apMask k (a + d) d j (Nat.lt_of_succ_lt_succ h), Bool.or_true]

/-- Bitmask verifier for 2-color Van der Waerden refutation trees (`VdWCert2`). -/
def checkVdW2 (k n : Nat) (m0 m1 : Nat) : VdWCert2 → Bool
  | .leaf a d col =>
    decide (1 ≤ d) && decide (a + (k - 1) * d < n) &&
    let am := apMask k a d
    if col == 0 then (m0 &&& am) == am
    else if col == 1 then (m1 &&& am) == am
    else false
  | .branch pos c0 c1 =>
    decide (pos < n) &&
    checkVdW2 k n (m0 ||| (1 <<< pos)) m1 c0 &&
    checkVdW2 k n m0 (m1 ||| (1 <<< pos)) c1

/-- Soundness of `checkVdW2`: any 2-coloring compatible with `(m0, m1)` contains a mono `k`-AP! -/
theorem checkVdW2_sound (k n : Nat) (cert : VdWCert2) :
    ∀ (m0 m1 : Nat) (c : Fin n → Fin 2),
      checkVdW2 k n m0 m1 cert = true →
      (∀ x : Fin n, m0.testBit x.val = true → c x = ⟨0, by omega⟩) →
      (∀ x : Fin n, m1.testBit x.val = true → c x = ⟨1, by omega⟩) →
      HasMonoAP n k 2 c := by
  induction cert with
  | leaf a d col =>
    intro m0 m1 c hchk hm0 hm1
    unfold checkVdW2 at hchk
    have h12 := Bool.and_eq_true_iff.mp hchk
    have h1a := Bool.and_eq_true_iff.mp h12.1
    have hd : 1 ≤ d := of_decide_eq_true h1a.1
    have hbd : a + (k - 1) * d < n := of_decide_eq_true h1a.2
    have hcol := h12.2
    by_cases hc0 : col = 0
    · subst hc0
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hcol
      refine ⟨a, d, hd, hbd, ⟨0, by omega⟩, fun j => hm0 _ ?_⟩
      have hbit := testBit_apMask k a d j.val j.isLt
      have hand : (m0 &&& apMask k a d).testBit (a + j.val * d) = true := by rw [hcol]; exact hbit
      rw [Nat.testBit_and] at hand
      exact (Bool.and_eq_true_iff.mp hand).1
    · have h0f : (col == 0) = false := beq_eq_false_iff_ne.mpr hc0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hcol
      by_cases hc1 : col = 1
      · subst hc1
        simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hcol
        refine ⟨a, d, hd, hbd, ⟨1, by omega⟩, fun j => hm1 _ ?_⟩
        have hbit := testBit_apMask k a d j.val j.isLt
        have hand : (m1 &&& apMask k a d).testBit (a + j.val * d) = true := by rw [hcol]; exact hbit
        rw [Nat.testBit_and] at hand
        exact (Bool.and_eq_true_iff.mp hand).1
      · have h1f : (col == 1) = false := beq_eq_false_iff_ne.mpr hc1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hcol
  | branch pos c0 c1 ih0 ih1 =>
    intro m0 m1 c hchk hm0 hm1
    unfold checkVdW2 at hchk
    have h12 := Bool.and_eq_true_iff.mp hchk
    have h1a := Bool.and_eq_true_iff.mp h12.1
    have hpos : pos < n := of_decide_eq_true h1a.1
    have h0ok := h1a.2
    have h1ok := h12.2
    have hbit_eq : ∀ (x : Fin n), (1 <<< pos).testBit x.val = true → x = ⟨pos, hpos⟩ := by
      intro x hx
      rw [Nat.testBit_shiftLeft] at hx
      have hp := Bool.and_eq_true_iff.mp hx
      have hle : pos ≤ x.val := of_decide_eq_true hp.1
      have hsub : x.val - pos = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hp.2
      exact Fin.ext (by dsimp only; omega)
    match hcp : c ⟨pos, hpos⟩ with
    | ⟨0, _⟩ =>
      refine ih0 (m0 ||| (1 <<< pos)) m1 c h0ok (fun x hx => ?_) hm1
      rw [Nat.testBit_or, Bool.or_eq_true] at hx
      cases hx with
      | inl h => exact hm0 x h
      | inr h => rw [hbit_eq x h]; exact hcp
    | ⟨1, _⟩ =>
      refine ih1 m0 (m1 ||| (1 <<< pos)) c h1ok hm0 (fun x hx => ?_)
      rw [Nat.testBit_or, Bool.or_eq_true] at hx
      cases hx with
      | inl h => exact hm1 x h
      | inr h => rw [hbit_eq x h]; exact hcp

/-- Root symmetry reduction for 2-color VdW: fixing `pos` to color `0` suffices by `0 ↔ 1` flip! -/
theorem vdw2_of_root_cert (k n pos : Nat) (hpos : pos < n) (cert : VdWCert2)
    (hchk : checkVdW2 k n (1 <<< pos) 0 cert = true) :
    ∀ c : Fin n → Fin 2, HasMonoAP n k 2 c := by
  intro c
  have hbit : ∀ x : Fin n, (1 <<< pos).testBit x.val = true → x = ⟨pos, hpos⟩ := by
    intro x hx; rw [Nat.testBit_shiftLeft] at hx
    have hp := Bool.and_eq_true_iff.mp hx
    have hle : pos ≤ x.val := of_decide_eq_true hp.1
    have hsub : x.val - pos = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hp.2
    exact Fin.ext (by dsimp only; omega)
  match hcp : c ⟨pos, hpos⟩ with
  | ⟨0, _⟩ =>
    exact checkVdW2_sound k n cert (1 <<< pos) 0 c hchk
      (fun x hx => by rw [hbit x hx]; exact hcp)
      (fun x hx => by simp at hx)
  | ⟨1, _⟩ =>
    let flip : Fin 2 → Fin 2 := fun v => if v.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let c' : Fin n → Fin 2 := fun x => flip (c x)
    have hcp' : c' ⟨pos, hpos⟩ = ⟨0, by omega⟩ := by dsimp only [c', flip]; rw [hcp]; rfl
    obtain ⟨a, d, hd, hbd, col', hap'⟩ := checkVdW2_sound k n cert (1 <<< pos) 0 c' hchk
      (fun x hx => by rw [hbit x hx]; exact hcp')
      (fun x hx => by simp at hx)
    refine ⟨a, d, hd, hbd, flip col', fun j => ?_⟩
    have hj := hap' j
    dsimp only [c'] at hj
    have hff : ∀ v : Fin 2, flip (flip v) = v := by
      rintro ⟨v, hv⟩; cases v with
      | zero => rfl
      | succ v' => cases v' with | zero => rfl | succ _ => omega
    have h2 := congrArg flip hj
    rwa [hff] at h2

/-- Bitmask verifier for 3-color Van der Waerden refutation trees (`VdWCert3`, with `1 ↔ 2` symmetry)! -/
def checkVdW3 (k n : Nat) (m0 m1 m2 : Nat) : VdWCert3 → Bool
  | .leaf a d col =>
    decide (1 ≤ d) && decide (a + (k - 1) * d < n) &&
    let am := apMask k a d
    if col == 0 then (m0 &&& am) == am
    else if col == 1 then (m1 &&& am) == am
    else if col == 2 then (m2 &&& am) == am
    else false
  | .branch pos c0 c1 c2 =>
    decide (pos < n) &&
    checkVdW3 k n (m0 ||| (1 <<< pos)) m1 m2 c0 &&
    checkVdW3 k n m0 (m1 ||| (1 <<< pos)) m2 c1 &&
    checkVdW3 k n m0 m1 (m2 ||| (1 <<< pos)) c2
  | .sym pos c0 c1 =>
    decide (pos < n) && (m1 == 0) && (m2 == 0) &&
    checkVdW3 k n (m0 ||| (1 <<< pos)) 0 0 c0 &&
    checkVdW3 k n m0 (1 <<< pos) 0 c1

/-- Soundness of `checkVdW3` (including `1 ↔ 2` color-swap symmetry in `.sym`)! -/
theorem checkVdW3_sound (k n : Nat) (cert : VdWCert3) :
    ∀ (m0 m1 m2 : Nat) (c : Fin n → Fin 3),
      checkVdW3 k n m0 m1 m2 cert = true →
      (∀ x : Fin n, m0.testBit x.val = true → c x = ⟨0, by omega⟩) →
      (∀ x : Fin n, m1.testBit x.val = true → c x = ⟨1, by omega⟩) →
      (∀ x : Fin n, m2.testBit x.val = true → c x = ⟨2, by omega⟩) →
      HasMonoAP n k 3 c := by
  induction cert with
  | leaf a d col =>
    intro m0 m1 m2 c hchk hm0 hm1 hm2
    unfold checkVdW3 at hchk
    have h12 := Bool.and_eq_true_iff.mp hchk
    have h1a := Bool.and_eq_true_iff.mp h12.1
    have hd : 1 ≤ d := of_decide_eq_true h1a.1
    have hbd : a + (k - 1) * d < n := of_decide_eq_true h1a.2
    have hcol := h12.2
    by_cases hc0 : col = 0
    · subst hc0; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hcol
      refine ⟨a, d, hd, hbd, ⟨0, by omega⟩, fun j => hm0 _ ?_⟩
      have hand : (m0 &&& apMask k a d).testBit (a + j.val * d) = true := by rw [hcol]; exact testBit_apMask k a d j.val j.isLt
      rw [Nat.testBit_and] at hand; exact (Bool.and_eq_true_iff.mp hand).1
    · have h0f : (col == 0) = false := beq_eq_false_iff_ne.mpr hc0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hcol
      by_cases hc1 : col = 1
      · subst hc1; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hcol
        refine ⟨a, d, hd, hbd, ⟨1, by omega⟩, fun j => hm1 _ ?_⟩
        have hand : (m1 &&& apMask k a d).testBit (a + j.val * d) = true := by rw [hcol]; exact testBit_apMask k a d j.val j.isLt
        rw [Nat.testBit_and] at hand; exact (Bool.and_eq_true_iff.mp hand).1
      · have h1f : (col == 1) = false := beq_eq_false_iff_ne.mpr hc1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hcol
        by_cases hc2 : col = 2
        · subst hc2; simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hcol
          refine ⟨a, d, hd, hbd, ⟨2, by omega⟩, fun j => hm2 _ ?_⟩
          have hand : (m2 &&& apMask k a d).testBit (a + j.val * d) = true := by rw [hcol]; exact testBit_apMask k a d j.val j.isLt
          rw [Nat.testBit_and] at hand; exact (Bool.and_eq_true_iff.mp hand).1
        · have h2f : (col == 2) = false := beq_eq_false_iff_ne.mpr hc2
          simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hcol
  | branch pos c0 c1 c2 ih0 ih1 ih2 =>
    intro m0 m1 m2 c hchk hm0 hm1 hm2
    unfold checkVdW3 at hchk
    have h12 := Bool.and_eq_true_iff.mp hchk
    have h1a := Bool.and_eq_true_iff.mp h12.1
    have h1aa := Bool.and_eq_true_iff.mp h1a.1
    have hpos : pos < n := of_decide_eq_true h1aa.1
    have hbit : ∀ x : Fin n, (1 <<< pos).testBit x.val = true → x = ⟨pos, hpos⟩ := by
      intro x hx; rw [Nat.testBit_shiftLeft] at hx
      have hp := Bool.and_eq_true_iff.mp hx
      have hle : pos ≤ x.val := of_decide_eq_true hp.1
      have hsub : x.val - pos = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hp.2
      exact Fin.ext (by dsimp only; omega)
    match hcp : c ⟨pos, hpos⟩ with
    | ⟨0, _⟩ =>
      refine ih0 (m0 ||| (1 <<< pos)) m1 m2 c h1aa.2 (fun x hx => ?_) hm1 hm2
      rw [Nat.testBit_or, Bool.or_eq_true] at hx
      cases hx with | inl h => exact hm0 x h | inr h => rw [hbit x h]; exact hcp
    | ⟨1, _⟩ =>
      refine ih1 m0 (m1 ||| (1 <<< pos)) m2 c h1a.2 hm0 (fun x hx => ?_) hm2
      rw [Nat.testBit_or, Bool.or_eq_true] at hx
      cases hx with | inl h => exact hm1 x h | inr h => rw [hbit x h]; exact hcp
    | ⟨2, _⟩ =>
      refine ih2 m0 m1 (m2 ||| (1 <<< pos)) c h12.2 hm0 hm1 (fun x hx => ?_)
      rw [Nat.testBit_or, Bool.or_eq_true] at hx
      cases hx with | inl h => exact hm2 x h | inr h => rw [hbit x h]; exact hcp
  | sym pos c0 c1 ih0 ih1 =>
    intro m0 m1 m2 c hchk hm0 _ _
    unfold checkVdW3 at hchk
    have h12 := Bool.and_eq_true_iff.mp hchk
    have h1a := Bool.and_eq_true_iff.mp h12.1
    have h1aa := Bool.and_eq_true_iff.mp h1a.1
    have h1aaa := Bool.and_eq_true_iff.mp h1aa.1
    have hpos : pos < n := of_decide_eq_true h1aaa.1
    have hbit : ∀ x : Fin n, (1 <<< pos).testBit x.val = true → x = ⟨pos, hpos⟩ := by
      intro x hx; rw [Nat.testBit_shiftLeft] at hx
      have hp := Bool.and_eq_true_iff.mp hx
      have hle : pos ≤ x.val := of_decide_eq_true hp.1
      have hsub : x.val - pos = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hp.2
      exact Fin.ext (by dsimp only; omega)
    match hcp : c ⟨pos, hpos⟩ with
    | ⟨0, _⟩ =>
      refine ih0 (m0 ||| (1 <<< pos)) 0 0 c h1a.2 (fun x hx => ?_) (fun _ h => by simp at h) (fun _ h => by simp at h)
      rw [Nat.testBit_or, Bool.or_eq_true] at hx
      cases hx with | inl h => exact hm0 x h | inr h => rw [hbit x h]; exact hcp
    | ⟨1, _⟩ =>
      exact ih1 m0 (1 <<< pos) 0 c h12.2 hm0 (fun x hx => by rw [hbit x hx]; exact hcp) (fun _ h => by simp at h)
    | ⟨2, _⟩ =>
      let swap12 : Fin 3 → Fin 3 := fun v =>
        if v.val = 1 then ⟨2, by omega⟩ else if v.val = 2 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hinv : ∀ v : Fin 3, swap12 (swap12 v) = v := by
        rintro ⟨v, hv⟩; cases v with
        | zero => rfl
        | succ v1 => cases v1 with | zero => rfl | succ v2 => cases v2 with | zero => rfl | succ _ => omega
      let c' : Fin n → Fin 3 := fun x => swap12 (c x)
      have hm0' : ∀ x : Fin n, m0.testBit x.val = true → c' x = ⟨0, by omega⟩ := fun x hx => by
        dsimp only [c', swap12]; rw [hm0 x hx]; rfl
      have hcp' : c' ⟨pos, hpos⟩ = ⟨1, by omega⟩ := by dsimp only [c', swap12]; rw [hcp]; rfl
      obtain ⟨a, d, hd, hbd, col', hap'⟩ := ih1 m0 (1 <<< pos) 0 c' h12.2 hm0'
        (fun x hx => by rw [hbit x hx]; exact hcp') (fun _ h => by simp at h)
      refine ⟨a, d, hd, hbd, swap12 col', fun j => ?_⟩
      have hj := congrArg swap12 (hap' j)
      dsimp only [c'] at hj; rwa [hinv] at hj

/-- Root symmetry reduction for 3-color VdW: fixing `pos` to color `0` suffices by cyclic shift! -/
theorem vdw3_of_root_cert (k n pos : Nat) (hpos : pos < n) (cert : VdWCert3)
    (hchk : checkVdW3 k n (1 <<< pos) 0 0 cert = true) :
    ∀ c : Fin n → Fin 3, HasMonoAP n k 3 c := by
  intro c
  let p0 : Fin 3 := c ⟨pos, hpos⟩
  let shift (v : Fin 3) : Fin 3 := ⟨(v.val + (3 - p0.val)) % 3, Nat.mod_lt _ (by omega)⟩
  let unshift (v : Fin 3) : Fin 3 := ⟨(v.val + p0.val) % 3, Nat.mod_lt _ (by omega)⟩
  have hinv : ∀ v : Fin 3, unshift (shift v) = v := by
    intro v; apply Fin.ext; dsimp only [unshift, shift]
    have hv := v.isLt; have hp := p0.isLt
    omega
  let c' : Fin n → Fin 3 := fun x => shift (c x)
  have hcp' : c' ⟨pos, hpos⟩ = ⟨0, by omega⟩ := by
    apply Fin.ext; dsimp only [c', shift, p0]
    have hp := (c ⟨pos, hpos⟩).isLt; omega
  have hbit : ∀ x : Fin n, (1 <<< pos).testBit x.val = true → x = ⟨pos, hpos⟩ := by
    intro x hx; rw [Nat.testBit_shiftLeft] at hx
    have hp := Bool.and_eq_true_iff.mp hx
    have hle : pos ≤ x.val := of_decide_eq_true hp.1
    have hsub : x.val - pos = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hp.2
    exact Fin.ext (by dsimp only; omega)
  obtain ⟨a, d, hd, hbd, col', hap'⟩ := checkVdW3_sound k n cert (1 <<< pos) 0 0 c' hchk
    (fun x hx => by rw [hbit x hx]; exact hcp') (fun _ h => by simp at h) (fun _ h => by simp at h)
  refine ⟨a, d, hd, hbd, unshift col', fun j => ?_⟩
  have hj := congrArg unshift (hap' j)
  dsimp only [c'] at hj; rwa [hinv] at hj

/-! #### Pure-Kernel Lower-Bound Witness Checker (`checkNoMonoAP`) -/

/-- Decidable check that a coloring list `W` of length `M` over `Fin r` has NO monochromatic `k`-AP! -/
def checkNoMonoAP (k r : Nat) (W : List Nat) : Bool :=
  let M := W.length
  W.all (fun v => decide (v < r)) &&
  (List.range M).all (fun a =>
    (List.range M).all (fun d =>
      if 1 ≤ d && a + (k - 1) * d < M then
        let c0 := W.getD a 0
        !(List.range k).all (fun j => W.getD (a + j * d) 0 == c0)
      else true))

theorem noMonoAP_of_witness {k r : Nat} (hk : 2 ≤ k) (W : List Nat)
    (hchk : checkNoMonoAP k r W = true) :
    ∃ c : Fin W.length → Fin r, ¬ HasMonoAP W.length k r c := by
  unfold checkNoMonoAP at hchk
  have h12 := Bool.and_eq_true_iff.mp hchk
  have hlt_all : ∀ x ∈ W, x < r := fun x hx => of_decide_eq_true ((List.all_eq_true.mp h12.1) x hx)
  have hno := h12.2
  have hgetD_lt : ∀ i : Fin W.length, W.getD i.val 0 < r := fun i => by
    have hmem : W[i.val]'i.isLt ∈ W := List.getElem_mem i.isLt
    have heq : W.getD i.val 0 = W[i.val]'i.isLt := by simp [List.getD]
    rw [heq]; exact hlt_all _ hmem
  let c : Fin W.length → Fin r := fun i => ⟨W.getD i.val 0, hgetD_lt i⟩
  refine ⟨c, ?_⟩
  rintro ⟨a, d, hd, hbd, col, hap⟩
  have ha_lt : a < W.length := by omega
  have hd_lt : d < W.length := by
    have h1 : 1 ≤ k - 1 := by omega
    have h2 : d ≤ (k - 1) * d := Nat.le_mul_of_pos_left d h1
    omega
  have hcheck_a := (List.all_eq_true.mp hno) a (List.mem_range.mpr ha_lt)
  have hcheck_d := (List.all_eq_true.mp hcheck_a) d (List.mem_range.mpr hd_lt)
  have hcond : (decide (1 ≤ d) && decide (a + (k - 1) * d < W.length)) = true := by
    simp [hd, hbd]
  simp only [hcond, ↓reduceIte, Bool.not_eq_true'] at hcheck_d
  have hc0 : c ⟨a, ha_lt⟩ = col := by
    have h0 := hap ⟨0, by omega⟩
    simpa using h0
  have hall_j : (List.range k).all (fun j => W.getD (a + j * d) 0 == W.getD a 0) = true := by
    rw [List.all_eq_true]; intro j hj
    have hjlt : j < k := List.mem_range.mp hj
    have hj_ap := hap ⟨j, hjlt⟩
    have hv1 : W.getD (a + j * d) 0 = col.val := congrArg Fin.val hj_ap
    have hv0 : W.getD a 0 = col.val := congrArg Fin.val hc0
    rw [hv1, hv0]; exact beq_self_eq_true _
  rw [hall_j] at hcheck_d; exact Bool.noConfusion hcheck_d

/-! #### Concrete Exact Van der Waerden Threshold Theorems (`W(3,2)=9`, `W(4,2)=35`, `W(3,3)=27`) -/

def witW32 : List Nat := [0, 0, 1, 1, 0, 0, 1, 1]
def witW42 : List Nat := [0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1]
def witW33 : List Nat := [0, 0, 1, 1, 0, 0, 1, 2, 1, 2, 2, 0, 2, 0, 0, 1, 0, 1, 1, 2, 0, 2, 2, 1, 2, 1]

theorem certW32_ok : checkVdW2 3 9 (1 <<< 4) 0 certW32 = true := by decide
theorem certW42_ok : checkVdW2 4 35 (1 <<< 17) 0 certW42 = true := by decide
theorem certW33_ok : checkVdW3 3 27 (1 <<< 13) 0 0 certW33 = true := by decide

/-- **CROWN THEOREM 5D-1 — EXACT VAN DER WAERDEN NUMBER `W(3, 2) = 9` (PURE KERNEL):** -/
theorem vdw_3_2_exact :
    (∃ c : Fin 8 → Fin 2, ¬ HasMonoAP 8 3 2 c) ∧
    (∀ c : Fin 9 → Fin 2, HasMonoAP 9 3 2 c) :=
  ⟨noMonoAP_of_witness (by omega) witW32 (by decide),
   vdw2_of_root_cert 3 9 4 (by omega) certW32 certW32_ok⟩

/-- **CROWN THEOREM 5D-2 — EXACT VAN DER WAERDEN NUMBER `W(4, 2) = 35` (PURE KERNEL):** -/
theorem vdw_4_2_exact :
    (∃ c : Fin 34 → Fin 2, ¬ HasMonoAP 34 4 2 c) ∧
    (∀ c : Fin 35 → Fin 2, HasMonoAP 35 4 2 c) :=
  ⟨noMonoAP_of_witness (by omega) witW42 (by decide),
   vdw2_of_root_cert 4 35 17 (by omega) certW42 certW42_ok⟩

/-- **CROWN THEOREM 5D-3 — EXACT VAN DER WAERDEN NUMBER `W(3, 3) = 27` (PURE KERNEL):** -/
theorem vdw_3_3_exact :
    (∃ c : Fin 26 → Fin 3, ¬ HasMonoAP 26 3 3 c) ∧
    (∀ c : Fin 27 → Fin 3, HasMonoAP 27 3 3 c) :=
  ⟨noMonoAP_of_witness (by omega) witW33 (by decide),
   vdw3_of_root_cert 3 27 13 (by omega) certW33 certW33_ok⟩

end SevenPillars.HalesJewettVdW
