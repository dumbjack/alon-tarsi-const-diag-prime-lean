module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/--
A latin square of order `n` is an `n × n` matrix with entries in `Fin n` such that each symbol
appears exactly once in every row and exactly once in every column.
-/
structure LatinSquare (n : ℕ) where
  mat : Matrix (Fin n) (Fin n) (Fin n)
  /-- Each row is a permutation of `Fin n`. -/
  row_injective : ∀ i, Function.Injective (mat i)
  /-- Each column is a permutation of `Fin n`. -/
  col_injective : ∀ j, Function.Injective (mat.transpose j)

namespace EvenOddLatinSquares

variable {n : ℕ}

/-- The `i`-th row of the latin square `L`, as a permutation of `Fin n`. -/
noncomputable def rowPerm (L : LatinSquare n) (i : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (L.mat i) (Finite.injective_iff_bijective.mp (L.row_injective i))

/-- The `j`-th column of the latin square `L`, as a permutation of `Fin n`. -/
noncomputable def colPerm (L : LatinSquare n) (j : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (L.mat.transpose j) (Finite.injective_iff_bijective.mp (L.col_injective j))

/-- The sign of a latin square: the product of the signs of all its rows and all its columns. -/
noncomputable def sign (L : LatinSquare n) : ℤˣ :=
  (∏ i, Equiv.Perm.sign (rowPerm L i)) * ∏ j, Equiv.Perm.sign (colPerm L j)

section Proof

private lemma latinSquare_ext {n : ℕ} {L₁ L₂ : LatinSquare n}
    (h : ∀ i j, L₁.mat i j = L₂.mat i j) : L₁ = L₂ := by
  cases L₁; cases L₂; congr 1; funext i j; exact h i j

private instance instFiniteLatinSquare (n : ℕ) : Finite (LatinSquare n) :=
  Finite.of_injective (fun L : LatinSquare n => L.mat) (fun _ _ h => by
    apply latinSquare_ext; intro i j; exact congr_fun (congr_fun h i) j)

private lemma int_units_sq (u : ℤˣ) : u ^ 2 = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

private lemma int_units_eq_one_of_pow_odd {u : ℤˣ} {p : ℕ} (hp : Odd p) (hup : u ^ p = 1) :
    u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rfl
  · exfalso
    rw [hp.neg_one_pow] at hup
    exact absurd hup (by decide)

private lemma rowPerm_apply' (L : LatinSquare n) (i j : Fin n) : rowPerm L i j = L.mat i j := rfl

private lemma colPerm_apply' (L : LatinSquare n) (i j : Fin n) : colPerm L j i = L.mat i j := rfl

/-- Permuting symbols of a Latin square by `τ`. -/
private def permSymbols {n : ℕ} (τ : Equiv.Perm (Fin n)) (L : LatinSquare n) : LatinSquare n where
  mat i j := τ (L.mat i j)
  row_injective i := τ.injective.comp (L.row_injective i)
  col_injective j := τ.injective.comp (L.col_injective j)

private lemma sign_permSymbols {n : ℕ} (τ : Equiv.Perm (Fin n)) (L : LatinSquare n) :
    sign (permSymbols τ L) = sign L := by
  have hrow : ∀ i, rowPerm (permSymbols τ L) i = τ * rowPerm L i := by
    intro i; ext j; rfl
  have hcol : ∀ j, colPerm (permSymbols τ L) j = τ * colPerm L j := by
    intro j; ext i; rfl
  unfold sign
  simp_rw [hrow, hcol, map_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hsq : Equiv.Perm.sign τ ^ n * Equiv.Perm.sign τ ^ n = 1 := by
    rw [← mul_pow, ← sq, int_units_sq, one_pow]
  calc (Equiv.Perm.sign τ ^ n * ∏ i, Equiv.Perm.sign (rowPerm L i)) *
        (Equiv.Perm.sign τ ^ n * ∏ j, Equiv.Perm.sign (colPerm L j))
      = (Equiv.Perm.sign τ ^ n * Equiv.Perm.sign τ ^ n) *
        ((∏ i, Equiv.Perm.sign (rowPerm L i)) * ∏ j, Equiv.Perm.sign (colPerm L j)) := by ac_rfl
    _ = (∏ i, Equiv.Perm.sign (rowPerm L i)) * ∏ j, Equiv.Perm.sign (colPerm L j) := by
        rw [hsq, one_mul]

/-- The case `p = 2`: both constant-diagonal Latin squares of order 2 are even. -/
private lemma const_diag_two :
    Nat.card {L : LatinSquare 2 // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = 1} ≠
      Nat.card {L : LatinSquare 2 // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = -1} := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x => by fin_cases x <;> simp
  have hsign : ∀ L : LatinSquare 2, (∃ c, ∀ i, L.mat i i = c) → sign L = 1 := by
    intro L ⟨c, hc⟩
    have h00 : L.mat 0 0 = c := hc 0
    have h11 : L.mat 1 1 = c := hc 1
    have h01 : L.mat 0 1 ≠ c := fun h => by
      have := L.row_injective 0 (h.trans h00.symm)
      exact absurd this (by decide)
    have h10 : L.mat 1 0 ≠ c := fun h => by
      have := L.col_injective 0 (h.trans h00.symm)
      exact absurd this (by decide)
    fin_cases c
    · have h01' : L.mat 0 1 = 1 := (hfin2 (L.mat 0 1)).resolve_left h01
      have h10' : L.mat 1 0 = 1 := (hfin2 (L.mat 1 0)).resolve_left h10
      have hr0 : rowPerm L 0 = 1 := by ext j; fin_cases j <;> simp [rowPerm_apply', h00, h01']
      have hr1 : rowPerm L 1 = Equiv.swap 0 1 := by
        ext j; fin_cases j <;> simp [rowPerm_apply', h10', h11]
      have hc0 : colPerm L 0 = 1 := by ext i; fin_cases i <;> simp [colPerm_apply', h00, h10']
      have hc1 : colPerm L 1 = Equiv.swap 0 1 := by
        ext i; fin_cases i <;> simp [colPerm_apply', h01', h11]
      unfold sign
      simp [Fin.prod_univ_two, hr0, hr1, hc0, hc1, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    · have h01' : L.mat 0 1 = 0 := (hfin2 (L.mat 0 1)).resolve_right h01
      have h10' : L.mat 1 0 = 0 := (hfin2 (L.mat 1 0)).resolve_right h10
      have hr0 : rowPerm L 0 = Equiv.swap 0 1 := by
        ext j; fin_cases j <;> simp [rowPerm_apply', h00, h01']
      have hr1 : rowPerm L 1 = 1 := by ext j; fin_cases j <;> simp [rowPerm_apply', h10', h11]
      have hc0 : colPerm L 0 = Equiv.swap 0 1 := by
        ext i; fin_cases i <;> simp [colPerm_apply', h00, h10']
      have hc1 : colPerm L 1 = 1 := by ext i; fin_cases i <;> simp [colPerm_apply', h01', h11]
      unfold sign
      simp [Fin.prod_univ_two, hr0, hr1, hc0, hc1, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  have hempty : IsEmpty {L : LatinSquare 2 // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = -1} :=
    ⟨fun ⟨L, hc, hs⟩ => by
      have h1 := hsign L hc
      rw [h1] at hs
      exact absurd hs (by decide)⟩
  let L0 : LatinSquare 2 :=
    { mat := fun i j => if i = j then 0 else 1
      row_injective := by intro i a b h; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all
      col_injective := by
        intro j a b h
        change (if a = j then (0 : Fin 2) else 1) = (if b = j then 0 else 1) at h
        fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all }
  have hL0c : ∃ c, ∀ i, L0.mat i i = c := ⟨0, fun i => by simp [L0]⟩
  have hne : Nonempty {L : LatinSquare 2 // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = 1} :=
    ⟨⟨L0, hL0c, hsign L0 hL0c⟩⟩
  rw [Nat.card_eq_zero.mpr (Or.inl hempty)]
  exact Nat.ne_of_gt Nat.card_pos

/-- Unipotent Latin squares of order `p` (constant main diagonal `0`). -/
private abbrev Unipotent (p : ℕ) [NeZero p] :=
  {L : LatinSquare p // ∀ i : Fin p, L.mat i i = 0}

/-- Equivalence reducing constant-diagonal Latin squares of a given sign to `Fin p ×` unipotent ones. -/
private noncomputable def constDiagEquiv (p : ℕ) [NeZero p] (s : ℤˣ) :
    {L : LatinSquare p // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = s} ≃
      Fin p × {L : Unipotent p // sign L.1 = s} where
  toFun := fun ⟨L, hc, hs⟩ =>
    let c := L.mat 0 0
    let τ := Equiv.swap c (0 : Fin p)
    ⟨c, ⟨⟨permSymbols τ L, fun i => by
      obtain ⟨c', hc'⟩ := hc
      have hcc' : c = c' := hc' 0
      simp only [permSymbols, hc' i, ← hcc', τ, Equiv.swap_apply_left]⟩,
      by rw [sign_permSymbols, hs]⟩⟩
  invFun := fun ⟨c, ⟨⟨L, hL⟩, hs⟩⟩ =>
    let τ := Equiv.swap c (0 : Fin p)
    ⟨permSymbols τ L,
      ⟨c, fun i => by simp only [permSymbols, hL i, τ, Equiv.swap_apply_right]⟩,
      by rw [sign_permSymbols, hs]⟩
  left_inv := fun ⟨L, _, _⟩ => by
    ext1
    apply latinSquare_ext
    intro i j
    simp only [permSymbols, Equiv.swap_apply_self]
  right_inv := fun ⟨c, ⟨⟨L, hL⟩, _⟩⟩ => by
    have h0 : (permSymbols (Equiv.swap c (0 : Fin p)) L).mat 0 0 = c := by
      simp only [permSymbols, hL 0, Equiv.swap_apply_right]
    apply Prod.ext h0
    ext1; ext1
    apply latinSquare_ext
    intro i j
    change Equiv.swap ((permSymbols (Equiv.swap c 0) L).mat 0 0) 0
      ((Equiv.swap c 0) (L.mat i j)) = L.mat i j
    rw [h0, Equiv.swap_apply_self]

/-- The permutation `i ↦ i + k` on `Fin p` induced by `k : ZMod p`. -/
private def addPerm {p : ℕ} [NeZero p] (k : ZMod p) : Equiv.Perm (Fin p) :=
  (ZMod.finEquiv p).toEquiv.trans ((Equiv.addRight k).trans (ZMod.finEquiv p).toEquiv.symm)

private lemma addPerm_apply {p : ℕ} [NeZero p] (k : ZMod p) (i : Fin p) :
    addPerm k i = (ZMod.finEquiv p).symm (ZMod.finEquiv p i + k) := rfl

private lemma addPerm_zero {p : ℕ} [NeZero p] : addPerm (0 : ZMod p) = 1 := by
  ext i; simp [addPerm_apply]

private lemma addPerm_add {p : ℕ} [NeZero p] (a b : ZMod p) :
    addPerm (a + b) = addPerm b * addPerm a := by
  ext i; simp [addPerm_apply, add_assoc]

/-- Simultaneous cyclic shift of rows and columns by `k : ZMod p`. -/
private def shiftSquare {p : ℕ} [NeZero p] (k : ZMod p) (L : LatinSquare p) : LatinSquare p where
  mat i j := L.mat (addPerm k i) (addPerm k j)
  row_injective i := (L.row_injective (addPerm k i)).comp (addPerm k).injective
  col_injective j := (L.col_injective (addPerm k j)).comp (addPerm k).injective

private lemma sign_shiftSquare {p : ℕ} [NeZero p] (k : ZMod p) (L : LatinSquare p) :
    sign (shiftSquare k L) = sign L := by
  have hrow : ∀ i, rowPerm (shiftSquare k L) i = rowPerm L (addPerm k i) * addPerm k := by
    intro i; ext j; rfl
  have hcol : ∀ j, colPerm (shiftSquare k L) j = colPerm L (addPerm k j) * addPerm k := by
    intro j; ext i; rfl
  unfold sign
  simp_rw [hrow, hcol, map_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hpr : (∏ i : Fin p, Equiv.Perm.sign (rowPerm L (addPerm k i))) =
      ∏ i : Fin p, Equiv.Perm.sign (rowPerm L i) :=
    Fintype.prod_equiv (addPerm k) _ _ (fun _ => rfl)
  have hpc : (∏ j : Fin p, Equiv.Perm.sign (colPerm L (addPerm k j))) =
      ∏ j : Fin p, Equiv.Perm.sign (colPerm L j) :=
    Fintype.prod_equiv (addPerm k) _ _ (fun _ => rfl)
  rw [hpr, hpc]
  have hsq : Equiv.Perm.sign (addPerm k) ^ p * Equiv.Perm.sign (addPerm k) ^ p = 1 := by
    rw [← mul_pow, ← sq, int_units_sq, one_pow]
  calc ((∏ i, Equiv.Perm.sign (rowPerm L i)) * Equiv.Perm.sign (addPerm k) ^ p) *
        ((∏ j, Equiv.Perm.sign (colPerm L j)) * Equiv.Perm.sign (addPerm k) ^ p)
      = (Equiv.Perm.sign (addPerm k) ^ p * Equiv.Perm.sign (addPerm k) ^ p) *
        ((∏ i, Equiv.Perm.sign (rowPerm L i)) * ∏ j, Equiv.Perm.sign (colPerm L j)) := by ac_rfl
    _ = (∏ i, Equiv.Perm.sign (rowPerm L i)) * ∏ j, Equiv.Perm.sign (colPerm L j) := by
        rw [hsq, one_mul]

private lemma sign_addPerm_eq_one {p : ℕ} [NeZero p] (hp : Odd p) (k : ZMod p) :
    Equiv.Perm.sign (addPerm k) = 1 := by
  apply int_units_eq_one_of_pow_odd hp
  have hpow : ∀ m : ℕ, addPerm ((m : ZMod p) * k) = addPerm k ^ m := by
    intro m
    induction m with
    | zero => simp [addPerm_zero]
    | succ m ih =>
      rw [Nat.cast_succ, add_mul, one_mul, addPerm_add, ih, pow_succ']
  have hp0 : ((p : ZMod p) * k) = 0 := by simp
  have h1 : addPerm k ^ p = 1 := by
    rw [← hpow p, hp0, addPerm_zero]
  rw [← map_pow, h1, map_one]

/-- The permutation `i ↦ -i` on `Fin p`. -/
private def negPerm (p : ℕ) [NeZero p] : Equiv.Perm (Fin p) :=
  (ZMod.finEquiv p).toEquiv.trans ((Equiv.neg (ZMod p)).trans (ZMod.finEquiv p).toEquiv.symm)

private lemma negPerm_apply {p : ℕ} [NeZero p] (i : Fin p) :
    negPerm p i = (ZMod.finEquiv p).symm (-ZMod.finEquiv p i) := rfl

/-- The circulant unipotent Latin square `L_f(i, j) = f(j - i)` for `f 0 = 0`. -/
private def circulantSquare {p : ℕ} [NeZero p] (f : {f : Equiv.Perm (Fin p) // f 0 = 0}) :
    Unipotent p :=
  ⟨{ mat := fun i j => f.1 ((ZMod.finEquiv p).symm (ZMod.finEquiv p j - ZMod.finEquiv p i))
     row_injective := fun i a b hab => by
       have h1 := f.1.injective hab
       have h2 := (ZMod.finEquiv p).symm.injective h1
       exact (ZMod.finEquiv p).injective (sub_left_inj.mp h2)
     col_injective := fun j a b hab => by
       have h1 := f.1.injective hab
       have h2 := (ZMod.finEquiv p).symm.injective h1
       exact (ZMod.finEquiv p).injective (sub_right_inj.mp h2) },
   fun i => by
     have h0 : (ZMod.finEquiv p).symm (0 : ZMod p) = (0 : Fin p) := by
       apply (ZMod.finEquiv p).injective
       simp [ZMod.finEquiv]
     simp [sub_self, h0, f.2]⟩

private lemma sign_circulantSquare {p : ℕ} [NeZero p] (hp : Odd p)
    (f : {f : Equiv.Perm (Fin p) // f 0 = 0}) :
    sign (circulantSquare f).1 = Equiv.Perm.sign (negPerm p) := by
  have hrow : ∀ i, rowPerm (circulantSquare f).1 i = f.1 * addPerm (-ZMod.finEquiv p i) := by
    intro i; ext j
    simp [rowPerm_apply', circulantSquare, addPerm_apply, sub_eq_add_neg]
  have hcol : ∀ j, colPerm (circulantSquare f).1 j =
      f.1 * addPerm (ZMod.finEquiv p j) * negPerm p := by
    intro j; ext i
    simp [colPerm_apply', circulantSquare, addPerm_apply, negPerm_apply, sub_eq_add_neg, add_comm]
  unfold sign
  simp_rw [hrow, hcol, map_mul, sign_addPerm_eq_one hp, mul_one,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfsq : Equiv.Perm.sign f.1 ^ p * Equiv.Perm.sign f.1 ^ p = 1 := by
    rw [← mul_pow, ← sq, int_units_sq, one_pow]
  have hnegpow : Equiv.Perm.sign (negPerm p) ^ p = Equiv.Perm.sign (negPerm p) := by
    obtain ⟨m, rfl⟩ := hp
    rw [pow_add, pow_mul, int_units_sq, one_pow, one_mul, pow_one]
  calc Equiv.Perm.sign f.1 ^ p * (Equiv.Perm.sign f.1 ^ p * Equiv.Perm.sign (negPerm p) ^ p)
      = (Equiv.Perm.sign f.1 ^ p * Equiv.Perm.sign f.1 ^ p) * Equiv.Perm.sign (negPerm p) ^ p := by
          ac_rfl
    _ = Equiv.Perm.sign (negPerm p) := by rw [hfsq, one_mul, hnegpow]

/-- Action of `Multiplicative (ZMod p)` on `{L : Unipotent p // sign L.1 = s}`. -/
private instance instUnipotentSignAction (p : ℕ) [NeZero p] (s : ℤˣ) :
    MulAction (Multiplicative (ZMod p)) {L : Unipotent p // sign L.1 = s} where
  smul g x :=
    let k := Multiplicative.toAdd g
    ⟨⟨shiftSquare k x.1.1, fun i => by
        simp only [shiftSquare]; exact x.1.2 _⟩,
      by rw [sign_shiftSquare, x.2]⟩
  one_smul x := by
    ext1; ext1; apply latinSquare_ext; intro i j
    change x.1.1.mat (addPerm 0 i) (addPerm 0 j) = x.1.1.mat i j
    rw [addPerm_zero]; rfl
  mul_smul g₁ g₂ x := by
    ext1; ext1; apply latinSquare_ext; intro i j
    change x.1.1.mat (addPerm (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂) i)
        (addPerm (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂) j) =
      x.1.1.mat (addPerm (Multiplicative.toAdd g₂) (addPerm (Multiplicative.toAdd g₁) i))
        (addPerm (Multiplicative.toAdd g₂) (addPerm (Multiplicative.toAdd g₁) j))
    simp only [addPerm_add, Equiv.Perm.mul_apply]

private lemma card_perm_fix_zero (p : ℕ) [NeZero p] :
    Nat.card {f : Equiv.Perm (Fin p) // f 0 = 0} = (p - 1).factorial := by
  let e : {f : Equiv.Perm (Fin p) // f 0 = 0} ≃ Equiv.Perm {x : Fin p // x ≠ 0} :=
    { toFun := fun ⟨f, hf⟩ =>
        { toFun := fun ⟨x, hx⟩ => ⟨f x, fun h => hx (f.injective (h.trans hf.symm))⟩
          invFun := fun ⟨y, hy⟩ => ⟨f.symm y, fun h => hy (by rw [← f.apply_symm_apply y, h, hf])⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (f.symm_apply_apply x)
          right_inv := fun ⟨y, _⟩ => Subtype.ext (f.apply_symm_apply y) }
      invFun := fun g =>
        ⟨{ toFun := fun x => if hx : x = 0 then 0 else (g ⟨x, hx⟩).1
           invFun := fun y => if hy : y = 0 then 0 else (g.symm ⟨y, hy⟩).1
           left_inv := fun x => by
             by_cases hx : x = 0
             · simp [hx]
             · have hgx : (g ⟨x, hx⟩).1 ≠ 0 := (g ⟨x, hx⟩).2
               simp [hx, hgx]
           right_inv := fun y => by
             by_cases hy : y = 0
             · simp [hy]
             · have hgy : (g.symm ⟨y, hy⟩).1 ≠ 0 := (g.symm ⟨y, hy⟩).2
               simp [hy, hgy] },
         by simp⟩
      left_inv := fun ⟨f, hf⟩ => by
        ext x
        by_cases hx : x = 0
        · simp [hx, hf]
        · simp [hx]
      right_inv := fun g => by
        ext ⟨x, hx⟩
        simp [hx] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm]
  have hcard : Fintype.card {x : Fin p // x ≠ 0} = p - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hcard]

private lemma const_diag_odd_prime (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.card {L : LatinSquare p // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = 1} ≠
      Nat.card {L : LatinSquare p // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = -1} := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two hp2
  rw [Nat.card_congr (constDiagEquiv p 1), Nat.card_congr (constDiagEquiv p (-1)),
    Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin]
  intro hEq
  have hU : Nat.card {L : Unipotent p // sign L.1 = 1} =
      Nat.card {L : Unipotent p // sign L.1 = -1} :=
    Nat.eq_of_mul_eq_mul_left hp.pos hEq
  have hpg : IsPGroup p (Multiplicative (ZMod p)) := by
    rw [IsPGroup.iff_card]
    refine ⟨1, ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card, pow_one]
  have hmod1 : Nat.card {L : Unipotent p // sign L.1 = 1} ≡
      Nat.card (MulAction.fixedPoints (Multiplicative (ZMod p))
        {L : Unipotent p // sign L.1 = 1}) [MOD p] :=
    hpg.card_modEq_card_fixedPoints _
  have hmod2 : Nat.card {L : Unipotent p // sign L.1 = -1} ≡
      Nat.card (MulAction.fixedPoints (Multiplicative (ZMod p))
        {L : Unipotent p // sign L.1 = -1}) [MOD p] :=
    hpg.card_modEq_card_fixedPoints _
  have hfix_mod :
      Nat.card (MulAction.fixedPoints (Multiplicative (ZMod p))
        {L : Unipotent p // sign L.1 = 1}) ≡
      Nat.card (MulAction.fixedPoints (Multiplicative (ZMod p))
        {L : Unipotent p // sign L.1 = -1}) [MOD p] :=
    hmod1.symm.trans (hU ▸ hmod2)
  have hfix_char : ∀ (s : ℤˣ) (x : {L : Unipotent p // sign L.1 = s}),
      x ∈ MulAction.fixedPoints (Multiplicative (ZMod p)) {L : Unipotent p // sign L.1 = s} ↔
      ∃ f : {f : Equiv.Perm (Fin p) // f 0 = 0}, x.1 = circulantSquare f := by
    intro s x
    constructor
    · intro hx
      let f0 : Equiv.Perm (Fin p) := rowPerm x.1.1 0
      have hf0 : f0 0 = 0 := x.1.2 0
      refine ⟨⟨f0, hf0⟩, ?_⟩
      ext1
      apply latinSquare_ext
      intro i j
      have hact := hx (Multiplicative.ofAdd (-ZMod.finEquiv p i))
      have hmat : ((Multiplicative.ofAdd (-ZMod.finEquiv p i)) • x).1.1.mat i j = x.1.1.mat i j := by
        rw [hact]
      change x.1.1.mat i j =
        x.1.1.mat 0 ((ZMod.finEquiv p).symm (ZMod.finEquiv p j - ZMod.finEquiv p i))
      rw [← hmat]
      change x.1.1.mat (addPerm (-ZMod.finEquiv p i) i) (addPerm (-ZMod.finEquiv p i) j) =
        x.1.1.mat 0 ((ZMod.finEquiv p).symm (ZMod.finEquiv p j - ZMod.finEquiv p i))
      have h0 : (ZMod.finEquiv p).symm (0 : ZMod p) = (0 : Fin p) := by
        apply (ZMod.finEquiv p).injective
        simp [ZMod.finEquiv]
      simp only [addPerm_apply, add_neg_cancel, h0, sub_eq_add_neg]
    · rintro ⟨f, hf⟩ g
      ext1; ext1
      apply latinSquare_ext
      intro i j
      have h1 : x.1.1.mat = (circulantSquare f).1.mat := congrArg (fun u => u.1.mat) hf
      change x.1.1.mat (addPerm (Multiplicative.toAdd g) i) (addPerm (Multiplicative.toAdd g) j) =
        x.1.1.mat i j
      rw [h1]
      simp [circulantSquare, addPerm_apply, add_sub_add_right_eq_sub]
  have hcard_eq : ∀ (s : ℤˣ),
      (Equiv.Perm.sign (negPerm p) = s →
        Nat.card (MulAction.fixedPoints (Multiplicative (ZMod p))
          {L : Unipotent p // sign L.1 = s}) = (p - 1).factorial) ∧
      (Equiv.Perm.sign (negPerm p) ≠ s →
        Nat.card (MulAction.fixedPoints (Multiplicative (ZMod p))
          {L : Unipotent p // sign L.1 = s}) = 0) := by
    intro s
    constructor
    · intro hcs
      let e : {f : Equiv.Perm (Fin p) // f 0 = 0} ≃
          MulAction.fixedPoints (Multiplicative (ZMod p)) {L : Unipotent p // sign L.1 = s} :=
        { toFun := fun f =>
            ⟨⟨circulantSquare f, by rw [sign_circulantSquare hodd, hcs]⟩,
              (hfix_char s _).mpr ⟨f, rfl⟩⟩
          invFun := fun ⟨x, _⟩ =>
            ⟨rowPerm x.1.1 0, x.1.2 0⟩
          left_inv := fun f => by
            ext j
            simp [rowPerm_apply', circulantSquare]
          right_inv := fun ⟨x, hx⟩ => by
            obtain ⟨f, hf⟩ := (hfix_char s x).mp hx
            ext1; ext1; ext1
            apply latinSquare_ext
            intro i j
            have h1 : x.1.1.mat = (circulantSquare f).1.mat := congrArg (fun u => u.1.mat) hf
            simp [circulantSquare, rowPerm_apply', h1] }
      rw [← Nat.card_congr e, card_perm_fix_zero]
    · intro hcs
      have hempty : IsEmpty (MulAction.fixedPoints (Multiplicative (ZMod p))
          {L : Unipotent p // sign L.1 = s}) :=
        ⟨fun ⟨x, hx⟩ => by
          obtain ⟨f, hf⟩ := (hfix_char s x).mp hx
          have hs := x.2
          rw [hf, sign_circulantSquare hodd] at hs
          exact hcs hs⟩
      exact Nat.card_eq_zero.mpr (Or.inl hempty)
  have hnotdvd : ¬ p ∣ (p - 1).factorial := by
    rw [Nat.Prime.dvd_factorial hp]
    have := hp.two_le
    omega
  rcases Int.units_eq_one_or (Equiv.Perm.sign (negPerm p)) with hc0 | hc0
  · rw [(hcard_eq 1).1 hc0, (hcard_eq (-1)).2 (by rw [hc0]; decide)] at hfix_mod
    exact hnotdvd (Nat.modEq_zero_iff_dvd.mp hfix_mod)
  · rw [(hcard_eq 1).2 (by rw [hc0]; decide), (hcard_eq (-1)).1 hc0] at hfix_mod
    exact hnotdvd (Nat.modEq_zero_iff_dvd.mp hfix_mod.symm)

end Proof

/-- Zappa's extension holds for every prime order [Dr98]. -/
theorem alon_tarsi.variants.const_diag_prime (p : ℕ) (hp : p.Prime) :
    Nat.card {L : LatinSquare p // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = 1} ≠
      Nat.card {L : LatinSquare p // (∃ c, ∀ i, L.mat i i = c) ∧ sign L = -1} := by
  by_cases hp2 : p = 2
  · subst hp2; exact const_diag_two
  · exact const_diag_odd_prime p hp hp2

end EvenOddLatinSquares
