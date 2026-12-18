import Mathlib
import Target

/-!
Barry's Conjecture 13 on Hankel determinants of g(x) = x + 1 / r(x^2) and binary run counts.

Proof outline:
1. Using the Rueppel functional equation r(x) = 1 + x * r(x^2) and b(x) = 1 / r(x),
   the series c(x) = (1 - b(x)) / x satisfies g(x) * c(x) = 1.
2. Two general reciprocal Hankel determinant identities (proved via lower-triangular
   Toeplitz inverses) give H(u, k, 2) = (-1)^k * H(f, k + 1, 0) and
   H(u, k, 1) = (-1)^k * H(f, k, 1) for any reciprocal power series f * u = 1.
3. Applying these to (g, c) gives H(b, k, 3) = H(g, k + 1, 0), and applying them to
   (r, b) reduces H(b, k, 0/1/2) to the Hankel determinants of r, which are evaluated
   by even/odd block splitting.
4. Even/odd block splitting of the Hankel matrix of g gives a rank-1 off-diagonal
   perturbation whose determinant satisfies
     H(g, m, 0) = H(b, p, 0) * H(b, q, 1) - H(b, p - 1, 2) * H(g, q, 0)
   for p = (m + 1) / 2, q = m / 2 >= 1.
5. Strong induction on m >= 1 yields H(g, m, 0) = -H(b, m, 1) * runCount(m), and
   since H(b, m, 1)^2 = 1 we conclude |H(g, n + 1, 0)| = runCount(n + 1).
-/

private def rueppelFn (k : ℕ) : ℤ :=
  if k + 1 = 2 ^ Nat.log2 (k + 1) then 1 else 0

private def hankelMat (s : ℕ → ℤ) (k d : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => s (i.val + j.val + d)

private def mhMat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => rueppelFn (i.val + j.val)

private def mHMat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => rueppelFn (i.val + j.val + 1)

private def mH2Mat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => rueppelFn (i.val + j.val + 2)

private def hdet (m : ℕ) : ℤ := (mhMat m).det

private def Hdet (m : ℕ) : ℤ := (mHMat m).det

private def H2det (m : ℕ) : ℤ := (mH2Mat m).det

private lemma rueppelFn_zero : rueppelFn 0 = 1 := by
  decide

private lemma log2_two_mul {a : ℕ} (ha : a ≠ 0) : Nat.log2 (2 * a) = Nat.log2 a + 1 := by
  rw [Nat.log2_eq_iff (by omega)]
  have h1 := Nat.log2_self_le ha
  have h2 := Nat.lt_log2_self (n := a)
  constructor
  · rw [pow_succ]; omega
  · rw [pow_succ, pow_succ]; omega

private lemma log2_two_mul_add_one {a : ℕ} (ha : a ≠ 0) :
    Nat.log2 (2 * a + 1) = Nat.log2 a + 1 := by
  rw [Nat.log2_eq_iff (by omega)]
  have h1 := Nat.log2_self_le ha
  have h2 := Nat.lt_log2_self (n := a)
  constructor
  · rw [pow_succ]; omega
  · rw [pow_succ, pow_succ]; omega

private lemma rueppelFn_two_mul_add_one (t : ℕ) : rueppelFn (2 * t + 1) = rueppelFn t := by
  unfold rueppelFn
  have h1 : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
  rw [h1, log2_two_mul (by omega), pow_succ']
  have hiff : 2 * (t + 1) = 2 * 2 ^ Nat.log2 (t + 1) ↔ t + 1 = 2 ^ Nat.log2 (t + 1) := by omega
  simp [hiff]

private lemma rueppelFn_two_mul_add_two (t : ℕ) : rueppelFn (2 * t + 2) = 0 := by
  unfold rueppelFn
  have hne : 2 * t + 2 + 1 ≠ 2 ^ Nat.log2 (2 * t + 2 + 1) := by
    intro heq
    have hge : 1 ≤ Nat.log2 (2 * t + 2 + 1) := by
      rw [Nat.le_log2 (by omega)]
      omega
    have heven : 2 ∣ 2 ^ Nat.log2 (2 * t + 2 + 1) := dvd_pow_self 2 (by omega)
    rw [← heq] at heven
    omega
  simp [hne]

private def swapPrefix (k : ℕ) : ℕ → Equiv.Perm (Fin k ⊕ Fin k)
  | 0 => 1
  | j + 1 =>
    if h : j < k then
      Equiv.swap (Sum.inl ⟨j, h⟩) (Sum.inr ⟨j, h⟩) * swapPrefix k j
    else
      swapPrefix k j

private lemma swapPrefix_apply_inl (k j : ℕ) (i : Fin k) :
    swapPrefix k j (Sum.inl i) = if i.val < j then Sum.inr i else Sum.inl i := by
  induction j with
  | zero => simp [swapPrefix]
  | succ j ih =>
    unfold swapPrefix
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply, ih]
      by_cases hij : i.val < j
      · have hne1 : Sum.inr i ≠ (Sum.inl ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by simp
        have hne2 : Sum.inr i ≠ (Sum.inr ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by
          intro h; cases h; dsimp at *; omega
        have hij1 : i.val < j + 1 := by omega
        simp [hij, hij1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · by_cases heq : i.val = j
        · have hi : i = ⟨j, hjk⟩ := Fin.ext heq
          subst hi
          simp
        · have hne1 : Sum.inl i ≠ (Sum.inl ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by
            intro h; cases h; dsimp at *; omega
          have hne2 : Sum.inl i ≠ (Sum.inr ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by simp
          have hij1 : ¬(i.val < j + 1) := by omega
          simp [hij, hij1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · simp only [hjk, ↓reduceDIte, ih]
      have h1 : i.val < j ↔ i.val < j + 1 := by omega
      simp [h1]

private lemma swapPrefix_apply_inr (k j : ℕ) (i : Fin k) :
    swapPrefix k j (Sum.inr i) = if i.val < j then Sum.inl i else Sum.inr i := by
  induction j with
  | zero => simp [swapPrefix]
  | succ j ih =>
    unfold swapPrefix
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply, ih]
      by_cases hij : i.val < j
      · have hne1 : Sum.inl i ≠ (Sum.inl ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by
          intro h; cases h; dsimp at *; omega
        have hne2 : Sum.inl i ≠ (Sum.inr ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by simp
        have hij1 : i.val < j + 1 := by omega
        simp [hij, hij1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · by_cases heq : i.val = j
        · have hi : i = ⟨j, hjk⟩ := Fin.ext heq
          subst hi
          simp
        · have hne1 : Sum.inr i ≠ (Sum.inl ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by simp
          have hne2 : Sum.inr i ≠ (Sum.inr ⟨j, hjk⟩ : Fin k ⊕ Fin k) := by
            intro h; cases h; dsimp at *; omega
          have hij1 : ¬(i.val < j + 1) := by omega
          simp [hij, hij1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · simp only [hjk, ↓reduceDIte, ih]
      have h1 : i.val < j ↔ i.val < j + 1 := by omega
      simp [h1]

private lemma swapPrefix_eq_sumComm (k : ℕ) :
    swapPrefix k k = Equiv.sumComm (Fin k) (Fin k) := by
  ext x
  cases x with
  | inl i => simp [swapPrefix_apply_inl, i.isLt]
  | inr i => simp [swapPrefix_apply_inr, i.isLt]

private lemma sign_swapPrefix (k j : ℕ) (hj : j ≤ k) :
    ((Equiv.Perm.sign (swapPrefix k j) : ℤ)) = (-1 : ℤ) ^ j := by
  induction j with
  | zero => simp [swapPrefix]
  | succ j ih =>
    have hjk : j < k := by omega
    simp only [swapPrefix, hjk, ↓reduceDIte, map_mul, Units.val_mul]
    rw [Equiv.Perm.sign_swap (by simp), ih (by omega)]
    simp [pow_succ']

private lemma sign_sumComm_fin (k : ℕ) :
    ((Equiv.Perm.sign (Equiv.sumComm (Fin k) (Fin k)) : ℤ)) = (-1 : ℤ) ^ k := by
  rw [← swapPrefix_eq_sumComm]
  exact sign_swapPrefix k k (le_refl k)

private lemma det_fromBlocks_zero₂₂ {k : ℕ} (E A C : Matrix (Fin k) (Fin k) ℤ) :
    (Matrix.fromBlocks E A C 0).det = (-1 : ℤ) ^ k * A.det * C.det := by
  let σ : Equiv.Perm (Fin k ⊕ Fin k) := Equiv.sumComm (Fin k) (Fin k)
  have hsub : (Matrix.fromBlocks E A C 0).submatrix σ id = Matrix.fromBlocks C 0 E A := by
    ext x y
    cases x <;> cases y <;> rfl
  have hperm := Matrix.det_permute σ (Matrix.fromBlocks E A C 0)
  rw [hsub, Matrix.det_fromBlocks_zero₁₂, sign_sumComm_fin, Int.cast_id] at hperm
  have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    (Matrix.fromBlocks E A C 0).det
        = (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * (Matrix.fromBlocks E A C 0).det) := by
          rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℤ) ^ k * (C.det * A.det) := by rw [← hperm]
    _ = (-1 : ℤ) ^ k * A.det * C.det := by ring

private lemma det_fromBlocks_zero₁₁ {k : ℕ} (B C D : Matrix (Fin k) (Fin k) ℤ) :
    (Matrix.fromBlocks 0 B C D).det = (-1 : ℤ) ^ k * B.det * C.det := by
  let σ : Equiv.Perm (Fin k ⊕ Fin k) := Equiv.sumComm (Fin k) (Fin k)
  have hsub : (Matrix.fromBlocks 0 B C D).submatrix σ id = Matrix.fromBlocks C D 0 B := by
    ext x y
    cases x <;> cases y <;> rfl
  have hperm := Matrix.det_permute σ (Matrix.fromBlocks 0 B C D)
  rw [hsub, Matrix.det_fromBlocks_zero₂₁, sign_sumComm_fin, Int.cast_id] at hperm
  have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    (Matrix.fromBlocks 0 B C D).det
        = (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * (Matrix.fromBlocks 0 B C D).det) := by
          rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℤ) ^ k * (C.det * B.det) := by rw [← hperm]
    _ = (-1 : ℤ) ^ k * B.det * C.det := by ring

private def evenOddEquiv (m : ℕ) : Fin ((m + 1) / 2) ⊕ Fin (m / 2) ≃ Fin m where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by omega⟩
  invFun x :=
    if h : x.val % 2 = 0 then
      Sum.inl ⟨x.val / 2, by omega⟩
    else
      Sum.inr ⟨x.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i =>
      simp only [show (2 * i.val) % 2 = 0 by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    | inr j =>
      simp only [show ¬((2 * j.val + 1) % 2 = 0) by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv x := by
    by_cases h : x.val % 2 = 0
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega

private lemma Hdet_rec (m : ℕ) : Hdet m = hdet ((m + 1) / 2) * Hdet (m / 2) := by
  unfold Hdet hdet
  have hsub :
      (mHMat m).submatrix (evenOddEquiv m) (evenOddEquiv m) =
        Matrix.fromBlocks (mhMat ((m + 1) / 2)) 0 0 (mHMat (m / 2)) := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, mHMat, mhMat, Matrix.of_apply, evenOddEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁]
        have h1 : 2 * i.val + 2 * j.val + 1 = 2 * (i.val + j.val) + 1 := by omega
        rw [h1, rueppelFn_two_mul_add_one]
      | inr j =>
        simp only [Matrix.submatrix_apply, mHMat, Matrix.of_apply, evenOddEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have h1 : 2 * i.val + (2 * j.val + 1) + 1 = 2 * (i.val + j.val) + 2 := by omega
        rw [h1, rueppelFn_two_mul_add_two]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, mHMat, Matrix.of_apply, evenOddEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have h1 : 2 * i.val + 1 + 2 * j.val + 1 = 2 * (i.val + j.val) + 2 := by omega
        rw [h1, rueppelFn_two_mul_add_two]
      | inr j =>
        simp only [Matrix.submatrix_apply, mHMat, Matrix.of_apply, evenOddEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂]
        have h1 : 2 * i.val + 1 + (2 * j.val + 1) + 1 = 2 * (i.val + j.val + 1) + 1 := by omega
        rw [h1, rueppelFn_two_mul_add_one]
  rw [← Matrix.det_submatrix_equiv_self (evenOddEquiv m) (mHMat m), hsub,
    Matrix.det_fromBlocks_zero₂₁]

private def evenOddEquivEven (k : ℕ) : Fin k ⊕ Fin k ≃ Fin (2 * k) where
  toFun
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr j => ⟨2 * j.val + 1, by omega⟩
  invFun x :=
    if h : x.val % 2 = 0 then
      Sum.inl ⟨x.val / 2, by omega⟩
    else
      Sum.inr ⟨x.val / 2, by omega⟩
  left_inv x := by
    cases x with
    | inl i =>
      simp only [show (2 * i.val) % 2 = 0 by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    | inr j =>
      simp only [show ¬((2 * j.val + 1) % 2 = 0) by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv x := by
    by_cases h : x.val % 2 = 0
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega

private lemma hdet_even (k : ℕ) : hdet (2 * k) = (-1 : ℤ) ^ k * hdet k ^ 2 := by
  unfold hdet
  let E : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => rueppelFn (2 * i.val + 2 * j.val)
  have hsub :
      (mhMat (2 * k)).submatrix (evenOddEquivEven k) (evenOddEquivEven k) =
        Matrix.fromBlocks E (mhMat k) (mhMat k) 0 := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp [Matrix.submatrix_apply, mhMat, evenOddEquivEven, E]
      | inr j =>
        simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂]
        have h1 : 2 * i.val + (2 * j.val + 1) = 2 * (i.val + j.val) + 1 := by omega
        rw [h1, rueppelFn_two_mul_add_one]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁]
        have h1 : 2 * i.val + 1 + 2 * j.val = 2 * (i.val + j.val) + 1 := by omega
        rw [h1, rueppelFn_two_mul_add_one]
      | inr j =>
        simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        have h1 : 2 * i.val + 1 + (2 * j.val + 1) = 2 * (i.val + j.val) + 2 := by omega
        rw [h1, rueppelFn_two_mul_add_two]
  rw [← Matrix.det_submatrix_equiv_self (evenOddEquivEven k) (mhMat (2 * k)), hsub,
    det_fromBlocks_zero₂₂]
  ring

private def oddSplitEquiv (k : ℕ) : Unit ⊕ (Fin k ⊕ Fin k) ≃ Fin (2 * k + 1) where
  toFun
    | Sum.inl () => ⟨0, by omega⟩
    | Sum.inr (Sum.inl i) => ⟨2 * (i.val + 1), by omega⟩
    | Sum.inr (Sum.inr j) => ⟨2 * j.val + 1, by omega⟩
  invFun x :=
    if h0 : x.val = 0 then
      Sum.inl ()
    else if h2 : x.val % 2 = 0 then
      Sum.inr (Sum.inl ⟨x.val / 2 - 1, by omega⟩)
    else
      Sum.inr (Sum.inr ⟨x.val / 2, by omega⟩)
  left_inv x := by
    cases x with
    | inl u =>
      cases u
      simp
    | inr y =>
      cases y with
      | inl i =>
        simp only [show ¬(2 * (i.val + 1) = 0) by omega,
          show (2 * (i.val + 1)) % 2 = 0 by omega, ↓reduceDIte]
        congr 2; ext; dsimp; omega
      | inr j =>
        simp only [show ¬(2 * j.val + 1 = 0) by omega,
          show ¬((2 * j.val + 1) % 2 = 0) by omega, ↓reduceDIte]
        congr 2; ext; dsimp; omega
  right_inv x := by
    by_cases h0 : x.val = 0
    · simp only [h0, ↓reduceDIte]; ext; dsimp; omega
    · by_cases h2 : x.val % 2 = 0
      · simp only [h0, h2, ↓reduceDIte]; ext; dsimp; omega
      · simp only [h0, h2, ↓reduceDIte]; ext; dsimp; omega

private lemma hdet_odd (k : ℕ) : hdet (2 * k + 1) = (-1 : ℤ) ^ k * Hdet k ^ 2 := by
  unfold hdet Hdet
  let v : Matrix (Fin k ⊕ Fin k) Unit ℤ :=
    Matrix.of fun x _ =>
      match x with
      | Sum.inl _ => 0
      | Sum.inr i => rueppelFn i.val
  let vT : Matrix Unit (Fin k ⊕ Fin k) ℤ :=
    Matrix.of fun _ y =>
      match y with
      | Sum.inl _ => 0
      | Sum.inr j => rueppelFn j.val
  let N : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ :=
    Matrix.fromBlocks 0 (mHMat k) (mHMat k) 0
  have hsub :
      (mhMat (2 * k + 1)).submatrix (oddSplitEquiv k) (oddSplitEquiv k) =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) vT v N := by
    ext x y
    cases x with
    | inl u =>
      cases u
      cases y with
      | inl u' =>
        cases u'
        simp [Matrix.submatrix_apply, mhMat, oddSplitEquiv, rueppelFn_zero]
      | inr y' =>
        cases y' with
        | inl j =>
          simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
            Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, vT]
          have h1 : 0 + 2 * (j.val + 1) = 2 * j.val + 2 := by omega
          rw [h1, rueppelFn_two_mul_add_two]
        | inr j =>
          simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
            Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, vT]
          have h1 : 0 + (2 * j.val + 1) = 2 * j.val + 1 := by omega
          rw [h1, rueppelFn_two_mul_add_one]
    | inr x' =>
      cases x' with
      | inl i =>
        cases y with
        | inl u' =>
          cases u'
          simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
            Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, v]
          have h1 : 2 * (i.val + 1) + 0 = 2 * i.val + 2 := by omega
          rw [h1, rueppelFn_two_mul_add_two]
        | inr y' =>
          cases y' with
          | inl j =>
            simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
              Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, N, Matrix.fromBlocks_apply₁₁,
              Matrix.zero_apply]
            have h1 : 2 * (i.val + 1) + 2 * (j.val + 1) = 2 * (i.val + j.val + 1) + 2 := by omega
            rw [h1, rueppelFn_two_mul_add_two]
          | inr j =>
            simp only [Matrix.submatrix_apply, mhMat, mHMat, Matrix.of_apply, oddSplitEquiv,
              Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, N, Matrix.fromBlocks_apply₁₂]
            have h1 : 2 * (i.val + 1) + (2 * j.val + 1) = 2 * (i.val + j.val + 1) + 1 := by omega
            rw [h1, rueppelFn_two_mul_add_one]
      | inr i =>
        cases y with
        | inl u' =>
          cases u'
          simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
            Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, v]
          have h1 : 2 * i.val + 1 + 0 = 2 * i.val + 1 := by omega
          rw [h1, rueppelFn_two_mul_add_one]
        | inr y' =>
          cases y' with
          | inl j =>
            simp only [Matrix.submatrix_apply, mhMat, mHMat, Matrix.of_apply, oddSplitEquiv,
              Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, N, Matrix.fromBlocks_apply₂₁]
            have h1 : 2 * i.val + 1 + 2 * (j.val + 1) = 2 * (i.val + j.val + 1) + 1 := by omega
            rw [h1, rueppelFn_two_mul_add_one]
          | inr j =>
            simp only [Matrix.submatrix_apply, mhMat, Matrix.of_apply, oddSplitEquiv,
              Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, N, Matrix.fromBlocks_apply₂₂,
              Matrix.zero_apply]
            have h1 : 2 * i.val + 1 + (2 * j.val + 1) = 2 * (i.val + j.val) + 2 := by omega
            rw [h1, rueppelFn_two_mul_add_two]
  let L : Matrix (Unit ⊕ (Fin k ⊕ Fin k)) (Unit ⊕ (Fin k ⊕ Fin k)) ℤ :=
    Matrix.fromBlocks 1 0 (-v) 1
  have hLdet : L.det = 1 := by
    simp [L]
  let D : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => -(rueppelFn i.val * rueppelFn j.val)
  have hmul :
      L * Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) vT v N =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) vT 0
          (Matrix.fromBlocks 0 (mHMat k) (mHMat k) D) := by
    simp only [L, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_one,
      add_zero, Matrix.neg_mul, neg_add_cancel]
    congr 1
    ext x y
    cases x <;> cases y <;> simp [Matrix.mul_apply, v, vT, N, D]
  have hdet_eq :
      (Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) vT v N).det =
        (L * Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) vT v N).det := by
    rw [Matrix.det_mul, hLdet, one_mul]
  rw [← Matrix.det_submatrix_equiv_self (oddSplitEquiv k) (mhMat (2 * k + 1)), hsub, hdet_eq,
    hmul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, det_fromBlocks_zero₁₁]
  ring

private lemma hdet_and_Hdet_sq (m : ℕ) : hdet m = (-1 : ℤ) ^ (m / 2) ∧ Hdet m ^ 2 = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp [hdet, Hdet, mhMat, mHMat]
    · by_cases hmod : m % 2 = 0
      · set k := m / 2
        have hmk : m = 2 * k := by omega
        have hklt : k < m := by omega
        have ⟨hhk, hHk⟩ := ih k hklt
        rw [hmk]
        have hh2k : hdet (2 * k) = (-1 : ℤ) ^ k := by
          rw [hdet_even, hhk]
          have hsq : ((-1 : ℤ) ^ (k / 2)) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [hsq, mul_one]
        have hH2k : Hdet (2 * k) ^ 2 = 1 := by
          rw [Hdet_rec]
          have h1 : (2 * k + 1) / 2 = k := by omega
          have h2 : (2 * k) / 2 = k := by omega
          rw [h1, h2, mul_pow, hhk, hHk, mul_one]
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        exact ⟨by simpa [show (2 * k) / 2 = k by omega] using hh2k, hH2k⟩
      · set k := m / 2
        have hmk : m = 2 * k + 1 := by omega
        have hklt : k < m := by omega
        have ⟨_, hHk⟩ := ih k hklt
        rw [hmk]
        have hh2k1 : hdet (2 * k + 1) = (-1 : ℤ) ^ k := by
          rw [hdet_odd, hHk, mul_one]
        have hhk1_sq : hdet (k + 1) ^ 2 = 1 := by
          by_cases hk0 : k = 0
          · rw [hk0]; simp [hdet, mhMat, rueppelFn_zero]
          · have hk1lt : k + 1 < m := by omega
            have ⟨hhk1, _⟩ := ih (k + 1) hk1lt
            rw [hhk1, ← pow_mul, mul_comm, pow_mul]; norm_num
        have hH2k1 : Hdet (2 * k + 1) ^ 2 = 1 := by
          rw [Hdet_rec]
          have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
          have h2 : (2 * k + 1) / 2 = k := by omega
          rw [h1, h2, mul_pow, hhk1_sq, hHk, mul_one]
        exact ⟨by simpa [show (2 * k + 1) / 2 = k by omega] using hh2k1, hH2k1⟩

private lemma H2det_even (k : ℕ) : H2det (2 * k) = (-1 : ℤ) ^ k := by
  unfold H2det
  have hsub :
      (mH2Mat (2 * k)).submatrix (evenOddEquivEven k) (evenOddEquivEven k) =
        Matrix.fromBlocks 0 (mHMat k) (mHMat k) 0 := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, mH2Mat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
        have h1 : 2 * i.val + 2 * j.val + 2 = 2 * (i.val + j.val) + 2 := by omega
        rw [h1, rueppelFn_two_mul_add_two]
      | inr j =>
        simp only [Matrix.submatrix_apply, mH2Mat, mHMat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂]
        have h1 : 2 * i.val + (2 * j.val + 1) + 2 = 2 * (i.val + j.val + 1) + 1 := by omega
        rw [h1, rueppelFn_two_mul_add_one]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, mH2Mat, mHMat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁]
        have h1 : 2 * i.val + 1 + 2 * j.val + 2 = 2 * (i.val + j.val + 1) + 1 := by omega
        rw [h1, rueppelFn_two_mul_add_one]
      | inr j =>
        simp only [Matrix.submatrix_apply, mH2Mat, Matrix.of_apply, evenOddEquivEven,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
        have h1 : 2 * i.val + 1 + (2 * j.val + 1) + 2 = 2 * (i.val + j.val + 1) + 2 := by omega
        rw [h1, rueppelFn_two_mul_add_two]
  rw [← Matrix.det_submatrix_equiv_self (evenOddEquivEven k) (mH2Mat (2 * k)), hsub,
    det_fromBlocks_zero₁₁]
  have hsq := (hdet_and_Hdet_sq k).2
  unfold Hdet at hsq
  calc
    (-1 : ℤ) ^ k * (mHMat k).det * (mHMat k).det = (-1 : ℤ) ^ k * (mHMat k).det ^ 2 := by ring
    _ = (-1 : ℤ) ^ k := by rw [hsq, mul_one]

private lemma H2det_odd (k : ℕ) : H2det (2 * k + 1) = 0 := by
  unfold H2det
  let M := (mH2Mat (2 * k + 1)).submatrix (evenOddEquiv (2 * k + 1)) (evenOddEquiv (2 * k + 1))
  have hM_eq : (mH2Mat (2 * k + 1)).det = M.det :=
    (Matrix.det_submatrix_equiv_self (evenOddEquiv (2 * k + 1)) (mH2Mat (2 * k + 1))).symm
  rw [hM_eq, Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  have hex : ∃ i : Fin ((2 * k + 1 + 1) / 2), ∃ j : Fin ((2 * k + 1 + 1) / 2),
      σ (Sum.inl i) = Sum.inl j := by
    by_contra hno
    have hno' : ∀ i j, σ (Sum.inl i) ≠ Sum.inl j := fun i j h => hno ⟨i, j, h⟩
    have hfun : ∀ i : Fin ((2 * k + 1 + 1) / 2), ∃ j : Fin ((2 * k + 1) / 2),
        σ (Sum.inl i) = Sum.inr j := by
      intro i
      cases h : σ (Sum.inl i) with
      | inl j => exact False.elim (hno' i j h)
      | inr j => exact ⟨j, rfl⟩
    choose f hf using hfun
    have hinj : Function.Injective f := by
      intro i1 i2 heq
      have hσ : σ (Sum.inl i1) = σ (Sum.inl i2) := by rw [hf i1, hf i2, heq]
      exact Sum.inl.inj (σ.injective hσ)
    have hcard := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hcard
    omega
  rcases hex with ⟨i, j, hij⟩
  have hzero : M (σ (Sum.inl i)) (Sum.inl i) = 0 := by
    rw [hij]
    simp only [M, Matrix.submatrix_apply, mH2Mat, Matrix.of_apply, evenOddEquiv, Equiv.coe_fn_mk]
    have h1 : 2 * j.val + 2 * i.val + 2 = 2 * (j.val + i.val) + 2 := by omega
    rw [h1, rueppelFn_two_mul_add_two]
  have hprod : (∏ x, M (σ x) x) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (Sum.inl i)) hzero
  rw [hprod, smul_zero]

/-! General reciprocal Hankel determinant identities via lower-triangular Toeplitz inverses. -/

private def revPrefix (n : ℕ) : ℕ → Equiv.Perm (Fin n)
  | 0 => 1
  | j + 1 =>
    if h : j < n / 2 then
      Equiv.swap ⟨j, by omega⟩ ⟨n - 1 - j, by omega⟩ * revPrefix n j
    else
      revPrefix n j

private lemma revPrefix_apply (n t : ℕ) (ht : t ≤ n / 2) (i : Fin n) :
    (revPrefix n t i).val =
      if i.val < t ∨ n - t ≤ i.val then n - 1 - i.val else i.val := by
  induction t with
  | zero =>
    simp only [revPrefix, Equiv.Perm.coe_one, id_eq, Nat.not_lt_zero, false_or]
    have h1 : ¬(n - 0 ≤ i.val) := by omega
    simp only [h1, ↓reduceIte]
  | succ t ih =>
    have htn : t < n / 2 := by omega
    have hih := ih (by omega)
    simp only [revPrefix, htn, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply]
    set x := revPrefix n t i
    set a : Fin n := ⟨t, by omega⟩
    set b : Fin n := ⟨n - 1 - t, by omega⟩
    by_cases h1 : i.val < t ∨ n - t ≤ i.val
    · have hx : x.val = n - 1 - i.val := by rw [hih]; simp only [h1, ↓reduceIte]
      have hxa : x ≠ a := by intro h; rw [h] at hx; dsimp [a] at hx; omega
      have hxb : x ≠ b := by intro h; rw [h] at hx; dsimp [b] at hx; omega
      rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, hx]
      have h1' : i.val < t + 1 ∨ n - (t + 1) ≤ i.val := by omega
      simp only [h1', ↓reduceIte]
    · have hx : x.val = i.val := by rw [hih]; simp only [h1, ↓reduceIte]
      by_cases hit : i.val = t
      · have hxa : x = a := Fin.ext (by rw [hx, hit])
        rw [hxa, Equiv.swap_apply_left]
        have h1' : i.val < t + 1 ∨ n - (t + 1) ≤ i.val := by omega
        rw [ite_eq_left h1']; dsimp [b]; omega
      · by_cases hit2 : i.val = n - 1 - t
        · have hxb : x = b := Fin.ext (by rw [hx, hit2])
          rw [hxb, Equiv.swap_apply_right]
          have h1' : i.val < t + 1 ∨ n - (t + 1) ≤ i.val := by omega
          simp only [a, h1', ↓reduceIte]
          omega
        · have hxa : x ≠ a := by intro h; rw [h] at hx; dsimp [a] at hx; omega
          have hxb : x ≠ b := by intro h; rw [h] at hx; dsimp [b] at hx; omega
          rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, hx]
          have h1' : ¬(i.val < t + 1 ∨ n - (t + 1) ≤ i.val) := by omega
          simp only [h1', ↓reduceIte]

private lemma sign_revPrefix (n t : ℕ) (ht : t ≤ n / 2) :
    ((Equiv.Perm.sign (revPrefix n t) : ℤ)) = (-1 : ℤ) ^ t := by
  induction t with
  | zero => simp [revPrefix]
  | succ t ih =>
    have htn : t < n / 2 := by omega
    simp only [revPrefix, htn, ↓reduceDIte, map_mul, Units.val_mul]
    have hne : (⟨t, by omega⟩ : Fin n) ≠ ⟨n - 1 - t, by omega⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    rw [Equiv.Perm.sign_swap hne, ih (by omega)]
    simp [pow_succ']

private def revPerm (n : ℕ) : Equiv.Perm (Fin n) := revPrefix n (n / 2)

private lemma revPerm_apply (n : ℕ) (i : Fin n) : (revPerm n i).val = n - 1 - i.val := by
  unfold revPerm
  rw [revPrefix_apply n (n / 2) (le_refl _)]
  by_cases h : i.val < n / 2 ∨ n - n / 2 ≤ i.val
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; omega

private lemma sign_revPerm (n : ℕ) : ((Equiv.Perm.sign (revPerm n) : ℤ)) = (-1 : ℤ) ^ (n / 2) :=
  sign_revPrefix n (n / 2) (le_refl _)

private def rotPrefix (n : ℕ) : ℕ → Equiv.Perm (Fin n)
  | 0 => 1
  | j + 1 =>
    if h : j + 1 < n then
      Equiv.swap ⟨j, by omega⟩ ⟨j + 1, h⟩ * rotPrefix n j
    else
      rotPrefix n j

private lemma rotPrefix_apply (n t : ℕ) (ht : t < n) (i : Fin n) :
    (rotPrefix n t i).val =
      if i.val = 0 then t
      else if i.val ≤ t then i.val - 1
      else i.val := by
  induction t with
  | zero =>
    simp only [rotPrefix, Equiv.Perm.coe_one, id_eq]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]
    · have hle : ¬(i.val ≤ 0) := by omega
      simp only [h0, hle, ↓reduceIte]
  | succ t ih =>
    have htn : t + 1 < n := ht
    have hih := ih (by omega)
    simp only [rotPrefix, htn, ↓reduceDIte, Equiv.Perm.coe_mul, Function.comp_apply]
    set x := rotPrefix n t i
    set a : Fin n := ⟨t, by omega⟩
    set b : Fin n := ⟨t + 1, htn⟩
    by_cases h0 : i.val = 0
    · have hx : x = a := Fin.ext (by rw [hih]; simp only [h0, ↓reduceIte]; rfl)
      rw [hx, Equiv.swap_apply_left]
      simp only [h0, ↓reduceIte, b]
    · by_cases hle : i.val ≤ t
      · have hx : x.val = i.val - 1 := by rw [hih]; simp only [h0, hle, ↓reduceIte]
        have hxa : x ≠ a := by intro h; rw [h] at hx; dsimp [a] at hx; omega
        have hxb : x ≠ b := by intro h; rw [h] at hx; dsimp [b] at hx; omega
        rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, hx]
        have hle' : i.val ≤ t + 1 := by omega
        simp only [h0, hle', ↓reduceIte]
      · by_cases heq : i.val = t + 1
        · have hx : x = b := Fin.ext (by rw [hih]; simp only [h0, hle, ↓reduceIte]; exact heq)
          rw [hx, Equiv.swap_apply_right]
          have hle' : i.val ≤ t + 1 := by omega
          rw [ite_eq_right h0, ite_eq_left hle']; dsimp [a]; omega
        · have hx : x.val = i.val := by rw [hih]; simp only [h0, hle, ↓reduceIte]
          have hxa : x ≠ a := by intro h; rw [h] at hx; dsimp [a] at hx; omega
          have hxb : x ≠ b := by intro h; rw [h] at hx; dsimp [b] at hx; omega
          rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, hx]
          have hle' : ¬(i.val ≤ t + 1) := by omega
          simp only [h0, hle', ↓reduceIte]

private lemma sign_rotPrefix (n t : ℕ) (ht : t < n) :
    ((Equiv.Perm.sign (rotPrefix n t) : ℤ)) = (-1 : ℤ) ^ t := by
  induction t with
  | zero => simp [rotPrefix]
  | succ t ih =>
    have htn : t + 1 < n := ht
    simp only [rotPrefix, htn, ↓reduceDIte, map_mul, Units.val_mul]
    have hne : (⟨t, by omega⟩ : Fin n) ≠ ⟨t + 1, htn⟩ := by
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    rw [Equiv.Perm.sign_swap hne, ih (by omega)]
    simp [pow_succ']

private def rotCycle (n : ℕ) (_hn : 0 < n) : Equiv.Perm (Fin n) :=
  (rotPrefix n (n - 1))⁻¹

private lemma rotCycle_apply (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (rotCycle n hn i).val = (i.val + 1) % n := by
  unfold rotCycle
  set y : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
  have hy : rotPrefix n (n - 1) y = i := by
    apply Fin.ext
    rw [rotPrefix_apply n (n - 1) (by omega) y]
    by_cases hlast : i.val + 1 = n
    · have hy0 : y.val = 0 := by simp [y, hlast]
      simp only [hy0, ↓reduceIte]
      omega
    · have hyval : y.val = i.val + 1 := by
        dsimp [y]
        exact Nat.mod_eq_of_lt (by omega)
      have hy0 : y.val ≠ 0 := by omega
      have hyle : y.val ≤ n - 1 := by omega
      simp only [hy0, ↓reduceIte, hyle]
      omega
  have hinv := congrArg (fun z => ((rotPrefix n (n - 1))⁻¹ : Equiv.Perm (Fin n)) z) hy
  simpa using congrArg Fin.val hinv.symm

private lemma rotCycle_pow_apply (n : ℕ) (hn : 0 < n) (t : ℕ) (i : Fin n) :
    ((rotCycle n hn ^ t) i).val = (i.val + t) % n := by
  induction t with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, rotCycle_apply, ih]
    rw [Nat.mod_add_mod, add_assoc]

private lemma sign_rotCycle_odd (k : ℕ) :
    ((Equiv.Perm.sign (rotCycle (2 * k + 1) (by omega)) : ℤ)) = 1 := by
  have hs := sign_rotPrefix (2 * k + 1) (2 * k) (by omega)
  have h1 : (-1 : ℤ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  rw [h1] at hs
  have hunit : Equiv.Perm.sign (rotPrefix (2 * k + 1) (2 * k)) = 1 := Units.ext hs
  unfold rotCycle
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hsub, map_inv, hunit, inv_one]
  rfl

private def toepMat (s : ℕ → ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if j.val ≤ i.val then s (i.val - j.val) else 0

private lemma toepMat_det (s : ℕ → ℤ) (hs : s 0 = 1) (n : ℕ) : (toepMat s n).det = 1 := by
  have hlt : (toepMat s n).IsLowerTriangular := by
    intro i j hij
    simp only [toepMat, Matrix.of_apply]
    have hlt' : i.val < j.val := hij
    have : ¬(j.val ≤ i.val) := by omega
    simp [this]
  rw [Matrix.det_of_isLowerTriangular (toepMat s n) hlt]
  apply Finset.prod_eq_one
  intro i _
  simp [toepMat, hs]

private lemma toepMat_mul (f u : ℕ → ℤ)
    (hfu : ∀ n, ∑ i ∈ Finset.range (n + 1), u i * f (n - i) = if n = 0 then 1 else 0)
    (n : ℕ) :
    toepMat u n * toepMat f n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, toepMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hij : j.val ≤ i.val
  · have hfilt :
        (∑ k : Fin n, (if k.val ≤ i.val then u (i.val - k.val) else 0) *
          (if j.val ≤ k.val then f (k.val - j.val) else 0)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => j.val ≤ k.val ∧ k.val ≤ i.val),
          u (i.val - k.val) * f (k.val - j.val) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases h1 : k.val ≤ i.val <;> by_cases h2 : j.val ≤ k.val <;> simp [h1, h2]
    rw [hfilt]
    have hbij :
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => j.val ≤ k.val ∧ k.val ≤ i.val),
          u (i.val - k.val) * f (k.val - j.val)) =
        ∑ t ∈ Finset.range (i.val - j.val + 1), u t * f (i.val - j.val - t) := by
      apply Finset.sum_bij (fun k _ => i.val - k.val)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_range]
        omega
      · intro k1 hk1 k2 hk2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
        exact Fin.ext (by omega)
      · intro t ht
        simp only [Finset.mem_range] at ht
        refine ⟨⟨i.val - t, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · dsimp; omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        have hsub : i.val - j.val - (i.val - k.val) = k.val - j.val := by omega
        rw [hsub]
    rw [hbij, hfu (i.val - j.val)]
    by_cases heq : i = j
    · subst heq; simp
    · have hne : i.val - j.val ≠ 0 := by
        intro h0
        apply heq
        exact Fin.ext (by omega)
      simp [heq, hne]
  · have hne : i ≠ j := by intro h; subst h; exact hij (le_refl _)
    simp only [hne, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h1 : k.val ≤ i.val
    · have h2 : ¬(j.val ≤ k.val) := by omega
      simp [h1, h2]
    · simp [h1]

private def splitEquiv (a b n : ℕ) (hab : a + b = n) : Fin a ⊕ Fin b ≃ Fin n where
  toFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr j => ⟨a + j.val, by omega⟩
  invFun x :=
    if h : x.val < a then
      Sum.inl ⟨x.val, h⟩
    else
      Sum.inr ⟨x.val - a, by omega⟩
  left_inv x := by
    cases x with
    | inl i =>
      simp only [i.isLt, ↓reduceDIte]
    | inr j =>
      simp only [show ¬(a + j.val < a) by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  right_inv x := by
    by_cases h : x.val < a
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega

private lemma hankel_inv_shift1 (f u : ℕ → ℤ) (hf0 : f 0 = 1) (hu0 : u 0 = 1)
    (hfu : ∀ n, ∑ i ∈ Finset.range (n + 1), u i * f (n - i) = if n = 0 then 1 else 0)
    (k : ℕ) :
    (hankelMat u k 1).det = (-1 : ℤ) ^ k * (hankelMat f k 1).det := by
  let e : Fin k ⊕ Fin k ≃ Fin (2 * k) := splitEquiv k k (2 * k) (by omega)
  let Cu : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => u (k + i.val - j.val)
  let Cf : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => f (k + i.val - j.val)
  have hLu : (toepMat u (2 * k)).submatrix e e =
      Matrix.fromBlocks (toepMat u k) 0 Cu (toepMat u k) := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp [e, splitEquiv, toepMat]
      | inr j =>
        simp only [Matrix.submatrix_apply, toepMat, Matrix.of_apply, e, splitEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have hnot : ¬(k + j.val ≤ i.val) := by omega
        simp [hnot]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, toepMat, Cu, Matrix.of_apply, e, splitEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁]
        have hle : j.val ≤ k + i.val := by omega
        simp [hle]
      | inr j =>
        simp only [Matrix.submatrix_apply, toepMat, Matrix.of_apply, e, splitEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂]
        have hiff : k + j.val ≤ k + i.val ↔ j.val ≤ i.val := by omega
        have hsub : k + i.val - (k + j.val) = i.val - j.val := by omega
        simp [hiff, hsub]
  have hLf : (toepMat f (2 * k)).submatrix e e =
      Matrix.fromBlocks (toepMat f k) 0 Cf (toepMat f k) := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp [e, splitEquiv, toepMat]
      | inr j =>
        simp only [Matrix.submatrix_apply, toepMat, Matrix.of_apply, e, splitEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have hnot : ¬(k + j.val ≤ i.val) := by omega
        simp [hnot]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, toepMat, Cf, Matrix.of_apply, e, splitEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁]
        have hle : j.val ≤ k + i.val := by omega
        simp [hle]
      | inr j =>
        simp only [Matrix.submatrix_apply, toepMat, Matrix.of_apply, e, splitEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂]
        have hiff : k + j.val ≤ k + i.val ↔ j.val ≤ i.val := by omega
        have hsub : k + i.val - (k + j.val) = i.val - j.val := by omega
        simp [hiff, hsub]
  have hprod :
      Matrix.fromBlocks (toepMat u k) 0 Cu (toepMat u k) *
        Matrix.fromBlocks (toepMat f k) 0 Cf (toepMat f k) = 1 := by
    rw [← hLu, ← hLf, Matrix.submatrix_mul_equiv (toepMat u (2 * k)) (toepMat f (2 * k)) e e e,
      toepMat_mul f u hfu (2 * k)]
    ext x y
    cases x <;> cases y <;> simp [Matrix.one_apply]
  have hbl : Cu * toepMat f k + toepMat u k * Cf = 0 := by
    ext i j
    have h := congrFun (congrFun hprod (Sum.inr i)) (Sum.inl j)
    simpa [Matrix.fromBlocks_multiply] using h
  have hCu_eq : Cu * toepMat f k = -(toepMat u k * Cf) := eq_neg_of_add_eq_zero_left hbl
  have hdetC : Cu.det = (-1 : ℤ) ^ k * Cf.det := by
    have h := congrArg Matrix.det hCu_eq
    rw [Matrix.det_mul, toepMat_det f hf0 k, mul_one, Matrix.det_neg, Fintype.card_fin,
      Matrix.det_mul, toepMat_det u hu0 k, one_mul] at h
    exact h
  have hCu_rev : Cu.submatrix id (revPerm k) = hankelMat u k 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, Cu, hankelMat, Matrix.of_apply, revPerm_apply]
    congr 1; omega
  have hCf_rev : Cf.submatrix id (revPerm k) = hankelMat f k 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, Cf, hankelMat, Matrix.of_apply, revPerm_apply]
    congr 1; omega
  have hdu := Matrix.det_permute' (revPerm k) Cu
  have hdf := Matrix.det_permute' (revPerm k) Cf
  rw [hCu_rev, sign_revPerm, Int.cast_id] at hdu
  rw [hCf_rev, sign_revPerm, Int.cast_id] at hdf
  rw [hdu, hdf, hdetC]
  ring

private lemma hankel_inv_shift2 (f u : ℕ → ℤ) (_hf0 : f 0 = 1) (hu0 : u 0 = 1)
    (hfu : ∀ n, ∑ i ∈ Finset.range (n + 1), u i * f (n - i) = if n = 0 then 1 else 0)
    (k : ℕ) :
    (hankelMat u k 2).det = (-1 : ℤ) ^ k * (hankelMat f (k + 1) 0).det := by
  let N := 2 * k + 1
  let X : Matrix (Fin N) (Fin N) ℤ :=
    Matrix.of fun i j =>
      if j.val < k + 1 then toepMat f N i j
      else if i.val + (k + 1) = j.val then 1 else 0
  let G : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
    Matrix.of fun i j => f (k + i.val - j.val)
  let R : Matrix (Fin k) (Fin k) ℤ :=
    Matrix.of fun i j => u (k + 1 + i.val - j.val)
  let eRow : Fin k ⊕ Fin (k + 1) ≃ Fin N := splitEquiv k (k + 1) N (by omega)
  let eCol : Fin (k + 1) ⊕ Fin k ≃ Fin N := splitEquiv (k + 1) k N (by omega)
  let σ : Equiv.Perm (Fin N) := (rotCycle N (by omega)) ^ (k + 1)
  have hσ_sign : ((Equiv.Perm.sign σ : ℤ)) = 1 := by
    simp only [σ, map_pow, Units.val_pow_eq_pow_val]
    have hrot : ((Equiv.Perm.sign (rotCycle N (by omega)) : ℤ)) = 1 := sign_rotCycle_odd k
    rw [hrot, one_pow]
  have hσ_apply (j : Fin N) : (σ j).val = if j.val < k then j.val + (k + 1) else j.val - k := by
    simp only [σ, rotCycle_pow_apply]
    by_cases hjk : j.val < k
    · simp only [hjk, ↓reduceIte]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [hjk, ↓reduceIte]
      have h1 : j.val + (k + 1) = (j.val - k) + N := by omega
      rw [h1, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  let E : Matrix (Fin k) (Fin (k + 1)) ℤ :=
    Matrix.of fun i j => toepMat f N ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  have hX_sub : (X.submatrix id σ).submatrix eRow eRow = Matrix.fromBlocks 1 E 0 G := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, id_eq, X, Matrix.of_apply, eRow, splitEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
        have hσj : (σ ⟨j.val, by omega⟩).val = j.val + (k + 1) := by
          rw [hσ_apply]; simp [j.isLt]
        have hlt : ¬((σ ⟨j.val, by omega⟩).val < k + 1) := by omega
        rw [ite_eq_right hlt, hσj]
        by_cases hij : i = j
        · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
        · have hne : i.val + (k + 1) ≠ j.val + (k + 1) := by
            intro h; exact hij (Fin.ext (by omega))
          rw [ite_eq_right hne, ite_eq_right hij]
      | inr j =>
        simp only [Matrix.submatrix_apply, id_eq, X, E, Matrix.of_apply, eRow, splitEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂]
        have hσj : (σ ⟨k + j.val, by omega⟩).val = j.val := by
          rw [hσ_apply]
          have hnot : ¬(k + j.val < k) := by omega
          simp [hnot]
        have hlt : (σ ⟨k + j.val, by omega⟩).val < k + 1 := by omega
        simp only [hlt, ↓reduceIte]
        have hfin : σ ⟨k + j.val, by omega⟩ = ⟨j.val, by omega⟩ := Fin.ext hσj
        rw [hfin]
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, id_eq, X, Matrix.of_apply, eRow, splitEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have hσj : (σ ⟨j.val, by omega⟩).val = j.val + (k + 1) := by
          rw [hσ_apply]; simp [j.isLt]
        have hlt : ¬((σ ⟨j.val, by omega⟩).val < k + 1) := by omega
        have hne : k + i.val + (k + 1) ≠ (σ ⟨j.val, by omega⟩).val := by omega
        simp [hlt, hne]
      | inr j =>
        simp only [Matrix.submatrix_apply, id_eq, X, G, Matrix.of_apply, eRow, splitEquiv,
          Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂]
        have hσj : (σ ⟨k + j.val, by omega⟩).val = j.val := by
          rw [hσ_apply]
          have hnot : ¬(k + j.val < k) := by omega
          simp [hnot]
        have hlt : (σ ⟨k + j.val, by omega⟩).val < k + 1 := by omega
        rw [ite_eq_left hlt]
        simp only [toepMat, Matrix.of_apply, hσj]
        have hle : j.val ≤ k + i.val := by omega
        rw [ite_eq_left hle]
  have hdetX : X.det = G.det := by
    have hperm := Matrix.det_permute' σ X
    rw [hσ_sign, Int.cast_id, one_mul] at hperm
    rw [← hperm, ← Matrix.det_submatrix_equiv_self eRow (X.submatrix id σ), hX_sub,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  let P : Matrix (Fin (k + 1)) (Fin k) ℤ :=
    Matrix.of fun i j => toepMat u N ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  have hLuX_sub : (toepMat u N * X).submatrix eCol eCol = Matrix.fromBlocks 1 P 0 R := by
    have hLuLf := toepMat_mul f u hfu N
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, Matrix.mul_apply, eCol, splitEquiv, Equiv.coe_fn_mk,
          Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
        have hcol : ∀ t : Fin N, X t ⟨j.val, by omega⟩ = toepMat f N t ⟨j.val, by omega⟩ := by
          intro t
          simp only [X, Matrix.of_apply]
          exact ite_eq_left j.isLt
        simp_rw [hcol]
        have h := congrFun (congrFun hLuLf ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
        simp only [Matrix.mul_apply, Matrix.one_apply] at h
        rw [h]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (⟨i.val, by omega⟩ : Fin N) ≠ ⟨j.val, by omega⟩ := by
            intro heq
            have hv : i.val = j.val := congrArg (Fin.val : Fin N → ℕ) heq
            exact hij (Fin.ext hv)
          rw [ite_eq_right hne, ite_eq_right hij]
      | inr j =>
        simp only [Matrix.submatrix_apply, Matrix.mul_apply, eCol, splitEquiv, Equiv.coe_fn_mk,
          Matrix.fromBlocks_apply₁₂, P, Matrix.of_apply]
        have hsingle : ∀ t : Fin N,
            toepMat u N ⟨i.val, by omega⟩ t * X t ⟨k + 1 + j.val, by omega⟩ =
              if t = ⟨j.val, by omega⟩ then toepMat u N ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
              else 0 := by
          intro t
          simp only [X, Matrix.of_apply]
          have hnot : ¬(k + 1 + j.val < k + 1) := by omega
          simp only [hnot, ↓reduceIte]
          by_cases ht : t = ⟨j.val, by omega⟩
          · subst ht; simp [add_comm]
          · have hne : t.val + (k + 1) ≠ k + 1 + j.val := by
              intro h; exact ht (Fin.ext (by dsimp; omega))
            rw [ite_eq_right hne, ite_eq_right ht, mul_zero]
        simp_rw [hsingle]
        simp
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, Matrix.mul_apply, eCol, splitEquiv, Equiv.coe_fn_mk,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        have hcol : ∀ t : Fin N, X t ⟨j.val, by omega⟩ = toepMat f N t ⟨j.val, by omega⟩ := by
          intro t
          simp only [X, Matrix.of_apply]
          exact ite_eq_left j.isLt
        simp_rw [hcol]
        have h := congrFun (congrFun hLuLf ⟨k + 1 + i.val, by omega⟩) ⟨j.val, by omega⟩
        simp only [Matrix.mul_apply, Matrix.one_apply] at h
        rw [h]
        have hne : (⟨k + 1 + i.val, by omega⟩ : Fin N) ≠ ⟨j.val, by omega⟩ := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp at hv
          omega
        simp [hne]
      | inr j =>
        simp only [Matrix.submatrix_apply, Matrix.mul_apply, eCol, splitEquiv, Equiv.coe_fn_mk,
          Matrix.fromBlocks_apply₂₂, R, Matrix.of_apply]
        have hsingle : ∀ t : Fin N,
            toepMat u N ⟨k + 1 + i.val, by omega⟩ t * X t ⟨k + 1 + j.val, by omega⟩ =
              if t = ⟨j.val, by omega⟩ then u (k + 1 + i.val - j.val) else 0 := by
          intro t
          simp only [X, Matrix.of_apply]
          have hnot : ¬(k + 1 + j.val < k + 1) := by omega
          simp only [hnot, ↓reduceIte]
          by_cases ht : t = ⟨j.val, by omega⟩
          · subst ht
            rw [ite_eq_left (by dsimp; omega), ite_eq_left rfl, mul_one]
            simp only [toepMat, Matrix.of_apply]
            have hle : j.val ≤ k + 1 + i.val := by omega
            rw [ite_eq_left hle]
          · have hne : t.val + (k + 1) ≠ k + 1 + j.val := by
              intro h; exact ht (Fin.ext (by dsimp; omega))
            rw [ite_eq_right hne, ite_eq_right ht, mul_zero]
        simp_rw [hsingle]
        simp
  have hdetLuX : (toepMat u N * X).det = R.det := by
    rw [← Matrix.det_submatrix_equiv_self eCol (toepMat u N * X), hLuX_sub,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have hGR : G.det = R.det := by
    rw [← hdetX, ← hdetLuX, Matrix.det_mul, toepMat_det u hu0 N, one_mul]
  have hG_rev : G.submatrix id (revPerm (k + 1)) = hankelMat f (k + 1) 0 := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, G, hankelMat, Matrix.of_apply, revPerm_apply]
    congr 1; omega
  have hR_rev : R.submatrix id (revPerm k) = hankelMat u k 2 := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, R, hankelMat, Matrix.of_apply, revPerm_apply]
    congr 1; omega
  have hdG := Matrix.det_permute' (revPerm (k + 1)) G
  have hdR := Matrix.det_permute' (revPerm k) R
  rw [hG_rev, sign_revPerm, Int.cast_id] at hdG
  rw [hR_rev, sign_revPerm, Int.cast_id] at hdR
  have hpow : (-1 : ℤ) ^ ((k + 1) / 2) * (-1 : ℤ) ^ (k / 2) = (-1 : ℤ) ^ k := by
    rw [← pow_add]
    congr 1
    omega
  have hsq : (-1 : ℤ) ^ ((k + 1) / 2) * (-1 : ℤ) ^ ((k + 1) / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc
    (hankelMat u k 2).det = (-1 : ℤ) ^ (k / 2) * R.det := hdR
    _ = (-1 : ℤ) ^ (k / 2) * G.det := by rw [← hGR]
    _ = (-1 : ℤ) ^ (k / 2) * ((-1 : ℤ) ^ ((k + 1) / 2) *
          ((-1 : ℤ) ^ ((k + 1) / 2) * G.det)) := by
        rw [← mul_assoc ((-1 : ℤ) ^ ((k + 1) / 2)), hsq, one_mul]
    _ = ((-1 : ℤ) ^ ((k + 1) / 2) * (-1 : ℤ) ^ (k / 2)) * (hankelMat f (k + 1) 0).det := by
        rw [← hdG]; ring
    _ = (-1 : ℤ) ^ k * (hankelMat f (k + 1) 0).det := by rw [hpow]

/-! Power series definitions and identities for r, b = 1/r, g = x + b(x^2), c = (1 - b)/x. -/

private noncomputable def rSeries : PowerSeries ℤ := by
  classical
  exact PowerSeries.mk fun k => if ∃ j : ℕ, k = 2 ^ j - 1 then 1 else 0

private noncomputable def bSeries : PowerSeries ℤ :=
  PowerSeries.invOfUnit rSeries 1

private noncomputable def gSeries : PowerSeries ℤ :=
  PowerSeries.X + PowerSeries.subst (PowerSeries.X ^ 2) bSeries

private noncomputable def bFn (k : ℕ) : ℤ := PowerSeries.coeff k bSeries

private noncomputable def gFn (k : ℕ) : ℤ := PowerSeries.coeff k gSeries

private noncomputable def cFn (k : ℕ) : ℤ := -bFn (k + 1)

private noncomputable def cSeries : PowerSeries ℤ := PowerSeries.mk cFn

private lemma coeff_rSeries (k : ℕ) : PowerSeries.coeff k rSeries = rueppelFn k := by
  classical
  simp only [rSeries, PowerSeries.coeff_mk, rueppelFn]
  have hiff : (∃ j : ℕ, k = 2 ^ j - 1) ↔ k + 1 = 2 ^ Nat.log2 (k + 1) := by
    constructor
    · rintro ⟨j, rfl⟩
      have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have h1 : 2 ^ j - 1 + 1 = 2 ^ j := by omega
      rw [h1, Nat.log2_two_pow]
    · intro h
      refine ⟨Nat.log2 (k + 1), ?_⟩
      omega
  simp [hiff]

private lemma constantCoeff_rSeries : PowerSeries.constantCoeff rSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_rSeries, rueppelFn_zero]

private lemma rSeries_mul_bSeries : rSeries * bSeries = 1 :=
  PowerSeries.mul_invOfUnit rSeries 1 (by simpa using constantCoeff_rSeries)

private lemma bSeries_mul_rSeries : bSeries * rSeries = 1 :=
  PowerSeries.invOfUnit_mul rSeries 1 (by simpa using constantCoeff_rSeries)

private lemma bFn_zero : bFn 0 = 1 := by
  have h := congrArg (PowerSeries.coeff 0) rSeries_mul_bSeries
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_one,
    constantCoeff_rSeries, one_mul] at h
  simpa [bFn, PowerSeries.coeff_zero_eq_constantCoeff] using h

private lemma coeff_subst_X_sq (f : PowerSeries ℤ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.subst (PowerSeries.X ^ 2) f) =
      if k % 2 = 0 then PowerSeries.coeff (k / 2) f else 0 := by
  have hsub : PowerSeries.HasSubst (PowerSeries.X ^ 2 : PowerSeries ℤ) :=
    PowerSeries.HasSubst.X_pow (by omega)
  have hc := PowerSeries.coeff_subst hsub f (Finsupp.single () k)
  change (MvPowerSeries.coeff (Finsupp.single () k))
      (PowerSeries.subst (PowerSeries.X ^ 2) f) = _
  rw [hc]
  have hterm : ∀ d : ℕ,
      (PowerSeries.coeff d) f •
        (MvPowerSeries.coeff (Finsupp.single () k)) ((PowerSeries.X ^ 2 : PowerSeries ℤ) ^ d) =
      if k = 2 * d then PowerSeries.coeff d f else 0 := by
    intro d
    change PowerSeries.coeff d f * PowerSeries.coeff k ((PowerSeries.X ^ 2 : PowerSeries ℤ) ^ d) = _
    rw [← pow_mul, PowerSeries.coeff_X_pow]
    by_cases hkd : k = 2 * d
    · rw [ite_eq_left hkd, ite_eq_left hkd, mul_one]
    · rw [ite_eq_right hkd, ite_eq_right hkd, mul_zero]
  simp_rw [hterm]
  by_cases hmod : k % 2 = 0
  · rw [ite_eq_left hmod, finsum_eq_single _ (k / 2)]
    · have hk : k = 2 * (k / 2) := by omega
      rw [ite_eq_left hk]
    · intro d hd
      have hne : k ≠ 2 * d := by omega
      rw [ite_eq_right hne]
  · rw [ite_eq_right hmod, finsum_eq_zero_of_forall_eq_zero]
    intro d
    have hne : k ≠ 2 * d := by omega
    rw [ite_eq_right hne]

private lemma gFn_even (k : ℕ) : gFn (2 * k) = bFn k := by
  simp only [gFn, gSeries, map_add, PowerSeries.coeff_X, coeff_subst_X_sq, bFn]
  have h1 : ¬(2 * k = 1) := by omega
  have h2 : (2 * k) % 2 = 0 := by omega
  have h3 : (2 * k) / 2 = k := by omega
  simp [h1, h2, h3]

private lemma gFn_odd (k : ℕ) : gFn (2 * k + 1) = if k = 0 then 1 else 0 := by
  simp only [gFn, gSeries, map_add, PowerSeries.coeff_X, coeff_subst_X_sq]
  have h2 : ¬((2 * k + 1) % 2 = 0) := by omega
  simp only [h2, ↓reduceIte, add_zero]
  by_cases hk : k = 0 <;> simp [hk]

private lemma rSeries_func_eq :
    rSeries = 1 + PowerSeries.X * PowerSeries.subst (PowerSeries.X ^ 2) rSeries := by
  ext k
  rw [map_add, coeff_rSeries]
  cases k with
  | zero =>
    simp [rueppelFn_zero]
  | succ m =>
    rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_add,
      PowerSeries.coeff_succ_X_mul, coeff_subst_X_sq, coeff_rSeries]
    by_cases hm : m % 2 = 0
    · have h1 : m + 1 = 2 * (m / 2) + 1 := by omega
      simp only [hm, ↓reduceIte]
      rw [h1, rueppelFn_two_mul_add_one]
    · have h1 : m + 1 = 2 * (m / 2) + 2 := by omega
      simp only [hm, ↓reduceIte]
      rw [h1, rueppelFn_two_mul_add_two]

private lemma X_mul_cSeries : PowerSeries.X * cSeries = 1 - bSeries := by
  ext k
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, map_sub, PowerSeries.coeff_one, ite_eq_left rfl]
    change 0 = 1 - bFn 0
    rw [bFn_zero]; ring
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero m), zero_sub]
    simp [cSeries, cFn, bFn]

private lemma cSeries_eq : cSeries = bSeries * PowerSeries.subst (PowerSeries.X ^ 2) rSeries := by
  have hX : PowerSeries.X * cSeries =
      PowerSeries.X * (bSeries * PowerSeries.subst (PowerSeries.X ^ 2) rSeries) := by
    rw [X_mul_cSeries]
    have hmul := congrArg (bSeries * ·) rSeries_func_eq
    rw [bSeries_mul_rSeries, mul_add, mul_one] at hmul
    have hsub : 1 - bSeries =
        bSeries * (PowerSeries.X * PowerSeries.subst (PowerSeries.X ^ 2) rSeries) := by
      rw [hmul]; ring
    rw [hsub]; ring
  ext k
  have hk := congrArg (PowerSeries.coeff (k + 1)) hX
  simpa [PowerSeries.coeff_succ_X_mul] using hk

private lemma subst_X_sq_one : PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries ℤ) (1 : PowerSeries ℤ) = 1 := by
  ext k
  rw [coeff_subst_X_sq, PowerSeries.coeff_one]
  by_cases hk : k = 0
  · subst hk; simp
  · by_cases hmod : k % 2 = 0
    · have hdiv : k / 2 ≠ 0 := by omega
      simp [hk, hmod, hdiv, PowerSeries.coeff_one]
    · simp [hk, hmod]

private lemma gSeries_mul_cSeries : gSeries * cSeries = 1 := by
  have hsub : PowerSeries.HasSubst (PowerSeries.X ^ 2 : PowerSeries ℤ) :=
    PowerSeries.HasSubst.X_pow (R := ℤ) (n := 2) (by omega)
  have hsb : PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries ℤ) bSeries *
      PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries ℤ) rSeries = 1 := by
    have hsm : PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries ℤ) (bSeries * rSeries) =
        PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries ℤ) bSeries *
          PowerSeries.subst (PowerSeries.X ^ 2 : PowerSeries ℤ) rSeries :=
      PowerSeries.subst_mul hsub bSeries rSeries
    rw [← hsm, bSeries_mul_rSeries, subst_X_sq_one]
  calc
    gSeries * cSeries
        = (PowerSeries.X + PowerSeries.subst (PowerSeries.X ^ 2) bSeries) *
            (bSeries * PowerSeries.subst (PowerSeries.X ^ 2) rSeries) := by
          rw [gSeries, cSeries_eq]
    _ = PowerSeries.X * (bSeries * PowerSeries.subst (PowerSeries.X ^ 2) rSeries) +
          bSeries * (PowerSeries.subst (PowerSeries.X ^ 2) bSeries *
            PowerSeries.subst (PowerSeries.X ^ 2) rSeries) := by ring
    _ = PowerSeries.X * cSeries + bSeries * 1 := by rw [← cSeries_eq, hsb]
    _ = (1 - bSeries) + bSeries := by rw [X_mul_cSeries, mul_one]
    _ = 1 := by ring

private lemma cauchy_of_mul_eq_one (F U : PowerSeries ℤ) (h : U * F = 1) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i U * PowerSeries.coeff (n - i) F =
      if n = 0 then 1 else 0 := by
  have hc := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i U * PowerSeries.coeff j F), PowerSeries.coeff_one] at hc
  exact hc

private lemma gFn_zero : gFn 0 = 1 := by
  simpa [bFn_zero] using gFn_even 0

private lemma cFn_zero : cFn 0 = 1 := by
  have h := congrArg (PowerSeries.coeff 0) gSeries_mul_cSeries
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_one] at h
  have hg0 : PowerSeries.constantCoeff gSeries = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    exact gFn_zero
  rw [hg0, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff] at h
  simpa [cSeries] using h

private lemma hb_shift3 (k : ℕ) :
    (hankelMat bFn k 3).det = (hankelMat gFn (k + 1) 0).det := by
  have hcauchy : ∀ n, ∑ i ∈ Finset.range (n + 1), cFn i * gFn (n - i) = if n = 0 then 1 else 0 := by
    intro n
    have hmul : cSeries * gSeries = 1 := by rw [mul_comm]; exact gSeries_mul_cSeries
    have h := cauchy_of_mul_eq_one gSeries cSeries hmul n
    simpa [cSeries, gFn] using h
  have hA := hankel_inv_shift2 gFn cFn gFn_zero cFn_zero hcauchy k
  have hneg : hankelMat cFn k 2 = -(hankelMat bFn k 3) := by
    ext i j
    simp only [hankelMat, Matrix.of_apply, Matrix.neg_apply, cFn]
  rw [hneg, Matrix.det_neg, Fintype.card_fin] at hA
  have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc
    (hankelMat bFn k 3).det
        = (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * (hankelMat bFn k 3).det) := by
          rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * (hankelMat gFn (k + 1) 0).det) := by rw [hA]
    _ = (hankelMat gFn (k + 1) 0).det := by rw [← mul_assoc, hsq, one_mul]

private lemma hb_shift2 (k : ℕ) :
    (hankelMat bFn k 2).det = (-1 : ℤ) ^ k * hdet (k + 1) := by
  have hcauchy : ∀ n, ∑ i ∈ Finset.range (n + 1), bFn i * rueppelFn (n - i) =
      if n = 0 then 1 else 0 := by
    intro n
    have h := cauchy_of_mul_eq_one rSeries bSeries bSeries_mul_rSeries n
    simpa [bFn, coeff_rSeries] using h
  have hA := hankel_inv_shift2 rueppelFn bFn rueppelFn_zero bFn_zero hcauchy k
  have hmat : hankelMat rueppelFn (k + 1) 0 = mhMat (k + 1) := by
    ext i j; simp [hankelMat, mhMat]
  simpa [hmat, hdet] using hA

private lemma hb_shift1 (k : ℕ) :
    (hankelMat bFn k 1).det = (-1 : ℤ) ^ k * Hdet k := by
  have hcauchy : ∀ n, ∑ i ∈ Finset.range (n + 1), bFn i * rueppelFn (n - i) =
      if n = 0 then 1 else 0 := by
    intro n
    have h := cauchy_of_mul_eq_one rSeries bSeries bSeries_mul_rSeries n
    simpa [bFn, coeff_rSeries] using h
  have hB := hankel_inv_shift1 rueppelFn bFn rueppelFn_zero bFn_zero hcauchy k
  have hmat : hankelMat rueppelFn k 1 = mHMat k := by
    ext i j; simp [hankelMat, mHMat]
  simpa [hmat, Hdet] using hB

private lemma hb_shift0 (k : ℕ) :
    (hankelMat bFn (k + 1) 0).det = (-1 : ℤ) ^ k * H2det k := by
  have hcauchy : ∀ n, ∑ i ∈ Finset.range (n + 1), rueppelFn i * bFn (n - i) =
      if n = 0 then 1 else 0 := by
    intro n
    have h := cauchy_of_mul_eq_one bSeries rSeries rSeries_mul_bSeries n
    simpa [bFn, coeff_rSeries] using h
  have hA := hankel_inv_shift2 bFn rueppelFn bFn_zero rueppelFn_zero hcauchy k
  have hmat : hankelMat rueppelFn k 2 = mH2Mat k := by
    ext i j; simp [hankelMat, mH2Mat]
  rw [hmat] at hA
  have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc
    (hankelMat bFn (k + 1) 0).det
        = (-1 : ℤ) ^ k * ((-1 : ℤ) ^ k * (hankelMat bFn (k + 1) 0).det) := by
          rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℤ) ^ k * H2det k := by rw [← hA]; rfl

/-! Block splitting of the Hankel matrix of g. -/

private lemma det_border_unit {n : ℕ} (v : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) ℤ) :
    (Matrix.of fun i j : Fin (n + 1) =>
      if hi : i.val = 0 then (if j.val = 0 then (1 : ℤ) else 0)
      else if hj : j.val = 0 then v ⟨i.val - 1, by omega⟩
      else A ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩).det = A.det := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    Matrix.of fun i j =>
      if hi : i.val = 0 then (if j.val = 0 then (1 : ℤ) else 0)
      else if hj : j.val = 0 then v ⟨i.val - 1, by omega⟩
      else A ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
  let e : Unit ⊕ Fin n ≃ Fin (n + 1) :=
    { toFun := fun
        | Sum.inl () => ⟨0, by omega⟩
        | Sum.inr i => ⟨i.val + 1, by omega⟩
      invFun := fun x =>
        if h : x.val = 0 then Sum.inl () else Sum.inr ⟨x.val - 1, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl u => cases u; simp
        | inr i =>
          simp only [show ¬(i.val + 1 = 0) by omega, ↓reduceDIte, Nat.add_sub_cancel]
      right_inv := fun x => by
        by_cases h : x.val = 0
        · simp only [h, ↓reduceDIte]; ext; dsimp; omega
        · simp only [h, ↓reduceDIte]; ext; dsimp; omega }
  let vc : Matrix (Fin n) Unit ℤ := Matrix.of fun i _ => v i
  have hsub : M.submatrix e e = Matrix.fromBlocks (1 : Matrix Unit Unit ℤ) 0 vc A := by
    ext x y
    cases x with
    | inl u =>
      cases u
      cases y with
      | inl u' => cases u'; simp [M, e]
      | inr j => simp [M, e]
    | inr i =>
      cases y with
      | inl u' => cases u'; simp [M, e, vc]
      | inr j => simp [M, e]
  rw [← Matrix.det_submatrix_equiv_self e M, hsub, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul]

private lemma hg_block_rec (m : ℕ) (hm : 2 ≤ m) :
    (hankelMat gFn m 0).det =
      (hankelMat bFn ((m + 1) / 2) 0).det * (hankelMat bFn (m / 2) 1).det -
      (hankelMat bFn ((m + 1) / 2 - 1) 2).det * (hankelMat bFn (m / 2 - 1) 3).det := by
  set p := (m + 1) / 2
  set q := m / 2
  have hp : 1 ≤ p := by omega
  have hq : 1 ≤ q := by omega
  let p0 : Fin p := ⟨0, by omega⟩
  let q0 : Fin q := ⟨0, by omega⟩
  let E0 : Matrix (Fin p) (Fin q) ℤ :=
    Matrix.of fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0
  let E0T : Matrix (Fin q) (Fin p) ℤ :=
    Matrix.of fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0
  let N : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℤ :=
    Matrix.fromBlocks (hankelMat bFn p 0) E0 E0T (hankelMat bFn q 1)
  have hsub : (hankelMat gFn m 0).submatrix (evenOddEquiv m) (evenOddEquiv m) = N := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, hankelMat, Matrix.of_apply, evenOddEquiv,
          Equiv.coe_fn_mk, N, Matrix.fromBlocks_apply₁₁, add_zero]
        have h1 : 2 * i.val + 2 * j.val = 2 * (i.val + j.val) := by omega
        rw [h1, gFn_even]
      | inr j =>
        simp only [Matrix.submatrix_apply, hankelMat, Matrix.of_apply, evenOddEquiv,
          Equiv.coe_fn_mk, N, Matrix.fromBlocks_apply₁₂, E0, add_zero]
        have h1 : 2 * i.val + (2 * j.val + 1) = 2 * (i.val + j.val) + 1 := by omega
        rw [h1, gFn_odd]
        simp
    | inr i =>
      cases y with
      | inl j =>
        simp only [Matrix.submatrix_apply, hankelMat, Matrix.of_apply, evenOddEquiv,
          Equiv.coe_fn_mk, N, Matrix.fromBlocks_apply₂₁, E0T, add_zero]
        have h1 : 2 * i.val + 1 + 2 * j.val = 2 * (i.val + j.val) + 1 := by omega
        rw [h1, gFn_odd]
        simp
      | inr j =>
        simp only [Matrix.submatrix_apply, hankelMat, Matrix.of_apply, evenOddEquiv,
          Equiv.coe_fn_mk, N, Matrix.fromBlocks_apply₂₂, add_zero]
        have h1 : 2 * i.val + 1 + (2 * j.val + 1) = 2 * (i.val + j.val + 1) := by omega
        rw [h1, gFn_even]
  rw [← Matrix.det_submatrix_equiv_self (evenOddEquiv m) (hankelMat gFn m 0), hsub]
  let u1 : Fin p ⊕ Fin q → ℤ := fun y =>
    match y with
    | Sum.inl j => bFn j.val
    | Sum.inr _ => 0
  let u2 : Fin p ⊕ Fin q → ℤ := fun y =>
    match y with
    | Sum.inl _ => 0
    | Sum.inr j => if j.val = 0 then 1 else 0
  have hrow : N = N.updateRow (Sum.inl p0) (u1 + u2) := by
    ext x y
    by_cases hx : x = Sum.inl p0
    · subst hx
      cases y with
      | inl j => simp [N, u1, u2, p0, hankelMat]
      | inr j => simp [N, u1, u2, p0, E0]
    · simp [Matrix.updateRow_ne hx]
  rw [hrow, Matrix.det_updateRow_add]
  have hN1 : N.updateRow (Sum.inl p0) u1 =
      Matrix.fromBlocks (hankelMat bFn p 0) 0 E0T (hankelMat bFn q 1) := by
    ext x y
    by_cases hx : x = Sum.inl p0
    · subst hx
      cases y with
      | inl j => simp [u1, p0, hankelMat]
      | inr j => simp [u1]
    · rw [Matrix.updateRow_ne hx]
      cases x with
      | inl i =>
        cases y with
        | inl j => rfl
        | inr j =>
          have hi0 : i.val ≠ 0 := by intro h; exact hx (congrArg Sum.inl (Fin.ext h))
          simp [N, E0, hi0]
      | inr i =>
        cases y <;> rfl
  have hdet1 : (N.updateRow (Sum.inl p0) u1).det =
      (hankelMat bFn p 0).det * (hankelMat bFn q 1).det := by
    rw [hN1, Matrix.det_fromBlocks_zero₁₂]
  let N2 := N.updateRow (Sum.inl p0) u2
  let τ : Equiv.Perm (Fin p ⊕ Fin q) := Equiv.swap (Sum.inl p0) (Sum.inr q0)
  have hτ_ne : (Sum.inl p0 : Fin p ⊕ Fin q) ≠ Sum.inr q0 := by simp
  have hperm2 := Matrix.det_permute τ N2
  rw [Equiv.Perm.sign_swap hτ_ne] at hperm2
  let topRight : Matrix (Fin p) (Fin q) ℤ :=
    Matrix.of fun i j => if i.val = 0 then bFn (j.val + 1) else 0
  let B1 : Matrix (Fin p) (Fin p) ℤ :=
    Matrix.of fun i j =>
      if i.val = 0 then (if j.val = 0 then (1 : ℤ) else 0)
      else bFn (i.val + j.val)
  let B2 : Matrix (Fin q) (Fin q) ℤ :=
    Matrix.of fun i j =>
      if i.val = 0 then (if j.val = 0 then (1 : ℤ) else 0)
      else bFn (i.val + j.val + 1)
  have hN2_sub : N2.submatrix τ id = Matrix.fromBlocks B1 topRight 0 B2 := by
    ext x y
    cases x with
    | inl i =>
      by_cases hi0 : i = p0
      · subst hi0
        have hτ : τ (Sum.inl p0) = Sum.inr q0 := Equiv.swap_apply_left _ _
        simp only [Matrix.submatrix_apply, id_eq, hτ, N2]
        rw [Matrix.updateRow_ne (by simp : (Sum.inr q0 : Fin p ⊕ Fin q) ≠ Sum.inl p0)]
        cases y with
        | inl j => simp [N, E0T, B1, p0, q0]
        | inr j => simp [N, topRight, hankelMat, p0, q0]
      · have hi_val : i.val ≠ 0 := by intro h; exact hi0 (Fin.ext h)
        have hτ : τ (Sum.inl i) = Sum.inl i :=
          Equiv.swap_apply_of_ne_of_ne (by intro h; exact hi0 (Sum.inl.inj h)) (by simp)
        simp only [Matrix.submatrix_apply, id_eq, hτ, N2]
        rw [Matrix.updateRow_ne (by intro h; exact hi0 (Sum.inl.inj h))]
        cases y with
        | inl j => simp [N, hankelMat, B1, hi_val]
        | inr j => simp [N, E0, topRight, hi_val]
    | inr i =>
      by_cases hi0 : i = q0
      · subst hi0
        have hτ : τ (Sum.inr q0) = Sum.inl p0 := Equiv.swap_apply_right _ _
        simp only [Matrix.submatrix_apply, id_eq, hτ, N2, Matrix.updateRow_self]
        cases y with
        | inl j => simp [u2, q0]
        | inr j => simp [u2, B2, q0]
      · have hi_val : i.val ≠ 0 := by intro h; exact hi0 (Fin.ext h)
        have hτ : τ (Sum.inr i) = Sum.inr i :=
          Equiv.swap_apply_of_ne_of_ne (by simp) (by intro h; exact hi0 (Sum.inr.inj h))
        simp only [Matrix.submatrix_apply, id_eq, hτ, N2]
        rw [Matrix.updateRow_ne (by simp)]
        cases y with
        | inl j => simp [N, E0T, hi_val]
        | inr j => simp [N, hankelMat, B2, hi_val]
  have hB1_det : B1.det = (hankelMat bFn (p - 1) 2).det := by
    have hp1 : p - 1 + 1 = p := by omega
    let eP : Fin (p - 1 + 1) ≃ Fin p := finCongr hp1
    rw [← Matrix.det_submatrix_equiv_self eP B1]
    have hEq : B1.submatrix eP eP =
        Matrix.of fun i j : Fin (p - 1 + 1) =>
          if hi : i.val = 0 then (if j.val = 0 then (1 : ℤ) else 0)
          else if hj : j.val = 0 then bFn (i.val - 1 + 1)
          else (hankelMat bFn (p - 1) 2) ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ := by
      ext i j
      simp only [Matrix.submatrix_apply, B1, hankelMat, Matrix.of_apply, eP, finCongr_apply,
        Fin.val_cast]
      by_cases hi : i.val = 0
      · simp [hi]
      · by_cases hj : j.val = 0
        · simp only [hi, hj, ↓reduceIte, ↓reduceDIte]
          congr 1; omega
        · simp only [hi, hj, ↓reduceIte, ↓reduceDIte]
          congr 1; omega
    rw [hEq]
    exact det_border_unit (fun i : Fin (p - 1) => bFn (i.val + 1)) (hankelMat bFn (p - 1) 2)
  have hB2_det : B2.det = (hankelMat bFn (q - 1) 3).det := by
    have hq1 : q - 1 + 1 = q := by omega
    let eQ : Fin (q - 1 + 1) ≃ Fin q := finCongr hq1
    rw [← Matrix.det_submatrix_equiv_self eQ B2]
    have hEq : B2.submatrix eQ eQ =
        Matrix.of fun i j : Fin (q - 1 + 1) =>
          if hi : i.val = 0 then (if j.val = 0 then (1 : ℤ) else 0)
          else if hj : j.val = 0 then bFn (i.val - 1 + 2)
          else (hankelMat bFn (q - 1) 3) ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ := by
      ext i j
      simp only [Matrix.submatrix_apply, B2, hankelMat, Matrix.of_apply, eQ, finCongr_apply,
        Fin.val_cast]
      by_cases hi : i.val = 0
      · simp [hi]
      · by_cases hj : j.val = 0
        · simp only [hi, hj, ↓reduceIte, ↓reduceDIte]
          congr 1; omega
        · simp only [hi, hj, ↓reduceIte, ↓reduceDIte]
          congr 1; omega
    rw [hEq]
    exact det_border_unit (fun i : Fin (q - 1) => bFn (i.val + 2)) (hankelMat bFn (q - 1) 3)
  have hdet2 : N2.det = -(hankelMat bFn (p - 1) 2).det * (hankelMat bFn (q - 1) 3).det := by
    rw [hN2_sub, Matrix.det_fromBlocks_zero₂₁, hB1_det, hB2_det] at hperm2
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hperm2
    linarith
  rw [hdet1, hdet2]
  ring

/-! Binary run count recurrence and strong induction. -/

private def runCountTarget (m : ℕ) : ℕ :=
  ((Finset.range (Nat.log2 m + 1)).filter
    (fun i => Nat.testBit m i ≠ Nat.testBit m (i + 1))).card

private lemma runCountTarget_one : runCountTarget 1 = 1 := by
  decide

private lemma runCountTarget_step (m : ℕ) (hm : 2 ≤ m) :
    runCountTarget m =
      runCountTarget (m / 2) +
        if Nat.testBit m 0 ≠ Nat.testBit (m / 2) 0 then 1 else 0 := by
  unfold runCountTarget
  have hq : m / 2 ≠ 0 := by omega
  have hlog : Nat.log2 m = Nat.log2 (m / 2) + 1 := by
    by_cases hmod : m % 2 = 0
    · have hm_eq : m = 2 * (m / 2) := by omega
      conv_lhs => rw [hm_eq]
      exact log2_two_mul hq
    · have hm_eq : m = 2 * (m / 2) + 1 := by omega
      conv_lhs => rw [hm_eq]
      exact log2_two_mul_add_one hq
  rw [hlog, Finset.range_add_one']
  rw [Finset.filter_insert]
  have hbit : ∀ i : ℕ, Nat.testBit m (i + 1) = Nat.testBit (m / 2) i := by
    intro i
    rw [Nat.testBit_succ]
  have hbit1 : Nat.testBit m 1 = Nat.testBit (m / 2) 0 := hbit 0
  have hmap :
      ((Finset.range (Nat.log2 (m / 2) + 1)).map ⟨Nat.succ, Nat.succ_injective⟩).filter
        (fun i => Nat.testBit m i ≠ Nat.testBit m (i + 1)) =
      ((Finset.range (Nat.log2 (m / 2) + 1)).filter
        (fun i => Nat.testBit (m / 2) i ≠ Nat.testBit (m / 2) (i + 1))).map
          ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hne⟩
      refine ⟨i, ⟨hi, ?_⟩, rfl⟩
      simpa [hbit] using hne
    · rintro ⟨i, ⟨hi, hne⟩, rfl⟩
      refine ⟨⟨i, hi, rfl⟩, ?_⟩
      simpa [hbit] using hne
  have hnotmem : (0 : ℕ) ∉ ((Finset.range (Nat.log2 (m / 2) + 1)).map
      ⟨Nat.succ, Nat.succ_injective⟩).filter
        (fun i => Nat.testBit m i ≠ Nat.testBit m (i + 1)) := by
    simp
  rw [hbit1]
  by_cases h0 : Nat.testBit m 0 ≠ Nat.testBit (m / 2) 0
  · rw [ite_eq_left h0, ite_eq_left h0, Finset.card_insert_of_notMem hnotmem, hmap, Finset.card_map]
  · rw [ite_eq_right h0, ite_eq_right h0, hmap, Finset.card_map, add_zero]

private lemma hb_shift1_rec_even (q : ℕ) (hq : 1 ≤ q) :
    (hankelMat bFn (2 * q) 1).det =
      -(hankelMat bFn q 1).det * (hankelMat bFn (q - 1) 2).det := by
  rw [hb_shift1, hb_shift1, hb_shift2, Hdet_rec]
  have h1 : (2 * q + 1) / 2 = q := by omega
  have h2 : (2 * q) / 2 = q := by omega
  have h3 : q - 1 + 1 = q := by omega
  rw [h1, h2, h3]
  have hpow1 : (-1 : ℤ) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
  have hpow2 : (-1 : ℤ) ^ q * (-1 : ℤ) ^ (q - 1) = -1 := by
    rw [← pow_add]
    have hsum : q + (q - 1) = 2 * (q - 1) + 1 := by omega
    rw [hsum, pow_succ, pow_mul]; norm_num
  rw [hpow1, one_mul]
  calc
    hdet q * Hdet q = -(-1 : ℤ) * (Hdet q * hdet q) := by ring
    _ = -((-1 : ℤ) ^ q * (-1 : ℤ) ^ (q - 1)) * (Hdet q * hdet q) := by rw [hpow2]
    _ = -((-1 : ℤ) ^ q * Hdet q) * ((-1 : ℤ) ^ (q - 1) * hdet q) := by ring

private lemma hb_shift1_rec_odd (q : ℕ) :
    (hankelMat bFn (2 * q + 1) 1).det =
      -(hankelMat bFn q 1).det * (hankelMat bFn q 2).det := by
  rw [hb_shift1, hb_shift1, hb_shift2, Hdet_rec]
  have h1 : (2 * q + 1 + 1) / 2 = q + 1 := by omega
  have h2 : (2 * q + 1) / 2 = q := by omega
  rw [h1, h2]
  have hpow1 : (-1 : ℤ) ^ (2 * q + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have hpow2 : (-1 : ℤ) ^ q * (-1 : ℤ) ^ q = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hpow1]
  calc
    -1 * (hdet (q + 1) * Hdet q) = -(((-1 : ℤ) ^ q * (-1 : ℤ) ^ q) * (Hdet q * hdet (q + 1))) := by
      rw [hpow2]; ring
    _ = -((-1 : ℤ) ^ q * Hdet q) * ((-1 : ℤ) ^ q * hdet (q + 1)) := by ring

private lemma hb_shift0_even (t : ℕ) (ht : 1 ≤ t) :
    (hankelMat bFn (2 * t) 0).det = 0 := by
  have h1 : 2 * t = (2 * (t - 1) + 1) + 1 := by omega
  rw [h1, hb_shift0, H2det_odd, mul_zero]

private lemma hb_shift0_eq_shift2 (t : ℕ) :
    (hankelMat bFn (2 * t + 1) 0).det = (hankelMat bFn (2 * t) 2).det := by
  rw [hb_shift0, hb_shift2, H2det_even, (hdet_and_Hdet_sq (2 * t + 1)).1]
  have h1 : (2 * t + 1) / 2 = t := by omega
  rw [h1]

private lemma hg_eq_neg_hb1_mul_runCount (m : ℕ) (hm : 1 ≤ m) :
    (hankelMat gFn m 0).det = -(hankelMat bFn m 1).det * (runCountTarget m : ℤ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      have hg1 : (hankelMat gFn 1 0).det = 1 := by
        simp [hankelMat, gFn_zero]
      have hb1 : (hankelMat bFn 1 1).det = -1 := by
        rw [hb_shift1]
        have hH1 : Hdet 1 = 1 := by simp [Hdet, mHMat, rueppelFn_two_mul_add_one 0, rueppelFn_zero]
        rw [hH1]; norm_num
      rw [hg1, hb1, runCountTarget_one]
      norm_num
    · have hm2 : 2 ≤ m := by omega
      set q := m / 2
      have hq1 : 1 ≤ q := by omega
      have hqlt : q < m := by omega
      have hih := ih q hqlt hq1
      have hrec := hg_block_rec m hm2
      have hshift3 : (hankelMat bFn (q - 1) 3).det = (hankelMat gFn q 0).det := by
        have hq' : q - 1 + 1 = q := by omega
        rw [← hq']
        exact hb_shift3 (q - 1)
      have hstep := runCountTarget_step m hm2
      by_cases hmeven : m % 2 = 0
      · have hmq : m = 2 * q := by omega
        have hp : (m + 1) / 2 = q := by omega
        have hrec' : (hankelMat gFn m 0).det =
            (hankelMat bFn q 0).det * (hankelMat bFn q 1).det -
            (hankelMat bFn (q - 1) 2).det * (hankelMat bFn (q - 1) 3).det := by
          rw [hp] at hrec
          exact hrec
        rw [hrec', hshift3, hih]
        have hbit0 : Nat.testBit m 0 = false := by
          rw [Nat.testBit_zero]; simp [show m % 2 ≠ 1 by omega]
        by_cases hqeven : q % 2 = 0
        · have hbitq : Nat.testBit q 0 = false := by
            rw [Nat.testBit_zero]; simp [show q % 2 ≠ 1 by omega]
          have hR : runCountTarget m = runCountTarget q := by
            simpa [q, hbit0, hbitq] using hstep
          have hhb0 : (hankelMat bFn q 0).det = 0 := by
            have hq2 : q = 2 * (q / 2) := by omega
            rw [hq2]; exact hb_shift0_even (q / 2) (by omega)
          rw [hhb0, zero_mul, zero_sub, hR, hmq, hb_shift1_rec_even q hq1]
          ring
        · have hbitq : Nat.testBit q 0 = true := by
            rw [Nat.testBit_zero]; simp [show q % 2 = 1 by omega]
          have hR : runCountTarget m = runCountTarget q + 1 := by
            simpa [q, hbit0, hbitq] using hstep
          have hhb0 : (hankelMat bFn q 0).det = (hankelMat bFn (q - 1) 2).det := by
            have hq2 : q = 2 * (q / 2) + 1 := by omega
            have hqm : q - 1 = 2 * (q / 2) := by omega
            conv_lhs => rw [hq2]
            rw [hqm]
            exact hb_shift0_eq_shift2 (q / 2)
          rw [hhb0, hR, Nat.cast_add, Nat.cast_one, hmq, hb_shift1_rec_even q hq1]
          ring
      · have hmq : m = 2 * q + 1 := by omega
        have hp : (m + 1) / 2 = q + 1 := by omega
        have hrec' : (hankelMat gFn m 0).det =
            (hankelMat bFn (q + 1) 0).det * (hankelMat bFn q 1).det -
            (hankelMat bFn q 2).det * (hankelMat bFn (q - 1) 3).det := by
          rw [hp, Nat.add_sub_cancel] at hrec
          exact hrec
        rw [hrec', hshift3, hih]
        have hbit0 : Nat.testBit m 0 = true := by
          rw [Nat.testBit_zero]; simp [show m % 2 = 1 by omega]
        by_cases hqeven : q % 2 = 0
        · have hbitq : Nat.testBit q 0 = false := by
            rw [Nat.testBit_zero]; simp [show q % 2 ≠ 1 by omega]
          have hR : runCountTarget m = runCountTarget q + 1 := by
            simpa [q, hbit0, hbitq] using hstep
          have hhb0 : (hankelMat bFn (q + 1) 0).det = (hankelMat bFn q 2).det := by
            have hq2 : q = 2 * (q / 2) := by omega
            have hqp : q + 1 = 2 * (q / 2) + 1 := by omega
            conv_lhs => rw [hqp]
            conv_rhs => rw [hq2]
            exact hb_shift0_eq_shift2 (q / 2)
          rw [hhb0, hR, Nat.cast_add, Nat.cast_one, hmq, hb_shift1_rec_odd q]
          ring
        · have hbitq : Nat.testBit q 0 = true := by
            rw [Nat.testBit_zero]; simp [show q % 2 = 1 by omega]
          have hR : runCountTarget m = runCountTarget q := by
            simpa [q, hbit0, hbitq] using hstep
          have hhb0 : (hankelMat bFn (q + 1) 0).det = 0 := by
            have hqp : q + 1 = 2 * ((q + 1) / 2) := by omega
            rw [hqp]; exact hb_shift0_even ((q + 1) / 2) (by omega)
          rw [hhb0, zero_mul, zero_sub, hR, hmq, hb_shift1_rec_odd q]
          ring

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  dsimp only
  intro n
  change (hankelMat gFn (n + 1) 0).det.natAbs = runCountTarget (n + 1)
  rw [hg_eq_neg_hb1_mul_runCount (n + 1) (by omega), Int.natAbs_mul, Int.natAbs_neg,
    Int.natAbs_natCast]
  have hsq : (hankelMat bFn (n + 1) 1).det ^ 2 = 1 := by
    rw [hb_shift1, mul_pow, (hdet_and_Hdet_sq (n + 1)).2, mul_one, ← pow_mul, mul_comm, pow_mul]
    norm_num
  have habs : (hankelMat bFn (n + 1) 1).det.natAbs = 1 := by
    have h1 : ((hankelMat bFn (n + 1) 1).det.natAbs : ℤ) ^ 2 = 1 := by
      rw [Int.natAbs_sq, hsq]
    have h2 : (hankelMat bFn (n + 1) 1).det.natAbs * (hankelMat bFn (n + 1) 1).det.natAbs = 1 := by
      have h2' : (hankelMat bFn (n + 1) 1).det.natAbs ^ 2 = 1 := by exact_mod_cast h1
      simpa [sq] using h2'
    exact Nat.eq_one_of_mul_eq_one_left h2
  rw [habs, one_mul]
