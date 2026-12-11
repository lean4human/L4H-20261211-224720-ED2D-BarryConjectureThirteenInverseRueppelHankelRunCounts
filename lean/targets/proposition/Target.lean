import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    let r : PowerSeries ℤ :=
      PowerSeries.mk fun k => if ∃ j : ℕ, k = 2 ^ j - 1 then 1 else 0
    let g : PowerSeries ℤ :=
      PowerSeries.X + PowerSeries.subst (PowerSeries.X ^ 2) (PowerSeries.invOfUnit r 1)
    ∀ n : ℕ,
      let h := (Matrix.of (fun i j : Fin (n + 1) => PowerSeries.coeff (i.val + j.val) g)).det
      let m := n + 1
      h.natAbs = ((Finset.range (Nat.log2 m + 1)).filter
        (fun i => Nat.testBit m i ≠ Nat.testBit m (i + 1))).card
