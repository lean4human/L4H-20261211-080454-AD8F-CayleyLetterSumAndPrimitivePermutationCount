import Mathlib

def wishpool_target_prop : Prop := by
  classical
  let cayleyWords : (m : ℕ) → Finset (Fin m → Fin m) :=
    fun m => Finset.univ.filter fun w =>
      ∀ a b : Fin m, a < b →
        (∃ i : Fin m, w i = b) → ∃ j : Fin m, w j = a
  let primitiveWords : (m : ℕ) → Finset (Fin m → Fin m) :=
    fun m => (cayleyWords m).filter fun w =>
      0 < m ∧ ∀ i j : Fin m, i.val + 1 = j.val → w i ≠ w j
  exact ∀ n : ℕ, 1 ≤ n →
    n * (primitiveWords (n + 1)).card =
      2 * Finset.sum (cayleyWords n) (fun w =>
        Finset.sum (Finset.univ : Finset (Fin n)) (fun i => (w i).val + 1))
