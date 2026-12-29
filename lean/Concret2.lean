import Concret1

open Finset Real

namespace Concret

lemma grand (r : ℕ) (hr : 1 ≤ r) :
    (10 : ℕ) ^ (200 * r) ≤ 2 ^ ((10 ^ (101 * r)) ^ 4) ∧ Even (2 ^ ((10 ^ (101 * r)) ^ 4)) := by
  have h1 : r < 10 ^ r := Nat.lt_pow_self (by norm_num)
  have h2 : 800 * r ≤ 10 ^ (101 * r) := by
    calc 800 * r ≤ 10 ^ 3 * 10 ^ r := by
          have : 800 ≤ 10 ^ 3 := by norm_num
          exact Nat.mul_le_mul this h1.le
      _ = 10 ^ (r + 3) := by rw [← pow_add]; ring_nf
      _ ≤ 10 ^ (101 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 10 ^ (101 * r) ≤ (10 ^ (101 * r)) ^ 4 :=
    Nat.le_self_pow (by norm_num) _
  have hpos : 0 < (10 ^ (101 * r)) ^ 4 := by positivity
  refine ⟨?_, ?_⟩
  · calc (10 : ℕ) ^ (200 * r) ≤ 16 ^ (200 * r) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (800 * r) := by rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]; ring_nf
      _ ≤ 2 ^ ((10 ^ (101 * r)) ^ 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [Nat.even_pow]; exact ⟨even_two, hpos.ne'⟩

end Concret
#print axioms Concret.grand
