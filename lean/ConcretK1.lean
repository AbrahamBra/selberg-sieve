import FinalK
import Concret1

/-! # Paramètres concrets en dimension k : lemmes auxiliaires -/

open Finset Real Harmonique PolyA Bonf

namespace ConcretK

variable {K : ℕ}

lemma lamS_scale (k : ℝ) (S : Finset (Fin K)) : lamS k S = k / 2 * lamS 2 S := by
  unfold lamS; rw [mul_sum]; apply sum_congr rfl; intro j _; field_simp

lemma lamYk_le (k : ℕ) (J : ℕ) (hJ : 1 ≤ J) (hJK : J ≤ K) :
    lamS (k : ℝ) (Pont2.Ys (K := K) J) ≤ k * log ((K : ℝ) / J) := by
  rw [lamS_scale]
  have := Concret.lamY_le (K := K) J hJ hJK
  have hk : (0 : ℝ) ≤ k / 2 := by positivity
  have := mul_le_mul_of_nonneg_left this hk
  linarith [show (k : ℝ) / 2 * (2 * log ((K : ℝ) / J)) = k * log ((K : ℝ) / J) by ring]

lemma lamS_ge (k : ℕ) (hk : 2 ≤ k) (S : Finset (Fin K)) : lamS 2 S ≤ lamS (k : ℝ) S := by
  conv_rhs => rw [lamS_scale]
  have h0 : 0 ≤ lamS 2 S := sum_nonneg fun j _ => by positivity
  have : (1 : ℝ) ≤ k / 2 := by
    rw [le_div_iff₀ (by norm_num)]; have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have := mul_le_mul_of_nonneg_right this h0
  linarith

lemma choose_le_k (k K : ℕ) (X : ℝ) (hk : 2 ≤ k) (hKX : (K : ℝ) ≤ X) (hX : 2 * (k : ℝ) ^ 2 ≤ X) :
    ((K + k).choose k : ℝ) ≤ X ^ k := by
  have h1 : ((K + k).choose k : ℝ) ≤ (((K + k : ℕ) : ℝ) ^ k) / (k.factorial : ℝ) :=
    Nat.choose_le_pow_div k (K + k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have h2 : ((K + k : ℕ) : ℝ) ≤ X * (1 + k / X) := by
    push_cast; rw [mul_add, mul_one, mul_div_cancel₀ _ hX0.ne']; linarith
  have h3 : (1 + (k : ℝ) / X) ^ k ≤ 2 := by
    have he : 1 + (k : ℝ) / X ≤ exp ((k : ℝ) / X) := by linarith [add_one_le_exp ((k : ℝ) / X)]
    have hp : (1 + (k : ℝ) / X) ^ k ≤ exp ((k : ℝ) / X) ^ k :=
      pow_le_pow_left₀ (by positivity) he k
    rw [← exp_nat_mul] at hp
    have hkk : (k : ℝ) * (k / X) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hX0]; nlinarith
    have hhalf : exp (1 / 2 : ℝ) ≤ 2 := by
      have h := exp_one_lt_d9
      have hsq : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
      nlinarith [exp_pos (1 / 2 : ℝ)]
    linarith [exp_le_exp.mpr hkk]
  have h4 : (((K + k : ℕ) : ℝ) ^ k) ≤ X ^ k * 2 := by
    calc (((K + k : ℕ) : ℝ) ^ k) ≤ (X * (1 + k / X)) ^ k := pow_le_pow_left₀ (by positivity) h2 k
      _ = X ^ k * (1 + k / X) ^ k := mul_pow _ _ _
      _ ≤ X ^ k * 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hf : (2 : ℝ) ≤ k.factorial := by
    have : 2 ≤ k.factorial := le_trans hk (Nat.self_le_factorial k)
    exact_mod_cast this
  refine le_trans h1 ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [pow_pos hX0 k]

lemma log_le_k (k : ℕ) (hk : 1 ≤ k) (y : ℝ) (hy0 : 0 < y) (hy : y ≤ 10 ^ 15 * (k : ℝ) ^ 3) :
    log y ≤ 40 * k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : log y ≤ log (10 ^ 15 * (k : ℝ) ^ 3) := log_le_log hy0 hy
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at h1
  have h10 := Concret.log10_lt
  have hlk : log (k : ℝ) ≤ k - 1 := log_le_sub_one_of_pos (by linarith)
  push_cast at h1
  linarith

lemma k_le_pow (k : ℕ) : (k : ℝ) ≤ 10 ^ k := by
  have : k < 10 ^ k := Nat.lt_pow_self (by norm_num)
  exact_mod_cast this.le

/-- c·10^e ≤ 10^f comme outil : (k^p)·10^e ≤ 10^(e + p k). -/
lemma kpow_le (k p e : ℕ) : (k : ℝ) ^ p * 10 ^ e ≤ (10 : ℝ) ^ (e + p * k) := by
  rw [pow_add, mul_comm ((10 : ℝ) ^ e)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [mul_comm p k, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (k_le_pow k) p

end ConcretK

#print axioms ConcretK.choose_le_k
#print axioms ConcretK.log_le_k
#print axioms ConcretK.kpow_le
#print axioms ConcretK.lamS_ge
#print axioms ConcretK.lamYk_le
