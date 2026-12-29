import Final
import PenNum

/-! # Paramètres concrets : lemmes auxiliaires -/

open Finset Real Harmonique PolyA Bonf

namespace Concret

open Classical

variable {K : ℕ}

lemma lamY_le (J : ℕ) (hJ : 1 ≤ J) (hJK : J ≤ K) :
    lamS 2 (Pont2.Ys (K := K) J) ≤ 2 * log ((K : ℝ) / J) := by
  unfold lamS Pont2.Ys
  have e : (univ : Finset (Fin K)).filter (fun j : Fin K => J < (j : ℕ) + 1) =
      univ.filter (fun j : Fin K => J < (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ K) := by
    ext j; simp only [mem_filter, mem_univ, true_and]; constructor
    · intro h; exact ⟨h, j.2⟩
    · exact fun h => h.1
  rw [e]
  have := Gain.sum_fin_Ioc (K := K) J K le_rfl (fun l => (2 : ℝ) / l)
  simp only [Nat.cast_add, Nat.cast_one] at this
  rw [this]
  have hh := Densite.harm_log J K hJ hJK
  have : ∑ l ∈ Ioc J K, (2 : ℝ) / l = 2 * ∑ l ∈ Ioc J K, (1 : ℝ) / l := by
    rw [mul_sum]; apply sum_congr rfl; intro l _; ring
  linarith

lemma log10_lt : log 10 < 2311 / 1000 := by
  have h2 := log_two_lt_d9
  have : log ((10 : ℝ) ^ 3) < log ((2 : ℝ) ^ 10) := log_lt_log (by norm_num) (by norm_num)
  rw [log_pow, log_pow] at this; push_cast at this
  linarith

lemma choose_le (K : ℕ) (X : ℝ) (hK : 4 ≤ K) (hX : (K : ℝ) ≤ X) : ((K + 2).choose 2 : ℝ) ≤ X ^ 2 := by
  rw [Nat.choose_two_right]
  have h : (K + 2) * (K + 2 - 1) / 2 ≤ K * K := by
    have : (K + 2) * (K + 2 - 1) ≤ 2 * (K * K) := by
      have : K + 2 - 1 = K + 1 := by omega
      rw [this]; nlinarith
    omega
  have h' : (((K + 2) * (K + 2 - 1) / 2 : ℕ) : ℝ) ≤ (K : ℝ) * K := by exact_mod_cast h
  have hK0 : (0 : ℝ) ≤ K := by positivity
  nlinarith

end Concret

#print axioms Concret.lamY_le
#print axioms Concret.log10_lt
#print axioms Concret.choose_le
