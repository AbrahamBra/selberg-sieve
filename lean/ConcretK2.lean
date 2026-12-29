import ConcretK1

/-! # Paramètres concrets en dimension k : la taille B = 10^s, s = 10¹²k²(21+2k) -/

open Real

namespace ConcretK

lemma pow10_mono {e f : ℕ} (h : e ≤ f) : (10 : ℝ) ^ e ≤ 10 ^ f := pow_le_pow_right₀ (by norm_num) h

lemma Bfacts (k : ℕ) (hk : 3 ≤ k) (s : ℕ) (hs : s = 10 ^ 12 * k ^ 2 * (21 + 2 * k)) :
    (10 : ℝ) ^ 18 ≤ 10 ^ s ∧
    (4 * 10 ^ 20 * (k : ℝ) ^ 2) ^ (10 ^ 12 * k ^ 2) ≤ 10 ^ s ∧
    ((8 : ℝ) * (200 * k + 4)) ^ k ≤ 10 ^ s ∧
    (2 * 10 ^ 15 * (k : ℝ) ^ 3) ^ k ≤ ((10 : ℝ) ^ s) ^ 3 ∧
    10 ^ 15 * (k : ℝ) ^ 4 ≤ ((10 : ℝ) ^ s) ^ 2 ∧
    4 * (2 * (k : ℝ) + 4) ≤ 10 ^ s ∧
    10 ^ 30 * (k : ℝ) ^ 3 ≤ 10 ^ s := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  have hk3 : (k : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
  have hs1 : 30 + 3 * k ≤ s := by rw [hs]; nlinarith
  refine ⟨pow10_mono (by omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : 4 * 10 ^ 20 * (k : ℝ) ^ 2 ≤ 10 ^ (21 + 2 * k) := by
      have := kpow_le k 2 20
      rw [show 21 + 2 * k = 1 + (20 + 2 * k) by ring, pow_add]; nlinarith
    calc (4 * 10 ^ 20 * (k : ℝ) ^ 2) ^ (10 ^ 12 * k ^ 2) ≤ ((10 : ℝ) ^ (21 + 2 * k)) ^ (10 ^ 12 * k ^ 2) :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ = 10 ^ s := by rw [← pow_mul, hs]; ring_nf
  · have h1 : (8 : ℝ) * (200 * k + 4) ≤ 10 ^ (4 + 1 * k) := by
      have := kpow_le k 1 4; nlinarith
    calc ((8 : ℝ) * (200 * k + 4)) ^ k ≤ ((10 : ℝ) ^ (4 + 1 * k)) ^ k := pow_le_pow_left₀ (by positivity) h1 _
      _ = 10 ^ ((4 + 1 * k) * k) := by rw [← pow_mul]
      _ ≤ 10 ^ s := pow10_mono (by rw [hs]; nlinarith)
  · have h1 : 2 * 10 ^ 15 * (k : ℝ) ^ 3 ≤ 10 ^ (16 + 3 * k) := by
      have := kpow_le k 3 15
      rw [show 16 + 3 * k = 1 + (15 + 3 * k) by ring, pow_add]; nlinarith
    calc (2 * 10 ^ 15 * (k : ℝ) ^ 3) ^ k ≤ ((10 : ℝ) ^ (16 + 3 * k)) ^ k := pow_le_pow_left₀ (by positivity) h1 _
      _ = 10 ^ ((16 + 3 * k) * k) := by rw [← pow_mul]
      _ ≤ 10 ^ (s * 3) := pow10_mono (by rw [hs]; nlinarith)
      _ = ((10 : ℝ) ^ s) ^ 3 := by rw [pow_mul]
  · have := kpow_le k 4 15
    calc 10 ^ 15 * (k : ℝ) ^ 4 ≤ 10 ^ (15 + 4 * k) := by linarith
      _ ≤ 10 ^ (s * 2) := pow10_mono (by rw [hs]; nlinarith)
      _ = ((10 : ℝ) ^ s) ^ 2 := by rw [pow_mul]
  · have := kpow_le k 1 2
    calc 4 * (2 * (k : ℝ) + 4) ≤ 10 ^ (2 + 1 * k) := by nlinarith
      _ ≤ 10 ^ s := pow10_mono (by omega)
  · have := kpow_le k 3 30
    calc 10 ^ 30 * (k : ℝ) ^ 3 ≤ 10 ^ (30 + 3 * k) := by linarith
      _ ≤ 10 ^ s := pow10_mono hs1

/-- Petites inégalités en t = k. -/
lemma petites (t : ℝ) (ht : 3 ≤ t) :
    (200 * t + 4) * (1 / 10 ^ 15 / t ^ 3) ≤ (1 / 10 ^ 6 / t) / 4 ∧
    (1 / 10 ^ 15 / t ^ 3) / 2 ≤ (1 / 10 ^ 6 / t) / 5 ∧
    (1 / 10 ^ 15 / t ^ 3) ≤ (1 / 10 ^ 6 / t) / 10 ∧
    t * (1 / 10 ^ 6 / t) ≤ 1 / 10 ^ 6 ∧
    3 / (1 / 10 ^ 6 / t) ≤ 10 ^ 12 * t ^ 2 ∧
    2 * 10 ^ 4 * t ^ 2 ≤ 10 ^ 12 * t ^ 2 ∧
    200 * (2 * 10 ^ 4 * t ^ 2 + 1) ≤ 3 / 100 * (10 ^ 12 * t ^ 2) ∧
    1 / 10 ^ 15 / t ^ 3 ≤ 1 / 10 ^ 15 ∧
    1 / 10 ^ 15 / t ^ 3 * (10 ^ 30 * t ^ 3) = 10 ^ 15 := by
  have ht0 : 0 < t := by linarith
  have ht2 : 9 ≤ t ^ 2 := by nlinarith
  have ht3 : 1 ≤ t ^ 3 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_div, div_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [div_div, div_div, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [div_div, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [mul_div_assoc', mul_one_div, div_div, mul_comm, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [div_div, div_div_eq_mul_div, div_le_iff₀ (by norm_num)]; nlinarith
  · nlinarith
  · nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · field_simp

end ConcretK

#print axioms ConcretK.Bfacts
#print axioms ConcretK.petites
