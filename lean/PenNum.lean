import Mathlib

/-! # (5.4) : les pénalités chiffrées, lemme purement réel (B = 10^r) -/

namespace PenNum

lemma powB (B : ℝ) (hB : 2 ≤ B) (c : ℝ) (hc : c ≤ 2 ^ 20) (k l : ℕ) (hkl : k + 20 ≤ l) :
    c * B ^ k ≤ B ^ l := by
  have hB0 : 0 < B := by linarith
  have h2 : (2 : ℝ) ^ 20 ≤ B ^ 20 := pow_le_pow_left₀ (by norm_num) hB 20
  have e : B ^ l = B ^ (l - k - 20) * (B ^ 20 * B ^ k) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [e]
  have h1 : 1 ≤ B ^ (l - k - 20) := one_le_pow₀ (by linarith)
  have hk : 0 < B ^ k := by positivity
  calc c * B ^ k ≤ 2 ^ 20 * B ^ k := mul_le_mul_of_nonneg_right hc hk.le
    _ ≤ B ^ 20 * B ^ k := mul_le_mul_of_nonneg_right h2 hk.le
    _ = 1 * (B ^ 20 * B ^ k) := by ring
    _ ≤ B ^ (l - k - 20) * (B ^ 20 * B ^ k) := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- c B^k / Y ≤ 1/(16 B^34) dès que Y ≥ B^l, l ≥ k + 44, 16 c ≤ 2^10. -/
lemma frac (B : ℝ) (hB : 2 ≤ B) (c : ℝ) (hc0 : 0 ≤ c) (hc : 16 * c ≤ 2 ^ 20) (k l : ℕ) (hkl : k + 54 ≤ l)
    (Y : ℝ) (hY : B ^ l ≤ Y) : c * B ^ k / Y ≤ 1 / (16 * B ^ 34) := by
  have hB0 : 0 < B := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  rw [div_le_div_iff₀ hY0 (by positivity)]
  have := powB B hB (16 * c) hc (k + 34) l (by omega)
  rw [pow_add] at this
  calc c * B ^ k * (16 * B ^ 34) = 16 * c * (B ^ k * B ^ 34) := by ring
    _ ≤ B ^ l := this
    _ ≤ Y := hY
    _ = 1 * Y := by ring

theorem pen_num (B n X M α σ E0 βs a : ℝ) (hB : 10 ^ 18 ≤ B) (hn : B ^ 200 ≤ n) (hX : n ^ 3 ≤ X)
    (hM : B ^ 101 ≤ M) (hα0 : 0 ≤ α) (hα : α * B ^ 102 ≤ 1) (hσ0 : 0 ≤ σ) (hσ : σ * B ^ 300 ≤ n)
    (hE0 : 0 ≤ E0) (hE : E0 ≤ B ^ 3) (hβ0 : 0 ≤ βs) (hβ : βs * X ≤ B ^ 5) (ha0 : 0 ≤ 1 - 2 * a)
    (ha1 : 1 - 2 * a ≤ 1) :
    E0 / M + ((n + 1) * (16 * X / n ^ 2 + 1) + (4 * α * X + 1)) * βs +
      6 * E0 ^ 2 * ((20 * X / n + 1) * βs) + 2 * σ * (((1 - 2 * a) * X / n + 1) * βs) ≤ 1 / B ^ 34 := by
  have hB2 : (2 : ℝ) ≤ B := le_trans (by norm_num) hB
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hn1 : 1 ≤ n := le_trans (one_le_pow₀ hB1) hn
  have hn0 : 0 < n := by linarith
  have hnX : n ≤ X := le_trans (le_self_pow₀ hn1 (by norm_num)) hX
  have hX0 : 0 < X := by linarith
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  set ε := 1 / (16 * B ^ 34) with hε
  -- βs ≤ B^5 / X ≤ B^5 / n
  have hβX : βs ≤ B ^ 5 / X := by rw [le_div_iff₀ hX0]; exact hβ
  have hβn : βs ≤ B ^ 5 / n := le_trans hβX (div_le_div_of_nonneg_left (by positivity) hn0 hnX)
  -- n ≤ n² / n, n+1 ≤ 2n
  have hn2 : n ^ 2 ≤ X := le_trans (pow_le_pow_right₀ hn1 (by norm_num)) hX
  -- T1
  have T1 : E0 / M ≤ ε := by
    calc E0 / M ≤ 1 * B ^ 3 / M := by rw [one_mul]; exact div_le_div_of_nonneg_right hE hM0.le
      _ ≤ ε := frac B hB2 1 (by norm_num) (by norm_num) 3 101 (by norm_num) M hM
  have fn : ∀ (c : ℝ), 0 ≤ c → 16 * c ≤ 2 ^ 20 → ∀ k, k + 54 ≤ 200 → c * B ^ k / n ≤ ε :=
    fun c hc0 hc k hk => frac B hB2 c hc0 hc k 200 hk n hn
  -- T2
  have T2a : 16 * (n + 1) / n ^ 2 * (βs * X) ≤ ε := by
    have h1 : 16 * (n + 1) / n ^ 2 ≤ 32 / n := by
      rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
    calc 16 * (n + 1) / n ^ 2 * (βs * X) ≤ 32 / n * B ^ 5 :=
          mul_le_mul h1 hβ (by positivity) (by positivity)
      _ = 32 * B ^ 5 / n := by ring
      _ ≤ ε := fn 32 (by norm_num) (by norm_num) 5 (by norm_num)
  have T2b : (n + 1) * βs ≤ ε := by
    have h1 : (n + 1) * βs ≤ 2 * n * (B ^ 5 / X) :=
      mul_le_mul (by linarith) hβX hβ0 (by positivity)
    have h2 : 2 * n * (B ^ 5 / X) ≤ 2 * B ^ 5 / n := by
      rw [show 2 * n * (B ^ 5 / X) = 2 * B ^ 5 * n / X by ring,
        div_le_div_iff₀ hX0 hn0]
      have : n * n ≤ X := by nlinarith
      nlinarith [pow_pos hB0 5]
    linarith [fn 2 (by norm_num) (by norm_num) 5 (by norm_num)]
  have T2c : 4 * α * (βs * X) ≤ ε := by
    have h1 : 4 * α * (βs * X) ≤ 4 * α * B ^ 5 := mul_le_mul_of_nonneg_left hβ (by positivity)
    have hα' : α ≤ 1 / B ^ 102 := by rw [le_div_iff₀ (by positivity)]; exact hα
    have h2 : 4 * α * B ^ 5 ≤ 4 * B ^ 5 / B ^ 102 := by
      rw [show 4 * B ^ 5 / B ^ 102 = 4 * (1 / B ^ 102) * B ^ 5 by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα' (by norm_num)) (by positivity)
    linarith [frac B hB2 4 (by norm_num) (by norm_num) 5 102 (by norm_num) (B ^ 102) le_rfl]
  have T2d : βs ≤ ε := by
    have := fn 1 (by norm_num) (by norm_num) 5 (by norm_num); rw [one_mul] at this; linarith
  have T2 : ((n + 1) * (16 * X / n ^ 2 + 1) + (4 * α * X + 1)) * βs ≤ 4 * ε := by
    have e : ((n + 1) * (16 * X / n ^ 2 + 1) + (4 * α * X + 1)) * βs =
        16 * (n + 1) / n ^ 2 * (βs * X) + (n + 1) * βs + 4 * α * (βs * X) + βs := by
      field_simp; ring
    rw [e]; linarith
  -- T3
  have hE2 : E0 ^ 2 ≤ B ^ 6 := by
    calc E0 ^ 2 ≤ (B ^ 3) ^ 2 := pow_le_pow_left₀ hE0 hE 2
      _ = B ^ 6 := by ring
  have T3 : 6 * E0 ^ 2 * ((20 * X / n + 1) * βs) ≤ 2 * ε := by
    have e : 6 * E0 ^ 2 * ((20 * X / n + 1) * βs) = 120 * E0 ^ 2 * (βs * X) / n + 6 * E0 ^ 2 * βs := by
      field_simp; ring
    rw [e]
    have a1 : 120 * E0 ^ 2 * (βs * X) / n ≤ 120 * B ^ 11 / n := by
      apply div_le_div_of_nonneg_right _ hn0.le
      calc 120 * E0 ^ 2 * (βs * X) ≤ 120 * B ^ 6 * B ^ 5 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hE2 (by norm_num)) hβ (by positivity) (by positivity)
        _ = 120 * B ^ 11 := by ring
    have a2 : 6 * E0 ^ 2 * βs ≤ 6 * B ^ 11 / n := by
      calc 6 * E0 ^ 2 * βs ≤ 6 * B ^ 6 * (B ^ 5 / n) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hE2 (by norm_num)) hβn hβ0 (by positivity)
        _ = 6 * B ^ 11 / n := by ring
    linarith [fn 120 (by norm_num) (by norm_num) 11 (by norm_num), fn 6 (by norm_num) (by norm_num) 11 (by norm_num)]
  -- T4
  have hσn : σ / n ≤ 1 / B ^ 300 := by
    rw [div_le_div_iff₀ hn0 (by positivity)]; linarith
  have T4 : 2 * σ * (((1 - 2 * a) * X / n + 1) * βs) ≤ 2 * ε := by
    have e : 2 * σ * (((1 - 2 * a) * X / n + 1) * βs) = 2 * (1 - 2 * a) * (σ / n) * (βs * X) + 2 * σ * βs := by
      field_simp; try ring
    rw [e]
    have hfr := frac B hB2 2 (by norm_num) (by norm_num) 5 300 (by norm_num) (B ^ 300) le_rfl
    have a1 : 2 * (1 - 2 * a) * (σ / n) * (βs * X) ≤ 2 * B ^ 5 / B ^ 300 := by
      calc 2 * (1 - 2 * a) * (σ / n) * (βs * X) ≤ 2 * 1 * (1 / B ^ 300) * B ^ 5 := by
            apply mul_le_mul _ hβ (by positivity) (by positivity)
            apply mul_le_mul (by linarith) hσn (by positivity) (by norm_num)
        _ = 2 * B ^ 5 / B ^ 300 := by ring
    have a2 : 2 * σ * βs ≤ 2 * B ^ 5 / B ^ 300 := by
      have hσ' : σ ≤ n / B ^ 300 := by rw [le_div_iff₀ (by positivity)]; exact hσ
      calc 2 * σ * βs ≤ 2 * (n / B ^ 300) * (B ^ 5 / X) :=
            mul_le_mul (by linarith) hβX hβ0 (by positivity)
        _ = 2 * B ^ 5 / B ^ 300 * (n / X) := by ring
        _ ≤ 2 * B ^ 5 / B ^ 300 * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); rw [div_le_one hX0]; exact hnX
        _ = 2 * B ^ 5 / B ^ 300 := by ring
    linarith
  have : 1 / B ^ 34 = 16 * ε := by rw [hε]; field_simp
  rw [this]; linarith

end PenNum

#print axioms PenNum.pen_num
