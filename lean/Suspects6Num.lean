import Suspects

/-!
# § 6 numérique de PREUVE_DIM2 : comptage chiffré des indices suspects

Paramètres du texte : r = 10^18, M = 10^(101 r), α = 1/10^(102 r), m = 2^(M^4) (n = m + 1),
H = M^7, β = 1/2^(M^3/4).

Méthode : on ne calcule JAMAIS ces tours de puissances. Tout est prouvé pour un entier M
quelconque avec M ≥ 64 et α ≥ 1/M² (énoncés génériques), puis pour r ≥ 1 quelconque, et
seulement à la fin on substitue r = 10^18 (simple substitution, aucune évaluation).
Les seuls calculs numériques portent sur de petits nombres (64 ≤ 10², 2 ≤ 101·r, …).

Résultats :
* `Suspects6Num.hcond_generique` / `hcond_chiffre` : l'hypothèse `hcond` de `Suspects.prop_6_3`.
* `Suspects6Num.comptage_generique` : #suspects ≤ (m + 1)/M³ pour tout M ≥ 64, α ≥ 1/M².
* `Suspects6Num.suspects_chiffre` : #{1 ≤ i ≤ m suspect} ≤ (m + 1)/10^(300 r) pour r = 10^18.
-/

open Finset

namespace Suspects6Num

open Classical

/-- `M^k ≤ 2^(k M)` (réels), via `M < 2^M`. -/
lemma pow_le_two_pow (M k : ℕ) : (M : ℝ) ^ k ≤ (2 : ℝ) ^ (k * M) := by
  have h : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast (Nat.lt_two_pow_self).le
  calc (M : ℝ) ^ k ≤ ((2 : ℝ) ^ M) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) h k
    _ = (2 : ℝ) ^ (k * M) := by rw [← pow_mul, mul_comm]

/-- Si 0 ≤ c ≤ 2^D et D + B + 1 ≤ A, alors c / 2^A ≤ (1/2)·(1/2^B). -/
lemma petit (c : ℝ) (D A B : ℕ) (_hc0 : 0 ≤ c) (hc : c ≤ (2 : ℝ) ^ D) (h : D + B + 1 ≤ A) :
    c / (2 : ℝ) ^ A ≤ (1 / 2) * (1 / (2 : ℝ) ^ B) := by
  have hA : (2 : ℝ) ^ A = 2 ^ D * 2 ^ B * 2 * 2 ^ (A - (D + B + 1)) := by
    rw [← pow_add (2 : ℝ) D B, ← pow_succ, ← pow_add]; congr 1; omega
  have h1 : (1 : ℝ) ≤ 2 ^ (A - (D + B + 1)) := one_le_pow₀ (by norm_num)
  have hD : (0 : ℝ) < 2 ^ D := by positivity
  have hB : (0 : ℝ) < 2 ^ B := by positivity
  rw [hA, div_le_iff₀ (by positivity)]
  calc c ≤ 2 ^ D := hc
    _ ≤ 2 ^ D * 2 ^ (A - (D + B + 1)) := le_mul_of_one_le_right hD.le h1
    _ = (1 / 2) * (1 / 2 ^ B) * (2 ^ D * 2 ^ B * 2 * 2 ^ (A - (D + B + 1))) := by
        field_simp

/-- exp(−2N) ≤ 1/2^N. -/
lemma exp_le (N : ℕ) : Real.exp (-(2 * (N : ℝ))) ≤ 1 / (2 : ℝ) ^ N := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hpow : (2 : ℝ) ^ N ≤ Real.exp (2 * (N : ℝ)) := by
    calc (2 : ℝ) ^ N ≤ (Real.exp 1) ^ N := pow_le_pow_left₀ (by norm_num) h2 N
      _ = Real.exp ((N : ℝ) * 1) := (Real.exp_natCast_mul N 1).symm
      _ ≤ Real.exp (2 * (N : ℝ)) := Real.exp_le_exp.mpr (by
            have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; nlinarith)
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) hpow

/-- q^(H+1) ≤ exp(−2α(H+1)) avec q = (1/2−α)/(1/2+α). -/
lemma q_pow_le (α : ℝ) (hα : 0 < α) (hα2 : α < 1 / 2) (n : ℕ) :
    ((1 / 2 - α) / (1 / 2 + α)) ^ n ≤ Real.exp (-(2 * α * n)) := by
  have hq0 : 0 ≤ (1 / 2 - α) / (1 / 2 + α) := div_nonneg (by linarith) (by linarith)
  have hq : (1 / 2 - α) / (1 / 2 + α) ≤ Real.exp (-(2 * α)) := by
    rw [div_le_iff₀ (by linarith)]
    have h := Real.add_one_le_exp (-(2 * α))
    have he : 0 < Real.exp (-(2 * α)) := Real.exp_pos _
    nlinarith
  calc ((1 / 2 - α) / (1 / 2 + α)) ^ n ≤ (Real.exp (-(2 * α))) ^ n := pow_le_pow_left₀ hq0 hq n
    _ = Real.exp (n * (-(2 * α))) := (Real.exp_natCast_mul n _).symm
    _ = Real.exp (-(2 * α * n)) := by congr 1; ring

/-- **Hypothèse `hcond` de `Suspects.prop_6_3`, forme générique** : pour tout M ≥ 64,
H = M^7, m = 2^(M^4), β = 1/2^(M^3/4) et 1/M² ≤ α < 1/2. -/
theorem hcond_generique (M : ℕ) (hM : 64 ≤ M) (α : ℝ) (hα : 0 < α) (hα2 : α < 1 / 2)
    (hαM : 1 / (M : ℝ) ^ 2 ≤ α) :
    (M : ℝ) * (2 * ((M ^ 7 : ℕ) : ℝ) * (((M ^ 7 : ℕ) : ℝ) + 1) / ((2 ^ (M ^ 4) : ℕ) : ℝ))
        + M * ((1 / 2 - α) / (1 / 2 + α)) ^ (M ^ 7 + 1)
      ≤ (1 / (2 : ℝ) ^ (M ^ 3 / 4)) ^ (M - 1) / (2 * M) := by
  set k := M ^ 3 / 4 with hk
  have hk4 : 4 * k ≤ M ^ 3 := by rw [hk]; exact Nat.mul_div_le (M ^ 3) 4
  have hMR : (64 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := by linarith
  -- B = k M + M + 1 : le membre de droite est ≥ 1/2^B
  set B := k * M + M + 1 with hB
  have hRHS : 1 / (2 : ℝ) ^ B ≤ (1 / (2 : ℝ) ^ k) ^ (M - 1) / (2 * M) := by
    rw [one_div_pow, ← pow_mul, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have h2M : 2 * (M : ℝ) ≤ 2 ^ (M + 1) := by
      rw [pow_succ]; have := pow_le_two_pow M 1; simp only [one_mul, pow_one] at this; linarith
    calc (2 : ℝ) ^ (k * (M - 1)) * (2 * M) ≤ 2 ^ (k * M) * 2 ^ (M + 1) := by
          apply mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
            h2M (by positivity) (by positivity)
      _ = 2 ^ B := by rw [← pow_add, hB, Nat.add_assoc]
  refine le_trans ?_ hRHS
  rw [show (1 : ℝ) / 2 ^ B = 1 / 2 * (1 / 2 ^ B) + 1 / 2 * (1 / 2 ^ B) by ring]
  push_cast
  apply add_le_add
  · -- premier terme : M·2M^7(M^7+1)/2^(M^4) ≤ 4 M^15 / 2^(M^4)
    have hc : (M : ℝ) * (2 * (M : ℝ) ^ 7 * ((M : ℝ) ^ 7 + 1)) ≤ 2 ^ (15 * M + 2) := by
      have h15 := pow_le_two_pow M 15
      have h7 : (M : ℝ) ^ 7 + 1 ≤ 2 * (M : ℝ) ^ 7 := by
        have : (1 : ℝ) ≤ (M : ℝ) ^ 7 := one_le_pow₀ (by linarith); linarith
      calc (M : ℝ) * (2 * (M : ℝ) ^ 7 * ((M : ℝ) ^ 7 + 1))
          ≤ (M : ℝ) * (2 * (M : ℝ) ^ 7 * (2 * (M : ℝ) ^ 7)) := by gcongr
        _ = 4 * (M : ℝ) ^ 15 := by ring
        _ ≤ 4 * 2 ^ (15 * M) := by gcongr
        _ = 2 ^ (15 * M + 2) := by rw [pow_add]; ring
    rw [← mul_div_assoc]
    apply petit _ _ _ _ (by positivity) hc
    -- 15M+2 + (kM + M + 1) + 1 ≤ M^4
    have h4 : 4 * (k * M) ≤ M ^ 4 := by
      calc 4 * (k * M) = (4 * k) * M := by ring
        _ ≤ M ^ 3 * M := Nat.mul_le_mul_right _ hk4
        _ = M ^ 4 := by ring
    have hM4 : 64 * M ^ 3 ≤ M ^ 4 := by
      calc 64 * M ^ 3 ≤ M * M ^ 3 := Nat.mul_le_mul_right _ hM
        _ = M ^ 4 := by ring
    have hM3 : 64 * M ^ 2 ≤ M ^ 3 := by
      calc 64 * M ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul_right _ hM
        _ = M ^ 3 := by ring
    have hM2 : 64 * M ≤ M ^ 2 := by
      calc 64 * M ≤ M * M := Nat.mul_le_mul_right _ hM
        _ = M ^ 2 := by ring
    omega
  · -- second terme : M q^(H+1) ≤ 2^M · exp(−2M^5) ≤ 2^M / 2^(M^5)
    have hαH : (M : ℝ) ^ 5 ≤ α * (((M ^ 7 + 1 : ℕ)) : ℝ) := by
      push_cast
      have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
      have : (1 : ℝ) ≤ α * (M : ℝ) ^ 2 := by
        rw [div_le_iff₀ hM2] at hαM; linarith
      have e : (M : ℝ) ^ 7 = (M : ℝ) ^ 2 * (M : ℝ) ^ 5 := by ring
      have h5 : (0 : ℝ) ≤ (M : ℝ) ^ 5 := by positivity
      nlinarith
    have hq := q_pow_le α hα hα2 (M ^ 7 + 1)
    have hexp : Real.exp (-(2 * α * (((M ^ 7 + 1 : ℕ)) : ℝ))) ≤ 1 / (2 : ℝ) ^ (M ^ 5) := by
      calc Real.exp (-(2 * α * (((M ^ 7 + 1 : ℕ)) : ℝ)))
          ≤ Real.exp (-(2 * (((M ^ 5 : ℕ)) : ℝ))) := by
            apply Real.exp_le_exp.mpr; push_cast at hαH ⊢; linarith
        _ ≤ 1 / (2 : ℝ) ^ (M ^ 5) := exp_le _
    have hM2M : (M : ℝ) ≤ 2 ^ M := by have := pow_le_two_pow M 1; simpa using this
    calc (M : ℝ) * ((1 / 2 - α) / (1 / 2 + α)) ^ (M ^ 7 + 1)
        ≤ 2 ^ M * (1 / (2 : ℝ) ^ (M ^ 5)) := by
          apply mul_le_mul hM2M (hq.trans hexp) (by
            apply pow_nonneg; exact div_nonneg (by linarith) (by linarith)) (by positivity)
      _ = 2 ^ M / 2 ^ (M ^ 5) := by ring
      _ ≤ 1 / 2 * (1 / 2 ^ B) := by
          apply petit _ _ _ _ (by positivity) le_rfl
          have h4 : 4 * (k * M) ≤ M ^ 4 := by
            calc 4 * (k * M) = (4 * k) * M := by ring
              _ ≤ M ^ 3 * M := Nat.mul_le_mul_right _ hk4
              _ = M ^ 4 := by ring
          have hM5 : 64 * M ^ 4 ≤ M ^ 5 := by
            calc 64 * M ^ 4 ≤ M * M ^ 4 := Nat.mul_le_mul_right _ hM
              _ = M ^ 5 := by ring
          have hM2 : 64 * M ≤ M ^ 2 := by
            calc 64 * M ≤ M * M := Nat.mul_le_mul_right _ hM
              _ = M ^ 2 := by ring
          have hM3 : 64 * M ^ 2 ≤ M ^ 3 := by
            calc 64 * M ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul_right _ hM
              _ = M ^ 3 := by ring
          have hM4 : 64 * M ^ 3 ≤ M ^ 4 := by
            calc 64 * M ^ 3 ≤ M * M ^ 3 := Nat.mul_le_mul_right _ hM
              _ = M ^ 4 := by ring
          omega

/-- Majoration de la borne de `prop_6_3` : (2H+3)^M · M(βm+1) ≤ (m+1)/M³ pour M ≥ 64. -/
lemma borne_generique (M : ℕ) (hM : 64 ≤ M) :
    (2 * ((M ^ 7 : ℕ) : ℝ) + 3) ^ M * (M * ((1 / (2 : ℝ) ^ (M ^ 3 / 4)) * ((2 ^ (M ^ 4) : ℕ) : ℝ) + 1))
      ≤ (((2 ^ (M ^ 4) : ℕ) : ℝ) + 1) / (M : ℝ) ^ 3 := by
  set k := M ^ 3 / 4 with hk
  have hk4 : M ^ 3 < 4 * k + 4 := by
    rw [hk]; have := Nat.lt_mul_div_succ (M ^ 3) (show 0 < 4 by norm_num); linarith
  have hMR : (64 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := by linarith
  have hkle : k ≤ M ^ 4 := by
    have : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    rw [hk]; exact (Nat.div_le_self _ _).trans this
  push_cast
  -- β m = 2^(M^4 − k)
  have hβm : 1 / (2 : ℝ) ^ k * (2 : ℝ) ^ (M ^ 4) = 2 ^ (M ^ 4 - k) := by
    rw [one_div_mul_eq_div, div_eq_mul_inv, ← pow_sub₀ (2 : ℝ) (by norm_num) hkle]
  rw [hβm, le_div_iff₀ (by positivity)]
  have h8 : 2 * (M : ℝ) ^ 7 + 3 ≤ (M : ℝ) ^ 8 := by
    have h7 : (64 : ℝ) * (M : ℝ) ^ 7 ≤ (M : ℝ) ^ 8 := by
      have : (0 : ℝ) ≤ (M : ℝ) ^ 7 := by positivity
      nlinarith
    have : (1 : ℝ) ≤ (M : ℝ) ^ 7 := one_le_pow₀ (by linarith)
    linarith
  have hplus : (2 : ℝ) ^ (M ^ 4 - k) + 1 ≤ 2 ^ (M ^ 4 - k + 1) := by
    have e : (2 : ℝ) ^ (M ^ 4 - k + 1) = 2 ^ (M ^ 4 - k) * 2 := pow_succ _ _
    have : (1 : ℝ) ≤ 2 ^ (M ^ 4 - k) := one_le_pow₀ (by norm_num)
    rw [e]; linarith
  have hP := pow_le_two_pow M (8 * M + 4)
  calc (2 * (M : ℝ) ^ 7 + 3) ^ M * ((M : ℝ) * (2 ^ (M ^ 4 - k) + 1)) * (M : ℝ) ^ 3
      ≤ ((M : ℝ) ^ 8) ^ M * ((M : ℝ) * 2 ^ (M ^ 4 - k + 1)) * (M : ℝ) ^ 3 := by
        gcongr
    _ = (M : ℝ) ^ (8 * M + 4) * 2 ^ (M ^ 4 - k + 1) := by ring
    _ ≤ 2 ^ ((8 * M + 4) * M) * 2 ^ (M ^ 4 - k + 1) := by gcongr
    _ = 2 ^ ((8 * M + 4) * M + (M ^ 4 - k + 1)) := by rw [← pow_add]
    _ ≤ 2 ^ (M ^ 4) := by
        apply pow_le_pow_right₀ (by norm_num)
        have hM3 : 64 * M ^ 2 ≤ M ^ 3 := by
          calc 64 * M ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul_right _ hM
            _ = M ^ 3 := by ring
        have hM2 : 64 * M ≤ M ^ 2 := by
          calc 64 * M ≤ M * M := Nat.mul_le_mul_right _ hM
            _ = M ^ 2 := by ring
        have e : (8 * M + 4) * M = 8 * M ^ 2 + 4 * M := by ring
        omega
    _ ≤ 2 ^ (M ^ 4) + 1 := by linarith

/-- **Comptage générique** : pour M ≥ 64 et 1/M² ≤ α < 1/2, avec m = 2^(M^4), H = M^7,
β = 1/2^(M^3/4), le nombre d'indices suspects 1 ≤ i ≤ m est au plus (m + 1)/M³. -/
theorem comptage_generique (M : ℕ) (hM : 64 ≤ M) (α : ℝ) (hα : 0 < α) (hα2 : α < 1 / 2)
    (hαM : 1 / (M : ℝ) ^ 2 ≤ α) :
    (((range (2 ^ (M ^ 4) + 1)).filter
        (fun i => 1 ≤ i ∧ SelbergN.Suspect (2 ^ (M ^ 4)) M α i)).card : ℝ)
      ≤ (((2 ^ (M ^ 4) : ℕ) : ℝ) + 1) / (M : ℝ) ^ 3 := by
  have h := Suspects.prop_6_3 (2 ^ (M ^ 4)) M (M ^ 7) α (1 / (2 : ℝ) ^ (M ^ 3 / 4))
    (by positivity) hα hα2 (by positivity)
    (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
    (by omega) (hcond_generique M hM α hα hα2 hαM)
  exact h.trans (borne_generique M hM)

/-- Version forte (celle du texte) : (2H+3)^M · M(βm+1) ≤ (m+1)/2^(M³/8) pour M ≥ 128. -/
lemma borne_fort (M : ℕ) (hM : 128 ≤ M) :
    (2 * ((M ^ 7 : ℕ) : ℝ) + 3) ^ M * (M * ((1 / (2 : ℝ) ^ (M ^ 3 / 4)) * ((2 ^ (M ^ 4) : ℕ) : ℝ) + 1))
      ≤ (((2 ^ (M ^ 4) : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (M ^ 3 / 8) := by
  set k := M ^ 3 / 4 with hk
  have hk4 : M ^ 3 < 4 * k + 4 := by
    rw [hk]; have := Nat.lt_mul_div_succ (M ^ 3) (show 0 < 4 by norm_num); linarith
  have hM64 : 64 ≤ M := by omega
  have hMR : (64 : ℝ) ≤ M := by exact_mod_cast hM64
  have hMpos : (0 : ℝ) < M := by linarith
  have hkle : k ≤ M ^ 4 := by
    have : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    rw [hk]; exact (Nat.div_le_self _ _).trans this
  push_cast
  -- β m = 2^(M^4 − k)
  have hβm : 1 / (2 : ℝ) ^ k * (2 : ℝ) ^ (M ^ 4) = 2 ^ (M ^ 4 - k) := by
    rw [one_div_mul_eq_div, div_eq_mul_inv, ← pow_sub₀ (2 : ℝ) (by norm_num) hkle]
  rw [hβm, le_div_iff₀ (by positivity)]
  have h8 : 2 * (M : ℝ) ^ 7 + 3 ≤ (M : ℝ) ^ 8 := by
    have h7 : (64 : ℝ) * (M : ℝ) ^ 7 ≤ (M : ℝ) ^ 8 := by
      have : (0 : ℝ) ≤ (M : ℝ) ^ 7 := by positivity
      nlinarith
    have : (1 : ℝ) ≤ (M : ℝ) ^ 7 := one_le_pow₀ (by linarith)
    linarith
  have hplus : (2 : ℝ) ^ (M ^ 4 - k) + 1 ≤ 2 ^ (M ^ 4 - k + 1) := by
    have e : (2 : ℝ) ^ (M ^ 4 - k + 1) = 2 ^ (M ^ 4 - k) * 2 := pow_succ _ _
    have : (1 : ℝ) ≤ 2 ^ (M ^ 4 - k) := one_le_pow₀ (by norm_num)
    rw [e]; linarith
  have hP := pow_le_two_pow M (8 * M + 4)
  have hP1 := pow_le_two_pow M (8 * M + 1)
  calc (2 * (M : ℝ) ^ 7 + 3) ^ M * ((M : ℝ) * (2 ^ (M ^ 4 - k) + 1)) * (2 : ℝ) ^ (M ^ 3 / 8)
      ≤ ((M : ℝ) ^ 8) ^ M * ((M : ℝ) * 2 ^ (M ^ 4 - k + 1)) * (2 : ℝ) ^ (M ^ 3 / 8) := by
        gcongr
    _ = (M : ℝ) ^ (8 * M + 1) * 2 ^ (M ^ 4 - k + 1 + M ^ 3 / 8) := by rw [pow_add]; ring
    _ ≤ 2 ^ ((8 * M + 1) * M) * 2 ^ (M ^ 4 - k + 1 + M ^ 3 / 8) := by gcongr
    _ = 2 ^ ((8 * M + 1) * M + (M ^ 4 - k + 1 + M ^ 3 / 8)) := by rw [← pow_add]
    _ ≤ 2 ^ (M ^ 4) := by
        apply pow_le_pow_right₀ (by norm_num)
        have hM3 : 64 * M ^ 2 ≤ M ^ 3 := by
          calc 64 * M ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul_right _ hM64
            _ = M ^ 3 := by ring
        have hM2 : 64 * M ≤ M ^ 2 := by
          calc 64 * M ≤ M * M := Nat.mul_le_mul_right _ hM64
            _ = M ^ 2 := by ring
        have e : (8 * M + 1) * M = 8 * M ^ 2 + M := by ring
        have h8 : 8 * (M ^ 3 / 8) ≤ M ^ 3 := Nat.mul_div_le (M ^ 3) 8
        have hM3' : 128 * M ^ 2 ≤ M ^ 3 := by
          calc 128 * M ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul_right _ hM
            _ = M ^ 3 := by ring
        omega
    _ ≤ 2 ^ (M ^ 4) + 1 := by linarith

/-- **Comptage fort (forme du texte)** : pour M ≥ 128 et 1/M² ≤ α < 1/2, le nombre d'indices
suspects 1 ≤ i ≤ m est au plus (m + 1)/2^(M³/8)  (le texte : σ(m)/m ≤ 2^(−M³/8)). -/
theorem comptage_fort (M : ℕ) (hM : 128 ≤ M) (α : ℝ) (hα : 0 < α) (hα2 : α < 1 / 2)
    (hαM : 1 / (M : ℝ) ^ 2 ≤ α) :
    (((range (2 ^ (M ^ 4) + 1)).filter
        (fun i => 1 ≤ i ∧ SelbergN.Suspect (2 ^ (M ^ 4)) M α i)).card : ℝ)
      ≤ (((2 ^ (M ^ 4) : ℕ) : ℝ) + 1) / (2 : ℝ) ^ (M ^ 3 / 8) := by
  have hM64 : 64 ≤ M := by omega
  have h := Suspects.prop_6_3 (2 ^ (M ^ 4)) M (M ^ 7) α (1 / (2 : ℝ) ^ (M ^ 3 / 4))
    (by positivity) hα hα2 (by positivity)
    (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))
    (by omega) (hcond_generique M hM64 α hα hα2 hαM)
  exact h.trans (borne_fort M hM)

/-- Les paramètres du texte en fonction de r : M = 10^(101 r), α = 1/10^(102 r). -/
lemma parametres (r : ℕ) (hr : 1 ≤ r) :
    64 ≤ 10 ^ (101 * r) ∧ (0 : ℝ) < 1 / (10 : ℝ) ^ (102 * r) ∧ 1 / (10 : ℝ) ^ (102 * r) < 1 / 2 ∧
      1 / (((10 ^ (101 * r) : ℕ) : ℝ)) ^ 2 ≤ 1 / (10 : ℝ) ^ (102 * r) := by
  refine ⟨?_, by positivity, ?_, ?_⟩
  · calc 64 ≤ 10 ^ 2 := by norm_num
      _ ≤ 10 ^ (101 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (10 : ℝ) ≤ 10 ^ (102 * r) := by
      calc (10 : ℝ) = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ (102 * r) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  · push_cast
    rw [← pow_mul]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- **hcond pour les paramètres du texte**, r ≥ 1 quelconque. -/
theorem hcond_r (r : ℕ) (hr : 1 ≤ r) :
    ((10 ^ (101 * r) : ℕ) : ℝ) * (2 * (((10 ^ (101 * r)) ^ 7 : ℕ) : ℝ)
        * ((((10 ^ (101 * r)) ^ 7 : ℕ) : ℝ) + 1) / ((2 ^ ((10 ^ (101 * r)) ^ 4) : ℕ) : ℝ))
      + ((10 ^ (101 * r) : ℕ) : ℝ) * ((1 / 2 - 1 / (10 : ℝ) ^ (102 * r)) / (1 / 2 + 1 / (10 : ℝ) ^ (102 * r)))
          ^ ((10 ^ (101 * r)) ^ 7 + 1)
      ≤ (1 / (2 : ℝ) ^ ((10 ^ (101 * r)) ^ 3 / 4)) ^ (10 ^ (101 * r) - 1)
          / (2 * ((10 ^ (101 * r) : ℕ) : ℝ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := parametres r hr
  exact hcond_generique _ h1 _ h2 h3 h4

/-- **Comptage chiffré, r ≥ 1 quelconque** : #{1 ≤ i ≤ m suspect} ≤ (m + 1)/10^(300 r),
avec M = 10^(101 r), α = 1/10^(102 r), m = 2^(M^4) (et H = M^7, β = 1/2^(M^3/4) dans prop_6_3). -/
theorem suspects_r (r : ℕ) (hr : 1 ≤ r) :
    (((range (2 ^ ((10 ^ (101 * r)) ^ 4) + 1)).filter
        (fun i => 1 ≤ i ∧ SelbergN.Suspect (2 ^ ((10 ^ (101 * r)) ^ 4)) (10 ^ (101 * r))
          (1 / (10 : ℝ) ^ (102 * r)) i)).card : ℝ)
      ≤ (((2 ^ ((10 ^ (101 * r)) ^ 4) : ℕ) : ℝ) + 1) / (10 : ℝ) ^ (300 * r) := by
  obtain ⟨h1, h2, h3, h4⟩ := parametres r hr
  refine (comptage_generique _ h1 _ h2 h3 h4).trans ?_
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  push_cast
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- **hcond pour r = 10^18** (paramètres exacts du § 6). -/
theorem hcond_chiffre :
    ((10 ^ (101 * 10 ^ 18) : ℕ) : ℝ) * (2 * (((10 ^ (101 * 10 ^ 18)) ^ 7 : ℕ) : ℝ)
        * ((((10 ^ (101 * 10 ^ 18)) ^ 7 : ℕ) : ℝ) + 1) / ((2 ^ ((10 ^ (101 * 10 ^ 18)) ^ 4) : ℕ) : ℝ))
      + ((10 ^ (101 * 10 ^ 18) : ℕ) : ℝ) * ((1 / 2 - 1 / (10 : ℝ) ^ (102 * 10 ^ 18))
          / (1 / 2 + 1 / (10 : ℝ) ^ (102 * 10 ^ 18))) ^ ((10 ^ (101 * 10 ^ 18)) ^ 7 + 1)
      ≤ (1 / (2 : ℝ) ^ ((10 ^ (101 * 10 ^ 18)) ^ 3 / 4)) ^ (10 ^ (101 * 10 ^ 18) - 1)
          / (2 * ((10 ^ (101 * 10 ^ 18) : ℕ) : ℝ)) :=
  hcond_r (10 ^ 18) (Nat.one_le_pow _ _ (by norm_num))

/-- **Comptage chiffré du § 6 (r = 10^18)** : avec M = 10^(101 r), α = 1/10^(102 r),
m = 2^(M^4) : #{1 ≤ i ≤ m : i suspect} ≤ (m + 1)/10^(300 r). -/
theorem suspects_chiffre :
    (((range (2 ^ ((10 ^ (101 * 10 ^ 18)) ^ 4) + 1)).filter
        (fun i => 1 ≤ i ∧ SelbergN.Suspect (2 ^ ((10 ^ (101 * 10 ^ 18)) ^ 4)) (10 ^ (101 * 10 ^ 18))
          (1 / (10 : ℝ) ^ (102 * 10 ^ 18)) i)).card : ℝ)
      ≤ (((2 ^ ((10 ^ (101 * 10 ^ 18)) ^ 4) : ℕ) : ℝ) + 1) / (10 : ℝ) ^ (300 * 10 ^ 18) :=
  suspects_r (10 ^ 18) (Nat.one_le_pow _ _ (by norm_num))

/-- **Comptage forme forte, r ≥ 1 quelconque** : #{1 ≤ i ≤ m suspect} ≤ (m + 1)/2^(M³/8),
M = 10^(101 r), α = 1/10^(102 r), m = 2^(M^4). -/
theorem suspects_r_fort (r : ℕ) (hr : 1 ≤ r) :
    (((range (2 ^ ((10 ^ (101 * r)) ^ 4) + 1)).filter
        (fun i => 1 ≤ i ∧ SelbergN.Suspect (2 ^ ((10 ^ (101 * r)) ^ 4)) (10 ^ (101 * r))
          (1 / (10 : ℝ) ^ (102 * r)) i)).card : ℝ)
      ≤ (((2 ^ ((10 ^ (101 * r)) ^ 4) : ℕ) : ℝ) + 1) / (2 : ℝ) ^ ((10 ^ (101 * r)) ^ 3 / 8) := by
  obtain ⟨_, h2, h3, h4⟩ := parametres r hr
  have h1 : 128 ≤ 10 ^ (101 * r) :=
    calc 128 ≤ 10 ^ 3 := by norm_num
      _ ≤ 10 ^ (101 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact comptage_fort _ h1 _ h2 h3 h4

/-- **Comptage chiffré, forme forte (r = 10^18)** : #{1 ≤ i ≤ m suspect} ≤ (m + 1)/2^(M³/8),
M = 10^(101 r). -/
theorem suspects_chiffre_fort :
    (((range (2 ^ ((10 ^ (101 * 10 ^ 18)) ^ 4) + 1)).filter
        (fun i => 1 ≤ i ∧ SelbergN.Suspect (2 ^ ((10 ^ (101 * 10 ^ 18)) ^ 4)) (10 ^ (101 * 10 ^ 18))
          (1 / (10 : ℝ) ^ (102 * 10 ^ 18)) i)).card : ℝ)
      ≤ (((2 ^ ((10 ^ (101 * 10 ^ 18)) ^ 4) : ℕ) : ℝ) + 1) / (2 : ℝ) ^ ((10 ^ (101 * 10 ^ 18)) ^ 3 / 8) :=
  suspects_r_fort (10 ^ 18) (Nat.one_le_pow _ _ (by norm_num))

end Suspects6Num

#print axioms Suspects6Num.hcond_chiffre
#print axioms Suspects6Num.suspects_chiffre
#print axioms Suspects6Num.comptage_generique
#print axioms Suspects6Num.suspects_chiffre_fort
