import Concret2
import Lambdas
import PenNum
import Marquage52Num

open Finset Real Harmonique PolyA Bonf Pont2 Final

namespace Concret

open Classical

noncomputable def aC : ℝ := 1 / (2 * 10 ^ 22)
noncomputable def ηC : ℝ := 1 / 10 ^ 22
noncomputable def ρC : ℝ := 1 / 10 ^ 12
noncomputable def XC (K : ℕ) : ℝ := K / (1 - aC)
noncomputable def JC (K : ℕ) : ℕ := ⌊ηC * XC K⌋₊

lemma lamS_nonneg {K : ℕ} (S : Finset (Fin K)) : 0 ≤ lamS 2 S :=
  sum_nonneg fun j _ => by positivity

set_option maxHeartbeats 4000000 in
theorem corr_at (r M m K : ℕ) (hr : r = 10 ^ 18) (hM : M = 10 ^ (101 * r)) (hm : Even m)
    (hN : ((10 : ℝ) ^ r) ^ 200 ≤ (m : ℝ) + 1) (hKN : ((m : ℝ) + 1) ^ 10 ≤ K)
    (hsusp : (((range (m + 1)).filter (fun i => 1 ≤ i ∧ SelbergN.Suspect m M
        (1 / (10 : ℝ) ^ (102 * r)) i)).card : ℝ) ≤ ((m : ℝ) + 1) / (10 : ℝ) ^ (300 * r)) :
    let P := Pcorr (K := K) m M r (JC K) (JC K / 272) aC (XC K) ρC (1 / (10 : ℝ) ^ (102 * r))
    Wt P (2 * K) ∧ (∀ x, ev P x ≤ SelbergMaj.Q 2 K x ^ 2) ∧ ev P 0 = 0 ∧
    (1 / (10 : ℝ) ^ (33 * r)) / (32000 * ηC ^ 2 * ((m : ℝ) + 1) ^ (2 * (m + 1) + 8) *
      ((m + 1).factorial : ℝ)) * ((K + 2).choose 2 : ℝ) ≤ E 2 P := by
  intro P
  set B : ℝ := (10 : ℝ) ^ r with hBdef
  set N : ℝ := (m : ℝ) + 1 with hNdef
  set X := XC K with hXdef
  set J := JC K with hJdef
  set α : ℝ := 1 / (10 : ℝ) ^ (102 * r) with hαdef
  have hr18 : 18 ≤ r := by rw [hr]; norm_num
  have hrR : (r : ℝ) = 10 ^ 18 := by rw [hr]; push_cast; ring
  have hfac := fun (hX : (10 : ℝ) ^ 40 ≤ X) (hJ : (J : ℝ) ≤ X / 10 ^ 19) (hK : X ≤ 2 * K) =>
    Marquage52Num.facteur_second_marquage (K := K) J X ρC r rfl hr hX hJ hK
  have hMB : B ^ 101 ≤ (M : ℝ) := by
    rw [hM, hBdef]; push_cast; rw [← pow_mul, mul_comm]
  have hαB : α * B ^ 102 ≤ 1 := by
    rw [hαdef, hBdef, ← pow_mul, mul_comm r]; field_simp; rfl
  have hαeq : α = 1 / B ^ 102 := by rw [hαdef, hBdef, ← pow_mul, mul_comm r]
  have h33 : (10 : ℝ) ^ (33 * r) = B ^ 33 := by rw [hBdef, ← pow_mul, mul_comm r]
  have hM0 : 0 < M := by rw [hM]; positivity
  clear hr hM
  have hB : (10 : ℝ) ^ 18 ≤ B := pow_le_pow_right₀ (by norm_num) hr18
  have hB0 : 0 < B := by positivity
  have hB1 : 1 ≤ B := le_trans (by norm_num) hB
  have hNB : B ^ 200 ≤ N := hN
  have hN36 : (10 : ℝ) ^ 36 ≤ N := by
    calc (10 : ℝ) ^ 36 = ((10 : ℝ) ^ 18) ^ 2 := by norm_num
      _ ≤ B ^ 2 := pow_le_pow_left₀ (by norm_num) hB 2
      _ ≤ B ^ 200 := pow_le_pow_right₀ hB1 (by norm_num)
      _ ≤ N := hNB
  have hN0 : 0 < N := lt_of_lt_of_le (by norm_num) hN36
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN36
  have ha : aC = 1 / (2 * 10 ^ 22) := rfl
  have hη : ηC = 1 / 10 ^ 22 := rfl
  have h1a : 0 < 1 - aC := by rw [ha]; norm_num
  have hKX : (K : ℝ) = (1 - aC) * X := by rw [hXdef, XC]; field_simp
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have hX0' : 0 ≤ X := by rw [hXdef, XC]; positivity
  have ha0' : 0 ≤ aC := by rw [ha]; norm_num
  have ha12 : aC ≤ 1 / 2 := by rw [ha]; norm_num
  have hXK : (K : ℝ) ≤ X := by rw [hKX]; linarith [mul_nonneg ha0' hX0']
  have hX2K : X ≤ 2 * K := by rw [hKX]; linarith [mul_le_mul_of_nonneg_right ha12 hX0']
  have hN4 : N ^ 4 ≤ N ^ 10 := pow_le_pow_right₀ hN1 (by norm_num)
  have hXN : N ^ 4 ≤ X := by linarith
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hXN
  have hXN1 : N ≤ X := le_trans (le_self_pow₀ hN1 (by norm_num)) hXN
  have hX36 : (10 : ℝ) ^ 36 ≤ X := le_trans hN36 hXN1
  -- J
  have hJle : (J : ℝ) ≤ ηC * X := Nat.floor_le (by rw [hη]; positivity)
  have hJge : ηC * X ≤ J + 1 := (Nat.lt_floor_add_one _).le
  have hηX : (10 : ℝ) ^ 14 ≤ ηC * X := by
    rw [hη]; calc (10 : ℝ) ^ 14 = 1 / 10 ^ 22 * 10 ^ 36 := by norm_num
      _ ≤ 1 / 10 ^ 22 * X := mul_le_mul_of_nonneg_left hX36 (by norm_num)
  have hJ2 : ηC * X / 2 ≤ J := by linarith
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hJ272 : 272 ≤ J := by
    have : (272 : ℝ) ≤ J := by linarith
    exact_mod_cast this
  have hJKn : J ≤ K := by
    have : (J : ℝ) ≤ K := by
      rw [hKX]; rw [hη] at hJle; linarith [mul_le_mul_of_nonneg_right ha12 hX0']
    exact_mod_cast this
  -- N inverses
  have hiN : 1 / N ≤ 1 / 10 ^ 36 := one_div_le_one_div_of_le (by norm_num) hN36
  have hiN2 : 1 / N ^ 2 ≤ 1 / N := one_div_le_one_div_of_le hN0 (le_self_pow₀ hN1 (by norm_num))
  have hiN3 : 1 / N ^ 3 ≤ 1 / N := one_div_le_one_div_of_le hN0 (le_self_pow₀ hN1 (by norm_num))
  have e2 : ∀ c : ℝ, c * X / N ^ 2 = c * X * (1 / N ^ 2) := fun c => by ring
  have e1 : ∀ c : ℝ, c * X / N = c * X * (1 / N) := fun c => by ring
  have e3 : ∀ c : ℝ, c * X / N ^ 3 = c * X * (1 / N ^ 3) := fun c => by ring
  have hiNpos : 0 < 1 / N := by positivity
  have hiN2pos : 0 < 1 / N ^ 2 := by positivity
  have hiN3pos : 0 < 1 / N ^ 3 := by positivity
  -- suspects
  have hσ : (((range (m + 1)).filter (fun i => 1 ≤ i ∧ SelbergN.Suspect m M α i)).card : ℝ) * B ^ 300 ≤ N := by
    have : (10 : ℝ) ^ (300 * r) = B ^ 300 := by rw [hBdef, ← pow_mul, mul_comm]
    rw [this] at hsusp
    rwa [le_div_iff₀ (by positivity)] at hsusp
  -- lambda of Ys
  set lam := lamS 2 (Ys (K := K) J) with hlam
  have hlam0 : 0 ≤ lam := lamS_nonneg _
  have hlamle : lam ≤ 2 * log ((K : ℝ) / J) := lamY_le J (by exact_mod_cast hJ1) hJKn
  have hKJ : (K : ℝ) / J ≤ 2 * 10 ^ 22 := by
    rw [div_le_iff₀ (by linarith)]; rw [hη] at hJ2; linarith
  have hE0 : exp lam ≤ B ^ 3 := by
    have hKJ0 : 0 < (K : ℝ) / J := by
      apply div_pos _ (by linarith); exact lt_of_lt_of_le (by positivity) (le_trans hN4 hKN)
    calc exp lam ≤ exp (2 * log ((K : ℝ) / J)) := exp_le_exp.mpr hlamle
      _ = ((K : ℝ) / J) ^ 2 := by rw [two_mul, exp_add, exp_log hKJ0]; ring
      _ ≤ (2 * 10 ^ 22) ^ 2 := pow_le_pow_left₀ hKJ0.le hKJ 2
      _ ≤ ((10 : ℝ) ^ 18) ^ 3 := by norm_num
      _ ≤ B ^ 3 := pow_le_pow_left₀ (by norm_num) hB 3
  have hβ : 2 * exp lam / (J + 1) * X ≤ B ^ 5 := by
    have hJ1' : ηC * X / 2 ≤ (J : ℝ) + 1 := by linarith
    have : X / ((J : ℝ) + 1) ≤ 2 * 10 ^ 22 := by
      rw [div_le_iff₀ (by linarith)]; rw [hη] at hJ1'; linarith
    have hex : 0 ≤ exp lam := (exp_pos _).le
    calc 2 * exp lam / (J + 1) * X = 2 * exp lam * (X / ((J : ℝ) + 1)) := by ring
      _ ≤ 2 * B ^ 3 * (2 * 10 ^ 22) := by
          apply mul_le_mul (by linarith) this (by positivity) (by positivity)
      _ = 4 * 10 ^ 22 * B ^ 3 := by ring
      _ ≤ B ^ 2 * B ^ 3 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc (4 : ℝ) * 10 ^ 22 ≤ ((10 : ℝ) ^ 18) ^ 2 := by norm_num
            _ ≤ B ^ 2 := pow_le_pow_left₀ (by norm_num) hB 2
      _ = B ^ 5 := by ring
  have hYs : ∀ j ∈ Ys (K := K) J, J < (j : ℕ) + 1 := by
    intro j hj; simp only [Ys, mem_filter] at hj; exact hj.2
  have hER : E 2 (Penal.R (Ys (K := K) J) X aC α m M) ≤ 1 / B ^ 34 := by
    have e : E 2 (Penal.R (Ys (K := K) J) X aC α m M) =
        E 2 (Penal.R1 (Ys (K := K) J) X aC M) + E 2 (Penal.R2 (Ys (K := K) J) X aC α m) +
        E 2 (Penal.R3 (Ys (K := K) J) X aC m) + E 2 (Penal.R4 (Ys (K := K) J) X aC α m M) := by
      simp only [Penal.R, E_add]
    rw [e]
    have b1 := Penal.E_R1_le (K := K) 2 (by norm_num) (Ys J) X aC M
    have b2 := Penal.E_R2_le (K := K) 2 (by norm_num) (Ys J) J hYs X aC α m hX0 (by positivity)
    have b3 := Penal.E_R3_le (K := K) 2 (by norm_num) (Ys J) J hYs X aC m hX0 hlam0
    have b4 := Penal.E_R4_le (K := K) 2 (by norm_num) (Ys J) J hYs X aC α m M hX0
      (by rw [ha]; norm_num) (by positivity)
    have hp := PenNum.pen_num B N X M α
      (((range (m + 1)).filter (fun i => 1 ≤ i ∧ SelbergN.Suspect m M α i)).card : ℝ)
      (exp lam) (2 * exp lam / (J + 1)) aC hB hNB (le_trans (pow_le_pow_right₀ hN1 (by norm_num)) hXN)
      hMB (by positivity) hαB (by positivity) hσ (exp_pos _).le hE0 (by positivity) hβ
      (by rw [ha]; norm_num) (by rw [ha]; norm_num)
    have em : (m : ℝ) + 2 = N + 1 := by rw [hNdef]; ring
    rw [em] at b2
    rw [← hlam] at b1 b2 b3 b4
    have e2' : (2 : ℝ) * exp lam / (J + 1) = 2 * exp lam / ((J : ℝ) + 1) := rfl
    linarith
  -- facteurs en X/N
  have hx1 : X * (1 / N) ≤ X * (1 / 10 ^ 36) := mul_le_mul_of_nonneg_left hiN hX0'
  have hy0 : 0 < X * (1 / N) := by positivity
  have hx2 : X * (1 / N ^ 2) ≤ X * (1 / N) * (1 / 10 ^ 36) := by
    have : X * (1 / N ^ 2) = X * (1 / N) * (1 / N) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left hiN hy0.le
  have hx3 : X * (1 / N ^ 3) ≤ X * (1 / N) * (1 / 10 ^ 36) :=
    le_trans (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hN1 (by norm_num : 2 ≤ 3))) hX0') hx2
  have hyy : X * (1 / N) * (1 / 10 ^ 36) ≤ X * (1 / 10 ^ 36) :=
    le_trans (mul_le_of_le_one_right hy0.le (by norm_num)) hx1
  have hx2' : X * (1 / N ^ 2) ≤ X * (1 / 10 ^ 36) := le_trans hx2 hyy
  have hx3' : X * (1 / N ^ 3) ≤ X * (1 / 10 ^ 36) := le_trans hx3 hyy
  have haX : 0 ≤ aC * (X * (1 / N)) := mul_nonneg ha0' hy0.le
  have hρ' : ρC = 1 / 10 ^ 12 := rfl
  have hJJ'r : ((J / 272 : ℕ) : ℝ) ≤ J / 272 := Nat.cast_div_le
  have hrne : (r : ℝ) ≠ 0 := by rw [hrR]; norm_num
  have hWGe : (r : ℝ) * ((1 / 2 - 199 * ρC / 100) / r * X) = (1 / 2 - 199 * ρC / 100) * X := by
    field_simp
  have hlog : 2 * log (X / (2 * J)) ≤ 102 := by
    have hpos : 0 < X / (2 * J) := by positivity
    have hle : X / (2 * J) ≤ 10 ^ 22 := by
      rw [div_le_iff₀ (by positivity)]; rw [hη] at hJ2; linarith
    have := log_le_log hpos hle
    rw [show ((10 : ℝ) ^ 22) = 10 ^ (22 : ℕ) by norm_num, log_pow] at this
    have := log10_lt; push_cast at *; linarith
  have hERb : 544 ^ 2 * 3 * (1 / B ^ 34) ≤ 19 / 10000 * (1 / (10 : ℝ) ^ (33 * r)) := by
    rw [h33]
    have hiB : 1 / B ≤ 1 / 10 ^ 18 := one_div_le_one_div_of_le (by norm_num) hB
    have e : 1 / B ^ 34 = 1 / B ^ 33 * (1 / B) := by field_simp; try ring
    rw [e]
    have hp : 0 < 1 / B ^ 33 := by positivity
    have := mul_le_mul_of_nonneg_left hiB hp.le
    linarith
  have hJ19 : (J : ℝ) ≤ X / 10 ^ 19 := by
    have h1 : ηC * X ≤ X / 10 ^ 19 := by
      rw [hη, show X / 10 ^ 19 = 1 / 10 ^ 19 * X by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) hX0'
    exact le_trans hJle h1
  have hX40 : (10 : ℝ) ^ 40 ≤ X := by
    calc (10 : ℝ) ^ 40 ≤ ((10 : ℝ) ^ 18) ^ 3 := by norm_num
      _ ≤ B ^ 3 := pow_le_pow_left₀ (by norm_num) hB 3
      _ ≤ B ^ 200 := pow_le_pow_right₀ hB1 (by norm_num)
      _ ≤ X := le_trans hNB hXN1
  have hfac' := hfac hX40 hJ19 hX2K
  have hNX4 : 4 * N ^ 2 ≤ X := by
    have h4 : (4 : ℝ) ≤ N ^ 2 := le_trans (by linarith) (le_self_pow₀ hN1 (by norm_num))
    have : 4 * N ^ 2 ≤ N ^ 4 := by
      rw [show N ^ 4 = N ^ 2 * N ^ 2 by ring]; exact mul_le_mul_of_nonneg_right h4 (by positivity)
    linarith
  have hNX3 : 2 * N ^ 3 ≤ X := by
    have : 2 * N ^ 3 ≤ N ^ 4 := by
      rw [show N ^ 4 = N * N ^ 3 by ring]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hlI := Lambdas.lamI (K := K) X m hN1 hNX4 (by
    rw [show 2 * X / ((m : ℝ) + 1) ^ 2 = 2 * (X * (1 / N ^ 2)) by rw [hNdef]; ring]; linarith)
  have hlL := Lambdas.lamL (K := K) X aC m ha0' (by rw [ha]; norm_num)
    (by rw [ha]; linarith) hNX3 (by
      rw [show (1 - 2 * aC) * X / ((m : ℝ) + 1) + X / ((m : ℝ) + 1) ^ 3 =
        (X * (1 / N)) - 2 * (aC * (X * (1 / N))) + X * (1 / N ^ 3) by rw [hNdef]; ring]
      rw [ha] at hKX ⊢; linarith)
  have hK4 : 4 ≤ K := by
    have : (4 : ℝ) ≤ K := le_trans (le_trans (by linarith) (le_self_pow₀ hN1 (by norm_num))) (le_trans hN4 hKN)
    exact_mod_cast this
  have := Final.corr_K (K := K) m M r J (J / 272) aC X ρC ηC α (1 / (10 : ℝ) ^ (33 * r)) (1 / B ^ 34)
    hm hX0 (by rw [ha]; norm_num) hKX
    (by rw [show 5 / ((m : ℝ) + 1) ^ 2 = 5 * (1 / N ^ 2) by rw [hNdef]; ring]; rw [ha]; linarith)
    (by rw [ha]; norm_num)
    (by rw [show 2 * X / ((m : ℝ) + 1) ^ 2 = 2 * (X * (1 / N ^ 2)) by rw [hNdef]; ring]
        rw [hη] at hJge hηX; linarith)
    (by rw [show (1 - 2 * aC) * X / ((m : ℝ) + 1) + X / ((m : ℝ) + 1) ^ 3 =
          (X * (1 / N)) - 2 * (aC * (X * (1 / N))) + X * (1 / N ^ 3) by rw [hNdef]; ring]
        rw [hη] at hJge hηX; linarith)
    (by rw [show 2 * X / ((m : ℝ) + 1) ^ 2 = 2 * (X * (1 / N ^ 2)) by rw [hNdef]; ring,
          show (1 - 2 * aC) * X / ((m : ℝ) + 1) = (X * (1 / N)) - 2 * (aC * (X * (1 / N))) by rw [hNdef]; ring]
        have : aC * (X * (1 / N)) ≤ 1 / 2 * (X * (1 / N)) := mul_le_mul_of_nonneg_right ha12 hy0.le
        rw [ha] at this ⊢; linarith)
    hM0
    (by rw [hαeq]; apply one_div_le_one_div_of_le (by positivity)
        have : B ^ 102 ≤ B ^ 200 := pow_le_pow_right₀ hB1 (by norm_num)
        rw [← hNdef]; linarith)
    (by rw [hη]; norm_num) hJge hJle
    (by rw [ha, hρ']; norm_num) (by rw [← hNdef, hρ']; linarith)
    (by rw [← hNdef, ha, hη]; linarith) (by rw [hρ']; norm_num) le_rfl
    (by rw [hrR]; norm_num) (by rw [hrR, hρ']; norm_num) (by rw [hrR]; norm_num)
    (by omega) (by omega) (by omega) hJKn
    (by rw [hWGe, hKX, show (1 - 2 * aC + 5 / ((m : ℝ) + 1) ^ 2) * X =
          (1 - 2 * aC) * X + 5 * (X * (1 / N ^ 2)) by rw [hNdef]; ring]
        rw [hη] at hJle; rw [hρ']; rw [ha]; linarith)
    (by rw [hKX, show (1 - 2 * aC + 5 / ((m : ℝ) + 1) ^ 2) * X =
          (1 - 2 * aC) * X + 5 * (X * (1 / N ^ 2)) by rw [hNdef]; ring]
        rw [hη] at hJle; rw [ha]; linarith)
    (le_trans (by norm_num) hX36) (by rw [hη] at hJle hηX; linarith)
    (by rw [hKX, ha]; linarith) hlog
    (by positivity) hfac' hER hERb hlI hlL (choose_le K X hK4 hXK)
  exact this

end Concret
#print axioms Concret.corr_at
