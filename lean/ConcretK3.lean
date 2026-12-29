import ConcretK2
import MasqueFamK
import PenNumK
import MarquageK
import Lambdas

/-! # Paramètres concrets, dimension k ≥ 3 : le correcteur existe pour tout K ≥ N¹⁰ -/

open Finset Real Harmonique PolyA Bonf Pont2

namespace ConcretK

open Classical

noncomputable def ηK (k : ℕ) : ℝ := 1 / 10 ^ 15 / (k : ℝ) ^ 3
noncomputable def aK (k : ℕ) : ℝ := ηK k / 2
noncomputable def ρK (k : ℕ) : ℝ := 1 / 10 ^ 6 / (k : ℝ)
noncomputable def XK (k K : ℕ) : ℝ := K / (1 - aK k)
noncomputable def JK (k K : ℕ) : ℕ := ⌊ηK k * XK k K⌋₊
def bwK (k : ℕ) : ℕ := 200 * k + 4

lemma cst_k (D B Y : ℝ) (hB18 : (10 : ℝ) ^ 18 ≤ B) (hD : D ≤ B) (hY : Y ≤ B) (hY0 : 0 < Y) :
    D * 3 * (1 / B ^ 34) ≤ 1 / 100 * (1 / (2 * Y)) := by
  have hB1 : 1 ≤ B := le_trans (by norm_num) hB18
  have hB0 : 0 < B := by linarith
  have hB32 : (600 : ℝ) ≤ B ^ 32 :=
    le_trans (by norm_num) (le_trans hB18 (le_self_pow₀ hB1 (by norm_num)))
  have h1 : D * 3 * (1 / B ^ 34) ≤ B * 3 * (1 / B ^ 34) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD (by norm_num)) (by positivity)
  have e1 : B * 3 * (1 / B ^ 34) = 3 / B ^ 32 * (1 / B) := by field_simp
  have h2 : 3 / B ^ 32 ≤ 1 / 200 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h4 : 3 / B ^ 32 * (1 / B) ≤ 1 / 200 * (1 / B) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  have h5 : 1 / B ≤ 1 / Y := one_div_le_one_div_of_le hY0 hY
  have e2 : 1 / 100 * (1 / (2 * Y)) = 1 / 200 * (1 / Y) := by field_simp; ring
  rw [e2]
  have := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 1 / 200 by norm_num)
  linarith

lemma pen_k {K : ℕ} (k m M J : ℕ) (t B N X a α : ℝ) (ht0 : 0 < t) (hNdef : N = (m : ℝ) + 1)
    (hX0 : 0 < X) (hB18 : (10 : ℝ) ^ 18 ≤ B) (hN200 : B ^ 200 ≤ N) (hN3X : N ^ 3 ≤ X)
    (hMB : B ^ 101 ≤ (M : ℝ)) (hα0 : 0 ≤ α) (hαB : α * B ^ 102 ≤ 1)
    (hσ : (((range (m + 1)).filter (fun i => 1 ≤ i ∧ SelbergN.Suspect m M α i)).card : ℝ) * B ^ 300 ≤ N)
    (hEB : exp (lamS t (Pont2.Ys (K := K) J)) ≤ B ^ 3)
    (hβ : t * exp (lamS t (Pont2.Ys (K := K) J)) / ((J : ℝ) + 1) * X ≤ B ^ 5)
    (hc : 2 * (2 * (2 * (k : ℝ) + 4)) ≤ B) (ha2 : 2 * a ≤ 1) (ha0 : 0 ≤ a) :
    E t (PenalK.R (Pont2.Ys (K := K) J) X a α m M k) ≤ 1 / B ^ 34 := by
  have hYs : ∀ j ∈ Pont2.Ys (K := K) J, J < (j : ℕ) + 1 := by
    intro j hj; simp only [Pont2.Ys, mem_filter] at hj; exact hj.2
  have hlam0 : 0 ≤ lamS t (Pont2.Ys (K := K) J) := sum_nonneg fun j _ => by positivity
  have hp := PenNumK.pen_numK B N X M α
    (((range (m + 1)).filter (fun i => 1 ≤ i ∧ SelbergN.Suspect m M α i)).card : ℝ)
    (exp (lamS t (Pont2.Ys (K := K) J))) (t * exp (lamS t (Pont2.Ys (K := K) J)) / ((J : ℝ) + 1)) a
    (2 * (2 * (k : ℝ) + 4)) (by positivity) hc
    hB18 hN200 hN3X hMB hα0 hαB (by positivity) hσ (exp_pos _).le hEB (by positivity) hβ
    (by linarith) (by linarith)
  have e : E t (PenalK.R (Pont2.Ys (K := K) J) X a α m M k) =
      E t (PenalK.R1 (Pont2.Ys (K := K) J) X a M) + E t (PenalK.R2 (Pont2.Ys (K := K) J) X a α m k) +
      E t (PenalK.R3 (Pont2.Ys (K := K) J) X a m) + E t (PenalK.R4 (Pont2.Ys (K := K) J) X a α m M) := by
    simp only [PenalK.R, E_add]
  rw [e]
  have b1 := PenalK.E_R1_le (K := K) t ht0.le (Pont2.Ys J) X a M
  have b2 := PenalK.E_R2_le (K := K) t ht0.le (Pont2.Ys J) J hYs X a α m hX0 (k := k) hα0
  have b3 := PenalK.E_R3_le (K := K) t ht0.le (Pont2.Ys J) J hYs X a m hX0 hlam0
  have b4 := PenalK.E_R4_le (K := K) t ht0.le (Pont2.Ys J) J hYs X a α m M hX0 ha2 hα0
  rw [← hNdef, show (m : ℝ) + 2 = N + 1 by rw [hNdef]; ring] at b2
  rw [← hNdef] at b3 b4
  linarith

set_option maxHeartbeats 8000000 in
theorem corr_atK (k r s M m K : ℕ) (hk : 3 ≤ k) (hr : r = 10 ^ 12 * k ^ 2)
    (hs : s = 10 ^ 12 * k ^ 2 * (21 + 2 * k)) (hM : M = 10 ^ (101 * s)) (hm : Even m)
    (hN : ((10 : ℝ) ^ s) ^ 200 ≤ (m : ℝ) + 1) (hKN : ((m : ℝ) + 1) ^ 10 ≤ K)
    (hsusp : (((range (m + 1)).filter (fun i => 1 ≤ i ∧ SelbergN.Suspect m M
        (1 / (10 : ℝ) ^ (102 * s)) i)).card : ℝ) ≤ ((m : ℝ) + 1) / (10 : ℝ) ^ (300 * s)) :
    let P := FinalK.Pcorr (MasqueFamK.famK (K := K) k (by omega)) k m M r (JK k K)
      (JK k K / (4 * bwK k)) (aK k) (XK k K) (ρK k) (1 / (10 : ℝ) ^ (102 * s))
    Wt P (2 * K) ∧ (∀ x, ev P x ≤ SelbergMaj.Q k K x ^ 2) ∧ ev P 0 = 0 ∧
    MarquageK.Lam0 k / (25 * 6 ^ k * ηK k ^ k * (k.factorial : ℝ) *
      ((m : ℝ) + 1) ^ (2 * (m + 1) + 4 * k) * ((m + 1).factorial : ℝ)) * ((K + k).choose k : ℝ)
      ≤ E k P := by
  intro P
  obtain ⟨hB18, hBΛ, hBD, hBE, hBβ, hBc, hBk⟩ := Bfacts k hk s hs
  have hfac := fun (X : ℝ) (J : ℕ) (hX : 10 ^ 22 * (k : ℝ) ^ 3 ≤ X)
      (hJ : (J : ℝ) ≤ X / (10 ^ 13 * (k : ℝ) ^ 2)) (hK : X ≤ 2 * K) =>
    MarquageK.facteur_second_marquage_k (K := K) k hk J X (ρK k) r rfl hr hX hJ hK
  have hrR0 : (r : ℝ) = 10 ^ 12 * (k : ℝ) ^ 2 := by rw [hr]; push_cast; ring
  have hΛe : MarquageK.Lam0 k = 1 / (2 * (4 * 10 ^ 20 * (k : ℝ) ^ 2) ^ r) := by
    rw [MarquageK.Lam0, hr]
  rw [← hr] at hBΛ
  clear hr hs
  set t : ℝ := (k : ℝ) with htdef
  have ht : (3 : ℝ) ≤ t := by rw [htdef]; exact_mod_cast hk
  have ht0 : 0 < t := by linarith
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := petites t ht
  set B : ℝ := (10 : ℝ) ^ s with hBdef
  set N : ℝ := (m : ℝ) + 1 with hNdef
  set η := ηK k with hηdef
  set ρ := ρK k with hρdef
  set a := aK k with hadef
  set X := XK k K with hXdef
  set J := JK k K with hJdef
  set bw := bwK k with hbwdef
  set α : ℝ := 1 / (10 : ℝ) ^ (102 * s) with hαdef
  have hη : η = 1 / 10 ^ 15 / t ^ 3 := rfl
  have hρ : ρ = 1 / 10 ^ 6 / t := rfl
  have ha : a = η / 2 := rfl
  have hrR : (r : ℝ) = 10 ^ 12 * t ^ 2 := hrR0
  have hMB : B ^ 101 ≤ (M : ℝ) := by
    rw [hM, hBdef]; push_cast; rw [← pow_mul, mul_comm]
  have hαeq : α = 1 / B ^ 102 := by rw [hαdef, hBdef, ← pow_mul, mul_comm s]
  have hM0 : 0 < M := by rw [hM]; positivity
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 / 10 ^ 15 := by rw [hη]; exact p8
  have h1a : 0 < 1 - a := by rw [ha]; linarith
  have hKX : (K : ℝ) = (1 - a) * X := by
    rw [hXdef, XK, ← hadef]; field_simp
  have hX0' : 0 ≤ X := by rw [hXdef, XK, ← hadef]; exact div_nonneg (by positivity) h1a.le
  have hJle : (J : ℝ) ≤ η * X := Nat.floor_le (by positivity)
  have hJge : η * X ≤ J + 1 := (Nat.lt_floor_add_one _).le
  have hbwR : (bw : ℝ) = 200 * t + 4 := by rw [hbwdef, bwK]; push_cast; ring
  set J' := J / (4 * bw) with hJ'def
  have hP : P = FinalK.Pcorr (MasqueFamK.famK (K := K) k (by omega)) k m M r J J' a X ρ α := rfl
  have hσ : (((range (m + 1)).filter (fun i => 1 ≤ i ∧ SelbergN.Suspect m M α i)).card : ℝ) * B ^ 300 ≤ N := by
    have : (10 : ℝ) ^ (300 * s) = B ^ 300 := by rw [hBdef, ← pow_mul, mul_comm]
    rw [this] at hsusp
    rwa [le_div_iff₀ (by positivity)] at hsusp
  clear hsusp
  clear_value P J' J X a ρ η α bw B N t
  have hB1 : 1 ≤ B := le_trans (by norm_num) hB18
  have hB0 : 0 < B := by linarith
  clear hM
  -- N
  have hNB2 : B ^ 2 ≤ N := le_trans (pow_le_pow_right₀ hB1 (by norm_num)) hN
  have hBB2 : B ≤ B ^ 2 := le_self_pow₀ hB1 (by norm_num)
  have hNB : B ≤ N := le_trans hBB2 hNB2
  have hN1 : 1 ≤ N := le_trans hB1 hNB
  have hN0 : 0 < N := by linarith
  have hα0 : 0 ≤ α := by rw [hαeq]; positivity
  have hαB : α * B ^ 102 ≤ 1 := by rw [hαeq]; field_simp; rfl
  have hαN : 1 / (2 * N) ≤ α := by
    rw [hαeq]; apply one_div_le_one_div_of_le (by positivity)
    have : B ^ 102 ≤ B ^ 200 := pow_le_pow_right₀ hB1 (by norm_num)
    linarith
  have heavy : True → (((range (m + 1)).filter (fun i => 1 ≤ i ∧ SelbergN.Suspect m M α i)).card : ℝ) * B ^ 300 ≤ N ∧
      (4 * 10 ^ 20 * t ^ 2) ^ r ≤ B ∧ MarquageK.Lam0 k = 1 / (2 * (4 * 10 ^ 20 * t ^ 2) ^ r) ∧
      ((8 : ℝ) * (200 * t + 4)) ^ k ≤ B ∧ (2 * 10 ^ 15 * t ^ 3) ^ k ≤ B ^ 3 ∧ B ^ 101 ≤ (M : ℝ) ∧
      B ^ 200 ≤ N ∧ α * B ^ 102 ≤ 1 ∧ J' = J / (4 * bw) :=
    fun _ => ⟨hσ, hBΛ, hΛe, hBD, hBE, hMB, hN, hαB, hJ'def⟩
  clear hσ hBΛ hΛe hBD hBE hMB hN hαB hJ'def hαeq hαdef hBdef
  have hiN : 1 / N ≤ η / 10 ^ 15 := by
    rw [hη, div_div, div_div, one_div_le_one_div hN0 (by positivity)]
    nlinarith
  have hiN2 : (2 * t + 1) / N ^ 2 ≤ η / 10 ^ 15 := by
    have h1 : (2 * t + 1) / N ^ 2 ≤ 1 / N := by
      rw [div_le_div_iff₀ (by positivity) hN0, pow_two]
      have : 2 * t + 1 ≤ N := by linarith
      nlinarith
    linarith
  have ha0 : 0 < a := by rw [ha]; linarith
  have ha12 : a ≤ 1 / 2 := by rw [ha]; linarith
  have hXK : (K : ℝ) ≤ X := by rw [hKX]; nlinarith
  have hX2K : X ≤ 2 * K := by rw [hKX]; nlinarith
  have hN4 : N ^ 2 ≤ N ^ 10 := pow_le_pow_right₀ hN1 (by norm_num)
  have hN3 : N ^ 3 ≤ N ^ 10 := pow_le_pow_right₀ hN1 (by norm_num)
  have hN4' : N ^ 4 ≤ N ^ 10 := pow_le_pow_right₀ hN1 (by norm_num)
  have hXN2 : N ^ 2 ≤ X := by linarith
  have hXN : N ≤ X := le_trans (le_self_pow₀ hN1 (by norm_num)) hXN2
  have hX0 : 0 < X := by linarith
  have hXB2 : B ^ 2 ≤ X := le_trans hNB2 hXN
  -- ηX grand
  have hηX : 10 ^ 15 * B ≤ η * X := by
    have h1 : η * B = 10 ^ 15 * (B / (10 ^ 30 * t ^ 3)) := by rw [hη]; field_simp; try ring
    have h2 : 1 ≤ B / (10 ^ 30 * t ^ 3) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : η * B ^ 2 ≤ η * X := mul_le_mul_of_nonneg_left hXB2 hη0.le
    have h4 : 10 ^ 15 * B ≤ η * B * B := by rw [h1]; nlinarith
    nlinarith
  have hJ2 : η * X / 2 ≤ J := by nlinarith
  have hJ1 : (1 : ℝ) ≤ J := by nlinarith
  have hJbw : 4 * bw ≤ J := by
    have : (4 * (bw : ℝ)) ≤ J := by rw [hbwR]; nlinarith
    exact_mod_cast this
  have hJKn : J ≤ K := by
    have : (J : ℝ) ≤ K := by rw [hKX]; nlinarith
    exact_mod_cast this
  -- J'
  have hbwpos : (0 : ℝ) < bw := by rw [hbwR]; linarith
  have hbw0 : 0 < 4 * bw := by
    have : 0 < bw := by exact_mod_cast hbwpos
    omega
  have hJ'def := (heavy trivial).2.2.2.2.2.2.2.2
  have hJ'1 : 1 ≤ J' := by rw [hJ'def]; exact (Nat.le_div_iff_mul_le hbw0).mpr (by omega)
  have hJ'J : J' ≤ J := by rw [hJ'def]; exact Nat.div_le_self _ _
  have hJ'nat : 4 * bw * J' ≤ J := by rw [hJ'def]; exact Nat.mul_div_le J (4 * bw)
  have hDmnat : J ≤ 2 * (4 * bw * J') := by
    have h1 := Nat.div_add_mod J (4 * bw)
    have h2 := Nat.mod_lt J hbw0
    have h3 : 4 * bw ≤ 4 * bw * J' := Nat.le_mul_of_pos_right _ hJ'1
    rw [← hJ'def] at h1
    omega
  clear hJ'def
  have hDm : (J : ℝ) ≤ (2 * (4 * (bw : ℝ))) * J' := by
    have : ((J : ℕ) : ℝ) ≤ ((2 * (4 * bw * J') : ℕ) : ℝ) := by exact_mod_cast hDmnat
    push_cast at this; linarith
  have hbwJ' : (bw : ℝ) * J' ≤ J / 4 := by
    have : ((4 * bw * J' : ℕ) : ℝ) ≤ J := by exact_mod_cast hJ'nat
    push_cast at this; linarith
  -- petits faits réels
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hkρ : t * ρ ≤ 1 / 10 ^ 6 := by rw [hρ]; exact p4
  have hr2 : 2 * 10 ^ 4 * t ^ 2 ≤ r := by rw [hrR]; exact p6
  have hr3 : 3 / ρ ≤ r := by rw [hrR, hρ]; exact p5
  have hrC : 200 * (2 * 10 ^ 4 * t ^ 2 + 1) ≤ 3 / 100 * r := by rw [hrR]; exact p7
  have hr0 : (r : ℝ) ≠ 0 := by rw [hrR]; positivity
  have ha2 : 2 * a ≤ 1 := by linarith
  have hηρ : η ≤ ρ / 10 := by rw [hη, hρ]; exact p3
  have haρ : a ≤ ρ / 5 := by rw [ha, hη, hρ]; exact p2
  have hbwη : (bw : ℝ) * η ≤ ρ / 4 := by rw [hbwR, hη, hρ]; exact p1
  have haC : (2 * t + 1) / N ^ 2 ≤ a := by rw [ha]; linarith
  have hiN2X : (2 * t + 1) / N ^ 2 * X ≤ η / 10 ^ 15 * X := mul_le_mul_of_nonneg_right hiN2 hX0.le
  have hiNX : 1 / N * X ≤ η / 10 ^ 15 * X := mul_le_mul_of_nonneg_right hiN hX0.le
  have hηX0 : 0 ≤ η * X := by positivity
  have haX0 : 0 ≤ a * X := by positivity
  have hηρX : η * X ≤ ρ / 10 * X := mul_le_mul_of_nonneg_right hηρ hX0.le
  have hIJ : 2 * X / N ^ 2 ≤ J := by
    have e : 2 * X / N ^ 2 ≤ (2 * t + 1) / N ^ 2 * X := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 2 * t + 1 by linarith) hX0.le
      linarith
    linarith
  have hN3N : 1 / N ^ 3 ≤ 1 / N := one_div_le_one_div_of_le hN0 (le_self_pow₀ hN1 (by norm_num))
  have hLJ : (1 - 2 * a) * X / N + X / N ^ 3 ≤ J := by
    have e1 : (1 - 2 * a) * X / N ≤ 1 / N * X := by
      rw [div_le_iff₀ hN0, show 1 / N * X * N = X by field_simp]; linarith
    have e2 : X / N ^ 3 ≤ 1 / N * X := by
      rw [show X / N ^ 3 = 1 / N ^ 3 * X by ring]; exact mul_le_mul_of_nonneg_right hN3N hX0.le
    linarith
  have hIL : 2 * X / N ^ 2 < (1 - 2 * a) * X / N := by
    have hXN0 : 0 < X / N := by positivity
    have e1 : 2 * X / N ^ 2 = 2 * (1 / N) * (X / N) := by field_simp
    have e2 : (1 - 2 * a) * X / N = (1 - 2 * a) * (X / N) := by ring
    rw [e1, e2]
    apply mul_lt_mul_of_pos_right _ hXN0
    linarith
  have hnρ : 1 / N ≤ ρ / 10 := by linarith
  have haη : 1 / N + a ≤ η := by rw [ha]; linarith
  have hrX : (r : ℝ) * ((1 / 2 - 199 * ρ / 100) / r * X) = (1 / 2 - 199 * ρ / 100) * X := by
    field_simp
  have hbwJ : (bw : ℝ) * J ≤ ρ / 4 * X := by
    have h1 := mul_le_mul_of_nonneg_left hJle (show (0 : ℝ) ≤ bw by positivity)
    have h2 := mul_le_mul_of_nonneg_right hbwη hX0.le
    linarith
  have hWG : (1 - 2 * a + (2 * t + 1) / N ^ 2) * X + bw * J +
      r * ((1 / 2 - 199 * ρ / 100) / r * X) + (1 / 2 + ρ) * X ≤ 2 * K := by
    rw [hrX, hKX]; linarith
  have haXe : a * X = η * X / 2 := by rw [ha]; ring
  have hWR : (1 - 2 * a + (2 * t + 1) / N ^ 2) * X + bw * J' ≤ K := by
    rw [hKX]; linarith
  have hBt : 10 ^ 30 * t ^ 3 ≤ X := le_trans hBk (le_trans hNB hXN)
  have ht3 : t ≤ t ^ 3 := by
    have : 1 ≤ t ^ 2 := by nlinarith
    calc t = t * 1 := by ring
      _ ≤ t * t ^ 2 := mul_le_mul_of_nonneg_left this ht0.le
      _ = t ^ 3 := by ring
  have ht32 : t ^ 2 ≤ t ^ 3 := by
    calc t ^ 2 = t ^ 2 * 1 := by ring
      _ ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = t ^ 3 := by ring
  have hXk : 10 ^ 15 * t ≤ X := by linarith
  have hJ100 : (J : ℝ) < X / 100 := by
    have := mul_le_mul_of_nonneg_right hη1 hX0.le
    linarith
  have hK6 : 6 / 10 * X ≤ K := by
    have := mul_le_mul_of_nonneg_right ha12 hX0.le
    rw [hKX]; linarith
  have hJ2' : η * X ≤ 2 * J := by linarith
  have hlog : log (X / (2 * J)) ≤ 40 * k := by
    apply log_le_k k (by omega) _ (by positivity)
    rw [← htdef, div_le_iff₀ (by positivity)]
    have e : 10 ^ 15 * t ^ 3 * η = 1 := by rw [hη]; field_simp
    have h := mul_le_mul_of_nonneg_left hJ2' (show (0 : ℝ) ≤ 10 ^ 15 * t ^ 3 by positivity)
    have e2 : 10 ^ 15 * t ^ 3 * (η * X) = X := by rw [← mul_assoc, e, one_mul]
    linarith
  have hX22 : 10 ^ 22 * t ^ 3 ≤ X := by linarith
  have hJ13 : (J : ℝ) ≤ X / (10 ^ 13 * t ^ 2) := by
    refine le_trans hJle ?_
    rw [hη, le_div_iff₀ (by positivity)]
    have e : 1 / 10 ^ 15 / t ^ 3 * X * (10 ^ 13 * t ^ 2) = X * (1 / (100 * t)) := by field_simp; ring
    rw [e]
    have : 1 / (100 * t) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_left this hX0.le
    linarith
  have hΛ := hfac X J hX22 hJ13 hX2K
  -- pénalités
  have hYs : ∀ j ∈ Pont2.Ys (K := K) J, J < (j : ℕ) + 1 := by
    intro j hj; simp only [Pont2.Ys, mem_filter] at hj; exact hj.2
  set lam := lamS t (Pont2.Ys (K := K) J) with hlamdef
  have hlam0 : 0 ≤ lam := sum_nonneg fun j _ => by positivity
  have hJ1n : 1 ≤ J := by exact_mod_cast hJ1
  have hlamle : lam ≤ t * log ((K : ℝ) / J) := by
    have := lamYk_le (K := K) k J hJ1n hJKn; rw [← htdef] at this; exact this
  have e15 : 10 ^ 15 * t ^ 3 * η = 1 := by rw [hη]; field_simp
  have hKJ : (K : ℝ) / J ≤ 2 * 10 ^ 15 * t ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have h := mul_le_mul_of_nonneg_left hJ2' (show (0 : ℝ) ≤ 10 ^ 15 * t ^ 3 by positivity)
    have e2 : 10 ^ 15 * t ^ 3 * (η * X) = X := by rw [← mul_assoc, e15, one_mul]
    linarith
  have hKJ0 : 0 < (K : ℝ) / J := by
    apply div_pos _ (by linarith); linarith
  have hE0 : exp lam ≤ ((K : ℝ) / J) ^ k := by
    calc exp lam ≤ exp (t * log ((K : ℝ) / J)) := exp_le_exp.mpr hlamle
      _ = ((K : ℝ) / J) ^ k := by rw [htdef, ← log_pow, exp_log (by positivity)]
  have hXJ1 : X / ((J : ℝ) + 1) ≤ 10 ^ 15 * t ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left hJge (show (0 : ℝ) ≤ 10 ^ 15 * t ^ 3 by positivity)
    have e2 : 10 ^ 15 * t ^ 3 * (η * X) = X := by rw [← mul_assoc, e15, one_mul]
    linarith
  have hN3X : N ^ 3 ≤ X := by linarith
  have hER : E t (PenalK.R (Pont2.Ys (K := K) J) X a α m M k) ≤ 1 / B ^ 34 := by
    obtain ⟨hσ, -, -, -, hBE, hMB, hN200, hαB, -⟩ := heavy trivial
    have hEB : exp lam ≤ B ^ 3 := by
      refine le_trans hE0 (le_trans ?_ hBE)
      exact pow_le_pow_left₀ hKJ0.le hKJ k
    have hβ : t * exp lam / ((J : ℝ) + 1) * X ≤ B ^ 5 := by
      have e : t * exp lam / ((J : ℝ) + 1) * X = exp lam * (t * (X / ((J : ℝ) + 1))) := by ring
      rw [e]
      have h1 : t * (X / ((J : ℝ) + 1)) ≤ 10 ^ 15 * t ^ 4 := by
        have := mul_le_mul_of_nonneg_left hXJ1 ht0.le
        linarith [show t * (10 ^ 15 * t ^ 3) = 10 ^ 15 * t ^ 4 by ring]
      calc exp lam * (t * (X / ((J : ℝ) + 1))) ≤ B ^ 3 * B ^ 2 :=
            mul_le_mul hEB (le_trans h1 hBβ) (by positivity) (by positivity)
        _ = B ^ 5 := by ring
    exact pen_k k m M J t B N X a α ht0 hNdef hX0 hB18 hN200 hN3X hMB hα0 hαB hσ hEB hβ
      (by rw [← htdef]; linarith) ha2 ha0.le
  have hERb : (2 * (4 * (bw : ℝ))) ^ k * 3 * (1 / B ^ 34) ≤ 1 / 100 * MarquageK.Lam0 k := by
    obtain ⟨-, hBΛ, hΛe, hBD, -, -, -, -, -⟩ := heavy trivial
    have hD : (2 * (4 * (bw : ℝ))) ^ k ≤ B := by
      rw [hbwR, show 2 * (4 * (200 * t + 4)) = (8 : ℝ) * (200 * t + 4) by ring]; exact hBD
    rw [hΛe]
    exact cst_k _ _ _ hB18 hD hBΛ (by positivity)
  -- λ_I, λ_L, binomial
  have hN4X : 4 * N ^ 2 ≤ X := by
    have : 4 ≤ N ^ 2 := le_trans (by linarith) (le_self_pow₀ hN1 (by norm_num))
    have : 4 * N ^ 2 ≤ N ^ 4 := by
      rw [show N ^ 4 = N ^ 2 * N ^ 2 by ring]; exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  have hN2X3 : 2 * N ^ 3 ≤ X := by
    have : 2 * N ^ 3 ≤ N ^ 4 := by
      rw [show N ^ 4 = N * N ^ 3 by ring]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hlI : 1 / 2 ≤ lamS t (Final.IdxI (K := K) X m) := by
    have h := Lambdas.lamI (K := K) X m (by rw [← hNdef]; exact hN1) (by rw [← hNdef]; exact hN4X)
      (by rw [← hNdef]; linarith)
    have h2 := lamS_ge (K := K) k (by omega) (Final.IdxI (K := K) X m)
    rw [← htdef] at h2; linarith
  have hJKr : (J : ℝ) ≤ K := by exact_mod_cast hJKn
  have hlL : 1 / N ^ 2 ≤ lamS t (Final.IdxL (K := K) X a m) := by
    have hN2N : 1 / N ^ 2 ≤ 1 / N := one_div_le_one_div_of_le hN0 (le_self_pow₀ hN1 (by norm_num))
    have haN : 1 / N ^ 2 ≤ 2 * a := by rw [ha]; linarith
    have hKL : (1 - 2 * a) * X / N + X / N ^ 3 ≤ K := by linarith
    rw [hNdef] at haN hN2X3 hKL
    have h := Lambdas.lamL (K := K) X a m ha0.le ha2 haN hN2X3 hKL
    have h2 := lamS_ge (K := K) k (by omega) (Final.IdxL (K := K) X a m)
    rw [← htdef] at h2; rw [hNdef]; linarith
  have hB2 : 2 * (k : ℝ) ^ 2 ≤ X := by
    rw [← htdef]; have : 0 ≤ t ^ 3 := by positivity
    linarith
  have hBc : ((K + k).choose k : ℝ) ≤ X ^ k := choose_le_k k K X (by omega) hXK hB2
  have hbwc : ((200 * k + 4 : ℕ) : ℝ) = (bw : ℝ) := by rw [hbwdef]; rfl
  have hlog' : log (X / (2 * J)) ≤ 40 * t := by rw [htdef]; exact hlog
  have hfin := FinalK.corr_K (K := K) k (MasqueFamK.famK (K := K) k (by omega)) m M r J J' a X ρ η α
    (MarquageK.Lam0 k) (1 / B ^ 34) (2 * (4 * (bw : ℝ))) hk hm hX0 ha0 hKX
    (by rw [← htdef, ← hNdef]; exact haC) ha2 (by rw [← hNdef]; exact hIJ) (by rw [← hNdef]; exact hLJ)
    (by rw [← hNdef]; exact hIL) hM0 (by rw [← hNdef]; exact hαN) hη0 hJge hJle haρ
    (by rw [← hNdef]; exact hnρ) (by rw [← hNdef]; exact haη) hρ0 (by rw [← htdef]; exact hkρ)
    (by rw [← htdef]; exact hr2) hr3 (by rw [← htdef]; exact hrC) (by norm_num) hJ'1 hJ'J hDm hJKn
    (by rw [← htdef, ← hNdef, hbwc]; exact hWG) (by rw [← htdef, ← hNdef, hbwc]; exact hWR)
    (by rw [← htdef]; exact hXk) hJ100 hK6 (by rw [← htdef]; exact hlog') (MarquageK.Lam0_pos k (by omega))
    (by rw [← htdef]; exact hΛ) (by rw [← htdef]; exact hER) hERb (by rw [← htdef]; exact hlI)
    (by rw [← htdef, ← hNdef]; exact hlL) hBc
  rw [hP, htdef, hNdef]
  exact hfin

end ConcretK

#print axioms ConcretK.corr_atK
