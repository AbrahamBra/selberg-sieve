import Final

/-!
# Minorants de dénombrement de `Final.corr_K` : λ_I ≥ 1/2 et λ_L ≥ 1/N² (N = m + 1)

Méthode : les entiers ℓ ∈ [max(⌈A⌉, 1), ⌊B⌋] d'une bande [A, B] (B ≤ K) donnent des indices
j = ℓ − 1 de la bande ; il y en a au moins B − A − 1, chacun avec 2/(j+1) ≥ 2/B.
-/

open Finset

namespace Lambdas

open Classical

variable {K : ℕ}

/-- Lemme générique de bande : si S contient toutes les longueurs j+1 ∈ [A, B] et seulement
des longueurs ≤ B, alors λ_S ≥ (B − A − 1)·2/B. -/
lemma band_lam (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (hBK : B ≤ K) (S : Finset (Fin K))
    (hS : ∀ j : Fin K, A ≤ ((j : ℕ) : ℝ) + 1 → ((j : ℕ) : ℝ) + 1 ≤ B → j ∈ S)
    (hS2 : ∀ j ∈ S, ((j : ℕ) : ℝ) + 1 ≤ B) :
    (B - A - 1) * (2 / B) ≤ Bonf.lamS 2 S := by
  set a := max ⌈A⌉₊ 1 with ha
  set b := ⌊B⌋₊ with hb
  -- injection Icc a b → S
  have hbK : b ≤ K := Nat.floor_le_of_le hBK
  have hinj : (Icc a b).card ≤ S.card := by
    refine card_le_card_of_injOn (fun l => if h : l - 1 < K then (⟨l - 1, h⟩ : Fin K) else ⟨0, by
      have : 0 < K := by
        have : (0 : ℝ) < K := lt_of_lt_of_le hB hBK
        exact_mod_cast this
      exact this⟩) ?_ ?_
    · intro l hl
      rw [coe_Icc, Set.mem_Icc] at hl
      have ha1 : 1 ≤ a := le_max_right _ _
      have hlK : l - 1 < K := by omega
      simp only [hlK, dite_true, mem_coe]
      have hl1 : (((l - 1 : ℕ) : ℝ)) + 1 = l := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      apply hS
      · simp only; rw [hl1]
        have : (⌈A⌉₊ : ℝ) ≤ l := by exact_mod_cast le_trans (le_max_left _ _) hl.1
        exact le_trans (Nat.le_ceil A) this
      · simp only; rw [hl1]
        have : (l : ℝ) ≤ b := by exact_mod_cast hl.2
        exact le_trans this (Nat.floor_le hB.le)
    · intro l hl l' hl' h
      rw [coe_Icc, Set.mem_Icc] at hl hl'
      have ha1 : 1 ≤ a := le_max_right _ _
      have hlK : l - 1 < K := by omega
      have hlK' : l' - 1 < K := by omega
      simp only [hlK, hlK', dite_true, Fin.mk.injEq] at h
      omega
  -- card Icc ≥ B − A − 1
  have hcard : B - A - 1 ≤ ((Icc a b).card : ℝ) := by
    rw [Nat.card_Icc]
    have ha' : (a : ℝ) ≤ A + 1 := by
      rw [ha, Nat.cast_max]; push_cast
      exact max_le (le_of_lt (Nat.ceil_lt_add_one hA)) (by linarith)
    have hb' : B < (b : ℝ) + 1 := Nat.lt_floor_add_one B
    rcases le_or_gt a (b + 1) with h | h
    · rw [Nat.cast_sub h]; push_cast; linarith
    · have : ((b : ℝ) + 1) < a := by exact_mod_cast h
      have : (0 : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
  -- chaque terme ≥ 2/B
  have hterm : (S.card : ℝ) * (2 / B) ≤ Bonf.lamS 2 S := by
    unfold Bonf.lamS
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro j hj
    have hj0 : (0 : ℝ) < (j : ℕ) + 1 := by positivity
    exact div_le_div_of_nonneg_left (by norm_num) hj0 (hS2 j hj)
  have : (B - A - 1) * (2 / B) ≤ (S.card : ℝ) * (2 / B) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_trans hcard (by exact_mod_cast hinj)
  linarith

/-- **λ_I ≥ 1/2.** -/
theorem lamI (X : ℝ) (m : ℕ) (hN : 1 ≤ (m : ℝ) + 1) (hX : 4 * ((m : ℝ) + 1) ^ 2 ≤ X)
    (hK : 2 * X / ((m : ℝ) + 1) ^ 2 ≤ K) :
    1 / 2 ≤ Bonf.lamS 2 (Final.IdxI (K := K) X m) := by
  set N : ℝ := (m : ℝ) + 1 with hNdef
  have hN0 : 0 < N := by linarith
  have hN2 : 0 < N ^ 2 := by positivity
  have hX0 : 0 < X := by nlinarith
  have hA : 0 ≤ X / N ^ 2 := by positivity
  have hB : 0 < 2 * X / N ^ 2 := by positivity
  have h := band_lam (X / N ^ 2) (2 * X / N ^ 2) hA hB hK (Final.IdxI (K := K) X m)
    (by intro j h1 h2; simp only [Final.IdxI, mem_filter, mem_univ, true_and]; exact ⟨h1, h2⟩)
    (by intro j hj; simp only [Final.IdxI, mem_filter, mem_univ, true_and] at hj; exact hj.2)
  refine le_trans ?_ h
  -- (X/N² − 1)·(N²/X) = 1 − N²/X ≥ 3/4
  have hq : N ^ 2 / X ≤ 1 / 4 := by
    rw [div_le_iff₀ hX0]; linarith
  have e : (2 * X / N ^ 2 - X / N ^ 2 - 1) * (2 / (2 * X / N ^ 2)) = 1 - N ^ 2 / X := by
    field_simp; ring
  rw [e]; linarith

/-- **λ_L ≥ 1/N².** -/
theorem lamL (X a : ℝ) (m : ℕ) (_ha0 : 0 ≤ a) (ha1 : 2 * a ≤ 1)
    (haN : 1 / ((m : ℝ) + 1) ^ 2 ≤ 2 * a) (hX : 2 * ((m : ℝ) + 1) ^ 3 ≤ X)
    (hK : (1 - 2 * a) * X / ((m : ℝ) + 1) + X / ((m : ℝ) + 1) ^ 3 ≤ K) :
    1 / ((m : ℝ) + 1) ^ 2 ≤ Bonf.lamS 2 (Final.IdxL (K := K) X a m) := by
  set N : ℝ := (m : ℝ) + 1 with hNdef
  have hN1 : 1 ≤ N := by simp [hNdef]
  have hN0 : 0 < N := by linarith
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  set A := (1 - 2 * a) * X / N
  set B := A + X / N ^ 3
  have hA : 0 ≤ A := by
    have : 0 ≤ 1 - 2 * a := by linarith
    positivity
  have hB : 0 < B := by positivity
  have h := band_lam A B hA hB hK (Final.IdxL (K := K) X a m)
    (by intro j h1 h2; simp only [Final.IdxL, mem_filter, mem_univ, true_and]; exact ⟨h1, h2⟩)
    (by intro j hj; simp only [Final.IdxL, mem_filter, mem_univ, true_and] at hj; exact hj.2)
  refine le_trans ?_ h
  -- B ≤ X/N (car 1 − 2a ≤ 1 − 1/N²)
  have hBX : B ≤ X / N := by
    have h1 : 1 - 2 * a ≤ 1 - 1 / N ^ 2 := by linarith
    have : A ≤ (1 - 1 / N ^ 2) * X / N := by
      apply div_le_div_of_nonneg_right _ hN0.le
      exact mul_le_mul_of_nonneg_right h1 hX0.le
    have e : (1 - 1 / N ^ 2) * X / N + X / N ^ 3 = X / N := by field_simp; ring
    linarith
  -- B − A − 1 = X/N³ − 1 ≥ 0
  have hdiff : B - A - 1 = X / N ^ 3 - 1 := by simp only [B]; ring
  have hpos : 0 ≤ X / N ^ 3 - 1 := by
    rw [sub_nonneg, le_div_iff₀ (by positivity)]; nlinarith [pow_pos hN0 3]
  have h2 : 2 / (X / N) ≤ 2 / B := div_le_div_of_nonneg_left (by norm_num) hB hBX
  have h3 : (X / N ^ 3 - 1) * (2 / (X / N)) ≤ (B - A - 1) * (2 / B) := by
    rw [hdiff]; exact mul_le_mul_of_nonneg_left h2 hpos
  refine le_trans ?_ h3
  -- (X/N³ − 1)·2N/X = 2/N² − 2N/X ≥ 1/N²
  have e : (X / N ^ 3 - 1) * (2 / (X / N)) = 2 / N ^ 2 - 2 * N / X := by
    field_simp
  rw [e]
  have : 2 * N / X ≤ 1 / N ^ 2 := by
    rw [div_le_div_iff₀ hX0 (by positivity)]; nlinarith
  have e2 : 2 / N ^ 2 = 1 / N ^ 2 + 1 / N ^ 2 := by ring
  linarith

end Lambdas

#print axioms Lambdas.band_lam
#print axioms Lambdas.lamI
#print axioms Lambdas.lamL
