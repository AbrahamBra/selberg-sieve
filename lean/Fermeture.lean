import Concret3
import Reduction
import Suspects6Num

/-! # Fermeture : Selberg N en dimension 2, sans `sorry`. -/

open Finset Real Harmonique PolyA

namespace Fermeture

/-- **Théorème (PREUVE_DIM2).** Même énoncé que `Harmonique.selberg_N_dim2`. -/
theorem selberg_N_dim2 : ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ μ : (Fin K → ℕ) → ℝ,
    Admissible 2 K μ → ((K + 2).choose 2 : ℝ) * μ 0 ≤ 1 - c := by
  apply selberg_N_dim2_de_correcteur
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = 10 ^ 18 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 10 ^ (101 * r) := ⟨_, rfl⟩
  obtain ⟨m, hmd⟩ : ∃ m : ℕ, m = 2 ^ (M ^ 4) := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by rw [hr]; exact Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨hg1, hg2⟩ := Concret.grand r hr1
  have hsusp := Suspects6Num.suspects_r r hr1
  rw [← hM, ← hmd] at hg1 hg2 hsusp
  have hN : ((10 : ℝ) ^ r) ^ 200 ≤ (m : ℝ) + 1 := by
    have : ((10 ^ (200 * r) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hg1
    rw [← pow_mul, mul_comm]; push_cast at this; linarith
  refine ⟨(1 / (10 : ℝ) ^ (33 * r)) / (32000 * Concret.ηC ^ 2 * ((m : ℝ) + 1) ^ (2 * (m + 1) + 8) *
      ((m + 1).factorial : ℝ)), by unfold Concret.ηC; positivity, (m + 1) ^ 10, fun K hK => ?_⟩
  have hKN : ((m : ℝ) + 1) ^ 10 ≤ K := by exact_mod_cast hK
  obtain ⟨hW, hQ, h0, hgain⟩ := Concret.corr_at r M m K hr hM hg2 hN hKN hsusp
  exact ⟨_, _, hW, hQ, h0, hgain⟩

end Fermeture

#print axioms Fermeture.selberg_N_dim2

/-- Contrôle : l'énoncé prouvé est exactement celui posé dans Harmonique.lean. -/
example : type_of% Harmonique.selberg_N_dim2 := Fermeture.selberg_N_dim2
