import ConcretK3
import ReductionK
import Fermeture
import Suspects6Num
import Concret2

/-! # Selberg N pour toute dimension entière k ≥ 2, sans `sorry`.
k = 2 : `Fermeture.selberg_N_dim2` ; k ≥ 3 : chaîne en dimension k (FinalK, ConcretK3). -/

open Finset Real Harmonique PolyA

namespace SelbergNK

theorem selberg_N_k3 (k : ℕ) (hk : 3 ≤ k) : ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, ∀ K ≥ K₀,
    ∀ μ : (Fin K → ℕ) → ℝ, Admissible k K μ → ((K + k).choose k : ℝ) * μ 0 ≤ 1 - c := by
  apply selberg_N_de_correcteur k (by omega)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = 10 ^ 12 * k ^ 2 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = 10 ^ 12 * k ^ 2 * (21 + 2 * k) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 10 ^ (101 * s) := ⟨_, rfl⟩
  obtain ⟨m, hmd⟩ : ∃ m : ℕ, m = 2 ^ (M ^ 4) := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by
    rw [hs]; have : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
    have : 1 ≤ 10 ^ 12 * k ^ 2 := by nlinarith
    nlinarith
  obtain ⟨hg1, hg2⟩ := Concret.grand s hs1
  have hsusp := Suspects6Num.suspects_r s hs1
  rw [← hM, ← hmd] at hg1 hg2 hsusp
  have hN : ((10 : ℝ) ^ s) ^ 200 ≤ (m : ℝ) + 1 := by
    have : ((10 ^ (200 * s) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hg1
    rw [← pow_mul, mul_comm]; push_cast at this; linarith
  refine ⟨MarquageK.Lam0 k / (25 * 6 ^ k * ConcretK.ηK k ^ k * (k.factorial : ℝ) *
      ((m : ℝ) + 1) ^ (2 * (m + 1) + 4 * k) * ((m + 1).factorial : ℝ)), ?_, (m + 1) ^ 10, fun K hK => ?_⟩
  · have h1 := MarquageK.Lam0_pos k (by omega)
    have h2 : 0 < ConcretK.ηK k := by unfold ConcretK.ηK; positivity
    positivity
  have hKN : ((m : ℝ) + 1) ^ 10 ≤ K := by exact_mod_cast hK
  obtain ⟨hW, hQ, h0, hgain⟩ := ConcretK.corr_atK k r s M m K hk hr hs hM hg2 hN hKN hsusp
  exact ⟨_, _, hW, hQ, h0, hgain⟩

/-- **Théorème A, toute dimension entière k ≥ 2.** Même énoncé que `Harmonique.selberg_N`. -/
theorem selberg_N (k : ℕ) (hk : 2 ≤ k) : ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, ∀ K ≥ K₀,
    ∀ μ : (Fin K → ℕ) → ℝ, Admissible k K μ → ((K + k).choose k : ℝ) * μ 0 ≤ 1 - c := by
  rcases Nat.lt_or_ge k 3 with h | h
  · obtain rfl : k = 2 := by omega
    exact Fermeture.selberg_N_dim2
  · exact selberg_N_k3 k h

end SelbergNK

#print axioms SelbergNK.selberg_N

/-- Contrôle : l'énoncé prouvé est exactement celui posé dans Harmonique.lean. -/
example : type_of% Harmonique.selberg_N := SelbergNK.selberg_N
