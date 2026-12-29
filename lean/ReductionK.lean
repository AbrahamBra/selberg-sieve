import Reduction

/-! # § 9 en dimension k : Selberg N réduit à l'existence d'un correcteur (copie de Reduction, κ = k) -/

namespace Harmonique
open Finset SelbergMaj

theorem selberg_N_de_correcteur (k : ℕ) (hk : 1 ≤ k)
    (hcorr : ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ F : Finset (Fin K → ℕ), ∃ φ : (Fin K → ℕ) → ℝ,
      (∀ u ∈ F, T u ≤ 2 * K) ∧ (∀ x, ∑ u ∈ F, φ u * A u x ≤ Q k K x ^ 2) ∧
      ∑ u ∈ F, φ u * A u 0 = 0 ∧ c * ((K + k).choose k : ℝ) ≤ ∑ u ∈ F, φ u * b k u) :
    ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ μ : (Fin K → ℕ) → ℝ,
      Admissible k K μ → ((K + k).choose k : ℝ) * μ 0 ≤ 1 - c := by
  obtain ⟨c, hc, K₀, h⟩ := hcorr
  refine ⟨c, hc, K₀, fun K hK μ hμ => ?_⟩
  obtain ⟨F, φ, hT, hle, h0, hgain⟩ := h K hK
  have := reduction k hk μ hμ F φ hT hle h0
  have hB : (0 : ℝ) < ((K + k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  unfold B at this
  have : c ≤ (∑ u ∈ F, φ u * b k u) / ((K + k).choose k : ℝ) := by
    rw [le_div_iff₀ hB]; linarith
  linarith

end Harmonique

#print axioms Harmonique.selberg_N_de_correcteur
