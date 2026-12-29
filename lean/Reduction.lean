import Harmonique

/-!
# § 9 de PREUVE_DIM2 : réduction de Selberg N à l'existence d'un correcteur
Lemme 2.3 (dualité) et fin du théorème A, sous forme abstraite : si, pour tout K assez grand,
il existe un polynôme Φ (combinaison finie de A_u de poids ≤ 2K) avec Φ ≤ Q² partout,
Φ(0) = 0 et π(Φ) ≥ c·B, alors B·μ(0) ≤ 1 − c pour toute loi admissible.
-/

namespace Harmonique
open Finset SelbergMaj

variable {K : ℕ}

/-- Dualité appliquée à P = (Q² − Φ)/B². -/
theorem reduction (κ : ℕ) (hκ : 1 ≤ κ) (μ : (Fin K → ℕ) → ℝ) (hμ : Admissible κ K μ)
    (F : Finset (Fin K → ℕ)) (φ : (Fin K → ℕ) → ℝ) (hT : ∀ u ∈ F, T u ≤ 2 * K)
    (hle : ∀ x, ∑ u ∈ F, φ u * A u x ≤ Q κ K x ^ 2)
    (h0 : ∑ u ∈ F, φ u * A u 0 = 0) :
    (B κ K : ℝ) * μ 0 ≤ 1 - (∑ u ∈ F, φ u * b κ u) / B κ K := by
  classical
  obtain ⟨hsQ, hQ⟩ := moment_Q2 κ hκ μ hμ
  have hsA : ∀ u ∈ F, Summable (fun x => φ u * (μ x * (A u x : ℝ))) :=
    fun u hu => ((hμ.moments u (hT u hu)).1).mul_left _
  have hsPhi : Summable (fun x => μ x * ∑ u ∈ F, φ u * A u x) := by
    have : (fun x => μ x * ∑ u ∈ F, φ u * (A u x : ℝ)) =
        fun x => ∑ u ∈ F, φ u * (μ x * (A u x : ℝ)) := by
      funext x; rw [mul_sum]; apply sum_congr rfl; intro u _; ring
    rw [this]; exact summable_sum hsA
  have hPhi : ∑' x, μ x * ∑ u ∈ F, φ u * A u x = ∑ u ∈ F, φ u * b κ u := by
    have : (fun x => μ x * ∑ u ∈ F, φ u * (A u x : ℝ)) =
        fun x => ∑ u ∈ F, φ u * (μ x * (A u x : ℝ)) := by
      funext x; rw [mul_sum]; apply sum_congr rfl; intro u _; ring
    rw [this, Summable.tsum_finsetSum hsA]
    apply sum_congr rfl; intro u hu; rw [tsum_mul_left, (hμ.moments u (hT u hu)).2]
  -- μ(Q² − Φ) ≥ μ(0) (Q(0)² − Φ(0)) = μ(0) B²
  have hdiff : Summable (fun x => μ x * (Q κ K x ^ 2 - ∑ u ∈ F, φ u * A u x)) := by
    have : (fun x => μ x * (Q κ K x ^ 2 - ∑ u ∈ F, φ u * (A u x : ℝ))) =
        fun x => μ x * Q κ K x ^ 2 - μ x * ∑ u ∈ F, φ u * (A u x : ℝ) := by funext x; ring
    rw [this]; exact hsQ.sub hsPhi
  have hle0 : μ 0 * (Q κ K 0 ^ 2 - ∑ u ∈ F, φ u * A u 0) ≤
      ∑' x, μ x * (Q κ K x ^ 2 - ∑ u ∈ F, φ u * A u x) :=
    hdiff.le_tsum 0 (fun x _ => mul_nonneg (hμ.pos x) (sub_nonneg.mpr (hle x)))
  have htot : ∑' x, μ x * (Q κ K x ^ 2 - ∑ u ∈ F, φ u * A u x) =
      cQ κ K 0 - ∑ u ∈ F, φ u * b κ u := by
    have : (fun x => μ x * (Q κ K x ^ 2 - ∑ u ∈ F, φ u * (A u x : ℝ))) =
        fun x => μ x * Q κ K x ^ 2 - μ x * ∑ u ∈ F, φ u * (A u x : ℝ) := by funext x; ring
    rw [this, hsQ.tsum_sub hsPhi, hQ, hPhi]
  rw [htot, h0, sub_zero, Q_zero, cQ_zero] at hle0
  have hB : (0 : ℝ) < ((K + κ).choose κ : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  unfold B
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hB]
  nlinarith

/-- **Selberg N dim 2, réduit à l'existence du correcteur** (fin du théorème A, § 9).
L'hypothèse `hcorr` est exactement ce que fournissent les §§ 4–8 de PREUVE_DIM2
(Φ = c'·Σ_v Φ_v, avec Φ ≤ Q² par la proposition 8.1) et le § 5 (π(Φ) ≥ c·B). -/
theorem selberg_N_dim2_de_correcteur
    (hcorr : ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ F : Finset (Fin K → ℕ), ∃ φ : (Fin K → ℕ) → ℝ,
      (∀ u ∈ F, T u ≤ 2 * K) ∧ (∀ x, ∑ u ∈ F, φ u * A u x ≤ Q 2 K x ^ 2) ∧
      ∑ u ∈ F, φ u * A u 0 = 0 ∧ c * ((K + 2).choose 2 : ℝ) ≤ ∑ u ∈ F, φ u * b 2 u) :
    ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ μ : (Fin K → ℕ) → ℝ,
      Admissible 2 K μ → ((K + 2).choose 2 : ℝ) * μ 0 ≤ 1 - c := by
  obtain ⟨c, hc, K₀, h⟩ := hcorr
  refine ⟨c, hc, K₀, fun K hK μ hμ => ?_⟩
  obtain ⟨F, φ, hT, hle, h0, hgain⟩ := h K hK
  have := reduction 2 (by norm_num) μ (by exact_mod_cast hμ) F φ hT hle h0
  have hB : (0 : ℝ) < ((K + 2).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  unfold B at this
  have : c ≤ (∑ u ∈ F, φ u * b (2 : ℕ) u) / ((K + 2).choose 2 : ℝ) := by
    rw [le_div_iff₀ hB]; push_cast; linarith
  push_cast at *
  linarith

end Harmonique

#print axioms Harmonique.reduction
#print axioms Harmonique.selberg_N_dim2_de_correcteur
