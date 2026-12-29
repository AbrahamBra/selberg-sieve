import PontDual
open Finset Real Harmonique PolyA SelbergMaj

/-! # Théorème B sans hypothèse : chaîne complète

Le correcteur du théorème A (`hcorr`) est fourni par la preuve de `Fermeture.selberg_N_dim2`
(autre fil, fichiers non modifiés) : on reprend ici textuellement le corps de cette preuve après
`apply selberg_N_dim2_de_correcteur`, pour obtenir `hcorr` lui-même. -/

namespace CribleB

theorem hcorr_prouve : ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ F : Finset (Fin K → ℕ),
    ∃ φ : (Fin K → ℕ) → ℝ,
      (∀ u ∈ F, T u ≤ 2 * K) ∧ (∀ x, ∑ u ∈ F, φ u * A u x ≤ Q 2 K x ^ 2) ∧
      ∑ u ∈ F, φ u * A u 0 = 0 ∧ c * ((K + 2).choose 2 : ℝ) ≤ ∑ u ∈ F, φ u * b 2 u := by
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

lemma HypDual_mono {c c' : ℝ} (h : c' ≤ c) (hA : HypDual c) : HypDual c' := by
  obtain ⟨K₀, hK⟩ := hA
  refine ⟨K₀, fun K hK' => ?_⟩
  obtain ⟨P, h1, h2, h3, h4⟩ := hK K hK'
  exact ⟨P, h1, h2, h3, by linarith⟩

/-- Le théorème A sous la forme duale utilisée au § 10 : PROUVÉ (sans hypothèse). -/
theorem hypDual_prouve : ∃ c₂ : ℝ, 0 < c₂ ∧ c₂ < 1 ∧ HypDual c₂ := by
  obtain ⟨c, hc, hA⟩ := dual_de_correcteur hcorr_prouve
  refine ⟨min c (1 / 2), lt_min hc (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num),
    HypDual_mono (min_le_left _ _) hA⟩

/-- **THÉORÈME B** (PREUVE_DIM2 § 10), sans hypothèse : il existe c₂ ∈ ]0,1[ tel que tout
D > (1 − c₂)·2e^{2γ} soit la constante d'un crible majorant (convention Li/Ford) de dimension 2 et
de niveau 2, et donc F₂(2) ≤ (1 − c₂)·2e^{2γ} < 2e^{2γ}. -/
theorem theoreme_B_final : ∃ c₂ : ℝ, 0 < c₂ ∧ c₂ < 1 ∧
    (∀ Dc : ℝ, (1 - c₂) * 2 * Real.exp (2 * eulerMascheroniConstant) < Dc → CribleMaj 2 2 Dc) ∧
    Fsieve 2 2 ≤ (1 - c₂) * 2 * Real.exp (2 * eulerMascheroniConstant) ∧
    Fsieve 2 2 < 2 * Real.exp (2 * eulerMascheroniConstant) := by
  obtain ⟨c₂, h0, h1, hA⟩ := hypDual_prouve
  refine ⟨c₂, h0, h1, fun Dc hD => theoreme_B h1 hA hD, F2_le h1 hA, ?_⟩
  have := F2_le h1 hA
  have he := Real.exp_pos (2 * eulerMascheroniConstant)
  nlinarith

end CribleB

#print axioms CribleB.theoreme_B_final
#print axioms CribleB.theoreme_B
#print axioms CribleB.F2_le
#print axioms CribleB.dual_de_correcteur
#print axioms CribleB.hypDual_prouve
#print axioms CribleB.Dtriv_Omega
#print axioms CribleB.CribleMaj_ge_one
#print axioms CribleB.crible_lineaire
