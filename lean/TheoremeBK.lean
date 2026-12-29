import PontDualK
import SelbergNK
open Finset Real Harmonique PolyA SelbergMaj CribleB

/-! # Théorème B pour toute dimension entière k ≥ 2, sans hypothèse

Le correcteur du théorème A (`hcorr`) en dimension k est fourni par les preuves de
`Fermeture.selberg_N_dim2` (k = 2) et `SelbergNK.selberg_N_k3` (k ≥ 3), fichiers non modifiés :
on reprend ici textuellement le corps de ces preuves après `apply …_de_correcteur`. -/

namespace CribleBK

theorem hcorr_k (k : ℕ) (hk : 2 ≤ k) : ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ F : Finset (Fin K → ℕ),
    ∃ φ : (Fin K → ℕ) → ℝ,
      (∀ u ∈ F, T u ≤ 2 * K) ∧ (∀ x, ∑ u ∈ F, φ u * A u x ≤ Q k K x ^ 2) ∧
      ∑ u ∈ F, φ u * A u 0 = 0 ∧ c * ((K + k).choose k : ℝ) ≤ ∑ u ∈ F, φ u * b k u := by
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · obtain rfl : k = 2 := by omega
    simp only [Nat.cast_ofNat]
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
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, r = 10 ^ 12 * k ^ 2 := ⟨_, rfl⟩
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
    obtain ⟨hW, hQ, h0, hgain⟩ := ConcretK.corr_atK k r s M m K hk3 hr hs hM hg2 hN hKN hsusp
    exact ⟨_, _, hW, hQ, h0, hgain⟩

lemma HypDual_mono {κ : ℕ} {c c' : ℝ} (h : c' ≤ c) (hA : HypDual κ c) : HypDual κ c' := by
  obtain ⟨K₀, hK⟩ := hA
  refine ⟨K₀, fun K hK' => ?_⟩
  obtain ⟨P, h1, h2, h3, h4⟩ := hK K hK'
  exact ⟨P, h1, h2, h3, by linarith⟩

/-- Le théorème A en dimension k, sous la forme duale du § 10 : PROUVÉ (sans hypothèse). -/
theorem hypDual_k (k : ℕ) (hk : 2 ≤ k) : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ HypDual k c := by
  obtain ⟨c, hc, hA⟩ := dual_de_correcteur k (by omega) (hcorr_k k hk)
  refine ⟨min c (1 / 2), lt_min hc (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num),
    HypDual_mono (min_le_left _ _) hA⟩

/-- **THÉORÈME B, toute dimension entière k ≥ 2**, sans hypothèse : il existe c(k) ∈ ]0,1[ tel que
tout D > (1 − c(k))·k!·e^{kγ} soit la constante d'un crible majorant (convention Li/Ford) de
dimension k et de niveau 2, et donc F_k(2) ≤ (1 − c(k))·k!·e^{kγ} < k!·e^{kγ}. -/
theorem theoreme_B_k (k : ℕ) (hk : 2 ≤ k) : ∃ c : ℝ, 0 < c ∧ c < 1 ∧
    (∀ Dc : ℝ, (1 - c) * (k.factorial : ℝ) * Real.exp ((k : ℝ) * eulerMascheroniConstant) < Dc →
      CribleMaj (k : ℝ) 2 Dc) ∧
    Fsieve (k : ℝ) 2 ≤ (1 - c) * (k.factorial : ℝ) * Real.exp ((k : ℝ) * eulerMascheroniConstant) ∧
    Fsieve (k : ℝ) 2 < (k.factorial : ℝ) * Real.exp ((k : ℝ) * eulerMascheroniConstant) := by
  obtain ⟨c, h0, h1, hA⟩ := hypDual_k k hk
  have hk1 : 1 ≤ k := by omega
  refine ⟨c, h0, h1, fun Dc hD => theoreme_B k hk1 h1 hA hD, F_le k hk1 h1 hA, ?_⟩
  have := F_le k hk1 h1 hA
  have he := Real.exp_pos ((k : ℝ) * eulerMascheroniConstant)
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hp := mul_pos hf he
  nlinarith

/-- Même énoncé avec Γ(k+1) : F_k(2) ≤ (1 − c(k))·e^{kγ}·Γ(k+1) < e^{kγ}·Γ(k+1). -/
theorem theoreme_B_k_Gamma (k : ℕ) (hk : 2 ≤ k) : ∃ c : ℝ, 0 < c ∧ c < 1 ∧
    Fsieve (k : ℝ) 2 ≤ (1 - c) * Real.exp ((k : ℝ) * eulerMascheroniConstant) * Real.Gamma ((k : ℝ) + 1) ∧
    Fsieve (k : ℝ) 2 < Real.exp ((k : ℝ) * eulerMascheroniConstant) * Real.Gamma ((k : ℝ) + 1) := by
  obtain ⟨c, h0, h1, -, h2, h3⟩ := theoreme_B_k k hk
  refine ⟨c, h0, h1, ?_, ?_⟩
  · rw [Real.Gamma_nat_eq_factorial]; linarith
  · rw [Real.Gamma_nat_eq_factorial]; linarith

/-- Contrôle : à k = 2 on retrouve la constante 2e^{2γ} de `CribleB.theoreme_B_final`. -/
example : ((2 : ℕ).factorial : ℝ) * Real.exp (((2 : ℕ) : ℝ) * eulerMascheroniConstant)
    = 2 * Real.exp (2 * eulerMascheroniConstant) := by norm_num [Nat.factorial]

end CribleBK

#print axioms CribleBK.theoreme_B_k
#print axioms CribleBK.theoreme_B_k_Gamma
#print axioms CribleBK.theoreme_B
#print axioms CribleBK.F_le
#print axioms CribleBK.dual_de_correcteur
#print axioms CribleBK.hcorr_k
