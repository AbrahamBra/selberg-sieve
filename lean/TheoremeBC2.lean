import TheoremeB
import FermetureC2
open Finset Real Harmonique PolyA SelbergMaj

/-! # Théorème B avec la constante écrite dans le texte : F₂(2) ≤ (1 − c₂)·2e^{2γ},
c₂ = 10^(−100r)·n^(−3n−8), r = 10¹⁸, M = 10^(101r), n = 2^(M⁴)+1. -/

namespace CribleBC2
open CribleB

theorem dual_explicite (c : ℝ) (K₀ : ℕ)
    (hcorr : ∀ K ≥ K₀, ∃ F : Finset (Fin K → ℕ), ∃ φ : (Fin K → ℕ) → ℝ,
      (∀ u ∈ F, T u ≤ 2 * K) ∧ (∀ x, ∑ u ∈ F, φ u * A u x ≤ Q 2 K x ^ 2) ∧
      ∑ u ∈ F, φ u * A u 0 = 0 ∧ c * ((K + 2).choose 2 : ℝ) ≤ ∑ u ∈ F, φ u * b 2 u) :
    HypDual c := by
  refine ⟨K₀, fun K hK => ?_⟩
  obtain ⟨F, φ, hT, hle, h0, hgain⟩ := hcorr K hK
  set Bk : ℝ := ((K + 2).choose 2 : ℝ) with hBk
  have hB : 0 < Bk := by rw [hBk]; exact_mod_cast Nat.choose_pos (by omega)
  set Φ : Pol K := ∑ u ∈ F, Finsupp.single u (φ u)
  have evΦ : ∀ x, ev Φ x = ∑ u ∈ F, φ u * A u x := by
    intro x; simp only [Φ, ev_sum, ev_single]
  have EΦ : E 2 Φ = ∑ u ∈ F, φ u * b 2 u := by simp only [Φ, E_sum, E_single]
  refine ⟨(1 / Bk ^ 2) • (Q2 K - Φ), ?_, ?_, ?_, ?_⟩
  · apply Wt_smul; apply Wt_sub Wt_Q2
    apply Wt_sum; intro u hu; exact Wt_single u _ (hT u hu)
  · intro x; rw [ev_smul, ev_sub, ev_Q2, evΦ]
    exact mul_nonneg (by positivity) (sub_nonneg.2 (hle x))
  · rw [ev_smul, ev_sub, ev_Q2, evΦ, h0, Q_zero, cQ_zero]
    rw [← hBk, sub_zero]; field_simp
  · rw [E_smul, E_sub, E_Q2, EΦ]
    have hBdef : (B 2 K : ℝ) = Bk := by unfold B; push_cast; rfl
    rw [hBdef]
    field_simp
    nlinarith


theorem theoreme_B_c2 (r M n : ℕ) (hr : r = 10 ^ 18) (hM : M = 10 ^ (101 * r))
    (hn : n = 2 ^ (M ^ 4) + 1) :
    (∀ Dc : ℝ, (1 - (1 / (10 : ℝ) ^ (100 * r)) / (n : ℝ) ^ (3 * n + 8)) * 2 *
        Real.exp (2 * eulerMascheroniConstant) < Dc → CribleMaj 2 2 Dc) ∧
    Fsieve 2 2 ≤ (1 - (1 / (10 : ℝ) ^ (100 * r)) / (n : ℝ) ^ (3 * n + 8)) * 2 *
        Real.exp (2 * eulerMascheroniConstant) := by
  obtain ⟨m, hmd⟩ : ∃ m : ℕ, m = 2 ^ (M ^ 4) := ⟨_, rfl⟩
  have hnm : n = m + 1 := by rw [hn, hmd]
  have hr1 : 1 ≤ r := by rw [hr]; exact Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨hg1, hg2⟩ := Concret.grand r hr1
  have hsusp := Suspects6Num.suspects_r r hr1
  rw [← hM, ← hmd] at hg1 hg2 hsusp
  have hN : ((10 : ℝ) ^ r) ^ 200 ≤ (m : ℝ) + 1 := by
    have : ((10 ^ (200 * r) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hg1
    rw [← pow_mul, mul_comm]; push_cast at this; linarith
  have hA := dual_explicite
    ((1 / (10 : ℝ) ^ (33 * r)) / (32000 * Concret.ηC ^ 2 * ((m : ℝ) + 1) ^ (2 * (m + 1) + 8) *
      ((m + 1).factorial : ℝ))) ((m + 1) ^ 10) (fun K hK => by
        have hKN : ((m : ℝ) + 1) ^ 10 ≤ K := by exact_mod_cast hK
        obtain ⟨hW, hQ, h0, hgain⟩ := Concret.corr_at r M m K hr hM hg2 hN hKN hsusp
        exact ⟨_, _, hW, hQ, h0, hgain⟩)
  have hle := FermetureC2.c2_le r n hr1 (by omega)
  rw [hnm] at hle ⊢
  push_cast at hle ⊢
  have hA2 := HypDual_mono hle hA
  have hc1 : (1 / (10 : ℝ) ^ (100 * r)) / ((m : ℝ) + 1) ^ (3 * (m + 1) + 8) < 1 := by
    rw [div_lt_one (by positivity)]
    have h1 : 1 / (10 : ℝ) ^ (100 * r) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ≤ ((m : ℝ) + 1) ^ (3 * (m + 1) + 8) := by
      have hm1 : (2 : ℝ) ≤ (m : ℝ) + 1 := by
        have : (1 : ℝ) ≤ m := by
          have : 10 ^ (200 * r) ≥ 1 := Nat.one_le_pow _ _ (by norm_num)
          exact_mod_cast (le_trans this hg1)
        linarith
      calc (2 : ℝ) ≤ (m : ℝ) + 1 := hm1
        _ = ((m : ℝ) + 1) ^ 1 := (pow_one _).symm
        _ ≤ ((m : ℝ) + 1) ^ (3 * (m + 1) + 8) := pow_le_pow_right₀ (by linarith) (by omega)
    linarith
  exact ⟨fun Dc hD => theoreme_B hc1 hA2 hD, F2_le hc1 hA2⟩

end CribleBC2

#print axioms CribleBC2.theoreme_B_c2
