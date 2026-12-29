import Fermeture

/-! # Théorème A avec la constante écrite dans le texte : c₂ = p·n^(−3n−8), K₀ = n¹⁰
r = 10¹⁸, p = 10^(−100r), M = 10^(101r), n = 2^(M⁴) + 1 (le plus petit impair ≥ 2^(M⁴)).
La constante obtenue par Lean (Fermeture) est ≥ c₂ ; on en déduit l'énoncé avec c₂. -/

open Finset Real Harmonique PolyA

namespace FermetureC2

/-- Réduction à constante explicite (même preuve que `selberg_N_dim2_de_correcteur`). -/
theorem de_correcteur_explicite (c : ℝ) (K₀ : ℕ)
    (hcorr : ∀ K ≥ K₀, ∃ F : Finset (Fin K → ℕ), ∃ φ : (Fin K → ℕ) → ℝ,
      (∀ u ∈ F, T u ≤ 2 * K) ∧ (∀ x, ∑ u ∈ F, φ u * A u x ≤ SelbergMaj.Q 2 K x ^ 2) ∧
      ∑ u ∈ F, φ u * A u 0 = 0 ∧ c * ((K + 2).choose 2 : ℝ) ≤ ∑ u ∈ F, φ u * b 2 u) :
    ∀ K ≥ K₀, ∀ μ : (Fin K → ℕ) → ℝ,
      Admissible 2 K μ → ((K + 2).choose 2 : ℝ) * μ 0 ≤ 1 - c := by
  intro K hK μ hμ
  obtain ⟨F, φ, hT, hle, h0, hgain⟩ := hcorr K hK
  have := reduction 2 (by norm_num) μ (by exact_mod_cast hμ) F φ hT hle h0
  have hB : (0 : ℝ) < ((K + 2).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  unfold B at this
  have : c ≤ (∑ u ∈ F, φ u * b (2 : ℕ) u) / ((K + 2).choose 2 : ℝ) := by
    rw [le_div_iff₀ hB]; push_cast; linarith
  push_cast at *
  linarith

/-- c₂ ≤ c_Lean, pour r ≥ 1 et n ≥ 1. -/
lemma c2_le (r n : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (1 / (10 : ℝ) ^ (100 * r)) / (n : ℝ) ^ (3 * n + 8) ≤
      (1 / (10 : ℝ) ^ (33 * r)) / (32000 * Concret.ηC ^ 2 * (n : ℝ) ^ (2 * n + 8) * (n.factorial : ℝ)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfact : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have hη : Concret.ηC ^ 2 = 1 / (10 : ℝ) ^ 44 := by unfold Concret.ηC; norm_num
  rw [hη]
  have hpos1 : (0 : ℝ) < (n : ℝ) ^ (2 * n + 8) := by positivity
  have hpos2 : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  -- 32000·10⁻⁴⁴·n^(2n+8)·n!·10^(-100r) ≤ n^(3n+8)·10^(-33r)
  have h1 : (n : ℝ) ^ (2 * n + 8) * (n.factorial : ℝ) ≤ (n : ℝ) ^ (3 * n + 8) := by
    calc (n : ℝ) ^ (2 * n + 8) * (n.factorial : ℝ) ≤ (n : ℝ) ^ (2 * n + 8) * (n : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left hfact hpos1.le
      _ = (n : ℝ) ^ (3 * n + 8) := by rw [← pow_add]; ring_nf
  have h2 : 1 / (10 : ℝ) ^ (100 * r) ≤ 1 / (10 : ℝ) ^ (33 * r) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have h3 : (32000 : ℝ) * (1 / (10 : ℝ) ^ 44) ≤ 1 := by norm_num
  have hA : 0 ≤ 1 / (10 : ℝ) ^ (100 * r) := by positivity
  have hB : 0 ≤ (n : ℝ) ^ (2 * n + 8) * (n.factorial : ℝ) := by positivity
  calc 1 / (10 : ℝ) ^ (100 * r) * (32000 * (1 / (10 : ℝ) ^ 44) * (n : ℝ) ^ (2 * n + 8) * (n.factorial : ℝ))
      = (32000 * (1 / (10 : ℝ) ^ 44)) * (1 / (10 : ℝ) ^ (100 * r) * ((n : ℝ) ^ (2 * n + 8) * (n.factorial : ℝ))) := by ring
    _ ≤ 1 * (1 / (10 : ℝ) ^ (100 * r) * ((n : ℝ) ^ (2 * n + 8) * (n.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_right h3 (mul_nonneg hA hB)
    _ ≤ 1 / (10 : ℝ) ^ (33 * r) * (n : ℝ) ^ (3 * n + 8) := by
        rw [one_mul]; exact mul_le_mul h2 h1 hB (by positivity)

/-- **Théorème A, constantes du texte** : r = 10¹⁸, M = 10^(101r), n = 2^(M⁴) + 1,
c₂ = 10^(−100r) n^(−3n−8), K₀ = n¹⁰. -/
theorem selberg_N_dim2_c2 (r M n : ℕ) (hr : r = 10 ^ 18) (hM : M = 10 ^ (101 * r))
    (hn : n = 2 ^ (M ^ 4) + 1) :
    ∀ K ≥ n ^ 10, ∀ μ : (Fin K → ℕ) → ℝ, Admissible 2 K μ →
      ((K + 2).choose 2 : ℝ) * μ 0 ≤ 1 - (1 / (10 : ℝ) ^ (100 * r)) / (n : ℝ) ^ (3 * n + 8) := by
  obtain ⟨m, hmd⟩ : ∃ m : ℕ, m = 2 ^ (M ^ 4) := ⟨_, rfl⟩
  have hnm : n = m + 1 := by rw [hn, hmd]
  have hr1 : 1 ≤ r := by rw [hr]; exact Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨hg1, hg2⟩ := Concret.grand r hr1
  have hsusp := Suspects6Num.suspects_r r hr1
  rw [← hM, ← hmd] at hg1 hg2 hsusp
  have hN : ((10 : ℝ) ^ r) ^ 200 ≤ (m : ℝ) + 1 := by
    have : ((10 ^ (200 * r) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hg1
    rw [← pow_mul, mul_comm]; push_cast at this; linarith
  intro K hK μ hμ
  have hle := c2_le r n hr1 (by omega)
  have hcorr := de_correcteur_explicite
    ((1 / (10 : ℝ) ^ (33 * r)) / (32000 * Concret.ηC ^ 2 * ((m : ℝ) + 1) ^ (2 * (m + 1) + 8) *
      ((m + 1).factorial : ℝ))) ((m + 1) ^ 10) (fun K hK => by
        have hKN : ((m : ℝ) + 1) ^ 10 ≤ K := by exact_mod_cast hK
        obtain ⟨hW, hQ, h0, hgain⟩ := Concret.corr_at r M m K hr hM hg2 hN hKN hsusp
        exact ⟨_, _, hW, hQ, h0, hgain⟩) K (by rw [← hnm]; exact hK) μ hμ
  rw [hnm] at hle ⊢
  push_cast at hle ⊢
  clear hr hM hn hmd hg1 hsusp hN
  linarith

end FermetureC2

#print axioms FermetureC2.selberg_N_dim2_c2
