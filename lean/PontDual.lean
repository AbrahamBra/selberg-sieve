import Coro
import Fermeture
open Finset Real Harmonique PolyA SelbergMaj

/-! # Pont : théorème A (forme primale avec correcteur) ⇒ forme duale P_K (§ 10)

On construit P = (Q² − Φ)/B² en base A : Q² est développé par la formule de produit `A_mul`
(lemme 2.2(a)) et π(Q²) = B par `b_comb` et `key_sum` (même calcul que `moment_AQ`). -/

namespace CribleB

variable {K : ℕ}

/-- Coefficient entier de A_{v+l} dans A_v · A_u. -/
def cm (v u l : Fin K → ℕ) : ℕ := ∏ j, (v j).choose (u j - l j) * (v j + l j).choose (v j)

/-- Q² en base A. -/
noncomputable def Q2 (K : ℕ) : Pol K :=
  ∑ v ∈ S K, ∑ u ∈ S K, ∑ l ∈ Fintype.piFinset (fun j => range (u j + 1)),
    Finsupp.single (v + l) (cQ 2 K v * cQ 2 K u * (cm v u l : ℝ))

lemma ev_Q2 (x : Fin K → ℕ) : ev (Q2 K) x = Q 2 K x ^ 2 := by
  unfold Q2
  simp only [ev_sum, ev_single]
  rw [sq, Q, sum_mul]
  apply sum_congr rfl; intro v _
  rw [mul_sum]
  apply sum_congr rfl; intro u _
  have := A_mul v u x
  have hc : ((A v x : ℕ) : ℝ) * (A u x : ℝ) = ∑ l ∈ Fintype.piFinset (fun j => range (u j + 1)),
      (cm v u l : ℝ) * (A (v + l) x : ℝ) := by
    rw [← Nat.cast_mul, this]; push_cast; unfold cm; push_cast; rfl
  calc ∑ l ∈ Fintype.piFinset (fun j => range (u j + 1)),
        cQ 2 K v * cQ 2 K u * (cm v u l : ℝ) * (A (v + l) x : ℝ)
      = cQ 2 K v * cQ 2 K u * (((A v x : ℕ) : ℝ) * (A u x : ℝ)) := by
        rw [hc, mul_sum]; apply sum_congr rfl; intro l _; ring
    _ = _ := by ring

lemma Wt_Q2 : Wt (Q2 K) (2 * K) := by
  unfold Q2
  apply Wt_sum; intro v hv; apply Wt_sum; intro u hu; apply Wt_sum; intro l hl
  apply Wt_single
  rw [Fintype.mem_piFinset] at hl
  have : ∀ j, l j ≤ u j := fun j => Nat.lt_succ_iff.mp (mem_range.mp (hl j))
  rw [T_add]; have := T_mono this; have := T_le_of_S hv; have := T_le_of_S hu; omega

lemma E_Q2 : E 2 (Q2 K) = ((K + 2).choose 2 : ℝ) := by
  classical
  unfold Q2
  simp only [E_sum, E_single]
  have h1 : ∀ v u : Fin K → ℕ, ∑ l ∈ Fintype.piFinset (fun j => range (u j + 1)),
      cQ 2 K v * cQ 2 K u * (cm v u l : ℝ) * b 2 (v + l) =
      cQ 2 K v * cQ 2 K u * (b 2 v * ∏ j : Fin K, g (lam 2 j) (v j) (u j)) := by
    intro v u
    rw [← b_comb]; rw [mul_sum]; apply sum_congr rfl; intro l _; unfold cm; ring
  simp_rw [h1]
  have h2 : ∀ v ∈ S K, ∑ u ∈ S K, cQ 2 K v * cQ 2 K u * (b 2 v * ∏ j : Fin K, g (lam 2 j) (v j) (u j))
      = cQ 2 K v * b 2 v * (if v = 0 then 1 else 0) := by
    intro v hv
    have hk := key_sum 2 (by norm_num) v (T_le_of_S hv)
    rw [← hk, mul_sum]
    apply sum_congr rfl; intro u _
    unfold cQ; push_cast
    rw [prod_mul_distrib]; ring
  rw [sum_congr rfl h2, sum_eq_single_of_mem 0 zero_mem_S]
  · rw [if_pos rfl, cQ_zero, b_zero]; push_cast; ring
  · intro v _ hv; rw [if_neg hv, mul_zero]

/-- Théorème A sous forme primale avec correcteur (hypothèse `hcorr` de Reduction) ⇒ forme duale. -/
theorem dual_de_correcteur
    (hcorr : ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ F : Finset (Fin K → ℕ), ∃ φ : (Fin K → ℕ) → ℝ,
      (∀ u ∈ F, T u ≤ 2 * K) ∧ (∀ x, ∑ u ∈ F, φ u * A u x ≤ Q 2 K x ^ 2) ∧
      ∑ u ∈ F, φ u * A u 0 = 0 ∧ c * ((K + 2).choose 2 : ℝ) ≤ ∑ u ∈ F, φ u * b 2 u) :
    ∃ c : ℝ, 0 < c ∧ HypDual c := by
  obtain ⟨c, hc, K₀, h⟩ := hcorr
  refine ⟨c, hc, K₀, fun K hK => ?_⟩
  obtain ⟨F, φ, hT, hle, h0, hgain⟩ := h K hK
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

end CribleB
