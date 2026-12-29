import Marge
import Corr

/-! # Masques et conclusion du § 5 (5.1), (5.5) : bornes génériques -/

open Finset Real Harmonique PolyA Bonf

namespace Gain

open Classical

/-- (5.1) sous forme générique. -/
lemma crochet (EMm EMp EMp' EGp EGm ER H H' z z' : ℝ)
    (h1 : 1 - z * exp z ≤ exp H * EMm) (h2 : exp H * EMp ≤ exp z) (h3 : exp H' * EMp' ≤ exp z')
    (hGp : 0 ≤ EGp) (hGm : 0 ≤ EGm) (hR : 0 ≤ ER) (hz : 0 ≤ z) :
    (EGp - EGm) - z * exp z * (EGp + EGm) - exp (H - H') * exp z' * ER ≤
      exp H * (EMm * EGp - EMp * EGm - EMp' * ER) := by
  have hez : exp z ≤ 1 + z * exp z := by
    have := add_one_le_exp (-z)
    have h : exp (-z) * exp z = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos z, exp_pos (-z)]
  have a1 : (1 - z * exp z) * EGp ≤ exp H * EMm * EGp := mul_le_mul_of_nonneg_right h1 hGp
  have a2 : exp H * EMp * EGm ≤ exp z * EGm := mul_le_mul_of_nonneg_right h2 hGm
  have a3 : exp H * EMp' * ER = exp (H - H') * (exp H' * EMp') * ER := by
    rw [← mul_assoc, ← exp_add]; ring_nf
  have a4 : exp (H - H') * (exp H' * EMp') * ER ≤ exp (H - H') * exp z' * ER :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (exp_pos _).le) hR
  have a5 : exp z * EGm ≤ (1 + z * exp z) * EGm := mul_le_mul_of_nonneg_right hez hGm
  nlinarith

variable {K : ℕ}

lemma sum_fin_Ioc (a b : ℕ) (hb : b ≤ K) (f : ℕ → ℝ) :
    ∑ j ∈ (univ : Finset (Fin K)).filter (fun j : Fin K => a < (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ b), f ((j : ℕ) + 1) =
      ∑ l ∈ Ioc a b, f l := by
  apply sum_nbij (fun j : Fin K => (j : ℕ) + 1)
  · intro j hj; rw [mem_filter] at hj; rw [mem_Ioc]; exact hj.2
  · intro j _ j' _ h; exact Fin.ext (by simpa using h)
  · intro l hl
    simp only [coe_Ioc, Set.mem_Ioc] at hl
    refine ⟨⟨l - 1, by omega⟩, ?_, by simp only; omega⟩
    rw [mem_coe, mem_filter]; refine ⟨mem_univ _, ?_⟩; simp only; omega
  · intro j _; rfl

/-- La somme harmonique des masques. -/
noncomputable def Hs (L : ℕ) : ℝ :=
  ∑ j ∈ (univ : Finset (Fin K)).filter (fun j : Fin K => (j : ℕ) + 1 ≤ L), (2 : ℝ) / ((j : ℕ) + 1 : ℝ)

lemma Hs_diff (J J' : ℕ) (hJ' : 1 ≤ J') (hJJ : J' ≤ J) (hJK : J ≤ K) :
    Hs (K := K) J - Hs (K := K) J' ≤ 2 * log ((J : ℝ) / J') := by
  unfold Hs
  have hsplit : (univ : Finset (Fin K)).filter (fun j : Fin K => (j : ℕ) + 1 ≤ J) =
      (univ.filter (fun j : Fin K => (j : ℕ) + 1 ≤ J')) ∪
        (univ.filter (fun j : Fin K => J' < (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ J)) := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
  rw [hsplit, sum_union (disjoint_filter.mpr (fun j _ h1 h2 => by omega))]
  have := sum_fin_Ioc (K := K) J' J hJK (fun l => (2 : ℝ) / l)
  push_cast at this
  rw [this]
  have hh := Densite.harm_log J' J hJ' hJJ
  have : ∑ l ∈ Ioc J' J, (2 : ℝ) / l = 2 * ∑ l ∈ Ioc J' J, (1 : ℝ) / l := by
    rw [mul_sum]; apply sum_congr rfl; intro l _; ring
  linarith

lemma Hs_le (J : ℕ) (hJ : 1 ≤ J) (hJK : J ≤ K) : Hs (K := K) J ≤ 2 * (1 + log J) := by
  have h0 : Hs (K := K) 1 ≤ 2 := by
    unfold Hs
    have := sum_fin_Ioc (K := K) 0 1 (by omega) (fun l => (2 : ℝ) / l)
    have e : (univ : Finset (Fin K)).filter (fun j : Fin K => (j : ℕ) + 1 ≤ 1) =
        univ.filter (fun j : Fin K => 0 < (j : ℕ) + 1 ∧ (j : ℕ) + 1 ≤ 1) := by
      ext j; simp
    rw [e]; simp only [Nat.cast_add, Nat.cast_one] at this; rw [this]; norm_num
  have := Hs_diff (K := K) J 1 le_rfl hJ hJK
  simp at this; linarith

end Gain

#print axioms Gain.crochet
#print axioms Gain.Hs_diff
#print axioms Gain.Hs_le
