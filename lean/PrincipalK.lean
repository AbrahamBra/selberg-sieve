import ArithBK
open Finset Real Harmonique PolyA CribleB

/-!
# Théorème B, § 10.4 : le terme principal
-/

namespace CribleBK

/-- Reste de la série exponentielle sur les ordres s₀ + 2i. -/
lemma tail_bound (cc : ℝ) (hc : 0 ≤ cc) (s0 : ℕ) (hs : 2 * cc ≤ s0 + 1) (I : Finset ℕ) :
    ∑ i ∈ I, cc ^ (s0 + 2 * i) / ((s0 + 2 * i).factorial : ℝ) ≤ 2 * (cc ^ s0 / s0.factorial) := by
  have hs1 : (0 : ℝ) < s0 + 1 := by positivity
  have hr : cc / (s0 + 1) ≤ 1 / 2 := by rw [div_le_iff₀ hs1]; linarith
  have hr0 : 0 ≤ cc / (s0 + 1) := div_nonneg hc hs1.le
  have term : ∀ m : ℕ, cc ^ (s0 + m) / ((s0 + m).factorial : ℝ) ≤
      cc ^ s0 / s0.factorial * (cc / (s0 + 1)) ^ m := by
    intro m
    have hf : ((s0.factorial * (s0 + 1) ^ m : ℕ) : ℝ) ≤ ((s0 + m).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_mul_pow_le_factorial
    have hpos : (0 : ℝ) < ((s0.factorial * (s0 + 1) ^ m : ℕ) : ℝ) := by positivity
    calc cc ^ (s0 + m) / ((s0 + m).factorial : ℝ)
        ≤ cc ^ (s0 + m) / ((s0.factorial * (s0 + 1) ^ m : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hpos hf
      _ = cc ^ s0 / s0.factorial * (cc / (s0 + 1)) ^ m := by
          push_cast; rw [pow_add, div_pow]; field_simp
  obtain ⟨M, hM⟩ : ∃ M, I ⊆ range M := ⟨I.sup id + 1, fun i hi => mem_range.2
    (Nat.lt_succ_of_le (le_sup (f := id) hi))⟩
  have hA : 0 ≤ cc ^ s0 / s0.factorial := by positivity
  calc ∑ i ∈ I, cc ^ (s0 + 2 * i) / ((s0 + 2 * i).factorial : ℝ)
      ≤ ∑ i ∈ I, cc ^ s0 / s0.factorial * (1 / 2) ^ i := by
        apply sum_le_sum; intro i _
        refine (term (2 * i)).trans (mul_le_mul_of_nonneg_left ?_ hA)
        rw [pow_mul]
        apply pow_le_pow_left₀ (by positivity)
        calc (cc / (s0 + 1)) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hr0 hr 2
          _ ≤ 1 / 2 := by norm_num
    _ ≤ ∑ i ∈ range M, cc ^ s0 / s0.factorial * (1 / 2) ^ i :=
        sum_le_sum_of_subset_of_nonneg hM (fun i _ _ => by positivity)
    _ = cc ^ s0 / s0.factorial * ∑ i ∈ range M, (1 / 2 : ℝ) ^ i := by rw [mul_sum]
    _ ≤ cc ^ s0 / s0.factorial * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le M) hA
    _ = _ := by ring

namespace Cfg
variable (c : Cfg)

noncomputable def Vb (i : ℕ) : ℝ := ∏ p ∈ c.blk i, (1 - c.g p)

lemma g_le_one' (p : Pr c.z) : c.g p ≤ 1 := (c.g_lt_one p).le

variable (hz : 1 < c.z) (hj0 : 1 ≤ c.j0) (hjK : c.j0 ≤ c.K)
  {B0 : ℝ} (hB0 : 0 < B0) (hΩ : c.Dn.Omega c.κ B0 c.z)
  (hzbig : Real.log 2 ≤ c.j0 / c.D0 * c.lz) (hs0 : Even c.s0)

/-- La charge c du § 10.4 (blocs). -/
noncomputable def ccB (κ : ℕ) (B0 : ℝ) : ℝ := (κ : ℝ) * Real.log 2 + B0 / Real.log 2

lemma ccB_nonneg (κ : ℕ) (hB0 : 0 < B0) : 0 ≤ ccB κ B0 := by
  unfold ccB; have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity

include hz hj0 hjK hB0 hΩ hzbig hs0 in
/-- Un bloc : E U_i ≤ V_i (1 + e^c c^{s_i}/s_i!). -/
lemma EB_le (i : ℕ) :
    0 ≤ c.EB i ∧ c.EB i ≤ c.Vb i * (1 + Real.exp (ccB c.κ B0) * (ccB c.κ B0) ^ (c.s0 + 2 * i) /
      ((c.s0 + 2 * i).factorial : ℝ)) := by
  have hev : Even (c.s0 + 2 * i) := by rcases hs0 with ⟨k, hk⟩; exact ⟨k + i, by omega⟩
  obtain ⟨h1, h2⟩ := EU_bounds (c.blk i) (c.s0 + 2 * i) hev c.g c.g_nonneg c.g_le_one'
  have hV : c.Vb i = Real.exp (- ∑ p ∈ c.blk i, c.ell p) := c.prod_one_sub_g _
  have hVpos : 0 ≤ c.Vb i := by rw [hV]; exact (Real.exp_pos _).le
  refine ⟨le_trans hVpos h1, ?_⟩
  have hsum := c.blk_sum hz hj0 hjK hB0 hΩ hzbig i
  have hcc := ccB_nonneg c.κ hB0
  have hes : es (c.blk i) c.g (c.s0 + 2 * i) ≤ (ccB c.κ B0) ^ (c.s0 + 2 * i) / ((c.s0 + 2 * i).factorial : ℝ) := by
    refine (es_le _ _ (fun p _ => c.g_nonneg p) _).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (sum_nonneg fun p _ => c.g_nonneg p)
    exact (sum_le_sum fun p _ => c.g_le_ell p).trans hsum
  have hVe : 1 ≤ c.Vb i * Real.exp (ccB c.κ B0) := by
    rw [hV, ← Real.exp_add, Real.one_le_exp_iff]; unfold ccB at *; linarith
  unfold EB
  calc ∑ T, cU (c.blk i) (c.s0 + 2 * i) T * ∏ p ∈ T, c.g p
      ≤ c.Vb i + es (c.blk i) c.g (c.s0 + 2 * i) := h2
    _ ≤ c.Vb i + c.Vb i * Real.exp (ccB c.κ B0) * ((ccB c.κ B0) ^ (c.s0 + 2 * i) / ((c.s0 + 2 * i).factorial : ℝ)) := by
        refine add_le_add le_rfl ?_
        calc es (c.blk i) c.g (c.s0 + 2 * i) ≤ (ccB c.κ B0) ^ (c.s0 + 2 * i) / ((c.s0 + 2 * i).factorial : ℝ) := hes
          _ ≤ _ := le_mul_of_one_le_left (by positivity) hVe
    _ = _ := by ring

include hz hj0 hjK hB0 hΩ hzbig hs0 in
/-- Tous les blocs : ∏ E U_i ≤ (∏ V_i) · exp(2 e^c c^{s₀}/s₀!) si 2c ≤ s₀ + 1. -/
theorem prod_EB_le (hsc : 2 * ccB c.κ B0 ≤ c.s0 + 1) :
    0 ≤ ∏ i ∈ c.Iblk, c.EB i ∧ ∏ i ∈ c.Iblk, c.EB i ≤
      (∏ i ∈ c.Iblk, c.Vb i) * Real.exp (2 * Real.exp (ccB c.κ B0) * ((ccB c.κ B0) ^ c.s0 / c.s0.factorial)) := by
  have hb := fun i => c.EB_le hz hj0 hjK hB0 hΩ hzbig hs0 i
  refine ⟨prod_nonneg fun i _ => (hb i).1, ?_⟩
  have hcc := ccB_nonneg c.κ hB0
  calc ∏ i ∈ c.Iblk, c.EB i
      ≤ ∏ i ∈ c.Iblk, (c.Vb i * (1 + Real.exp (ccB c.κ B0) * (ccB c.κ B0) ^ (c.s0 + 2 * i) /
          ((c.s0 + 2 * i).factorial : ℝ))) := prod_le_prod₀ (fun i _ => (hb i).1) (fun i _ => (hb i).2)
    _ = (∏ i ∈ c.Iblk, c.Vb i) * ∏ i ∈ c.Iblk, (1 + Real.exp (ccB c.κ B0) * (ccB c.κ B0) ^ (c.s0 + 2 * i) /
          ((c.s0 + 2 * i).factorial : ℝ)) := prod_mul_distrib
    _ ≤ (∏ i ∈ c.Iblk, c.Vb i) * Real.exp (2 * Real.exp (ccB c.κ B0) * ((ccB c.κ B0) ^ c.s0 / c.s0.factorial)) := by
        apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ => by
          rw [Vb, c.prod_one_sub_g]; exact (Real.exp_pos _).le)
        calc ∏ i ∈ c.Iblk, (1 + Real.exp (ccB c.κ B0) * (ccB c.κ B0) ^ (c.s0 + 2 * i) /
              ((c.s0 + 2 * i).factorial : ℝ))
            ≤ ∏ i ∈ c.Iblk, Real.exp (Real.exp (ccB c.κ B0) * (ccB c.κ B0) ^ (c.s0 + 2 * i) /
              ((c.s0 + 2 * i).factorial : ℝ)) :=
              prod_le_prod₀ (fun i _ => by positivity) (fun i _ => by
                have := Real.add_one_le_exp (Real.exp (ccB c.κ B0) * (ccB c.κ B0) ^ (c.s0 + 2 * i) /
                  ((c.s0 + 2 * i).factorial : ℝ)); linarith)
          _ = Real.exp (Real.exp (ccB c.κ B0) * ∑ i ∈ c.Iblk, (ccB c.κ B0) ^ (c.s0 + 2 * i) /
              ((c.s0 + 2 * i).factorial : ℝ)) := by
              rw [← Real.exp_sum, mul_sum]; congr 1; apply sum_congr rfl; intro i _; ring
          _ ≤ _ := by
              apply Real.exp_le_exp.2
              rw [mul_comm 2, mul_assoc]
              exact mul_le_mul_of_nonneg_left (tail_bound _ hcc _ hsc _) (Real.exp_pos _).le

end Cfg
end CribleBK
