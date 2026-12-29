import BandesK
open Finset Real Harmonique PolyA CribleB

/-! # Théorème B, § 10.4 : majoration à K, j₀, s₀, N fixés -/

namespace CribleBK
namespace Cfg
variable (c : Cfg)

lemma V_split (hjK : c.j0 ≤ c.K) : c.Dn.V c.z = (∏ p ∈ c.bandset, (1 - c.g p)) * (∏ i ∈ c.Iblk, c.Vb i) *
    ∏ p ∈ c.largeset, (1 - c.g p) := by
  have e1 : c.Dn.V c.z = ∏ p : Pr c.z, (1 - c.g p) :=
    (prod_coe_sort (premiers c.z) (fun p => 1 - c.Dn.g p)).symm
  rw [e1, ← prod_filter_mul_prod_filter_not univ c.isSmall]
  have e2 : ∏ p ∈ univ.filter c.isSmall, (1 - c.g p) = ∏ i ∈ c.Iblk, c.Vb i := by
    rw [← prod_fiberwise_of_maps_to (s := univ.filter c.isSmall) (t := c.Iblk) (g := c.bi)
      (fun p hp => mem_image_of_mem _ hp)]
    apply prod_congr rfl; intro i _; unfold Vb blk; rw [filter_filter]
  have e3 : ∏ p ∈ univ.filter (fun p => ¬ c.isSmall p), (1 - c.g p) =
      (∏ p ∈ c.bandset, (1 - c.g p)) * ∏ p ∈ c.largeset, (1 - c.g p) := by
    rw [← prod_filter_mul_prod_filter_not (univ.filter (fun p => ¬ c.isSmall p)) c.isLarge,
      filter_filter, filter_filter, mul_comm]
    congr 1
    · apply prod_congr _ (fun _ _ => rfl); ext p
      simp only [mem_filter, mem_univ, true_and, bandset]
      rw [c.band_ne_none_iff]; unfold isBand isSmall isLarge
      constructor <;> intro h <;> omega
    · apply prod_congr _ (fun _ _ => rfl); ext p
      simp only [mem_filter, mem_univ, true_and, largeset]
      unfold isSmall isLarge
      constructor <;> intro h <;> omega
  rw [e2, e3]; ring

lemma q2_le_one (hN : 4 * c.κ + 4 ≤ c.N) (t : c.C.Bt) : c.C.q2 c.g t ≤ 1 := by
  cases t with
  | inl p =>
    show c.C.thp p * c.g p ≤ 1
    have := c.C.thp_le_one c.θ_le_one p
    have := c.C.thp_nonneg c.θ_nonneg p
    have := c.g_lt_one p
    have := c.g_nonneg p
    nlinarith
  | inr x =>
    show c.aj x.1 / (c.N : ℝ) ≤ 1
    have hNp : (4 * c.κ + 4 : ℝ) ≤ c.N := by exact_mod_cast hN
    rw [div_le_one (by linarith [(Nat.cast_nonneg c.κ : (0:ℝ) ≤ c.κ)])]
    linarith [c.aj_le_lam x.1, c.lam_le_k x.1]

variable (hz : 1 < c.z) (hj0 : 1 ≤ c.j0) (hjK : c.j0 ≤ c.K)
  {B0 : ℝ} (hB0 : 0 < B0) (hΩ : c.Dn.Omega c.κ B0 c.z)
  (hzbig : Real.log 2 ≤ c.j0 / c.D0 * c.lz) (hs0 : Even c.s0)

/-- Exposant total (log du facteur multiplicatif devant π(P)). -/
noncomputable def Expo (B0 : ℝ) : ℝ :=
  (c.κ : ℝ) * ∑ i ∈ range c.K, (1 / ((i : ℝ) + 1))
  + ((c.κ : ℝ) / c.j0 + c.K * c.mb B0 + c.mb B0 * ((c.κ : ℝ) * Real.log ((c.K : ℝ) / c.j0) + c.mb B0)
    + 2 * (c.κ : ℝ) ^ 2 * c.K / c.N)
  + ((c.κ : ℝ) * Real.log ((c.D0 : ℝ) / c.K) + B0 * c.D0 / (c.K * c.lz))
  + 2 * Real.exp (ccB c.κ B0) * ((ccB c.κ B0) ^ c.s0 / c.s0.factorial)

include hz hj0 hjK hB0 hΩ hzbig hs0 in
/-- Majoration à paramètres fixés : S ≤ X₀·V·e^{Expo}·(π(P) + ε(η)) + MG·R. -/
theorem borne_fixe (hN : 4 * c.κ + 4 ≤ c.N) (hsc : 2 * ccB c.κ B0 ≤ c.s0 + 1) (P : Pol c.K)
    (hW : Wt P (2 * c.K)) (hP : ∀ x, 0 ≤ ev P x) (hP0 : ev P 0 = 1)
    {η : ℝ} (hη1 : c.mb B0 ≤ η) (hη2 : (c.κ : ℝ) / (c.N : ℝ) ≤ η) :
    c.Dn.S c.z ≤ c.Dn.X0 * c.Dn.V c.z * (Real.exp (c.Expo B0) * (E c.κ P + epsP c.κ P η))
      + c.MG P * c.Dn.Rerr c.z 2 := by
  have h0 := c.crible_Theta hz hj0 hs0 hN P hW hP hP0
  rw [mul_one] at h0
  refine le_trans h0 (add_le_add ?_ le_rfl)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ c.Dn.X0_pos.le
  -- pièces
  set X := ∑ R, wt (c.C.q2 c.g) R * ev P (prof c.C.tau R) with hX
  have hX0 : 0 ≤ X := EV_nonneg _ P _ (fun t => c.q2_nonneg t) (fun t => c.q2_le_one hN t) hP
  have hXE : X ≤ E c.κ P + epsP c.κ P η := c.X_le hz hj0 hjK hB0 hΩ hzbig hN P hη1 hη2
  have hEG : c.EG P = c.C.cN * X := rfl
  set Vband := ∏ p ∈ c.bandset, (1 - c.g p)
  set Vlarge := ∏ p ∈ c.largeset, (1 - c.g p)
  set Vsm := ∏ i ∈ c.Iblk, c.Vb i
  set Bo := 2 * Real.exp (ccB c.κ B0) * ((ccB c.κ B0) ^ c.s0 / c.s0.factorial)
  set LB := (c.κ : ℝ) * Real.log ((c.D0 : ℝ) / c.K) + B0 * c.D0 / (c.K * c.lz)
  set A := (c.κ : ℝ) * ∑ i ∈ range c.K, (1 / ((i : ℝ) + 1))
    + ((c.κ : ℝ) / c.j0 + c.K * c.mb B0 + c.mb B0 * ((c.κ : ℝ) * Real.log ((c.K : ℝ) / c.j0) + c.mb B0)
    + 2 * (c.κ : ℝ) ^ 2 * c.K / c.N)
  have hExpo : c.Expo B0 = A + LB + Bo := rfl
  obtain ⟨hEB0, hEB⟩ := c.prod_EB_le hz hj0 hjK hB0 hΩ hzbig hs0 hsc
  -- cN ≤ e^A · Vband
  have hVb : Vband = Real.exp (- ∑ j : Fin c.K, c.lj j) := by
    simp only [Vband]; rw [c.prod_one_sub_g, c.sum_band_split]; rfl
  have hcN : c.C.cN ≤ Real.exp A * Vband := by
    refine (c.cN_le hN).trans ?_
    rw [hVb, ← Real.exp_add]; apply Real.exp_le_exp.2
    have h1 : ∑ j, c.aj j + ∑ j, c.lj j ≤ ∑ j, c.lam j + ∑ j, max (c.lj j - c.lam j) 0
        + ∑ j, (c.lj j - c.Gj j) := by
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun j _ => c.aj_add_lj j
    have h2 := c.excess hz hj0 hjK hB0 hΩ hzbig
    have h3 := c.sum_lj_Gj hz hj0 hjK hB0 hΩ hzbig
    have h4 := c.sum_lam
    simp only [A]; linarith
  have hVl : 1 ≤ Vlarge * Real.exp LB := by
    simp only [Vlarge]; rw [c.prod_one_sub_g, ← Real.exp_add, Real.one_le_exp_iff]
    have := c.large_sum hz hj0 hjK hB0 hΩ hzbig; simp only [LB]; linarith
  have hVsm : 0 ≤ Vsm := prod_nonneg fun i _ => by
    unfold Vb; rw [c.prod_one_sub_g]; exact (Real.exp_pos _).le
  have hVband : 0 ≤ Vband := by rw [hVb]; exact (Real.exp_pos _).le
  have hVlarge : 0 ≤ Vlarge := by simp only [Vlarge]; rw [c.prod_one_sub_g]; exact (Real.exp_pos _).le
  have hEe : 0 ≤ E c.κ P + epsP c.κ P η := hX0.trans hXE
  have hcN0 : 0 ≤ c.C.cN := (c.C.cN_pos (by show 0 < c.N; omega) (c.aj_le hN)).le
  rw [c.V_split hjK, hExpo, Real.exp_add, Real.exp_add]
  calc c.EG P * ∏ i ∈ c.Iblk, c.EB i
      ≤ (Real.exp A * Vband * (E c.κ P + epsP c.κ P η)) * (Vsm * Real.exp Bo) := by
        rw [hEG]
        apply mul_le_mul _ hEB hEB0 (by positivity)
        exact mul_le_mul hcN hXE hX0 (by positivity)
    _ ≤ (Real.exp A * Vband * (E c.κ P + epsP c.κ P η)) * (Vsm * Real.exp Bo) * (Vlarge * Real.exp LB) :=
        le_mul_of_one_le_right (by positivity) hVl
    _ = Vband * Vsm * Vlarge * (Real.exp A * Real.exp LB * Real.exp Bo * (E c.κ P + epsP c.κ P η)) := by ring

end Cfg
end CribleBK
