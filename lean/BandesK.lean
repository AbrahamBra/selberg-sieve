import PrincipalK
open Finset Real Harmonique PolyA CribleB

/-! # Théorème B, § 10.4 : bandes (couplage), queue de Poisson, partition de V -/

namespace CribleBK

/-- Minorant de Maclaurin des moments, pour le pas η. -/
noncomputable def Lo {K : ℕ} (κ : ℕ) (η : ℝ) (u : Fin K → ℕ) : ℝ :=
  ∏ j : Fin K, max ((κ : ℝ) / ((j : ℕ) + 1 : ℝ) - ((u j : ℝ) - 1) * η) 0 ^ (u j) / ((u j).factorial : ℝ)

/-- Erreur d'approximation de Poisson ε(η). -/
noncomputable def epsP {K : ℕ} (κ : ℕ) (P : Pol K) (η : ℝ) : ℝ :=
  ∑ u ∈ P.support, |P u| * (b κ u - Lo κ η u)

lemma Lo_zero {K : ℕ} (κ : ℕ) (u : Fin K → ℕ) : Lo κ 0 u = b κ u := by
  unfold Lo b; apply prod_congr rfl; intro j _
  rw [mul_zero, sub_zero, max_eq_left (by positivity)]

lemma epsP_cont {K : ℕ} (κ : ℕ) (P : Pol K) : Continuous (epsP κ P) := by
  unfold epsP Lo; fun_prop

lemma epsP_zero {K : ℕ} (κ : ℕ) (P : Pol K) : epsP κ P 0 = 0 := by
  unfold epsP; simp [Lo_zero]

/-- Il existe η > 0 avec ε(η) ≤ δ. -/
lemma epsP_small {K : ℕ} (κ : ℕ) (P : Pol K) {δ : ℝ} (hδ : 0 < δ) : ∃ η > 0, ∀ η' ∈ Set.Icc 0 η, epsP κ P η' ≤ δ := by
  have hc := (epsP_cont κ P).continuousAt (x := 0)
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨r, hr, h⟩ := hc δ hδ
  refine ⟨r / 2, by positivity, fun η' hη' => ?_⟩
  have := h (x := η') (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hη'.1]; linarith [hη'.2])
  rw [Real.dist_eq, epsP_zero, sub_zero] at this
  exact (le_abs_self _).trans this.le

/-- Signe : P x ≤ P U + |P| (U − L) si L ≤ x ≤ U. -/
lemma mul_le_sign (p x L U : ℝ) (hL : L ≤ x) (hU : x ≤ U) : p * x ≤ p * U + |p| * (U - L) := by
  rcases le_total 0 p with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_nonpos h]; nlinarith

namespace Cfg
variable (c : Cfg)

noncomputable def mb (B0 : ℝ) : ℝ := B0 * c.D0 / (c.j0 * c.lz)

lemma sum_band_split (f : Pr c.z → ℝ) :
    ∑ p ∈ c.bandset, f p = ∑ j : Fin c.K, ∑ p ∈ univ.filter (fun p => c.band p = some j), f p := by
  rw [Finset.sum_comm' (t' := c.bandset) (s' := fun p => {j | c.band p = some j}.toFinset)]
  · apply sum_congr rfl; intro p hp
    simp only [bandset, mem_filter, mem_univ, true_and] at hp
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hp
    rw [show ({j' | c.band p = some j'}.toFinset : Finset (Fin c.K)) = {j} by
      ext j'; simp [hj, eq_comm]]
    simp
  · intro j p; simp only [mem_filter, mem_univ, true_and, bandset, Set.mem_toFinset,
      Set.mem_setOf_eq]
    constructor
    · intro h; exact ⟨h, by rw [h]; simp⟩
    · intro h; exact h.1

lemma sum_Ity_q2 (hN0 : 0 < c.N) (j : Fin c.K) :
    ∑ t ∈ Ity c.C.tau univ j, c.C.q2 c.g t = c.lam j := by
  unfold Ity
  rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : ∑ p : Pr c.z, (if c.C.tau (Sum.inl p) = some j then c.C.q2 c.g (Sum.inl p) else 0)
      = c.θ j * c.Gj j := by
    unfold Gj; rw [mul_sum, sum_filter]; apply sum_congr rfl; intro p _
    show (if c.band p = some j then c.C.thp p * c.g p else 0) = _
    split_ifs with h
    · simp [Cpl.thp, show c.C.band = c.band from rfl, h, show c.C.θ = c.θ from rfl]
    · rfl
  have h2 : ∑ x : Fin c.K, ∑ y : Fin c.C.N,
      (if c.C.tau (Sum.inr (x, y)) = some j then c.C.q2 c.g (Sum.inr (x, y)) else 0) = c.aj j := by
    have : ∀ x : Fin c.K, ∑ y : Fin c.C.N,
        (if c.C.tau (Sum.inr (x, y)) = some j then c.C.q2 c.g (Sum.inr (x, y)) else 0) =
        if x = j then (c.C.N : ℝ) * (c.aj j / c.N) else 0 := by
      intro x
      show ∑ y : Fin c.C.N, (if some x = some j then c.C.a x / c.C.N else 0) = _
      by_cases hx : x = j
      · subst hx; simp only [if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl
      · simp [hx]
    rw [sum_congr rfl (fun x _ => this x), sum_ite_eq' univ j]
    simp only [mem_univ, ite_true]
    have hN : (c.C.N : ℝ) = c.N := rfl
    have h0 : (c.N : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
    rw [hN]; field_simp
  rw [h1, h2]; unfold aj; ring


lemma q2_nonneg (t : c.C.Bt) : 0 ≤ c.C.q2 c.g t := by
  cases t with
  | inl p => exact mul_nonneg (c.C.thp_nonneg c.θ_nonneg p) (c.g_nonneg p)
  | inr x => exact div_nonneg (c.aj_nonneg x.1) (Nat.cast_nonneg _)

variable (hz : 1 < c.z) (hj0 : 1 ≤ c.j0) (hjK : c.j0 ≤ c.K)
  {B0 : ℝ} (hB0 : 0 < B0) (hΩ : c.Dn.Omega c.κ B0 c.z)
  (hzbig : Real.log 2 ≤ c.j0 / c.D0 * c.lz)

include hz hj0 hjK hB0 hΩ hzbig in
lemma q2_le (hN : 4 * c.κ + 4 ≤ c.N) {η : ℝ} (hη1 : c.mb B0 ≤ η) (hη2 : (c.κ : ℝ) / (c.N : ℝ) ≤ η) (j : Fin c.K)
    (t : c.C.Bt) (ht : t ∈ Ity c.C.tau univ j) : c.C.q2 c.g t ≤ η := by
  simp only [Ity, mem_filter, mem_univ, true_and] at ht
  cases t with
  | inl p =>
    have hb : c.band p = some j := ht
    show c.C.thp p * c.g p ≤ η
    have h1 : c.C.thp p ≤ 1 := c.C.thp_le_one c.θ_le_one p
    have h2 := c.g_band_le hz hj0 hjK hB0 hΩ hzbig p (by rw [hb]; simp)
    have h3 := c.g_nonneg p
    have h4 := c.C.thp_nonneg c.θ_nonneg p
    unfold mb at hη1
    nlinarith
  | inr x =>
    show c.aj x.1 / (c.N : ℝ) ≤ η
    have hNp : (0 : ℝ) < c.N := by exact_mod_cast (show 0 < c.N by omega)
    refine le_trans ?_ hη2
    exact div_le_div_of_nonneg_right ((c.aj_le_lam x.1).trans (c.lam_le_k x.1)) hNp.le

include hz hj0 hjK hB0 hΩ hzbig in
/-- Moyenne de P sous le couplage complet : X ≤ π(P) + ε(η). -/
theorem X_le (hN : 4 * c.κ + 4 ≤ c.N) (P : Pol c.K) {η : ℝ} (hη1 : c.mb B0 ≤ η) (hη2 : (c.κ : ℝ) / (c.N : ℝ) ≤ η) :
    ∑ R, wt (c.C.q2 c.g) R * ev P (prof c.C.tau R) ≤ E c.κ P + epsP c.κ P η := by
  have hN0 : 0 < c.N := by omega
  have hη0 : 0 ≤ η := le_trans (by positivity) hη2
  rw [EV1, EV2]
  have hE : E c.κ P = ∑ u ∈ P.support, P u * b c.κ u := rfl
  rw [hE, epsP, ← sum_add_distrib]
  apply sum_le_sum; intro u _
  apply mul_le_sign
  · unfold Lo
    apply prod_le_prod₀ (fun j _ => by positivity)
    intro j _
    have := es_ge (Ity c.C.tau univ j) (c.C.q2 c.g) η hη0 (fun t _ => c.q2_nonneg t)
      (fun t ht => c.q2_le hz hj0 hjK hB0 hΩ hzbig hN hη1 hη2 j t ht) (u j)
    rw [c.sum_Ity_q2 hN0] at this
    exact this
  · unfold b
    apply prod_le_prod₀ (fun j _ => es_nonneg _ _ (fun t _ => c.q2_nonneg t) _)
    intro j _
    have := es_le (Ity c.C.tau univ j) (c.C.q2 c.g) (fun t _ => c.q2_nonneg t) (u j)
    rw [c.sum_Ity_q2 hN0] at this
    exact this


lemma one_sub_ge {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) : Real.exp (-(u + 2 * u ^ 2)) ≤ 1 - u := by
  have hpos : 0 < 1 - u := by linarith
  have e := Real.add_one_le_exp (u / (1 - u))
  have e2 : u / (1 - u) + 1 = (1 - u)⁻¹ := by field_simp; ring
  rw [e2] at e
  have e3 : Real.exp (-(u / (1 - u))) ≤ 1 - u := by
    rw [Real.exp_neg]; have := inv_anti₀ (by positivity) e; rwa [inv_inv] at this
  refine le_trans (Real.exp_le_exp.2 ?_) e3
  have : u / (1 - u) ≤ u + 2 * u ^ 2 := by
    rw [div_le_iff₀ hpos]; nlinarith
  linarith

lemma cN_le (hN : 4 * c.κ + 4 ≤ c.N) :
    c.C.cN ≤ Real.exp (∑ j, c.aj j + 2 * (c.κ : ℝ) ^ 2 * c.K / c.N) := by
  have hNp : (0 : ℝ) < c.N := by exact_mod_cast (show 0 < c.N by omega)
  have hN4 : (4 * c.κ + 4 : ℝ) ≤ c.N := by exact_mod_cast hN
  have hk0 : (0 : ℝ) ≤ c.κ := Nat.cast_nonneg _
  set u : Fin c.K × Fin c.C.N → ℝ := fun x => c.aj x.1 / c.N with hu
  have hu0 : ∀ x, 0 ≤ u x := fun x => div_nonneg (c.aj_nonneg _) hNp.le
  have hu2 : ∀ x, u x ≤ (c.κ : ℝ) / c.N := fun x =>
    div_le_div_of_nonneg_right ((c.aj_le_lam _).trans (c.lam_le_k _)) hNp.le
  have hu1 : ∀ x, u x ≤ 1 / 2 := fun x => (hu2 x).trans (by
    rw [div_le_iff₀ hNp]; linarith)
  have hprod : Real.exp (-(∑ x, (u x + 2 * u x ^ 2))) ≤ ∏ x : Fin c.K × Fin c.C.N, (1 - c.C.a x.1 / c.C.N) := by
    rw [← sum_neg_distrib, Real.exp_sum]
    exact prod_le_prod₀ (fun x _ => (Real.exp_pos _).le) (fun x _ => one_sub_ge (hu0 x) (hu1 x))
  have hsum : ∑ x, (u x + 2 * u x ^ 2) ≤ ∑ j, c.aj j + 2 * (c.κ : ℝ) ^ 2 * c.K / c.N := by
    rw [sum_add_distrib]
    have hA : ∑ x, u x = ∑ j, c.aj j := by
      rw [hu, Fintype.sum_prod_type]; apply sum_congr rfl; intro j _
      simp only
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      show (c.N : ℝ) * (c.aj j / c.N) = c.aj j
      field_simp
    have hB : ∑ x, 2 * u x ^ 2 ≤ ∑ _x : Fin c.K × Fin c.C.N, 2 * ((c.κ : ℝ) / (c.N : ℝ)) ^ 2 :=
      sum_le_sum fun x _ => by nlinarith [hu0 x, hu2 x]
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul] at hB
    have hC : ((c.K * c.C.N : ℕ) : ℝ) * (2 * ((c.κ : ℝ) / (c.N : ℝ)) ^ 2) = 2 * (c.κ : ℝ) ^ 2 * c.K / c.N := by
      show ((c.K * c.N : ℕ) : ℝ) * _ = _
      push_cast; field_simp
    linarith
  unfold Cpl.cN
  calc (∏ x : Fin c.K × Fin c.C.N, (1 - c.C.a x.1 / c.C.N))⁻¹
      ≤ (Real.exp (-(∑ x, (u x + 2 * u x ^ 2))))⁻¹ := inv_anti₀ (Real.exp_pos _) hprod
    _ = Real.exp (∑ x, (u x + 2 * u x ^ 2)) := by rw [Real.exp_neg, inv_inv]
    _ ≤ _ := Real.exp_le_exp.2 hsum

lemma aj_add_lj (j : Fin c.K) :
    c.aj j + c.lj j ≤ c.lam j + max (c.lj j - c.lam j) 0 + (c.lj j - c.Gj j) := by
  have hGl : c.Gj j ≤ c.lj j := sum_le_sum fun p _ => c.g_le_ell p
  unfold aj θ
  split_ifs with h
  · have := le_max_right (c.lj j - c.lam j) 0; linarith
  · have hG : 0 < c.Gj j := lt_of_le_of_lt (c.lam_nonneg j) (not_le.1 h)
    rw [div_mul_cancel₀ _ hG.ne']
    have := le_max_left (c.lj j - c.lam j) 0; linarith

lemma sum_lam : ∑ j : Fin c.K, c.lam j = (c.κ : ℝ) * ∑ i ∈ range c.K, (1 / ((i : ℝ) + 1)) := by
  rw [mul_sum, ← Fin.sum_univ_eq_sum_range (fun i => (c.κ : ℝ) * (1 / ((i : ℝ) + 1)))]
  apply sum_congr rfl; intro j _; unfold lam; ring

include hz hj0 hjK hB0 hΩ hzbig in
lemma excess : ∑ j : Fin c.K, max (c.lj j - c.lam j) 0 ≤ (c.κ : ℝ) / c.j0 + c.K * c.mb B0 := by
  have hl := c.lz_pos hz
  have hD := c.D0_pos hj0
  have hj : (0 : ℝ) < c.j0 := by exact_mod_cast hj0
  have hmb : 0 ≤ c.mb B0 := by unfold mb; positivity
  set G : ℕ → ℝ := fun n => 1 / (max n c.j0 : ℕ) with hG
  have key : ∀ j : Fin c.K, max (c.lj j - c.lam j) 0 ≤ (c.κ : ℝ) * (G j - G (j + 1)) + c.mb B0 := by
    intro j
    have hk0 : (0 : ℝ) ≤ c.κ := Nat.cast_nonneg _
    by_cases hjj : c.j0 ≤ (j : ℕ)
    · have hjp : (0 : ℝ) < (j : ℕ) := by exact_mod_cast (show 0 < (j : ℕ) by omega)
      have h1 := c.lj_le hz hj0 hjK hB0 hΩ hzbig j hjj
      have hlog : Real.log (((j : ℕ) + 1 : ℝ) / (j : ℕ)) ≤ 1 / (j : ℕ) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((j : ℕ) + 1 : ℝ) / (j : ℕ) by positivity)
        have e : ((j : ℕ) + 1 : ℝ) / (j : ℕ) - 1 = 1 / (j : ℕ) := by field_simp; ring
        linarith
      have h2 : B0 * c.D0 / ((j : ℕ) * c.lz) ≤ c.mb B0 := by
        unfold mb; apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjj) hl.le
      have hGj : G j = 1 / (j : ℕ) := by
        simp only [hG, show max (j : ℕ) c.j0 = (j : ℕ) from max_eq_left hjj]
      have hGj1 : G (j + 1) = 1 / ((j : ℕ) + 1 : ℝ) := by
        simp only [hG, show max ((j : ℕ) + 1) c.j0 = (j : ℕ) + 1 from max_eq_left (by omega)]
        push_cast; ring
      rw [hGj, hGj1]
      apply max_le _ (by
        have : (0:ℝ) ≤ 1 / (j : ℕ) - 1 / ((j : ℕ) + 1 : ℝ) := by
          rw [sub_nonneg]; exact one_div_le_one_div_of_le hjp (by linarith)
        have := mul_nonneg hk0 this
        linarith)
      unfold lam
      have : (c.κ : ℝ) / ((j : ℕ) + 1) = (c.κ : ℝ) * (1 / ((j : ℕ) + 1 : ℝ)) := by ring
      have hkl := mul_le_mul_of_nonneg_left hlog hk0
      have e3 : (c.κ : ℝ) * (1 / (j : ℕ) - 1 / ((j : ℕ) + 1 : ℝ)) =
          (c.κ : ℝ) * (1 / (j : ℕ)) - (c.κ : ℝ) * (1 / ((j : ℕ) + 1 : ℝ)) := by ring
      linarith
    · have hl0 : c.lj j = 0 := by
        unfold lj; apply sum_eq_zero; intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        have := c.band_eq_some hp; unfold isBand at this; omega
      have hG0 : G j - G (j + 1) = 0 := by
        simp only [hG, show max (j : ℕ) c.j0 = c.j0 by omega,
          show max ((j : ℕ) + 1) c.j0 = c.j0 by omega, sub_self]
      rw [hl0, hG0, max_eq_right (by linarith [c.lam_nonneg j])]; linarith
  calc ∑ j : Fin c.K, max (c.lj j - c.lam j) 0
      ≤ ∑ j : Fin c.K, ((c.κ : ℝ) * (G j - G (j + 1)) + c.mb B0) := sum_le_sum fun j _ => key j
    _ = (c.κ : ℝ) * ∑ i ∈ range c.K, (G i - G (i + 1)) + c.K * c.mb B0 := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 2
        exact Fin.sum_univ_eq_sum_range (fun i => G i - G (i + 1)) c.K
    _ = (c.κ : ℝ) * (G 0 - G c.K) + c.K * c.mb B0 := by rw [sum_range_sub']
    _ ≤ (c.κ : ℝ) / c.j0 + c.K * c.mb B0 := by
        have h0 : G 0 = 1 / c.j0 := by simp [hG]
        have hK : 0 ≤ G c.K := by simp only [hG]; positivity
        rw [h0]; have : (c.κ : ℝ) * (1 / (c.j0 : ℝ)) = (c.κ : ℝ) / c.j0 := by ring
        have := mul_nonneg (Nat.cast_nonneg c.κ : (0:ℝ) ≤ c.κ) hK
        nlinarith

include hz hj0 hjK hB0 hΩ hzbig in
lemma sum_lj_Gj : ∑ j : Fin c.K, (c.lj j - c.Gj j) ≤
    c.mb B0 * ((c.κ : ℝ) * Real.log ((c.K : ℝ) / c.j0) + c.mb B0) := by
  have hmb : 0 ≤ c.mb B0 := by
    unfold mb; have := c.lz_pos hz; have := c.D0_pos hj0; positivity
  have e : ∑ j : Fin c.K, (c.lj j - c.Gj j) = ∑ p ∈ c.bandset, (c.ell p - c.g p) := by
    rw [c.sum_band_split]; apply sum_congr rfl; intro j _; unfold lj Gj; rw [sum_sub_distrib]
  rw [e]
  calc ∑ p ∈ c.bandset, (c.ell p - c.g p) ≤ ∑ p ∈ c.bandset, c.mb B0 * c.ell p := by
        apply sum_le_sum; intro p hp
        simp only [bandset, mem_filter, mem_univ, true_and] at hp
        have h1 := c.ell_sub_g p
        have h2 := c.g_band_le hz hj0 hjK hB0 hΩ hzbig p hp
        have h3 := c.ell_nonneg p
        unfold mb; nlinarith
    _ = c.mb B0 * ∑ p ∈ c.bandset, c.ell p := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (c.band_sum hz hj0 hjK hB0 hΩ hzbig) hmb

end Cfg
end CribleBK
