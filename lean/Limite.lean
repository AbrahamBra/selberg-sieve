import Borne
open Finset Real Harmonique PolyA Filter Topology

/-! # Théorème B : passage à la limite et énoncé final -/

namespace CribleB

/-- Théorème A sous forme DUALE (objet P_K du § 10) : hypothèse nommée. -/
def HypDual (c₂ : ℝ) : Prop :=
  ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ P : Pol K, Wt P (2 * K) ∧ (∀ x, 0 ≤ ev P x) ∧ ev P 0 = 1 ∧
    (B 2 K : ℝ) * E 2 P ≤ 1 - c₂

lemma ex_delta {M D : ℝ} (h : M < D) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (1 + δ) ^ 7 * (M + δ) ≤ D := by
  have hc : Continuous (fun δ : ℝ => (1 + δ) ^ 7 * (M + δ)) := by fun_prop
  have := (hc.continuousAt (x := 0))
  rw [Metric.continuousAt_iff] at this
  obtain ⟨r, hr, hh⟩ := this (D - M) (by linarith)
  refine ⟨min (r / 2) 1, by positivity, min_le_right _ _, ?_⟩
  have h1 := hh (x := min (r / 2) 1) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
  rw [Real.dist_eq] at h1
  have := (le_abs_self _).trans h1.le
  simp at this; linarith

lemma ex_j0 {δ : ℝ} (hδ : 0 < δ) : ∃ j0 : ℕ, 1 ≤ j0 ∧ Real.exp (2 / j0) ≤ 1 + δ := by
  have hl : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / Real.log (1 + δ))
  refine ⟨n + 1, by omega, ?_⟩
  rw [← Real.exp_log (show 0 < 1 + δ by linarith)]
  apply Real.exp_le_exp.2
  have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  rw [div_le_iff₀ hn1]
  rw [div_lt_iff₀ hl] at hn
  push_cast; nlinarith

lemma ex_s0 (cc : ℝ) (hc : 0 ≤ cc) {δ : ℝ} (hδ : 0 < δ) : ∃ s0 : ℕ, Even s0 ∧ 2 * cc ≤ s0 + 1 ∧
    Real.exp (2 * Real.exp cc * (cc ^ s0 / s0.factorial)) ≤ 1 + δ := by
  have hl : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have ht := FloorSemiring.tendsto_pow_div_factorial_atTop cc
  have hev : ∀ᶠ n : ℕ in atTop, cc ^ n / n.factorial < Real.log (1 + δ) / (2 * Real.exp cc) :=
    ht.eventually (gt_mem_nhds (by positivity))
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 hev
  obtain ⟨n2, hn2⟩ := exists_nat_gt (2 * cc)
  refine ⟨2 * (n1 + n2), even_two_mul _, ?_, ?_⟩
  · push_cast; nlinarith [(Nat.cast_nonneg n1 : (0:ℝ) ≤ n1)]
  · rw [← Real.exp_log (show 0 < 1 + δ by linarith)]
    apply Real.exp_le_exp.2
    have := hn1 (2 * (n1 + n2)) (by omega)
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith

lemma B2_ge (K : ℕ) : ((K : ℝ) ^ 2) / 2 ≤ (B 2 K : ℝ) := by
  unfold B
  rw [Nat.choose_two_right]
  have h := Nat.div_mul_cancel (show 2 ∣ (K + 2) * (K + 2 - 1) by
    exact (Nat.even_mul_pred_self (K + 2)).two_dvd)
  have e : (((K + 2) * (K + 2 - 1) / 2 : ℕ) : ℝ) = ((K + 2) * (K + 1) : ℝ) / 2 := by
    rw [eq_div_iff (by norm_num : (2:ℝ) ≠ 0)]
    have : ((K + 2) * (K + 2 - 1) / 2 * 2 : ℕ) = (K + 2) * (K + 1) := by rw [h, show K + 2 - 1 = K + 1 by omega]
    exact_mod_cast this
  rw [e]; apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith

lemma B2_pos (K : ℕ) : (0 : ℝ) < (B 2 K : ℝ) := by
  unfold B; exact_mod_cast Nat.choose_pos (by omega)

lemma ex_K {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (a : ℝ) (ha : 0 ≤ a) (K1 : ℕ) :
    ∃ K : ℕ, K1 ≤ K ∧ 1 ≤ K ∧ ((K + a) / K) ^ 2 ≤ 1 + δ ∧
      Real.exp (2 * ∑ i ∈ range K, (1 / ((i : ℝ) + 1))) / (B 2 K : ℝ) ≤
        2 * Real.exp (2 * eulerMascheroniConstant) * (1 + δ) := by
  have hl : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have ht := tendsto_harmonic_sub_log
  have hev : ∀ᶠ n : ℕ in atTop, (harmonic n : ℝ) - Real.log n < eulerMascheroniConstant + Real.log (1 + δ) / 2 :=
    ht.eventually (gt_mem_nhds (by linarith))
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 hev
  obtain ⟨n2, hn2⟩ := exists_nat_gt (3 * a / δ)
  set K := K1 + n1 + n2 + 1
  refine ⟨K, by omega, by omega, ?_, ?_⟩
  · have hK : (0 : ℝ) < K := by positivity
    have hKa : a / K ≤ δ / 3 := by
      rw [div_le_iff₀ hK]; rw [div_lt_iff₀ hδ] at hn2
      have : (n2 : ℝ) ≤ K := by simp only [K]; push_cast; linarith [(Nat.cast_nonneg K1 : (0:ℝ) ≤ K1), (Nat.cast_nonneg n1 : (0:ℝ) ≤ n1)]
      nlinarith
    have e : (K + a) / K = 1 + a / K := by field_simp
    rw [e]
    have h0 : 0 ≤ a / K := by positivity
    nlinarith
  · have hK : (0 : ℝ) < K := by positivity
    have hH : ∑ i ∈ range K, (1 / ((i : ℝ) + 1)) = (harmonic K : ℝ) := by
      simp [harmonic]
    rw [hH]
    have h1 := hn1 K (by omega)
    have hB := B2_ge K
    have hBp := B2_pos K
    have e1 : Real.exp (2 * (harmonic K : ℝ)) = (K : ℝ) ^ 2 * Real.exp (2 * ((harmonic K : ℝ) - Real.log K)) := by
      rw [mul_sub, Real.exp_sub, show 2 * Real.log (K : ℝ) = Real.log ((K : ℝ) ^ 2) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
      field_simp
    have e2 : Real.exp (2 * ((harmonic K : ℝ) - Real.log K)) ≤ Real.exp (2 * eulerMascheroniConstant) * (1 + δ) := by
      rw [← Real.exp_log (show 0 < 1 + δ by linarith), ← Real.exp_add]
      apply Real.exp_le_exp.2; linarith
    rw [e1, div_le_iff₀ hBp]
    calc (K : ℝ) ^ 2 * Real.exp (2 * ((harmonic K : ℝ) - Real.log K))
        ≤ (K : ℝ) ^ 2 * (Real.exp (2 * eulerMascheroniConstant) * (1 + δ)) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = 2 * Real.exp (2 * eulerMascheroniConstant) * (1 + δ) * ((K : ℝ) ^ 2 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)


namespace Cfg
variable (c : Cfg)

lemma MG_le (hN : 4 ≤ c.N) (P : Pol c.K) :
    c.MG P ≤ (∑ u ∈ P.support, |P u|) * Real.exp (6 * c.K) := by
  have hNp : (4 : ℝ) ≤ c.N := by exact_mod_cast hN
  have hsa : ∑ j, c.aj j ≤ 2 * c.K := by
    calc ∑ j, c.aj j ≤ ∑ _j : Fin c.K, (2 : ℝ) :=
          sum_le_sum fun j _ => (c.aj_le_lam j).trans (c.lam_le_two j)
      _ = 2 * c.K := by simp; ring
  have hcN : c.C.cN ≤ Real.exp (4 * c.K) := by
    refine (c.cN_le hN).trans (Real.exp_le_exp.2 ?_)
    have : 8 * (c.K : ℝ) / c.N ≤ 2 * c.K := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [(Nat.cast_nonneg c.K : (0:ℝ) ≤ c.K)]
    linarith
  have hpr : ∏ x : Fin c.K × Fin c.C.N, (1 + c.C.a x.1 / c.C.N) ≤ Real.exp (2 * c.K) := by
    calc ∏ x : Fin c.K × Fin c.C.N, (1 + c.C.a x.1 / c.C.N)
        ≤ ∏ x : Fin c.K × Fin c.C.N, Real.exp (c.C.a x.1 / c.C.N) :=
          prod_le_prod₀ (fun x _ => by
            have := div_nonneg (c.aj_nonneg x.1) (Nat.cast_nonneg c.N)
            show 0 ≤ 1 + c.aj x.1 / (c.N : ℝ); linarith)
            (fun x _ => by have := Real.add_one_le_exp (c.C.a x.1 / c.C.N); linarith)
      _ = Real.exp (∑ j, c.aj j) := by
          rw [← Real.exp_sum, Fintype.sum_prod_type]; congr 1; apply sum_congr rfl; intro j _
          simp only
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          show (c.N : ℝ) * (c.aj j / c.N) = c.aj j
          field_simp
      _ ≤ _ := Real.exp_le_exp.2 hsa
  have hF : 0 ≤ ∑ u ∈ P.support, |P u| := sum_nonneg fun _ _ => abs_nonneg _
  have hcN0 : 0 ≤ c.C.cN := (c.C.cN_pos (by show 0 < c.N; omega) (c.aj_le hN)).le
  unfold MG
  calc c.C.cN * (∑ u ∈ P.support, |P u|) * ∏ x : Fin c.K × Fin c.C.N, (1 + c.C.a x.1 / c.C.N)
      ≤ Real.exp (4 * c.K) * (∑ u ∈ P.support, |P u|) * Real.exp (2 * c.K) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hcN hF) hpr
          (prod_nonneg fun x _ => by
            have := div_nonneg (c.aj_nonneg x.1) (Nat.cast_nonneg c.N)
            show 0 ≤ 1 + c.aj x.1 / (c.N : ℝ); linarith) (by positivity)
    _ = _ := by rw [show (6 : ℝ) * c.K = 4 * c.K + 2 * c.K by ring, Real.exp_add]; ring

end Cfg

lemma V_nonneg (Dn : Donnee) (z : ℝ) : 0 ≤ Dn.V z :=
  prod_nonneg fun p hp => by
    have := Dn.g_lt_one p (mem_premiers.1 hp).1; linarith

lemma Rerr_nonneg (Dn : Donnee) (z s : ℝ) : 0 ≤ Dn.Rerr z s :=
  sum_nonneg fun _ _ => abs_nonneg _

/-- **Théorème B** (§ 10), sous l'hypothèse duale du théorème A : tout D > (1 − c₂)·2e^{2γ}
convient comme constante d'un crible majorant de dimension 2 et de niveau 2 (convention Li/Ford). -/
theorem theoreme_B {c₂ : ℝ} (hc1 : c₂ < 1) (hA : HypDual c₂) {Dc : ℝ}
    (hD : (1 - c₂) * 2 * Real.exp (2 * eulerMascheroniConstant) < Dc) :
    CribleMaj 2 2 Dc := by
  intro B0 hB0
  set M := (1 - c₂) * 2 * Real.exp (2 * eulerMascheroniConstant) with hM
  have hM0 : 0 < M := by have := Real.exp_pos (2 * eulerMascheroniConstant); simp only [hM]; nlinarith
  obtain ⟨δ, hδ, hδ1, hδD⟩ := ex_delta hD
  set lδ := Real.log (1 + δ) with hlδ
  have hl : 0 < lδ := Real.log_pos (by linarith)
  have toLog : ∀ x : ℝ, Real.exp x ≤ 1 + δ → x ≤ lδ := fun x hx => by
    rw [← Real.log_exp x]; exact Real.log_le_log (Real.exp_pos _) hx
  obtain ⟨j0, hj0, hj0δ⟩ := ex_j0 hδ
  obtain ⟨s0, hs0, hsc, hBo⟩ := ex_s0 (Cfg.ccB B0) (Cfg.ccB_nonneg hB0) hδ
  obtain ⟨K0, hK0⟩ := hA
  obtain ⟨K, hKK, hK1, hDK, hHB⟩ := ex_K hδ hδ1 (((s0 + 3) * j0 : ℕ) : ℝ) (Nat.cast_nonneg _) (max K0 j0)
  obtain ⟨P, hW, hP, hP0, hPB⟩ := hK0 K (le_of_max_le_left hKK)
  have hjK : j0 ≤ K := le_of_max_le_right hKK
  set H := 2 * ∑ i ∈ range K, (1 / ((i : ℝ) + 1)) with hH
  have hδ' : 0 < δ / Real.exp H := by positivity
  obtain ⟨η, hη, hηε⟩ := epsP_small P hδ'
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / η + 8 * K / lδ)
  set N := n + 4 with hNdef
  have hN : 4 ≤ N := by omega
  have hNp : (0 : ℝ) < N := by positivity
  have hNn : (n : ℝ) ≤ N := by simp only [N]; push_cast; linarith
  have h2N : 2 / (N : ℝ) ≤ η := by
    rw [div_le_iff₀ hNp]
    have : 2 / η ≤ N := by
      have := div_nonneg (show (0:ℝ) ≤ 8 * K by positivity) hl.le; linarith
    rw [div_le_iff₀ hη] at this; linarith
  have h8N : 8 * (K : ℝ) / N ≤ lδ := by
    rw [div_le_iff₀ hNp]
    have : 8 * (K : ℝ) / lδ ≤ N := by
      have := div_nonneg (show (0:ℝ) ≤ 2 by norm_num) hη.le; linarith
    rw [div_le_iff₀ hl] at this; linarith
  -- constantes
  set D0 : ℕ := K + (s0 + 3) * j0 with hD0
  have hD0p : (0 : ℝ) < D0 := by exact_mod_cast (show 0 < D0 by omega)
  have hj0p : (0 : ℝ) < j0 := by exact_mod_cast hj0
  have hKp : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  set Am := B0 * D0 / j0 with hAm
  have hAm0 : 0 < Am := by positivity
  set W := (K : ℝ) + 2 * Real.log ((K : ℝ) / j0) + 1 with hW'
  have hlogKj : 0 ≤ Real.log ((K : ℝ) / j0) :=
    Real.log_nonneg (by rw [le_div_iff₀ hj0p]; simp; exact_mod_cast hjK)
  have hW0 : 0 < W := by simp only [W]; positivity
  set L := 1 + Real.log 2 * D0 / j0 + Am / η + Am + Am * W / lδ + B0 * D0 / K / lδ with hL
  have hL1 : 1 ≤ L := by
    simp only [L]; have := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    have : 0 ≤ Real.log 2 * D0 / j0 + Am / η + Am + Am * W / lδ + B0 * D0 / K / lδ := by positivity
    linarith
  refine ⟨(∑ u ∈ P.support, |P u|) * Real.exp (6 * K), Real.exp L, ?_⟩
  intro z hz Dn hΩ
  -- la configuration
  set c : Cfg := ⟨z, K, j0, s0, N, Dn⟩ with hc
  have hlz : L ≤ c.lz := by
    show L ≤ Real.log z
    rw [← Real.log_exp L]; exact Real.log_le_log (Real.exp_pos _) hz
  have hlz0 : 0 < c.lz := by linarith
  have hz1 : 1 < c.z := by
    show 1 < z
    have := Real.one_lt_exp_iff.2 (show 0 < L by linarith); linarith
  have hD0c : (c.D0 : ℝ) = D0 := rfl
  have hmb : c.mb B0 = Am / c.lz := by
    unfold Cfg.mb; simp only [Am, hD0c]; show B0 * D0 / (j0 * c.lz) = _; field_simp
  -- bornes en lz
  have bnd : ∀ A β : ℝ, 0 ≤ A → 0 < β → A / β ≤ L → A / c.lz ≤ β := by
    intro A β hA hβ h
    rw [div_le_iff₀ hlz0]; rw [div_le_iff₀ hβ] at h; nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hzbig : Real.log 2 ≤ c.j0 / c.D0 * c.lz := by
    show Real.log 2 ≤ (j0 : ℝ) / D0 * c.lz
    have : Real.log 2 * D0 / j0 ≤ c.lz := by
      refine le_trans ?_ hlz; simp only [L]
      have := div_nonneg hAm0.le hη.le
      have := div_nonneg (mul_nonneg hAm0.le hW0.le) hl.le
      have : 0 ≤ B0 * D0 / K / lδ := by positivity
      linarith
    rw [div_le_iff₀ hj0p] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hD0p]; linarith
  have hmb0 : 0 ≤ c.mb B0 := by rw [hmb]; positivity
  have hmbη : c.mb B0 ≤ η := by
    rw [hmb]; apply bnd Am η hAm0.le hη; simp only [L]
    have := div_nonneg (mul_nonneg hAm0.le hW0.le) hl.le
    have : 0 ≤ B0 * D0 / K / lδ := by positivity
    have : 0 ≤ Real.log 2 * D0 / j0 := by positivity
    linarith
  have hmb1 : c.mb B0 ≤ 1 := by
    rw [hmb]; apply bnd Am 1 hAm0.le one_pos; rw [div_one]; simp only [L]
    have := div_nonneg hAm0.le hη.le
    have := div_nonneg (mul_nonneg hAm0.le hW0.le) hl.le
    have : 0 ≤ B0 * D0 / K / lδ := by positivity
    have : 0 ≤ Real.log 2 * D0 / j0 := by positivity
    linarith
  have hmbW : c.mb B0 * W ≤ lδ := by
    rw [hmb, div_mul_eq_mul_div]; apply bnd (Am * W) lδ (by positivity) hl; simp only [L]
    have := div_nonneg hAm0.le hη.le
    have : 0 ≤ B0 * D0 / K / lδ := by positivity
    have : 0 ≤ Real.log 2 * D0 / j0 := by positivity
    linarith
  have hLB : B0 * c.D0 / (c.K * c.lz) ≤ lδ := by
    rw [hD0c, show B0 * (D0 : ℝ) / (c.K * c.lz) = (B0 * D0 / K) / c.lz by
      show B0 * (D0 : ℝ) / (K * c.lz) = _; field_simp]
    apply bnd _ lδ (by positivity) hl; simp only [L]
    have := div_nonneg hAm0.le hη.le
    have := div_nonneg (mul_nonneg hAm0.le hW0.le) hl.le
    have : 0 ≤ Real.log 2 * D0 / j0 := by positivity
    linarith
  -- la majoration à paramètres fixés
  have hborne := c.borne_fixe hz1 hj0 hjK hB0 hΩ hzbig hs0 hN hsc P hW hP hP0 hmbη h2N
  -- exposant
  have hExpo : c.Expo B0 ≤ H + 6 * lδ := by
    have e1 : 2 / (j0 : ℝ) ≤ lδ := toLog _ hj0δ
    have e2 : (K : ℝ) * c.mb B0 + c.mb B0 * (2 * Real.log ((K : ℝ) / j0) + c.mb B0) ≤ lδ := by
      refine le_trans ?_ hmbW
      have h1 := mul_nonneg hmb0 (sub_nonneg.2 hmb1)
      have : c.mb B0 * W - ((K : ℝ) * c.mb B0 + c.mb B0 * (2 * Real.log ((K : ℝ) / j0) + c.mb B0))
          = c.mb B0 * (1 - c.mb B0) := by simp only [W]; ring
      linarith
    have e4 : 2 * Real.log ((D0 : ℝ) / K) ≤ lδ := by
      apply toLog
      rw [show 2 * Real.log ((D0 : ℝ) / K) = Real.log (((D0 : ℝ) / K) ^ 2) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]
      have : (D0 : ℝ) = K + (((s0 + 3) * j0 : ℕ) : ℝ) := by simp only [D0]; push_cast; ring
      rw [this]; exact hDK
    have e6 := toLog _ hBo
    unfold Cfg.Expo
    show 2 * ∑ i ∈ range K, (1 / ((i : ℝ) + 1))
      + (2 / (j0 : ℝ) + K * c.mb B0 + c.mb B0 * (2 * Real.log ((K : ℝ) / j0) + c.mb B0) + 8 * K / N)
      + (2 * Real.log ((D0 : ℝ) / K) + B0 * c.D0 / (c.K * c.lz))
      + 2 * Real.exp (Cfg.ccB B0) * ((Cfg.ccB B0) ^ s0 / s0.factorial) ≤ H + 6 * lδ
    have e3 : 8 * (K : ℝ) / N ≤ lδ := h8N
    have e5 : B0 * c.D0 / (c.K * c.lz) ≤ lδ := hLB
    linarith
  have hexp : Real.exp (c.Expo B0) ≤ Real.exp H * (1 + δ) ^ 6 := by
    refine (Real.exp_le_exp.2 hExpo).trans_eq ?_
    rw [Real.exp_add, show 6 * lδ = (6 : ℕ) * lδ by norm_num, Real.exp_nat_mul, hlδ,
      Real.exp_log (by linarith)]
  have hBp := B2_pos K
  have hE : E 2 P ≤ (1 - c₂) / (B 2 K : ℝ) := by rw [le_div_iff₀ hBp]; linarith
  have hε : epsP P η ≤ δ / Real.exp H := hηε η ⟨hη.le, le_rfl⟩
  have hDc0 : 0 < Dc := lt_trans hM0 hD
  have hY : Real.exp (c.Expo B0) * (E 2 P + epsP P η) ≤ Dc := by
    rcases le_or_gt (E 2 P + epsP P η) 0 with h | h
    · have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (c.Expo B0)).le h; linarith
    · have hc0 : 0 ≤ 1 - c₂ := by linarith
      have hHB' : Real.exp H / (B 2 K : ℝ) ≤ 2 * Real.exp (2 * eulerMascheroniConstant) * (1 + δ) := hHB
      calc Real.exp (c.Expo B0) * (E 2 P + epsP P η)
          ≤ Real.exp H * (1 + δ) ^ 6 * ((1 - c₂) / (B 2 K : ℝ) + δ / Real.exp H) :=
            mul_le_mul hexp (add_le_add hE hε) h.le (by positivity)
        _ = (1 + δ) ^ 6 * ((1 - c₂) * (Real.exp H / (B 2 K : ℝ)) + δ) := by
            field_simp
        _ ≤ (1 + δ) ^ 6 * ((1 - c₂) * (2 * Real.exp (2 * eulerMascheroniConstant) * (1 + δ)) + δ) := by
            gcongr
        _ ≤ (1 + δ) ^ 6 * ((1 + δ) * (M + δ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) 6)
            have e : (1 - c₂) * (2 * Real.exp (2 * eulerMascheroniConstant) * (1 + δ)) = M * (1 + δ) := by
              rw [hM]; ring
            have e2 : (1 + δ) * (M + δ) = M * (1 + δ) + δ + δ * δ := by ring
            have : 0 ≤ δ * δ := mul_self_nonneg δ
            rw [e, e2]; linarith
        _ = (1 + δ) ^ 7 * (M + δ) := by ring
        _ ≤ Dc := hδD
  have hXV : 0 ≤ c.Dn.X0 * c.Dn.V c.z := mul_nonneg c.Dn.X0_pos.le (V_nonneg _ _)
  have hMG := c.MG_le hN P
  have hR := Rerr_nonneg c.Dn c.z 2
  calc Dn.S z ≤ c.Dn.X0 * c.Dn.V c.z * (Real.exp (c.Expo B0) * (E 2 P + epsP P η))
        + c.MG P * c.Dn.Rerr c.z 2 := hborne
    _ ≤ c.Dn.X0 * c.Dn.V c.z * Dc + (∑ u ∈ P.support, |P u|) * Real.exp (6 * K) * c.Dn.Rerr c.z 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hY hXV) (mul_le_mul_of_nonneg_right hMG hR)
    _ = Dc * Dn.X0 * Dn.V z + (∑ u ∈ P.support, |P u|) * Real.exp (6 * K) * Dn.Rerr z 2 := by ring

end CribleB
