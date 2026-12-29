import Moments

/-!
# Sélecteur de la dimension k ≥ 3 (Ordre_3_2_N § 3)
f_k = V − 0,51 − V²/10 − C/(10⁴k²) − 2H, V = 3W/k ; G = (2·4^r)⁻¹ Σ_{w ∈ 𝒰} A_w ⋆ f_k.
Partie positive G₊ : V ; partie négative G₋ = G₊ − G.
-/

open Finset Harmonique PolyA Bonf LinA Selecteur

namespace SelK

variable {K : ℕ}

noncomputable def fval (k W C H : ℝ) : ℝ :=
  3 * W / k - 51 / 100 - (3 * W / k) ^ 2 / 10 - C / (10 ^ 4 * k ^ 2) - 2 * H

noncomputable def fP (k : ℝ) (cW cC cH : Fin K → ℝ) : Pol K :=
  (3 / k : ℝ) • lin cW - (51 / 100 : ℝ) • one - (9 / (10 * k ^ 2) : ℝ) • mulL cW (lin cW)
    - (1 / (10 ^ 4 * k ^ 2) : ℝ) • lin cC - (2 : ℝ) • lin cH

noncomputable def VP (k : ℝ) (cW : Fin K → ℝ) : Pol K := (3 / k : ℝ) • lin cW

noncomputable def Dn (r : ℕ) : ℝ := 2 * 4 ^ r

noncomputable def G (IU : Finset (Fin K)) (r : ℕ) (k : ℝ) (cW cC cH : Fin K → ℝ) : Pol K :=
  (1 / Dn r) • ∑ w ∈ piAntidiag IU r, sh w (fP k cW cC cH)
noncomputable def Gp (IU : Finset (Fin K)) (r : ℕ) (k : ℝ) (cW : Fin K → ℝ) : Pol K :=
  (1 / Dn r) • ∑ w ∈ piAntidiag IU r, sh w (VP k cW)
noncomputable def Gm (IU : Finset (Fin K)) (r : ℕ) (k : ℝ) (cW cC cH : Fin K → ℝ) : Pol K :=
  Gp IU r k cW - G IU r k cW cC cH

lemma ev_fP (k : ℝ) (cW cC cH : Fin K → ℝ) (x : Fin K → ℕ) :
    ev (fP k cW cC cH) x = fval k (Lv cW x) (Lv cC x) (Lv cH x) := by
  unfold fP fval
  simp only [ev_sub, ev_smul, ev_mulL, ev_lin, ev_one]; ring

lemma ev_VP (k : ℝ) (cW : Fin K → ℝ) (x : Fin K → ℕ) : ev (VP k cW) x = 3 * Lv cW x / k := by
  unfold VP; rw [ev_smul, ev_lin]; ring

section
variable (IU : Finset (Fin K)) (r : ℕ) (k : ℝ) (cW cC cH : Fin K → ℝ)

lemma ev_G (hWU : ∀ j ∈ IU, cW j = 0) (hHU : ∀ j ∈ IU, cH j = 0)
    (hCU : ∀ j ∈ IU, cC j = 1) (x : Fin K → ℕ) :
    ev (G IU r k cW cC cH) x =
      fval k (Lv cW x) (Lv cC x - r) (Lv cH x) * ((∑ j ∈ IU, x j).choose r : ℝ) / Dn r := by
  unfold G; rw [ev_smul, ev_sum]
  have : ∀ w ∈ piAntidiag IU r, ev (sh w (fP k cW cC cH)) x =
      (A w x : ℝ) * fval k (Lv cW x) (Lv cC x - r) (Lv cH x) := by
    intro w hw
    rw [ev_sh]
    split_ifs with hwx
    · rw [ev_fP, Lv_sub _ _ _ hwx, Lv_sub _ _ _ hwx, Lv_sub _ _ _ hwx,
        sum_w_IU IU r w hw cW hWU, sum_w_IU IU r w hw cH hHU, sum_w_IU1 IU r w hw cC hCU]
      simp
    · rw [A_zero_of_not_le w x hwx]; simp
  rw [sum_congr rfl this, ← sum_mul]
  have hc : ∑ w ∈ piAntidiag IU r, (A w x : ℝ) = ((∑ j ∈ IU, x j).choose r : ℝ) := by
    rw [← ev_cP]; unfold cP; rw [ev_sum]; apply sum_congr rfl; intro w _; rw [ev_single, one_mul]
  rw [hc]; ring

lemma Gpm_nonneg (hk : 0 < k) (hW0 : ∀ j, 0 ≤ cW j) (hC0 : ∀ j, 0 ≤ cC j)
    (hH0 : ∀ j, 0 ≤ cH j) (x : Fin K → ℕ) :
    0 ≤ ev (Gp IU r k cW) x ∧ 0 ≤ ev (Gm IU r k cW cC cH) x := by
  have hLv : ∀ c : Fin K → ℝ, (∀ j, 0 ≤ c j) → ∀ y, 0 ≤ Lv c y :=
    fun c hc y => sum_nonneg (fun j _ => mul_nonneg (hc j) (by positivity))
  have hD : 0 < Dn r := by unfold Dn; positivity
  constructor
  · unfold Gp; rw [ev_smul, ev_sum]
    apply mul_nonneg (by positivity); apply sum_nonneg; intro w _
    rw [ev_sh]; split_ifs
    · rw [ev_VP]; exact mul_nonneg (by positivity) (by have := hLv _ hW0 (x - w); positivity)
    · rfl
  · unfold Gm Gp G; rw [ev_sub, ev_smul, ev_smul, ev_sum, ev_sum, ← mul_sub, ← sum_sub_distrib]
    apply mul_nonneg (by positivity); apply sum_nonneg; intro w _
    rw [ev_sh, ev_sh]; split_ifs
    · rw [ev_VP, ev_fP, ← mul_sub]; apply mul_nonneg (by positivity)
      unfold fval
      have := hLv _ hC0 (x - w); have := hLv _ hH0 (x - w)
      have : 0 ≤ Lv cC (x - w) / (10 ^ 4 * k ^ 2) := by positivity
      nlinarith [sq_nonneg (3 * Lv cW (x - w) / k)]
    · simp

/-- max de V − 0,51 − V²/10 = 1,99. -/
lemma fval_le (W C H : ℝ) : fval k W C H + C / (10 ^ 4 * k ^ 2) + 2 * H ≤ 199 / 100 := by
  unfold fval; nlinarith [sq_nonneg (3 * W / k - 5)]

/-- LEMME 4.2 (dimension k) : G ≤ 1 ; si G(x) > 0, alors N_U ≥ r, W > 0,51, H = 0 et
C − r < 2·10⁴k² (hypothèses k ≥ 3, r ≥ 2·10⁴k²). -/
theorem lemme_4_2 (hk : 3 ≤ k) (hWU : ∀ j ∈ IU, cW j = 0) (hHU : ∀ j ∈ IU, cH j = 0)
    (hCU : ∀ j ∈ IU, cC j = 1) (hW0 : ∀ j, 0 ≤ cW j)
    (hC01 : ∀ j, cC j = 0 ∨ cC j = 1) (hH01 : ∀ j, cH j = 0 ∨ cH j = 1)
    (hr : 2 * 10 ^ 4 * k ^ 2 ≤ r) (x : Fin K → ℕ) :
    ev (G IU r k cW cC cH) x ≤ 1 ∧
    (0 < ev (G IU r k cW cC cH) x → r ≤ ∑ j ∈ IU, x j ∧ 51 / 100 < Lv cW x ∧ Lv cH x = 0 ∧
      Lv cC x - r < 2 * 10 ^ 4 * k ^ 2) := by
  rw [ev_G IU r k cW cC cH hWU hHU hCU x]
  set NU := ∑ j ∈ IU, x j
  set W := Lv cW x; set C := Lv cC x; set H := Lv cH x
  have hk0 : 0 < k := by linarith
  have hD : 0 < Dn r := by unfold Dn; positivity
  have hLv : ∀ c : Fin K → ℝ, (∀ j, 0 ≤ c j) → 0 ≤ Lv c x :=
    fun c hc => sum_nonneg (fun j _ => mul_nonneg (hc j) (by positivity))
  have hW : 0 ≤ W := hLv _ hW0
  have hH : 0 ≤ H := hLv _ (fun j => by rcases hH01 j with h | h <;> rw [h] <;> norm_num)
  have hHnat : ∃ n : ℕ, H = n := by
    refine ⟨∑ j ∈ univ.filter (fun j => cH j = 1), x j, ?_⟩
    simp only [H, Lv]; push_cast
    rw [sum_filter]; apply sum_congr rfl; intro j _
    rcases hH01 j with h | h <;> simp [h]
  have hCNU : (NU : ℝ) ≤ C := by
    simp only [C, NU, Lv]; push_cast
    calc ∑ j ∈ IU, (x j : ℝ) = ∑ j ∈ IU, cC j * x j := by
          apply sum_congr rfl; intro j hj; rw [hCU j hj, one_mul]
      _ ≤ ∑ j, cC j * x j := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun j _ _ => mul_nonneg (by rcases hC01 j with h | h <;> rw [h] <;> norm_num) (by positivity))
  by_cases hpos : 0 < fval k W (C - r) H * (NU.choose r : ℝ) / Dn r
  · have hch : 0 < (NU.choose r : ℝ) := by
      by_contra h; push Not at h
      have : (NU.choose r : ℝ) = 0 := le_antisymm h (by positivity)
      rw [this] at hpos; simp at hpos
    have hrNU : r ≤ NU := by
      by_contra h; push Not at h; rw [Nat.choose_eq_zero_of_lt h] at hch; simp at hch
    have hC' : 0 ≤ C - r := by
      have : (r : ℝ) ≤ NU := by exact_mod_cast hrNU
      linarith
    have hf0 : 0 < fval k W (C - r) H := by
      by_contra h; push Not at h
      have : fval k W (C - r) H * (NU.choose r : ℝ) / Dn r ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hch.le) hD.le
      linarith
    have hle := fval_le k W (C - r) H
    have hCk : 0 ≤ (C - r) / (10 ^ 4 * k ^ 2) := by positivity
    have hH0 : H = 0 := by
      obtain ⟨n, hn⟩ := hHnat
      have : (n : ℝ) < 1 := by rw [← hn]; linarith
      have : n = 0 := by exact_mod_cast (show n < 1 by exact_mod_cast this) |> Nat.lt_one_iff.mp
      rw [hn, this]; simp
    have hCr : C - r < 2 * 10 ^ 4 * k ^ 2 := by
      have h1 : (C - r) / (10 ^ 4 * k ^ 2) < 2 := by linarith
      rw [div_lt_iff₀ (by positivity)] at h1; linarith
    have hW51 : 51 / 100 < W := by
      have hV : 51 / 100 < 3 * W / k := by
        unfold fval at hf0
        nlinarith [sq_nonneg (3 * W / k)]
      have : 3 * W / k * k = 3 * W := by field_simp
      nlinarith
    refine ⟨?_, fun _ => ⟨hrNU, hW51, hH0, hCr⟩⟩
    have hNU2 : NU ≤ 2 * r := by
      have : (NU : ℝ) < 2 * r := by nlinarith
      exact_mod_cast this.le
    have hch4 : (NU.choose r : ℝ) ≤ 4 ^ r := by
      have h1 : NU.choose r ≤ 2 ^ NU := Nat.choose_le_two_pow NU r
      have h2 : 2 ^ NU ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) hNU2
      have : NU.choose r ≤ 4 ^ r := by rw [show 4 ^ r = 2 ^ (2 * r) by rw [pow_mul]; norm_num]; omega
      exact_mod_cast this
    unfold Dn
    rw [div_le_one (by positivity)]
    have hfle : fval k W (C - r) H ≤ 2 := by linarith
    calc fval k W (C - r) H * (NU.choose r : ℝ) ≤ 2 * 4 ^ r :=
          mul_le_mul hfle hch4 hch.le (by norm_num)
      _ = _ := rfl
  · push Not at hpos
    exact ⟨by linarith, fun h => absurd h (not_lt.mpr hpos)⟩

/-- LEMME 5.2 : π(G) = Λ_r π(f), Λ_r = λ_U^r / (r! · 2·4^r). -/
theorem lemme_5_2 (κ : ℝ) :
    E κ (G IU r k cW cC cH) = lamS κ IU ^ r / ((r.factorial : ℝ) * Dn r) * E κ (fP k cW cC cH) ∧
    E κ (Gp IU r k cW) = lamS κ IU ^ r / ((r.factorial : ℝ) * Dn r) * E κ (VP k cW) := by
  have hsum : ∀ P : Pol K, E κ ((1 / Dn r) • ∑ w ∈ piAntidiag IU r, sh w P) =
      lamS κ IU ^ r / ((r.factorial : ℝ) * Dn r) * E κ P := by
    intro P
    rw [E_smul, E_sum]; simp_rw [E_sh]; rw [← sum_mul]
    have : ∑ w ∈ piAntidiag IU r, b κ w = lamS κ IU ^ r / (r.factorial : ℝ) := by
      rw [← E_cP]; unfold cP; rw [E_sum]; apply sum_congr rfl; intro w _; rw [E_single, one_mul]
    rw [this]; field_simp
  exact ⟨hsum _, hsum _⟩

end

/-- π(f_k) en cumulants. -/
lemma E_fP (κ k : ℝ) (cW cC cH : Fin K → ℝ) :
    E κ (fP k cW cC cH) = 3 / k * sm κ cW - 51 / 100
      - 9 / (10 * k ^ 2) * (sm κ cW ^ 2 + sm κ (cW * cW))
      - 1 / (10 ^ 4 * k ^ 2) * sm κ cC - 2 * sm κ cH := by
  unfold fP
  rw [E_sub, E_sub, E_sub, E_sub, E_smul, E_smul, E_smul, E_smul, E_smul, E_lin, E_one, E_prod2,
    E_lin, E_lin]
  simp only [sm]; ring

lemma E_VP (κ k : ℝ) (cW : Fin K → ℝ) : E κ (VP k cW) = 3 / k * sm κ cW := by
  unfold VP; rw [E_smul, E_lin]; rfl

lemma Supp_one (S : Set (Fin K)) : Supp (one (K := K)) S := by
  intro u hu i hi
  unfold one at hu
  have := Finsupp.support_single_subset hu
  rw [mem_singleton] at this; subst this; rfl

lemma Supp_G (IU : Finset (Fin K)) (r : ℕ) (k : ℝ) (cW cC cH : Fin K → ℝ) (S : Set (Fin K))
    (hIU : ∀ j ∈ IU, j ∈ S)
    (hW : ∀ j, j ∉ S → cW j = 0) (hC : ∀ j, j ∉ S → cC j = 0)
    (hH : ∀ j, j ∉ S → cH j = 0) :
    Supp (G IU r k cW cC cH) S ∧ Supp (Gp IU r k cW) S ∧ Supp (Gm IU r k cW cC cH) S := by
  have hw : ∀ w ∈ piAntidiag IU r, ∀ j, j ∉ S → w j = 0 := by
    intro w hw j hj; rw [mem_piAntidiag] at hw
    by_contra h; exact hj (hIU j (hw.2 j h))
  have hf : Supp (fP k cW cC cH) S := by
    unfold fP
    refine Bonf.Supp_sub (Bonf.Supp_sub (Bonf.Supp_sub (Bonf.Supp_sub ?_ ?_) ?_) ?_) ?_
    · exact Bonf.Supp_smul _ (Supp_lin _ _ hW)
    · exact Bonf.Supp_smul _ (Supp_one S)
    · exact Bonf.Supp_smul _ (Supp_mulL _ _ _ hW (Supp_lin _ _ hW))
    · exact Bonf.Supp_smul _ (Supp_lin _ _ hC)
    · exact Bonf.Supp_smul _ (Supp_lin _ _ hH)
  have h1 : Supp (G IU r k cW cC cH) S := by
    unfold G; apply Bonf.Supp_smul; apply Bonf.Supp_sum; intro w hw'
    exact Supp_sh w _ S (hw w hw') hf
  have h2 : Supp (Gp IU r k cW) S := by
    unfold Gp; apply Bonf.Supp_smul; apply Bonf.Supp_sum; intro w hw'
    exact Supp_sh w _ S (hw w hw') (Bonf.Supp_smul _ (Supp_lin _ _ hW))
  exact ⟨h1, h2, Bonf.Supp_sub h2 h1⟩

lemma Wt_one (L : ℕ) : Wt (one (K := K)) L := by
  intro u hu; unfold one at hu
  have := Finsupp.support_single_subset hu
  rw [mem_singleton] at this; subst this; simp [T]

lemma Wt_fP (k : ℝ) (cW cC cH : Fin K → ℝ) (mW mC mH Lf : ℕ)
    (hW : ∀ j, cW j ≠ 0 → (j : ℕ) + 1 ≤ mW)
    (hC : ∀ j, cC j ≠ 0 → (j : ℕ) + 1 ≤ mC) (hH : ∀ j, cH j ≠ 0 → (j : ℕ) + 1 ≤ mH)
    (h2 : 2 * mW ≤ Lf) (h4 : mC ≤ Lf) (h5 : mH ≤ Lf) :
    Wt (fP k cW cC cH) Lf ∧ Wt (VP k cW) Lf := by
  have hV : Wt (VP k cW) Lf := Wt_smul _ (Wt_mono (Wt_lin _ _ hW) (by omega))
  refine ⟨?_, hV⟩
  unfold fP
  refine Wt_sub (Wt_sub (Wt_sub (Wt_sub hV ?_) ?_) ?_) ?_
  · exact Wt_smul _ (Wt_one _)
  · exact Wt_smul _ (Wt_mono (Wt_mulL _ _ _ _ (Wt_lin _ _ hW) hW) (by omega))
  · exact Wt_smul _ (Wt_mono (Wt_lin _ _ hC) h4)
  · exact Wt_smul _ (Wt_mono (Wt_lin _ _ hH) h5)

lemma Wt_G (IU : Finset (Fin K)) (r : ℕ) (k : ℝ) (cW cC cH : Fin K → ℝ) (mU Lf : ℕ)
    (hU : ∀ j ∈ IU, (j : ℕ) + 1 ≤ mU) (hf : Wt (fP k cW cC cH) Lf) (hv : Wt (VP k cW) Lf) :
    Wt (G IU r k cW cC cH) (r * mU + Lf) ∧ Wt (Gp IU r k cW) (r * mU + Lf) ∧
      Wt (Gm IU r k cW cC cH) (r * mU + Lf) := by
  have hTw : ∀ w ∈ piAntidiag IU r, T w ≤ r * mU := by
    intro w hw
    rw [mem_piAntidiag] at hw
    unfold T
    calc ∑ j : Fin K, ((j : ℕ) + 1) * w j = ∑ j ∈ IU, ((j : ℕ) + 1) * w j := by
          rw [← sum_subset (subset_univ IU)]; intro j _ hj
          have : w j = 0 := by by_contra h; exact hj (hw.2 j h)
          simp [this]
      _ ≤ ∑ j ∈ IU, mU * w j := sum_le_sum (fun j hj => Nat.mul_le_mul_right _ (hU j hj))
      _ = r * mU := by rw [← mul_sum, hw.1, mul_comm]
  have hsum : ∀ P : Pol K, Wt P Lf → Wt ((1 / Dn r) • ∑ w ∈ piAntidiag IU r, sh w P) (r * mU + Lf) := by
    intro P hP
    apply Wt_smul; apply Wt_sum; intro w hw
    exact Wt_mono (Wt_sh w hP) (by have := hTw w hw; omega)
  have h1 := hsum _ hf
  have h2 := hsum _ hv
  exact ⟨h1, h2, Wt_sub h2 h1⟩

end SelK

#print axioms SelK.lemme_4_2
#print axioms SelK.lemme_5_2
#print axioms SelK.E_fP
#print axioms SelK.Supp_G
#print axioms SelK.Wt_G
#print axioms SelK.Gpm_nonneg
