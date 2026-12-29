import LinA
import Bonf

/-!
# Le sélecteur et le second marquage (§ 4.3, lemmes 4.2 et 5.2 de PREUVE_DIM2), forme générique
f = (W − 0,51)Z − 0,02(W² + Z³) − 10⁻⁶C − 10⁶H ; G = (N₀ 4^r)⁻¹ Σ_{w ∈ 𝒰} A_w ⋆ f.
Les bandes sont des paramètres (coefficients cW, cZ, cC, cH) ; on les fixe plus tard.
-/

open Finset Harmonique PolyA Bonf LinA

namespace Selecteur

variable {K : ℕ}

noncomputable def fval (W Z C H : ℝ) : ℝ :=
  (W - 51 / 100) * Z - 2 / 100 * (W ^ 2 + Z ^ 3) - C / 10 ^ 6 - 10 ^ 6 * H

noncomputable def fP (cW cZ cC cH : Fin K → ℝ) : Pol K :=
  mulL cZ (lin cW) - (51 / 100 : ℝ) • lin cZ - (2 / 100 : ℝ) • mulL cW (lin cW)
    - (2 / 100 : ℝ) • mulL cZ (mulL cZ (lin cZ)) - (1 / 10 ^ 6 : ℝ) • lin cC - (10 ^ 6 : ℝ) • lin cH

noncomputable def WZ (cW cZ : Fin K → ℝ) : Pol K := mulL cZ (lin cW)

noncomputable def Dn (r : ℕ) : ℝ := 10 ^ 6 * 4 ^ r

noncomputable def G (IU : Finset (Fin K)) (r : ℕ) (cW cZ cC cH : Fin K → ℝ) : Pol K :=
  (1 / Dn r) • ∑ w ∈ piAntidiag IU r, sh w (fP cW cZ cC cH)
noncomputable def Gp (IU : Finset (Fin K)) (r : ℕ) (cW cZ : Fin K → ℝ) : Pol K :=
  (1 / Dn r) • ∑ w ∈ piAntidiag IU r, sh w (WZ cW cZ)
noncomputable def Gm (IU : Finset (Fin K)) (r : ℕ) (cW cZ cC cH : Fin K → ℝ) : Pol K :=
  Gp IU r cW cZ - G IU r cW cZ cC cH

lemma ev_fP (cW cZ cC cH : Fin K → ℝ) (x : Fin K → ℕ) :
    ev (fP cW cZ cC cH) x = fval (Lv cW x) (Lv cZ x) (Lv cC x) (Lv cH x) := by
  unfold fP fval
  simp only [ev_sub, ev_smul, ev_mulL, ev_lin]; ring

lemma ev_WZ (cW cZ : Fin K → ℝ) (x : Fin K → ℕ) : ev (WZ cW cZ) x = Lv cW x * Lv cZ x := by
  unfold WZ; rw [ev_mulL, ev_lin]; ring

lemma A_zero_of_not_le (w x : Fin K → ℕ) (h : ¬ w ≤ x) : A w x = 0 := by
  rw [Pi.le_def] at h; push Not at h; obtain ⟨j, hj⟩ := h
  unfold A; exact prod_eq_zero (mem_univ j) (Nat.choose_eq_zero_of_lt hj)

lemma Lv_sub (c : Fin K → ℝ) (w x : Fin K → ℕ) (hwx : w ≤ x) :
    Lv c (x - w) = Lv c x - ∑ j, c j * w j := by
  unfold Lv; rw [← sum_sub_distrib]; apply sum_congr rfl; intro j _
  simp only [Pi.sub_apply]; rw [Nat.cast_sub (hwx j)]; ring

lemma sum_w_IU (IU : Finset (Fin K)) (r : ℕ) (w : Fin K → ℕ) (hw : w ∈ piAntidiag IU r)
    (c : Fin K → ℝ) (hc : ∀ j ∈ IU, c j = 0) : ∑ j, c j * w j = 0 := by
  rw [mem_piAntidiag] at hw
  apply sum_eq_zero; intro j _
  by_cases h : w j = 0
  · simp [h]
  · simp [hc j (hw.2 j h)]

lemma sum_w_IU1 (IU : Finset (Fin K)) (r : ℕ) (w : Fin K → ℕ) (hw : w ∈ piAntidiag IU r)
    (c : Fin K → ℝ) (hc : ∀ j ∈ IU, c j = 1) : ∑ j, c j * w j = r := by
  rw [mem_piAntidiag] at hw
  rw [← sum_subset (subset_univ IU)]
  · rw [← hw.1]; push_cast; apply sum_congr rfl; intro j hj; rw [hc j hj, one_mul]
  · intro j _ hj; have : w j = 0 := by by_contra h; exact hj (hw.2 j h)
    simp [this]

section
variable (IU : Finset (Fin K)) (r : ℕ) (cW cZ cC cH : Fin K → ℝ)

/-- Valeur ponctuelle de G : G(x) = f₀ · C(N_U, r) / (N₀ 4^r), avec f₀ = f(W, Z, C − r, H). -/
lemma ev_G (hWU : ∀ j ∈ IU, cW j = 0) (hZU : ∀ j ∈ IU, cZ j = 0) (hHU : ∀ j ∈ IU, cH j = 0)
    (hCU : ∀ j ∈ IU, cC j = 1) (x : Fin K → ℕ) :
    ev (G IU r cW cZ cC cH) x =
      fval (Lv cW x) (Lv cZ x) (Lv cC x - r) (Lv cH x) * ((∑ j ∈ IU, x j).choose r : ℝ) / Dn r := by
  unfold G; rw [ev_smul, ev_sum]
  have : ∀ w ∈ piAntidiag IU r, ev (sh w (fP cW cZ cC cH)) x =
      (A w x : ℝ) * fval (Lv cW x) (Lv cZ x) (Lv cC x - r) (Lv cH x) := by
    intro w hw
    rw [ev_sh]
    split_ifs with hwx
    · rw [ev_fP, Lv_sub _ _ _ hwx, Lv_sub _ _ _ hwx, Lv_sub _ _ _ hwx, Lv_sub _ _ _ hwx,
        sum_w_IU IU r w hw cW hWU, sum_w_IU IU r w hw cZ hZU, sum_w_IU IU r w hw cH hHU,
        sum_w_IU1 IU r w hw cC hCU]
      simp
    · rw [A_zero_of_not_le w x hwx]; simp
  rw [sum_congr rfl this, ← sum_mul]
  have hc : ∑ w ∈ piAntidiag IU r, (A w x : ℝ) = ((∑ j ∈ IU, x j).choose r : ℝ) := by
    rw [← ev_cP]; unfold cP; rw [ev_sum]; apply sum_congr rfl; intro w _; rw [ev_single, one_mul]
  rw [hc]; ring

/-- G₊ et G₋ sont ≥ 0 aux points entiers. -/
lemma Gpm_nonneg (hW0 : ∀ j, 0 ≤ cW j) (hZ0 : ∀ j, 0 ≤ cZ j) (hC0 : ∀ j, 0 ≤ cC j)
    (hH0 : ∀ j, 0 ≤ cH j) (x : Fin K → ℕ) :
    0 ≤ ev (Gp IU r cW cZ) x ∧ 0 ≤ ev (Gm IU r cW cZ cC cH) x := by
  have hLv : ∀ c : Fin K → ℝ, (∀ j, 0 ≤ c j) → ∀ y, 0 ≤ Lv c y :=
    fun c hc y => sum_nonneg (fun j _ => mul_nonneg (hc j) (by positivity))
  have hD : 0 < Dn r := by unfold Dn; positivity
  constructor
  · unfold Gp; rw [ev_smul, ev_sum]
    apply mul_nonneg (by positivity); apply sum_nonneg; intro w _
    rw [ev_sh]; split_ifs
    · rw [ev_WZ]; exact mul_nonneg (by positivity) (mul_nonneg (hLv _ hW0 _) (hLv _ hZ0 _))
    · rfl
  · unfold Gm Gp G; rw [ev_sub, ev_smul, ev_smul, ev_sum, ev_sum, ← mul_sub, ← sum_sub_distrib]
    apply mul_nonneg (by positivity); apply sum_nonneg; intro w _
    rw [ev_sh, ev_sh]; split_ifs
    · rw [ev_WZ, ev_fP, ← mul_sub]; apply mul_nonneg (by positivity)
      unfold fval
      have := hLv _ hW0 (x - w); have := hLv _ hZ0 (x - w); have := hLv _ hC0 (x - w)
      have := hLv _ hH0 (x - w)
      nlinarith [pow_two_nonneg (Lv cW (x - w)), pow_nonneg (hLv _ hZ0 (x - w)) 3]
    · simp

/-- Majoration élémentaire : f(W,Z,C,H) < 7,24·10⁵ pour W, Z, C, H ≥ 0. -/
lemma fval_lt (W Z C H : ℝ) (hW : 0 ≤ W) (hZ : 0 ≤ Z) (hC : 0 ≤ C) (hH : 0 ≤ H) :
    fval W Z C H + C / 10 ^ 6 + 10 ^ 6 * H < 724000 := by
  unfold fval
  have h1 : W * Z - 2 / 100 * W ^ 2 ≤ 25 / 2 * Z ^ 2 := by nlinarith [sq_nonneg (W - 25 * Z)]
  have h2 : 25 / 2 * Z ^ 2 - 2 / 100 * Z ^ 3 < 724000 := by
    nlinarith [sq_nonneg (Z - 1250 / 3), mul_nonneg hZ (sq_nonneg (Z - 1250 / 3))]
  nlinarith

/-- LEMME 4.2 (b), (c) : G ≤ 1 partout ; si G(x) > 0, alors N_U ≥ r, W > 0,51, H = 0 et
C − r < 10¹² (hypothèse r ≥ 10¹²). -/
theorem lemme_4_2 (hWU : ∀ j ∈ IU, cW j = 0) (hZU : ∀ j ∈ IU, cZ j = 0) (hHU : ∀ j ∈ IU, cH j = 0)
    (hCU : ∀ j ∈ IU, cC j = 1) (hW0 : ∀ j, 0 ≤ cW j) (hZ0 : ∀ j, 0 ≤ cZ j)
    (hC01 : ∀ j, cC j = 0 ∨ cC j = 1) (hH01 : ∀ j, cH j = 0 ∨ cH j = 1)
    (hr : (10 : ℝ) ^ 12 ≤ r) (x : Fin K → ℕ) :
    ev (G IU r cW cZ cC cH) x ≤ 1 ∧
    (0 < ev (G IU r cW cZ cC cH) x → r ≤ ∑ j ∈ IU, x j ∧ 51 / 100 < Lv cW x ∧ Lv cH x = 0 ∧
      Lv cC x - r < 10 ^ 12) := by
  rw [ev_G IU r cW cZ cC cH hWU hZU hHU hCU x]
  set NU := ∑ j ∈ IU, x j
  set W := Lv cW x; set Z := Lv cZ x; set C := Lv cC x; set H := Lv cH x
  have hD : 0 < Dn r := by unfold Dn; positivity
  have hLv : ∀ c : Fin K → ℝ, (∀ j, 0 ≤ c j) → 0 ≤ Lv c x :=
    fun c hc => sum_nonneg (fun j _ => mul_nonneg (hc j) (by positivity))
  have hW : 0 ≤ W := hLv _ hW0
  have hZ : 0 ≤ Z := hLv _ hZ0
  have hH : 0 ≤ H := hLv _ (fun j => by rcases hH01 j with h | h <;> rw [h] <;> norm_num)
  -- H est un entier
  have hHnat : ∃ n : ℕ, H = n := by
    refine ⟨∑ j ∈ univ.filter (fun j => cH j = 1), x j, ?_⟩
    simp only [H, Lv]; push_cast
    rw [sum_filter]; apply sum_congr rfl; intro j _
    rcases hH01 j with h | h <;> simp [h]
  -- C ≥ N_U
  have hCNU : (NU : ℝ) ≤ C := by
    simp only [C, NU, Lv]; push_cast
    calc ∑ j ∈ IU, (x j : ℝ) = ∑ j ∈ IU, cC j * x j := by
          apply sum_congr rfl; intro j hj; rw [hCU j hj, one_mul]
      _ ≤ ∑ j, cC j * x j := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun j _ _ => mul_nonneg (by rcases hC01 j with h | h <;> rw [h] <;> norm_num) (by positivity))
  by_cases hpos : 0 < fval W Z (C - r) H * (NU.choose r : ℝ) / Dn r
  · have hch : 0 < (NU.choose r : ℝ) := by
      by_contra h; push Not at h
      have : (NU.choose r : ℝ) = 0 := le_antisymm h (by positivity)
      rw [this] at hpos; simp at hpos
    have hrNU : r ≤ NU := by
      by_contra h; push Not at h; rw [Nat.choose_eq_zero_of_lt h] at hch; simp at hch
    have hC' : 0 ≤ C - r := by have : (r : ℝ) ≤ NU := by exact_mod_cast hrNU
                               linarith
    have hf0 : 0 < fval W Z (C - r) H := by
      by_contra h; push Not at h
      have : fval W Z (C - r) H * (NU.choose r : ℝ) / Dn r ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hch.le) hD.le
      linarith
    have hlt := fval_lt W Z (C - r) H hW hZ hC' hH
    have hH0 : H = 0 := by
      obtain ⟨n, hn⟩ := hHnat
      have : (n : ℝ) < 1 := by rw [← hn]; nlinarith
      have : n = 0 := by exact_mod_cast (show n < 1 by exact_mod_cast this) |> Nat.lt_one_iff.mp
      rw [hn, this]; simp
    have hCr : C - r < 10 ^ 12 := by nlinarith
    have hW51 : 51 / 100 < W := by
      unfold fval at hf0
      have hpz : 0 < (W - 51 / 100) * Z := by nlinarith [pow_nonneg hZ 3, sq_nonneg W]
      by_contra h; push Not at h
      nlinarith
    refine ⟨?_, fun _ => ⟨hrNU, hW51, hH0, hCr⟩⟩
    -- N_U < 2r ⇒ C(N_U, r) ≤ 4^r
    have hNU2 : NU ≤ 2 * r := by
      have : (NU : ℝ) - r < r := by linarith
      have : (NU : ℝ) < 2 * r := by linarith
      exact_mod_cast this.le
    have hch4 : (NU.choose r : ℝ) ≤ 4 ^ r := by
      have h1 : NU.choose r ≤ 2 ^ NU := Nat.choose_le_two_pow NU r
      have h2 : 2 ^ NU ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) hNU2
      have : NU.choose r ≤ 4 ^ r := by rw [show 4 ^ r = 2 ^ (2 * r) by rw [pow_mul]; norm_num]; omega
      exact_mod_cast this
    unfold Dn
    rw [div_le_one (by positivity)]
    have hfle : fval W Z (C - r) H ≤ 10 ^ 6 := by nlinarith
    calc fval W Z (C - r) H * (NU.choose r : ℝ) ≤ 10 ^ 6 * 4 ^ r :=
          mul_le_mul hfle hch4 hch.le (by norm_num)
      _ = _ := rfl
  · push Not at hpos
    exact ⟨by linarith, fun h => absurd h (not_lt.mpr hpos)⟩

/-- LEMME 5.2 : π(G) = Λ_r π(f), avec Λ_r = λ_U^r / (r! N₀ 4^r). -/
theorem lemme_5_2 (κ : ℝ) :
    E κ (G IU r cW cZ cC cH) = lamS κ IU ^ r / ((r.factorial : ℝ) * Dn r) * E κ (fP cW cZ cC cH) ∧
    E κ (Gp IU r cW cZ) = lamS κ IU ^ r / ((r.factorial : ℝ) * Dn r) * E κ (WZ cW cZ) := by
  have hsum : ∀ P : Pol K, E κ ((1 / Dn r) • ∑ w ∈ piAntidiag IU r, sh w P) =
      lamS κ IU ^ r / ((r.factorial : ℝ) * Dn r) * E κ P := by
    intro P
    rw [E_smul, E_sum]; simp_rw [E_sh]; rw [← sum_mul]
    have : ∑ w ∈ piAntidiag IU r, b κ w = lamS κ IU ^ r / (r.factorial : ℝ) := by
      rw [← E_cP]; unfold cP; rw [E_sum]; apply sum_congr rfl; intro w _; rw [E_single, one_mul]
    rw [this]; field_simp
  exact ⟨hsum _, hsum _⟩

end

end Selecteur

#print axioms Selecteur.lemme_4_2
#print axioms Selecteur.lemme_5_2
#print axioms Selecteur.Gpm_nonneg
