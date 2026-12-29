import Riemann

/-!
# Facteur du second marquage, valeur numérique (PREUVE_DIM2, § 5.3, inégalité (5.2))

Constantes du § 3 : ρ = 10⁻¹², r = 10¹⁸, N₀ = 10⁶ (dans `Selecteur.Dn r = 10⁶·4^r`).
On montre
  Λ₀ := 1/10^(33 r) ≤ λ_U^r / (r! · N₀ 4^r),   λ_U = lamS 2 I_U = Σ_{j ∈ I_U} 2/(j+1),
sous les hypothèses X ≥ 10⁴⁰, J ≤ X/10¹⁹ (le texte a J = ⌊10⁻²² X⌋) et X ≤ 2K (le texte a K = (1−a)X).

Aucune grande puissance n'est évaluée : r reste une variable soumise à (r : ℝ) = 10¹⁸.

Remarque : l'hypothèse « J < X/100 » NE suffit PAS (voir `faux_si_J_grand`) : la bande I_U est
au poids ≈ 1/(2r) = 5·10⁻¹⁹, il faut que la coupure J soit au-dessous de ce poids.
-/

open Finset

namespace Marquage52Num

open Classical

variable {K : ℕ}

/-- Partie purement arithmétique : λ ≥ 10⁻¹⁴, r ≥ 16, r! ≤ 10^(18 r) ⇒ 10^(−33 r) ≤ λ^r/(r!·10⁶·4^r). -/
lemma facteur_abstrait (lam : ℝ) (r : ℕ) (hl : 1 / 10 ^ 14 ≤ lam) (hr : 16 ≤ r)
    (hf : (r.factorial : ℝ) ≤ (10 : ℝ) ^ (18 * r)) :
    1 / (10 : ℝ) ^ (33 * r) ≤ lam ^ r / ((r.factorial : ℝ) * Selecteur.Dn r) := by
  unfold Selecteur.Dn
  have hfpos : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h1 : (1 / 10 ^ 14 : ℝ) ^ r ≤ lam ^ r := pow_le_pow_left₀ (by positivity) hl r
  have h2 : (10 : ℝ) ^ 6 * 4 ^ r ≤ 10 ^ r := by
    have a : (10 : ℝ) ^ 6 ≤ (5 / 2) ^ 16 := by norm_num
    have b : ((5 : ℝ) / 2) ^ 16 ≤ (5 / 2) ^ r := pow_le_pow_right₀ (by norm_num) hr
    calc (10 : ℝ) ^ 6 * 4 ^ r ≤ (5 / 2) ^ r * 4 ^ r := by
          apply mul_le_mul_of_nonneg_right (a.trans b) (by positivity)
      _ = 10 ^ r := by rw [← mul_pow]; norm_num
  have e : (10 : ℝ) ^ (18 * r) * 10 ^ r = (1 / 10 ^ 14) ^ r * 10 ^ (33 * r) := by
    rw [show 33 * r = 14 * r + (18 * r + r) by ring, pow_add, pow_add, ← mul_assoc]
    have : (1 / (10 : ℝ) ^ 14) ^ r * 10 ^ (14 * r) = 1 := by
      rw [pow_mul, ← mul_pow, one_div, inv_mul_cancel₀ (by positivity), one_pow]
    rw [this, one_mul]
  calc (r.factorial : ℝ) * (10 ^ 6 * 4 ^ r) ≤ 10 ^ (18 * r) * 10 ^ r :=
        mul_le_mul hf h2 (by positivity) (by positivity)
    _ = (1 / 10 ^ 14) ^ r * 10 ^ (33 * r) := e
    _ ≤ lam ^ r * 10 ^ (33 * r) := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- r! ≤ r^r = 10^(18 r) quand r = 10¹⁸ (sans évaluer). -/
lemma fact_le (r : ℕ) (hr : r = 10 ^ 18) : (r.factorial : ℝ) ≤ (10 : ℝ) ^ (18 * r) := by
  have h : r.factorial ≤ r ^ r := Nat.factorial_le_pow r
  have h' : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast h
  calc (r.factorial : ℝ) ≤ (r : ℝ) ^ r := h'
    _ = (10 : ℝ) ^ (18 * r) := by
        rw [pow_mul]; congr 1; rw [hr]; push_cast; ring

/-- Bornes de la bande I_U. -/
noncomputable def lo (ρ : ℝ) (r : ℕ) : ℝ := (1 / 2 - 2 * ρ) / r
noncomputable def hi (ρ : ℝ) (r : ℕ) : ℝ := (1 / 2 - 199 * ρ / 100) / r

lemma IU_eq_band (J : ℕ) (X ρ : ℝ) (r : ℕ) :
    (Pont2.IU (K := K) J X ρ r) = (univ : Finset (Fin K)).filter
      (fun j : Fin K => J < (j : ℕ) + 1 ∧ lo ρ r ≤ Pont2.wj X j ∧ Pont2.wj X j ≤ hi ρ r) := rfl

lemma card_eq_band (J : ℕ) (X ρ : ℝ) (r : ℕ) :
    ((Pont2.IU (K := K) J X ρ r).card : ℝ) = Riemann.bandS (K := K) J X (lo ρ r) (hi ρ r) 0 := by
  unfold Riemann.bandS; rw [← IU_eq_band]; simp

/-- Minoration de λ_U : chaque terme 2/(j+1) ≥ 2/(hi X). -/
lemma lam_ge_card (J : ℕ) (X ρ : ℝ) (r : ℕ) (hX : 0 < X) :
    ((Pont2.IU (K := K) J X ρ r).card : ℝ) * (2 / (hi ρ r * X)) ≤
      Bonf.lamS 2 (Pont2.IU (K := K) J X ρ r) := by
  unfold Bonf.lamS
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro j hj
  rw [IU_eq_band, mem_filter] at hj
  obtain ⟨-, -, -, hj⟩ := hj
  unfold Pont2.wj at hj
  rw [div_le_iff₀ hX] at hj
  have hj0 : (0 : ℝ) < (j : ℕ) + 1 := by positivity
  exact div_le_div_of_nonneg_left (by norm_num) hj0 hj

/-- Valeurs numériques : hi − lo = 10⁻³², 0 < hi ≤ 1/(2·10¹⁸). -/
lemma num_lo_hi (ρ : ℝ) (r : ℕ) (hρ : ρ = 1 / 10 ^ 12) (hr : (r : ℝ) = 10 ^ 18) :
    hi ρ r - lo ρ r = 1 / 10 ^ 32 ∧ 0 < lo ρ r ∧ lo ρ r < hi ρ r ∧ hi ρ r ≤ 1 / (2 * 10 ^ 18) ∧
      1 / 10 ^ 19 < lo ρ r := by
  unfold lo hi; rw [hρ, hr]; norm_num

/-- **Inégalité (5.2) de PREUVE_DIM2 (§ 5.3).** Avec ρ = 10⁻¹², r = 10¹⁸, X ≥ 10⁴⁰,
J ≤ X/10¹⁹ et X ≤ 2K : 10^(−33 r) ≤ λ_U^r / (r!·10⁶·4^r). -/
theorem facteur_second_marquage (J : ℕ) (X ρ : ℝ) (r : ℕ) (hρ : ρ = 1 / 10 ^ 12)
    (hr : r = 10 ^ 18) (hX : 10 ^ 40 ≤ X) (hJ : (J : ℝ) ≤ X / 10 ^ 19) (hK : X ≤ 2 * K) :
    1 / (10 : ℝ) ^ (33 * r) ≤
      Bonf.lamS 2 (Pont2.IU (K := K) J X ρ r) ^ r / ((r.factorial : ℝ) * Selecteur.Dn r) := by
  have hrR : (r : ℝ) = 10 ^ 18 := by rw [hr]; push_cast; ring
  obtain ⟨hd, hlo, hlohi, hhi, hlo19⟩ := num_lo_hi ρ r hρ hrR
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hX10 : (10 : ℝ) ≤ X := le_trans (by norm_num) hX
  have hhi0 : 0 < hi ρ r := hlo.trans hlohi
  -- hypothèses de bandS_bounds
  have hJlo : (J : ℝ) < lo ρ r * X := by
    calc (J : ℝ) ≤ X / 10 ^ 19 := hJ
      _ = 1 / 10 ^ 19 * X := by ring
      _ < lo ρ r * X := mul_lt_mul_of_pos_right hlo19 hX0
  have hKb : ⌊hi ρ r * X⌋₊ ≤ K := by
    have h1 : hi ρ r * X ≤ K := by
      calc hi ρ r * X ≤ 1 / (2 * 10 ^ 18) * X := mul_le_mul_of_nonneg_right hhi hX0.le
        _ ≤ X / 2 := by
            rw [div_mul_eq_mul_div, one_mul]
            exact div_le_div_of_nonneg_left hX0.le (by norm_num) (by norm_num)
        _ ≤ K := by linarith
    exact Nat.floor_le_of_le h1
  have hb := Riemann.bandS_bounds (K := K) J X (lo ρ r) (hi ρ r) 0 (by norm_num) hX10 hlo hlohi
    (by linarith [hhi, show (1 : ℝ) / (2 * 10 ^ 18) ≤ 1 by norm_num]) hJlo hKb
  rw [← card_eq_band] at hb
  simp only [zero_add, pow_one, Nat.cast_zero, div_one] at hb
  -- card ≥ (hi − lo) X − 2
  have hcard : (hi ρ r - lo ρ r) * X - 2 ≤ ((Pont2.IU (K := K) J X ρ r).card : ℝ) := by
    have := (abs_le.mp hb).1
    have h2 : ((Pont2.IU (K := K) J X ρ r).card : ℝ) / X - (hi ρ r - lo ρ r) ≥ -(2 / X) := by
      linarith
    have : (hi ρ r - lo ρ r) - 2 / X ≤ ((Pont2.IU (K := K) J X ρ r).card : ℝ) / X := by linarith
    rw [le_div_iff₀ hX0, sub_mul, div_mul_cancel₀ _ hX0.ne'] at this
    exact this
  -- λ_U ≥ 10⁻¹⁴
  have hlam : 1 / 10 ^ 14 ≤ Bonf.lamS 2 (Pont2.IU (K := K) J X ρ r) := by
    refine le_trans ?_ (lam_ge_card J X ρ r hX0)
    rw [hd] at hcard
    have hpos : 0 ≤ 1 / 10 ^ 32 * X - 2 := by
      have : (10 : ℝ) ^ 40 / 10 ^ 32 ≤ X / 10 ^ 32 := div_le_div_of_nonneg_right hX (by norm_num)
      norm_num at this ⊢; linarith
    have hfac : 2 * (2 * 10 ^ 18) / X ≤ 2 / (hi ρ r * X) := by
      rw [div_le_div_iff₀ hX0 (by positivity)]
      have : hi ρ r * (2 * 10 ^ 18) ≤ 1 := by
        rw [le_div_iff₀ (by norm_num)] at hhi; linarith
      nlinarith
    calc (1 : ℝ) / 10 ^ 14 ≤ (1 / 10 ^ 32 * X - 2) * (2 * (2 * 10 ^ 18) / X) := by
          rw [mul_div_assoc', le_div_iff₀ hX0]
          have : (10 : ℝ) ^ 40 ≤ X := hX
          nlinarith
      _ ≤ ((Pont2.IU (K := K) J X ρ r).card : ℝ) * (2 * (2 * 10 ^ 18) / X) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ ((Pont2.IU (K := K) J X ρ r).card : ℝ) * (2 / (hi ρ r * X)) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
  exact facteur_abstrait _ r hlam (by rw [hr]; norm_num) (fact_le r hr)

/-- **L'hypothèse « J < X/100 » ne suffit pas.** Si J ≥ hi·X (par exemple J = X/10¹⁸), la bande
I_U est vide, λ_U = 0 et le membre de droite vaut 0 < 10^(−33 r). -/
theorem faux_si_J_grand (J : ℕ) (X ρ : ℝ) (r : ℕ) (hr0 : 0 < r) (hX0 : 0 < X) (hJ : hi ρ r * X ≤ J) :
    Bonf.lamS 2 (Pont2.IU (K := K) J X ρ r) ^ r / ((r.factorial : ℝ) * Selecteur.Dn r) = 0 ∧
      (0 : ℝ) < 1 / (10 : ℝ) ^ (33 * r) := by
  have hX : ∀ j : Fin K, j ∉ Pont2.IU (K := K) J X ρ r := by
    intro j hj
    rw [IU_eq_band, mem_filter] at hj
    obtain ⟨-, hJj, -, hw⟩ := hj
    unfold Pont2.wj at hw
    rw [div_le_iff₀ hX0] at hw
    have : ((J : ℕ) : ℝ) < ((j : ℕ) : ℝ) + 1 := by exact_mod_cast hJj
    linarith
  refine ⟨?_, by positivity⟩
  have : Pont2.IU (K := K) J X ρ r = ∅ := Finset.eq_empty_iff_forall_notMem.mpr hX
  rw [this]; unfold Bonf.lamS; simp [zero_pow hr0.ne']

/-- Contre-exemple explicite à l'énoncé avec « J < X/100 » : ρ = 10⁻¹², r = 10¹⁸, X = 10⁴⁰,
J = 10³⁷ (< X/100), K = 10⁴⁰ (≥ X/2) ; le membre de droite est 0 < 10^(−33 r). -/
theorem contre_exemple_J_centieme (r : ℕ) (hr : r = 10 ^ 18) :
    ((10 ^ 37 : ℕ) : ℝ) < (10 : ℝ) ^ 40 / 100 ∧
    Bonf.lamS 2 (Pont2.IU (K := 10 ^ 40) (10 ^ 37) ((10 : ℝ) ^ 40) (1 / 10 ^ 12) r) ^ r /
        ((r.factorial : ℝ) * Selecteur.Dn r) < 1 / (10 : ℝ) ^ (33 * r) := by
  have hrR : (r : ℝ) = 10 ^ 18 := by rw [hr]; push_cast; ring
  obtain ⟨-, -, -, hhi, -⟩ := num_lo_hi (1 / 10 ^ 12) r rfl hrR
  have hJ : hi (1 / 10 ^ 12) r * (10 : ℝ) ^ 40 ≤ ((10 ^ 37 : ℕ) : ℝ) := by
    calc hi (1 / 10 ^ 12) r * (10 : ℝ) ^ 40 ≤ 1 / (2 * 10 ^ 18) * 10 ^ 40 :=
          mul_le_mul_of_nonneg_right hhi (by positivity)
      _ ≤ ((10 ^ 37 : ℕ) : ℝ) := by push_cast; norm_num
  obtain ⟨h0, hpos⟩ := faux_si_J_grand (K := 10 ^ 40) (10 ^ 37) ((10 : ℝ) ^ 40) (1 / 10 ^ 12) r
    (by rw [hr]; positivity) (by positivity) hJ
  refine ⟨by push_cast; norm_num, ?_⟩
  rw [h0]; exact hpos

end Marquage52Num

#print axioms Marquage52Num.facteur_abstrait
#print axioms Marquage52Num.facteur_second_marquage
#print axioms Marquage52Num.faux_si_J_grand
#print axioms Marquage52Num.contre_exemple_J_centieme
