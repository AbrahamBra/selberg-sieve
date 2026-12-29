import Final

/-!
# Facteur du second marquage en dimension k ≥ 3 (morceau F)

Paramètres : ρ = 10⁻⁶/k, r = 10¹²k², dénominateur r!·(2·4^r).
On montre, pour X ≥ 10²²k³, J ≤ X/(10¹³k²) et X ≤ 2K :
  Λ₀(k) := 1 / (2·(4·10²⁰·k²)^(10¹²k²)) ≤ λ_U^r / (r!·(2·4^r)),  λ_U = lamS k I_U.
Le seuil sur J est compatible avec J = ⌊ηX⌋, η = 10⁻¹⁵/k³ (car 10⁻¹⁵/k³ ≤ 10⁻¹³/k²).
Un seuil de la forme X/10^c avec c indépendant de k est impossible : la bande I_U est au poids
≈ 1/(2r) = 1/(2·10¹²k²), qui tend vers 0 avec k (pour J ≥ hi·X la bande est vide, cf. Marquage52Num).
Aucune grande puissance n'est évaluée.
-/

open Finset

namespace MarquageK

open Classical

variable {K : ℕ}

noncomputable def lo (ρ : ℝ) (r : ℕ) : ℝ := (1 / 2 - 2 * ρ) / r
noncomputable def hi (ρ : ℝ) (r : ℕ) : ℝ := (1 / 2 - 199 * ρ / 100) / r

lemma IU_eq_band (J : ℕ) (X ρ : ℝ) (r : ℕ) :
    (Pont2.IU (K := K) J X ρ r) = (univ : Finset (Fin K)).filter
      (fun j : Fin K => J < (j : ℕ) + 1 ∧ lo ρ r ≤ Pont2.wj X j ∧ Pont2.wj X j ≤ hi ρ r) := rfl

lemma card_eq_band (J : ℕ) (X ρ : ℝ) (r : ℕ) :
    ((Pont2.IU (K := K) J X ρ r).card : ℝ) = Riemann.bandS (K := K) J X (lo ρ r) (hi ρ r) 0 := by
  unfold Riemann.bandS; rw [← IU_eq_band]; simp

lemma lam_ge_card (κ : ℝ) (hκ : 0 ≤ κ) (J : ℕ) (X ρ : ℝ) (r : ℕ) (hX : 0 < X) :
    ((Pont2.IU (K := K) J X ρ r).card : ℝ) * (κ / (hi ρ r * X)) ≤
      Bonf.lamS κ (Pont2.IU (K := K) J X ρ r) := by
  unfold Bonf.lamS
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro j hj
  rw [IU_eq_band, mem_filter] at hj
  obtain ⟨-, -, -, hj⟩ := hj
  unfold Pont2.wj at hj
  rw [div_le_iff₀ hX] at hj
  have hj0 : (0 : ℝ) < (j : ℕ) + 1 := by positivity
  exact div_le_div_of_nonneg_left hκ hj0 hj

/-- Arithmétique : λ ≥ 10⁻⁸, r! ≤ r^r ⇒ 1/(2·(4·10⁸·r)^r) ≤ λ^r/(r!·(2·4^r)). -/
lemma facteur_abstrait (lam : ℝ) (r : ℕ) (hl : 1 / 10 ^ 8 ≤ lam) :
    1 / (2 * (4 * 10 ^ 8 * (r : ℝ)) ^ r) ≤ lam ^ r / ((r.factorial : ℝ) * (2 * 4 ^ r)) := by
  have hfpos : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hf : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst h0; norm_num
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hpos
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h1 : (1 / 10 ^ 8 : ℝ) ^ r ≤ lam ^ r := pow_le_pow_left₀ (by positivity) hl r
  have e : (1 / 10 ^ 8 : ℝ) ^ r * (2 * (4 * 10 ^ 8 * (r : ℝ)) ^ r) = (r : ℝ) ^ r * (2 * 4 ^ r) := by
    rw [mul_pow, mul_pow]
    have : (1 / 10 ^ 8 : ℝ) ^ r * (10 ^ 8) ^ r = 1 := by
      rw [← mul_pow, one_div, inv_mul_cancel₀ (by positivity), one_pow]
    calc (1 / 10 ^ 8 : ℝ) ^ r * (2 * (4 ^ r * (10 ^ 8) ^ r * (r : ℝ) ^ r))
        = ((1 / 10 ^ 8 : ℝ) ^ r * (10 ^ 8) ^ r) * ((r : ℝ) ^ r * (2 * 4 ^ r)) := by ring
      _ = (r : ℝ) ^ r * (2 * 4 ^ r) := by rw [this, one_mul]
  calc (r.factorial : ℝ) * (2 * 4 ^ r) ≤ (r : ℝ) ^ r * (2 * 4 ^ r) :=
        mul_le_mul_of_nonneg_right hf (by positivity)
    _ = (1 / 10 ^ 8 : ℝ) ^ r * (2 * (4 * 10 ^ 8 * (r : ℝ)) ^ r) := e.symm
    _ ≤ lam ^ r * (2 * (4 * 10 ^ 8 * (r : ℝ)) ^ r) := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- Valeurs de la bande pour ρ = 10⁻⁶/k, r = 10¹²k² (t = k réel, t ≥ 3). -/
lemma num_lo_hi (t ρ : ℝ) (r : ℕ) (ht : 3 ≤ t) (hρ : ρ = 1 / 10 ^ 6 / t) (hr : (r : ℝ) = 10 ^ 12 * t ^ 2) :
    hi ρ r - lo ρ r = 1 / (10 ^ 20 * t ^ 3) ∧ 4 / (10 ^ 13 * t ^ 2) ≤ lo ρ r ∧ lo ρ r < hi ρ r ∧
      hi ρ r ≤ 1 / (2 * 10 ^ 12 * t ^ 2) := by
  have ht0 : 0 < t := by linarith
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρs : ρ ≤ 1 / 10 ^ 6 := by
    rw [hρ, div_le_iff₀ ht0]; nlinarith
  have hr0 : (0 : ℝ) < r := by rw [hr]; positivity
  unfold lo hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hr, hρ]; field_simp; ring
  · rw [hr, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos ht0 2]
  · exact div_lt_div_of_pos_right (by linarith) hr0
  · rw [hr, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos ht0 2]

/-- Constante explicite Λ₀(k) = 1/(2·(4·10²⁰·k²)^(10¹²k²)). -/
noncomputable def Lam0 (k : ℕ) : ℝ := 1 / (2 * (4 * 10 ^ 20 * (k : ℝ) ^ 2) ^ (10 ^ 12 * k ^ 2))

lemma Lam0_pos (k : ℕ) (hk : 1 ≤ k) : 0 < Lam0 k := by
  unfold Lam0
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

/-- **Facteur du second marquage, dimension k ≥ 3.** ρ = 10⁻⁶/k, r = 10¹²k²,
X ≥ 10²²k³, J ≤ X/(10¹³k²), X ≤ 2K ⇒ Λ₀(k) ≤ (lamS k I_U)^r / (r!·(2·4^r)). -/
theorem facteur_second_marquage_k (k : ℕ) (hk : 3 ≤ k) (J : ℕ) (X ρ : ℝ) (r : ℕ)
    (hρ : ρ = 1 / 10 ^ 6 / k) (hr : r = 10 ^ 12 * k ^ 2)
    (hX : 10 ^ 22 * (k : ℝ) ^ 3 ≤ X) (hJ : (J : ℝ) ≤ X / (10 ^ 13 * (k : ℝ) ^ 2)) (hK : X ≤ 2 * K) :
    Lam0 k ≤
      Bonf.lamS (k : ℝ) (Pont2.IU (K := K) J X ρ r) ^ r / ((r.factorial : ℝ) * (2 * 4 ^ r)) := by
  set t : ℝ := (k : ℝ) with htdef
  have ht : (3 : ℝ) ≤ t := by simp only [htdef]; exact_mod_cast hk
  have ht0 : 0 < t := by linarith
  have hrR : (r : ℝ) = 10 ^ 12 * t ^ 2 := by rw [hr]; push_cast; ring
  obtain ⟨hd, hlo4, hlohi, hhi⟩ := num_lo_hi t ρ r ht hρ hrR
  have hlo : 0 < lo ρ r := lt_of_lt_of_le (by positivity) hlo4
  have hhi0 : 0 < hi ρ r := hlo.trans hlohi
  have ht3 : 0 < t ^ 3 := by positivity
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hX10 : (10 : ℝ) ≤ X := by
    have : (10 : ℝ) ≤ 10 ^ 22 * t ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 3]
    linarith
  have hJlo : (J : ℝ) < lo ρ r * X := by
    calc (J : ℝ) ≤ X / (10 ^ 13 * t ^ 2) := hJ
      _ < 4 / (10 ^ 13 * t ^ 2) * X := by
          rw [div_mul_eq_mul_div, div_lt_div_iff_of_pos_right (by positivity)]; linarith
      _ ≤ lo ρ r * X := mul_le_mul_of_nonneg_right hlo4 hX0.le
  have hhi1 : hi ρ r ≤ 1 := le_trans hhi (by
    rw [div_le_one (by positivity)]; nlinarith [pow_pos ht0 2])
  have hKb : ⌊hi ρ r * X⌋₊ ≤ K := by
    have h1 : hi ρ r * X ≤ K := by
      have hhi2 : hi ρ r ≤ 1 / 2 := le_trans hhi (by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pow_pos ht0 2])
      calc hi ρ r * X ≤ 1 / 2 * X := mul_le_mul_of_nonneg_right hhi2 hX0.le
        _ ≤ K := by linarith
    exact Nat.floor_le_of_le h1
  have hb := Riemann.bandS_bounds (K := K) J X (lo ρ r) (hi ρ r) 0 (by norm_num) hX10 hlo hlohi
    hhi1 hJlo hKb
  rw [← card_eq_band] at hb
  simp only [zero_add, pow_one, Nat.cast_zero, div_one] at hb
  have hcard : (hi ρ r - lo ρ r) * X - 2 ≤ ((Pont2.IU (K := K) J X ρ r).card : ℝ) := by
    have := (abs_le.mp hb).1
    have : (hi ρ r - lo ρ r) - 2 / X ≤ ((Pont2.IU (K := K) J X ρ r).card : ℝ) / X := by linarith
    rw [le_div_iff₀ hX0, sub_mul, div_mul_cancel₀ _ hX0.ne'] at this
    exact this
  -- λ_U ≥ 10⁻⁸
  have hlam : 1 / 10 ^ 8 ≤ Bonf.lamS t (Pont2.IU (K := K) J X ρ r) := by
    refine le_trans ?_ (lam_ge_card t ht0.le J X ρ r hX0)
    rw [hd] at hcard
    have hpos : 0 ≤ 1 / (10 ^ 20 * t ^ 3) * X - 2 := by
      rw [div_mul_eq_mul_div, one_mul, sub_nonneg, le_div_iff₀ (by positivity)]
      nlinarith
    have hfac : 2 * 10 ^ 12 * t ^ 3 / X ≤ t / (hi ρ r * X) := by
      rw [div_le_div_iff₀ hX0 (by positivity)]
      have : hi ρ r * (2 * 10 ^ 12 * t ^ 2) ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at hhi; linarith
      have e : 2 * 10 ^ 12 * t ^ 3 * (hi ρ r * X) = t * X * (hi ρ r * (2 * 10 ^ 12 * t ^ 2)) := by ring
      rw [e]
      have : 0 ≤ t * X := by positivity
      nlinarith
    calc (1 : ℝ) / 10 ^ 8 ≤ (1 / (10 ^ 20 * t ^ 3) * X - 2) * (2 * 10 ^ 12 * t ^ 3 / X) := by
          have e : (1 / (10 ^ 20 * t ^ 3) * X - 2) * (2 * 10 ^ 12 * t ^ 3 / X) =
              2 / 10 ^ 8 - 4 * 10 ^ 12 * t ^ 3 / X := by field_simp; ring
          rw [e]
          have : 4 * 10 ^ 12 * t ^ 3 / X ≤ 1 / 10 ^ 8 := by
            rw [div_le_div_iff₀ hX0 (by norm_num)]; nlinarith
          linarith
      _ ≤ ((Pont2.IU (K := K) J X ρ r).card : ℝ) * (2 * 10 ^ 12 * t ^ 3 / X) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ ((Pont2.IU (K := K) J X ρ r).card : ℝ) * (t / (hi ρ r * X)) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
  have hfin := facteur_abstrait _ r hlam
  have e : Lam0 k = 1 / (2 * (4 * 10 ^ 8 * (r : ℝ)) ^ r) := by
    unfold Lam0; rw [hrR, ← hr]; congr 3; ring
  rw [e]; exact hfin

/-- Compatibilité avec J = ⌊ηX⌋, η = 10⁻¹⁵/k³ : l'hypothèse sur J est satisfaite. -/
lemma J_compatible (k : ℕ) (hk : 1 ≤ k) (X : ℝ) (hX : 0 ≤ X) :
    ((⌊1 / 10 ^ 15 / (k : ℝ) ^ 3 * X⌋₊ : ℕ) : ℝ) ≤ X / (10 ^ 13 * (k : ℝ) ^ 2) := by
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 ≤ 1 / 10 ^ 15 / (k : ℝ) ^ 3 * X := by positivity
  refine le_trans (Nat.floor_le h0) ?_
  rw [div_div, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := pow_le_pow_right₀ hk0 (by norm_num)
  nlinarith [pow_pos (show (0 : ℝ) < k by linarith) 2]

end MarquageK

#print axioms MarquageK.facteur_abstrait
#print axioms MarquageK.facteur_second_marquage_k
#print axioms MarquageK.Lam0_pos
#print axioms MarquageK.J_compatible
