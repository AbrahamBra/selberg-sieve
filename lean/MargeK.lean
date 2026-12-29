import Marge
import SelecteurK

/-! # Marge du sélecteur f_k (Ordre_3_2_N § 3) : π_k(f_k) ≥ 0,11 -/

open Finset Real Harmonique PolyA LinA Selecteur Pont2 Riemann Marge

namespace MargeK

open Classical

variable {K : ℕ}

lemma sm_scale (k : ℝ) (c : Fin K → ℝ) : sm k c = k / 2 * sm 2 c := by
  unfold sm lamv; rw [mul_sum]; apply sum_congr rfl; intro j _; field_simp

/-- **Marge** pour f_k, k ≥ 3. -/
theorem marge (k : ℝ) (hk : 3 ≤ k) (J : ℕ) (X ρ : ℝ) (hXk : 10 ^ 15 * k ≤ X) (hρ0 : 0 < ρ)
    (hρ : k * ρ ≤ 1 / 10 ^ 6)
    (hJ1 : 1 ≤ J) (hJ : (J : ℝ) < X / 100) (hK : 6 / 10 * X ≤ K)
    (hlog : log (X / (2 * J)) ≤ 40 * k) :
    11 / 100 ≤ E k (SelK.fP k (cW (K := K) J X) (cC (K := K) J X) (cH (K := K) J X ρ)) ∧
    E k (SelK.VP k (cW (K := K) J X)) ≤ 1 ∧
    0 ≤ E k (SelK.VP k (cW (K := K) J X)) -
      E k (SelK.fP k (cW (K := K) J X) (cC (K := K) J X) (cH (K := K) J X ρ)) := by
  have hk0 : 0 < k := by linarith
  have hX : (10 : ℝ) ^ 15 ≤ X := by nlinarith
  have hX10 : (10 : ℝ) ≤ X := le_trans (by norm_num) hX
  have hX0 : 0 < X := by linarith
  have hJ' : (J : ℝ) < 1 / 100 * X := by linarith
  have hρ1 : ρ ≤ 1 / 10 ^ 6 := by nlinarith
  have m1W := mom (K := K) J X (1 / 100) (24 / 100) 0 (by norm_num) hX10 (by norm_num) (by norm_num) (by norm_num) hJ' (by linarith)
  have m2W := mom (K := K) J X (1 / 100) (24 / 100) 1 (by norm_num) hX10 (by norm_num) (by norm_num) (by norm_num) hJ' (by linarith)
  rw [← sm_band J X _ _ _ hX0] at m1W m2W
  rw [← cW_eq] at m1W; rw [← cWW_eq] at m2W
  norm_num at m1W m2W
  rw [abs_le] at m1W m2W
  have hδ : 4 / X ≤ 4 / 10 ^ 15 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hX
  rw [SelK.E_fP, SelK.E_VP, sm_scale k (cW J X), sm_scale k (cW J X * cW J X), sm_scale k (cC J X),
    sm_scale k (cH J X ρ)]
  set s1 := sm 2 (cW (K := K) J X)
  set s2 := sm 2 (cW (K := K) J X * cW J X)
  have hC := sm_cC_le (K := K) J X hX0 hJ1 (by linarith)
  have hH := sm_cH_le (K := K) J X ρ hX10 hρ0 (by linarith) (by linarith) (by nlinarith)
  have hC0 : 0 ≤ sm 2 (cC (K := K) J X) := by
    unfold sm cC; apply sum_nonneg; intro j _; unfold lamv; split_ifs <;> positivity
  have hH0 : 0 ≤ sm 2 (cH (K := K) J X ρ) := by
    unfold sm cH; apply sum_nonneg; intro j _; unfold lamv; split_ifs <;> positivity
  have a1 : 46 / 100 - 4 / 10 ^ 15 ≤ s1 := by linarith [m1W.1]
  have a2 : s1 ≤ 46 / 100 + 4 / 10 ^ 15 := by linarith [m1W.2]
  have d1 : 0 ≤ s2 := by linarith [m2W.1]
  have d2 : s2 ≤ 575 / 10000 + 4 / 10 ^ 15 := by linarith [m2W.2]
  -- termes normalisés
  have t1 : 3 / k * (k / 2 * s1) = 3 / 2 * s1 := by field_simp
  have t2 : 9 / (10 * k ^ 2) * ((k / 2 * s1) ^ 2 + k / 2 * s2) = 9 / 40 * s1 ^ 2 + 9 / 20 * s2 / k := by
    field_simp; try ring
  have t3 : 1 / (10 ^ 4 * k ^ 2) * (k / 2 * sm 2 (cC (K := K) J X)) =
      sm 2 (cC (K := K) J X) / (2 * 10 ^ 4 * k) := by field_simp; try ring
  have t4 : 2 * (k / 2 * sm 2 (cH (K := K) J X ρ)) = k * sm 2 (cH (K := K) J X ρ) := by ring
  rw [t1, t2, t3, t4]
  have hs2k : 9 / 20 * s2 / k ≤ 9 / 20 * (575 / 10000 + 4 / 10 ^ 15) / 3 := by
    rw [div_le_div_iff₀ hk0 (by norm_num)]; nlinarith
  have hCk : sm 2 (cC (K := K) J X) / (2 * 10 ^ 4 * k) ≤ 40 / 10 ^ 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hHk : k * sm 2 (cH (K := K) J X ρ) ≤ 4 * (1 / 10 ^ 6) + 8 / 10 ^ 15 := by
    have : k * sm 2 (cH (K := K) J X ρ) ≤ k * (4 * (ρ + 2 / X)) := mul_le_mul_of_nonneg_left hH hk0.le
    have h2X : k * (2 / X) ≤ 2 / 10 ^ 15 := by
      rw [mul_div_assoc', div_le_div_iff₀ hX0 (by norm_num)]; nlinarith
    nlinarith
  have hs2k0 : 0 ≤ 9 / 20 * s2 / k := by positivity
  have hCk0 : 0 ≤ sm 2 (cC (K := K) J X) / (2 * 10 ^ 4 * k) := by positivity
  have hHk0 : 0 ≤ k * sm 2 (cH (K := K) J X ρ) := mul_nonneg hk0.le hH0
  have p2 : s1 ^ 2 ≤ (46 / 100 + 4 / 10 ^ 15) ^ 2 := pow_le_pow_left₀ (by linarith) a2 2
  refine ⟨?_, ?_, ?_⟩
  · -- k * 8/10^15 : k est borné par ρ ? on utilise k ρ ≤ 10⁻⁶ et ρ > 0 seulement pour H ; ici k ≤ ?
    norm_num at p2 a1 hs2k hCk hHk ⊢
    linarith
  · nlinarith
  · nlinarith [sq_nonneg s1]

end MargeK

#print axioms MargeK.marge
