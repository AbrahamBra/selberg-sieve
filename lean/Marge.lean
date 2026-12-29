import Riemann
import Moments

/-! # La marge (PREUVE_DIM2 § 5.4) : π(f) ≥ 0,00395 pour le sélecteur concret -/

open Finset Real Harmonique PolyA LinA Selecteur Pont2 Riemann

namespace Marge

open Classical

variable {K : ℕ}

lemma sm_band (J : ℕ) (X lo hi : ℝ) (k : ℕ) (hX : 0 < X) :
    sm 2 (fun j : Fin K => if J < (j : ℕ) + 1 ∧ lo ≤ wj X j ∧ wj X j ≤ hi then wj X j ^ (k + 1) else 0) =
      2 * bandS (K := K) J X lo hi k / X ^ (k + 1) := by
  unfold sm bandS
  rw [mul_sum, sum_div, sum_filter]
  apply sum_congr rfl; intro j _
  simp only
  split_ifs with h
  swap; · simp
  unfold wj lamv; push_cast
  have : ((j : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  rw [div_pow, pow_succ]; field_simp

lemma cW_eq (J : ℕ) (X : ℝ) : cW (K := K) J X =
    fun j : Fin K => if J < (j : ℕ) + 1 ∧ 1 / 100 ≤ wj X j ∧ wj X j ≤ 24 / 100 then wj X j ^ (0 + 1) else 0 := by
  funext j; unfold cW; simp

lemma cZ_eq (J : ℕ) (X : ℝ) : cZ (K := K) J X =
    fun j : Fin K => if J < (j : ℕ) + 1 ∧ 1 / 100 ≤ wj X j ∧ wj X j ≤ 16 / 100 then wj X j ^ (0 + 1) else 0 := by
  funext j; unfold cZ; simp

lemma cWW_eq (J : ℕ) (X : ℝ) : cW (K := K) J X * cW J X =
    fun j : Fin K => if J < (j : ℕ) + 1 ∧ 1 / 100 ≤ wj X j ∧ wj X j ≤ 24 / 100 then wj X j ^ (1 + 1) else 0 := by
  funext j; unfold cW; simp only [Pi.mul_apply]; split_ifs <;> ring

lemma cZW_eq (J : ℕ) (X : ℝ) : cZ (K := K) J X * cW J X =
    fun j : Fin K => if J < (j : ℕ) + 1 ∧ 1 / 100 ≤ wj X j ∧ wj X j ≤ 16 / 100 then wj X j ^ (1 + 1) else 0 := by
  funext j; unfold cZ cW; simp only [Pi.mul_apply]
  split_ifs with h1 h2 h2 <;> try ring
  exfalso; exact h2 ⟨h1.1, h1.2.1, by linarith [h1.2.2]⟩

lemma cZZ_eq (J : ℕ) (X : ℝ) : cZ (K := K) J X * cZ J X = cZ J X * cW J X := by
  funext j; unfold cZ cW; simp only [Pi.mul_apply]
  split_ifs with h1 h2 <;> try ring
  exfalso; exact h2 ⟨h1.1, h1.2.1, by linarith [h1.2.2]⟩

lemma cZZZ_eq (J : ℕ) (X : ℝ) : cZ (K := K) J X * cZ J X * cZ J X =
    fun j : Fin K => if J < (j : ℕ) + 1 ∧ 1 / 100 ≤ wj X j ∧ wj X j ≤ 16 / 100 then wj X j ^ (2 + 1) else 0 := by
  funext j; unfold cZ; simp only [Pi.mul_apply]; split_ifs <;> ring

/-- Encadrement d'un moment de bande : 2 bandS_k / X^{k+1} = 2 (hi^{k+1} − lo^{k+1})/(k+1) ± 4/X. -/
lemma mom (J : ℕ) (X lo hi : ℝ) (k : ℕ) (hk : k ≤ 2) (hX : 10 ≤ X) (hlo : 0 < lo)
    (hlohi : lo < hi) (hhi : hi ≤ 1) (hJ : (J : ℝ) < lo * X) (hK : hi * X ≤ K) :
    |2 * bandS (K := K) J X lo hi k / X ^ (k + 1) - 2 * ((hi ^ (k + 1) - lo ^ (k + 1)) / (k + 1))| ≤ 4 / X := by
  have hK' : ⌊hi * X⌋₊ ≤ K := by
    have := Nat.floor_le_floor hK; simpa using this
  have := bandS_bounds J X lo hi k hk hX hlo hlohi hhi hJ hK'
  rw [mul_div_assoc, ← mul_sub, abs_mul, abs_two]
  have : (4 : ℝ) / X = 2 * (2 / X) := by ring
  rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)

lemma sm_cC_le (J : ℕ) (X : ℝ) (hX : 0 < X) (hJ1 : 1 ≤ J) (hJX : (J : ℝ) ≤ X / 2) :
    sm 2 (cC (K := K) J X) ≤ 2 * log (X / (2 * J)) := by
  unfold sm cC
  set F := (univ : Finset (Fin K)).filter (fun j : Fin K => J < (j : ℕ) + 1 ∧ wj X j < 1 / 2)
  have e : ∑ j : Fin K, (if J < (j : ℕ) + 1 ∧ wj X j < 1 / 2 then (1 : ℝ) else 0) * lamv 2 j =
      ∑ j ∈ F, (2 : ℝ) / (((j : ℕ) + 1 : ℕ) : ℝ) := by
    rw [sum_filter]; apply sum_congr rfl; intro j _; unfold lamv; split_ifs <;> push_cast <;> ring
  rw [e]
  set b := ⌊X / 2⌋₊
  have hJb : J ≤ b := Nat.le_floor hJX
  have hinj : Set.InjOn (fun j : Fin K => (j : ℕ) + 1) F := by
    intro j _ j' _ h; exact Fin.ext (by simpa using h)
  rw [← sum_image (f := fun l : ℕ => (2 : ℝ) / (l : ℝ)) hinj]
  have hsub : F.image (fun j : Fin K => (j : ℕ) + 1) ⊆ Ioc J b := by
    intro l hl; rw [mem_image] at hl; obtain ⟨j, hj, rfl⟩ := hl
    rw [mem_filter] at hj; obtain ⟨-, h1, h2⟩ := hj
    rw [mem_Ioc]; refine ⟨h1, Nat.le_floor ?_⟩
    unfold wj at h2; rw [div_lt_iff₀ hX] at h2; push_cast; linarith
  calc ∑ l ∈ F.image (fun j : Fin K => (j : ℕ) + 1), (2 : ℝ) / l ≤ ∑ l ∈ Ioc J b, (2 : ℝ) / l :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = 2 * ∑ l ∈ Ioc J b, (1 : ℝ) / l := by rw [mul_sum]; apply sum_congr rfl; intro l _; ring
    _ ≤ 2 * log ((b : ℝ) / J) := by
        have := Densite.harm_log J b hJ1 hJb; linarith
    _ ≤ 2 * log (X / (2 * J)) := by
        have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
        have hb0 : (0 : ℝ) < b := by
          have : (1 : ℝ) ≤ b := by exact_mod_cast (le_trans hJ1 hJb)
          linarith
        have : (b : ℝ) / J ≤ X / (2 * J) := by
          rw [div_le_div_iff₀ hJ0 (by positivity)]
          have := Nat.floor_le (a := X / 2) (by positivity)
          nlinarith
        have := log_le_log (by positivity) this
        linarith

lemma sm_cH_le (J : ℕ) (X ρ : ℝ) (hX : 10 ≤ X) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2)
    (hJ : (J : ℝ) < 1 / 2 * X) (hK : (1 / 2 + ρ) * X ≤ K) :
    sm 2 (cH (K := K) J X ρ) ≤ 4 * (ρ + 2 / X) := by
  have hX0 : 0 < X := by linarith
  have hK' : ⌊(1 / 2 + ρ) * X⌋₊ ≤ K := by have := Nat.floor_le_floor hK; simpa using this
  have hb := bandS_bounds (K := K) J X (1 / 2) (1 / 2 + ρ) 0 (by norm_num) hX (by norm_num) (by linarith)
    (by linarith) hJ hK'
  rw [abs_le] at hb
  have hcount : bandS (K := K) J X (1 / 2) (1 / 2 + ρ) 0 / X ≤ ρ + 2 / X := by
    norm_num at hb ⊢; linarith [hb.2]
  unfold sm cH
  have e : ∑ j : Fin K, (if J < (j : ℕ) + 1 ∧ 1 / 2 ≤ wj X j ∧ wj X j ≤ 1 / 2 + ρ then (1 : ℝ) else 0) * lamv 2 j ≤
      ∑ j : Fin K, (if J < (j : ℕ) + 1 ∧ 1 / 2 ≤ wj X j ∧ wj X j ≤ 1 / 2 + ρ then (4 / X : ℝ) else 0) := by
    apply sum_le_sum; intro j _; split_ifs with h
    · unfold lamv; rw [one_mul]
      have h1 := h.2.1; unfold wj at h1; rw [le_div_iff₀ hX0] at h1
      rw [div_le_div_iff₀ (by positivity) hX0]; nlinarith
    · simp
  have e2 : ∑ j : Fin K, (if J < (j : ℕ) + 1 ∧ 1 / 2 ≤ wj X j ∧ wj X j ≤ 1 / 2 + ρ then (4 / X : ℝ) else 0) =
      4 * (bandS (K := K) J X (1 / 2) (1 / 2 + ρ) 0 / X) := by
    rw [← sum_filter]; unfold bandS; rw [sum_const]; simp; ring
  rw [e2] at e; linarith

/-- **Marge (5.3)** et bornes associées pour le sélecteur concret. -/
theorem marge (J : ℕ) (X ρ : ℝ) (hX : 10 ^ 15 ≤ X) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 10 ^ 12)
    (hJ1 : 1 ≤ J) (hJ : (J : ℝ) < X / 100) (hK : 6 / 10 * X ≤ K)
    (hlog : 2 * log (X / (2 * J)) ≤ 102) :
    3950 / 10 ^ 6 ≤ E 2 (fP (cW (K := K) J X) (cZ (K := K) J X) (cC (K := K) J X) (cH (K := K) J X ρ)) ∧
    E 2 (WZ (cW (K := K) J X) (cZ (K := K) J X)) ≤ 1 / 5 ∧
    0 ≤ E 2 (WZ (cW (K := K) J X) (cZ (K := K) J X)) -
      E 2 (fP (cW (K := K) J X) (cZ (K := K) J X) (cC (K := K) J X) (cH (K := K) J X ρ)) := by
  have hX10 : (10 : ℝ) ≤ X := le_trans (by norm_num) hX
  have hX0 : 0 < X := by linarith
  have hJ' : (J : ℝ) < 1 / 100 * X := by linarith
  have m1W := mom (K := K) J X (1 / 100) (24 / 100) 0 (by norm_num) hX10 (by norm_num) (by norm_num) (by norm_num) hJ' (by linarith)
  have m2W := mom (K := K) J X (1 / 100) (24 / 100) 1 (by norm_num) hX10 (by norm_num) (by norm_num) (by norm_num) hJ' (by linarith)
  have m1Z := mom (K := K) J X (1 / 100) (16 / 100) 0 (by norm_num) hX10 (by norm_num) (by norm_num) (by norm_num) hJ' (by linarith)
  have m2Z := mom (K := K) J X (1 / 100) (16 / 100) 1 (by norm_num) hX10 (by norm_num) (by norm_num) (by norm_num) hJ' (by linarith)
  have m3Z := mom (K := K) J X (1 / 100) (16 / 100) 2 (by norm_num) hX10 (by norm_num) (by norm_num) (by norm_num) hJ' (by linarith)
  rw [← sm_band J X _ _ _ hX0] at m1W m2W m1Z m2Z m3Z
  rw [← cW_eq] at m1W; rw [← cWW_eq] at m2W; rw [← cZ_eq] at m1Z; rw [← cZW_eq] at m2Z; rw [← cZZZ_eq] at m3Z
  have hδ : 4 / X ≤ 4 / 10 ^ 15 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hX
  set δ := 4 / X
  have hδ0 : 0 ≤ δ := by positivity
  norm_num at m1W m2W m1Z m2Z m3Z
  rw [abs_le] at m1W m2W m1Z m2Z m3Z
  rw [E_fP, E_WZ, show sm 2 (cZ (K := K) J X * cZ J X) = sm 2 (cZ J X * cW J X) by rw [cZZ_eq]]
  set s1W := sm 2 (cW (K := K) J X)
  set s2W := sm 2 (cW (K := K) J X * cW J X)
  set s1Z := sm 2 (cZ (K := K) J X)
  set s2Z := sm 2 (cZ (K := K) J X * cW J X)
  set s3Z := sm 2 (cZ (K := K) J X * cZ J X * cZ J X)
  have hC := sm_cC_le (K := K) J X hX0 hJ1 (by linarith)
  have hH := sm_cH_le (K := K) J X ρ hX10 hρ0 (by linarith [show (1 : ℝ) / 10 ^ 12 ≤ 1 / 2 by norm_num])
    (by linarith) (by nlinarith [show ρ ≤ 1 / 10 by linarith [show (1 : ℝ) / 10 ^ 12 ≤ 1 / 10 by norm_num]])
  have hC0 : 0 ≤ sm 2 (cC (K := K) J X) := by
    unfold sm cC; apply sum_nonneg; intro j _; unfold lamv; split_ifs <;> positivity
  have hH0 : 0 ≤ sm 2 (cH (K := K) J X ρ) := by
    unfold sm cH; apply sum_nonneg; intro j _; unfold lamv; split_ifs <;> positivity
  have h2X : 2 / X ≤ 2 / 10 ^ 15 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hX
  refine ⟨?_, ?_, ?_⟩
  · -- borne inférieure de la marge
    have a1 : 46 / 100 - 4 / 10 ^ 15 ≤ s1W := by linarith [m1W.1]
    have a2 : s1W ≤ 46 / 100 + 4 / 10 ^ 15 := by linarith [m1W.2]
    have b2 : s1Z ≤ 3 / 10 + 4 / 10 ^ 15 := by linarith [m1Z.2]
    have b1 : 3 / 10 - 4 / 10 ^ 15 ≤ s1Z := by linarith [m1Z.1]
    have c1 : 255 / 10000 - 4 / 10 ^ 15 ≤ s2Z := by linarith [m2Z.1]
    have c2 : s2Z ≤ 255 / 10000 + 4 / 10 ^ 15 := by linarith [m2Z.2]
    have d2 : s2W ≤ 575 / 10000 + 4 / 10 ^ 15 := by linarith [m2W.2]
    have e2 : s3Z ≤ 273 / 100000 + 4 / 10 ^ 15 := by linarith [m3Z.2]
    have p1 : s1Z * (51 / 100 - s1W) ≤ (3 / 10 + 4 / 10 ^ 15) * (51 / 100 - (46 / 100 - 4 / 10 ^ 15)) :=
      mul_le_mul b2 (by linarith) (by linarith) (by norm_num)
    have p2 : s1W ^ 2 ≤ (46 / 100 + 4 / 10 ^ 15) ^ 2 := pow_le_pow_left₀ (by linarith) a2 2
    have p3 : s1Z ^ 3 ≤ (3 / 10 + 4 / 10 ^ 15) ^ 3 := pow_le_pow_left₀ (by linarith) b2 3
    have p4 : s1Z * s2Z ≤ (3 / 10 + 4 / 10 ^ 15) * (255 / 10000 + 4 / 10 ^ 15) :=
      mul_le_mul b2 c2 (by linarith) (by norm_num)
    have hlog' : 1 / 10 ^ 6 * sm 2 (cC (K := K) J X) ≤ 102 / 10 ^ 6 := by linarith
    have hH' : 10 ^ 6 * sm 2 (cH (K := K) J X ρ) ≤ 10 ^ 6 * (4 * (1 / 10 ^ 12 + 2 / 10 ^ 15)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num); linarith
    norm_num at p1 p2 p3 p4 hlog' hH' a1 b1 c1 ⊢
    linarith
  · have b2 : s1Z ≤ 3 / 10 + 4 / 10 ^ 15 := by linarith [m1Z.2]
    have a2 : s1W ≤ 46 / 100 + 4 / 10 ^ 15 := by linarith [m1W.2]
    have c2 : s2Z ≤ 255 / 10000 + 4 / 10 ^ 15 := by linarith [m2Z.2]
    have : s1Z * s1W ≤ (3 / 10 + 4 / 10 ^ 15) * (46 / 100 + 4 / 10 ^ 15) :=
      mul_le_mul b2 a2 (by linarith [m1W.1]) (by norm_num)
    norm_num at this ⊢
    linarith
  · have b1 : 0 ≤ s1Z := by linarith [m1Z.1]
    have d1 : 0 ≤ s2W := by linarith [m2W.1]
    have c1 : 0 ≤ s2Z := by linarith [m2Z.1]
    have e1 : 0 ≤ s3Z := by linarith [m3Z.1]
    have f1 : 0 ≤ s1Z * s2Z := mul_nonneg b1 c1
    have f2 : 0 ≤ s1W ^ 2 := sq_nonneg _
    have f3 : 0 ≤ s1Z ^ 3 := pow_nonneg b1 3
    linarith

end Marge

#print axioms Marge.sm_band
#print axioms Marge.mom
#print axioms Marge.cZW_eq
#print axioms Marge.sm_cC_le
#print axioms Marge.sm_cH_le
#print axioms Marge.marge
