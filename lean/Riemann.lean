import Pont2
import Densite

/-! # Sommes de Riemann des bandes (PREUVE_DIM2 § 5.4), par télescopage, sans intégrale -/

open Finset Real

namespace Riemann

lemma tele_le (f F : ℕ → ℝ) (h : ∀ l, f l ≤ F (l + 1) - F l) (a b : ℕ) (hab : a ≤ b + 1) :
    ∑ l ∈ Icc a b, f l ≤ F (b + 1) - F a := by
  induction b with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hab with h0 | h1
    · subst h0; simp; linarith [h 0]
    · subst h1; simp
  | succ b ih =>
    rcases Nat.lt_or_ge (b + 1) a with hlt | hge
    · have : a = b + 2 := by omega
      subst this; simp
    · rw [sum_Icc_succ_top hge]; have := ih (by omega); linarith [h (b + 1)]

lemma tele_ge (f F : ℕ → ℝ) (h : ∀ l, F (l + 1) - F l ≤ f (l + 1)) (a b : ℕ) (hab : a ≤ b + 1) :
    F (b + 1) - F a ≤ ∑ l ∈ Icc (a + 1) (b + 1), f l := by
  induction b with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hab with h0 | h1
    · subst h0; simp; linarith [h 0]
    · subst h1; simp
  | succ b ih =>
    rcases Nat.lt_or_ge (b + 1) a with hlt | hge
    · have : a = b + 2 := by omega
      subst this; simp
    · rw [sum_Icc_succ_top (by omega)]; have := ih (by omega); linarith [h (b + 1)]

/-- Encadrement des Σ_{l=a}^{b} l^k pour k = 0, 1, 2 (forme commune). -/
lemma pow_up (k : ℕ) (hk : k ≤ 2) (l : ℕ) :
    ((l : ℝ)) ^ k ≤ (((l + 1 : ℕ) : ℝ) ^ (k + 1) - (l : ℝ) ^ (k + 1)) / (k + 1) := by
  have hl : (0 : ℝ) ≤ l := by positivity
  interval_cases k <;> push_cast <;> norm_num <;> nlinarith
lemma pow_dn (k : ℕ) (hk : k ≤ 2) (l : ℕ) :
    (((l + 1 : ℕ) : ℝ) ^ (k + 1) - (l : ℝ) ^ (k + 1)) / (k + 1) ≤ ((l + 1 : ℕ) : ℝ) ^ k := by
  have hl : (0 : ℝ) ≤ l := by positivity
  interval_cases k <;> push_cast <;> norm_num <;> nlinarith

lemma sum_pow_up (k : ℕ) (hk : k ≤ 2) (a b : ℕ) (hab : a ≤ b + 1) :
    ∑ l ∈ Icc a b, (l : ℝ) ^ k ≤ (((b + 1 : ℕ) : ℝ) ^ (k + 1) - (a : ℝ) ^ (k + 1)) / (k + 1) := by
  have := tele_le (fun l => (l : ℝ) ^ k) (fun l => (l : ℝ) ^ (k + 1) / (k + 1))
    (fun l => by have := pow_up k hk l; rw [← sub_div]; exact this) a b hab
  rw [sub_div]; exact this

lemma sum_pow_dn (k : ℕ) (hk : k ≤ 2) (a b : ℕ) (hab : a ≤ b + 1) :
    (((b + 1 : ℕ) : ℝ) ^ (k + 1) - (a : ℝ) ^ (k + 1)) / (k + 1) ≤
      ∑ l ∈ Icc (a + 1) (b + 1), (l : ℝ) ^ k := by
  have := tele_ge (fun l => (l : ℝ) ^ k) (fun l => (l : ℝ) ^ (k + 1) / (k + 1))
    (fun l => by have := pow_dn k hk l; rw [← sub_div]; exact this) a b hab
  rw [sub_div]; exact this

lemma lo_aux (k : ℕ) (hk : k ≤ 2) (u v hi lo ε : ℝ) (hu : hi - ε ≤ u) (hu' : u ≤ hi) (hu0 : 0 ≤ u)
    (hv : v ≤ lo) (hv0 : 0 ≤ v) (hhi : hi ≤ 1) (hε : 0 ≤ ε) :
    (hi ^ (k + 1) - lo ^ (k + 1)) / (k + 1) - 2 * ε ≤ (u ^ (k + 1) - v ^ (k + 1)) / (k + 1) := by
  have hlo0 : 0 ≤ lo := le_trans hv0 hv
  have hd : 0 ≤ hi - u := by linarith
  interval_cases k <;> norm_num
  · linarith
  · have h1 : (hi - u) * (hi + u) ≤ (hi - u) * 2 := mul_le_mul_of_nonneg_left (by linarith) hd
    have h2 : v * v ≤ lo * lo := mul_le_mul hv hv hv0 hlo0
    nlinarith
  · have h3 : hi ^ 2 + hi * u + u ^ 2 ≤ 3 := by nlinarith
    have h1 : (hi - u) * (hi ^ 2 + hi * u + u ^ 2) ≤ (hi - u) * 3 := mul_le_mul_of_nonneg_left h3 hd
    have h2 : v ^ 3 ≤ lo ^ 3 := pow_le_pow_left₀ hv0 hv 3
    nlinarith

lemma hi_aux (k : ℕ) (hk : k ≤ 2) (u v hi lo ε : ℝ) (hu' : u ≤ hi) (hu0 : 0 ≤ u)
    (hv : lo ≤ v) (hlo0 : 0 ≤ lo) (hhi : hi ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 10) :
    ((u + ε) ^ (k + 1) - v ^ (k + 1)) / (k + 1) ≤ (hi ^ (k + 1) - lo ^ (k + 1)) / (k + 1) + 2 * ε := by
  have hhi0 : 0 ≤ hi := le_trans hu0 hu'
  have hue : u + ε ≤ hi + ε := by linarith
  interval_cases k <;> norm_num
  · linarith
  · have h1 : (u + ε) * (u + ε) ≤ (hi + ε) * (hi + ε) := mul_le_mul hue hue (by positivity) (by positivity)
    have h2 : lo * lo ≤ v * v := mul_le_mul hv hv hlo0 (le_trans hlo0 hv)
    nlinarith
  · have h1 : (u + ε) ^ 3 ≤ (hi + ε) ^ 3 := pow_le_pow_left₀ (by positivity) hue 3
    have h2 : lo ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ hlo0 hv 3
    have h3 : (hi + ε) ^ 3 ≤ hi ^ 3 + 6 * ε := by
      have : (hi + ε) ^ 3 = hi ^ 3 + ε * (3 * hi ^ 2 + 3 * hi * ε + ε ^ 2) := by ring
      rw [this]
      have : 3 * hi ^ 2 + 3 * hi * ε + ε ^ 2 ≤ 6 := by nlinarith
      nlinarith
    nlinarith

section
variable {K : ℕ}
open Classical

/-- Somme de (j+1)^k sur une bande de longueurs [lo X, hi X] (au-dessus de J). -/
noncomputable def bandS (J : ℕ) (X lo hi : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ (univ : Finset (Fin K)).filter (fun j : Fin K => J < (j : ℕ) + 1 ∧ lo ≤ Pont2.wj X j ∧ Pont2.wj X j ≤ hi),
    (((j : ℕ) + 1 : ℕ) : ℝ) ^ k

lemma bandS_eq (J : ℕ) (X lo hi : ℝ) (k : ℕ) (hX : 0 < X) (hlo : 0 < lo) (hJ : (J : ℝ) < lo * X)
    (hK : ⌊hi * X⌋₊ ≤ K) :
    bandS (K := K) J X lo hi k = ∑ l ∈ Icc ⌈lo * X⌉₊ ⌊hi * X⌋₊, (l : ℝ) ^ k := by
  unfold bandS
  have hlo1 : 1 ≤ ⌈lo * X⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; nlinarith)
  apply sum_nbij (fun j : Fin K => (j : ℕ) + 1)
  · intro j hj
    rw [mem_filter] at hj
    obtain ⟨-, hj⟩ := hj
    unfold Pont2.wj at hj
    rw [mem_Icc]
    rw [le_div_iff₀ hX, div_le_iff₀ hX] at hj
    constructor
    · exact Nat.ceil_le.mpr (by push_cast; linarith [hj.2.1])
    · exact Nat.le_floor (by push_cast; linarith [hj.2.2])
  · intro j _ j' _ h; exact Fin.ext (by simpa using h)
  · intro l hl
    simp only [coe_Icc, Set.mem_Icc] at hl
    have hlK : l - 1 < K := by omega
    refine ⟨⟨l - 1, hlK⟩, ?_, by simp only; omega⟩
    rw [mem_coe, mem_filter]; refine ⟨mem_univ _, ?_⟩
    unfold Pont2.wj; simp only
    have hl1 : ((l - 1 : ℕ) : ℝ) + 1 = l := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hl1, le_div_iff₀ hX, div_le_iff₀ hX]
    have h1 : lo * X ≤ l := le_trans (Nat.le_ceil _) (by exact_mod_cast hl.1)
    have h2 : (l : ℝ) ≤ hi * X := by
      have := Nat.floor_le (a := hi * X) (by
        by_contra hneg; push Not at hneg
        have : ⌊hi * X⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        omega)
      exact le_trans (by exact_mod_cast hl.2) this
    refine ⟨?_, by linarith, h2⟩
    have : (J : ℝ) < l := by linarith
    have : J < l := by exact_mod_cast this
    omega
  · intro j _; push_cast; rfl

/-- Encadrement de Riemann : (1/X^{k+1}) Σ_{bande} (j+1)^k = (hi^{k+1} − lo^{k+1})/(k+1) ± 2/X. -/
lemma bandS_bounds (J : ℕ) (X lo hi : ℝ) (k : ℕ) (hk : k ≤ 2) (hX : 10 ≤ X) (hlo : 0 < lo)
    (hlohi : lo < hi) (hhi : hi ≤ 1) (hJ : (J : ℝ) < lo * X) (hK : ⌊hi * X⌋₊ ≤ K) :
    |bandS (K := K) J X lo hi k / X ^ (k + 1) - (hi ^ (k + 1) - lo ^ (k + 1)) / (k + 1)| ≤ 2 / X := by
  have hX0 : 0 < X := by linarith
  rw [bandS_eq J X lo hi k hX0 hlo hJ hK]
  set a := ⌈lo * X⌉₊ with ha
  set b := ⌊hi * X⌋₊ with hb
  have hloX : 0 < lo * X := by positivity
  have ha1 : lo * X ≤ a := Nat.le_ceil _
  have ha2 : (a : ℝ) < lo * X + 1 := Nat.ceil_lt_add_one hloX.le
  have hb1 : (b : ℝ) ≤ hi * X := Nat.floor_le (by nlinarith)
  have hb2 : hi * X < b + 1 := Nat.lt_floor_add_one _
  have hapos : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (by
      intro h; rw [ha, Nat.ceil_eq_zero] at h; linarith)
  -- au moins (hi − lo) X − 1 ≥ 0 termes ? on traite le cas général a ≤ b + 1
  have hab : a ≤ b + 1 := by
    have : (a : ℝ) < b + 2 := by nlinarith
    have : a < b + 2 := by exact_mod_cast this
    omega
  have up := Riemann.sum_pow_up k hk a b hab
  have dn := Riemann.sum_pow_dn k hk (a - 1) (b - 1) (by omega)
  have e1 : a - 1 + 1 = a := by omega
  rw [e1] at dn
  have hb0 : 1 ≤ b ∨ b = 0 := by omega
  -- borne inférieure utilisable : Σ_{a}^{b} ≥ ((b)^{k+1} − (a−1)^{k+1})/(k+1)
  have dn' : ((b : ℝ) ^ (k + 1) - ((a : ℝ) - 1) ^ (k + 1)) / (k + 1) ≤ ∑ l ∈ Icc a b, (l : ℝ) ^ k := by
    rcases Nat.eq_zero_or_pos b with h0 | hbpos
    · -- b = 0 < a : somme vide
      have : Icc a b = ∅ := Icc_eq_empty (by omega)
      rw [this, sum_empty, h0]
      have : (0 : ℝ) ≤ (a : ℝ) - 1 := by
        have : (1 : ℝ) ≤ a := by exact_mod_cast hapos
        linarith
      have := pow_nonneg this (k + 1)
      push_cast
      rw [zero_pow (by omega)]
      apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    · have e2 : b - 1 + 1 = b := by omega
      rw [e2] at dn
      have e3 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub hapos]; simp
      rw [e3] at dn; exact dn
  rw [abs_le]
  have hXk : 0 < X ^ (k + 1) := by positivity
  set ε := 1 / X with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 10 := by rw [hε]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hX
  have h2X : 2 / X = 2 * ε := by rw [hε]; ring
  rw [h2X]
  -- se ramener à u = b/X, v = a/X
  have hb1' : (b : ℝ) / X ≤ hi := by rw [div_le_iff₀ hX0]; linarith
  have hb2' : hi - ε < (b : ℝ) / X := by rw [hε, lt_div_iff₀ hX0]; field_simp; linarith
  have ha1' : lo ≤ (a : ℝ) / X := by rw [le_div_iff₀ hX0]; linarith
  have ha2' : (a : ℝ) / X < lo + ε := by rw [hε, div_lt_iff₀ hX0]; field_simp; linarith
  have hlo1 : lo ≤ 1 := by linarith
  constructor
  · -- borne inférieure
    have key : ((b : ℝ) ^ (k + 1) - ((a : ℝ) - 1) ^ (k + 1)) / (k + 1) / X ^ (k + 1) =
        (((b : ℝ) / X) ^ (k + 1) - ((a : ℝ) / X - ε) ^ (k + 1)) / (k + 1) := by
      rw [hε, div_pow, sub_div' (c := X) (by positivity), div_pow]; field_simp
    have hdn := div_le_div_of_nonneg_right dn' hXk.le
    rw [key] at hdn
    set u := (b : ℝ) / X; set v := (a : ℝ) / X
    have hv : v - ε ≤ lo := by linarith
    have hv0 : 0 ≤ v - ε := by
      have : (1 : ℝ) ≤ a := by exact_mod_cast hapos
      have : 1 / X ≤ (a : ℝ) / X := div_le_div_of_nonneg_right this hX0.le
      linarith
    have hu0 : 0 ≤ u := by positivity
    have hs := lo_aux k hk u (v - ε) hi lo ε hb2'.le hb1' hu0 hv hv0 hhi hε0.le
    linarith
  · -- borne supérieure
    have key : ((((b + 1 : ℕ) : ℝ)) ^ (k + 1) - (a : ℝ) ^ (k + 1)) / (k + 1) / X ^ (k + 1) =
        (((b : ℝ) / X + ε) ^ (k + 1) - ((a : ℝ) / X) ^ (k + 1)) / (k + 1) := by
      rw [hε, show (b : ℝ) / X + 1 / X = ((b : ℝ) + 1) / X by ring]; push_cast
      rw [div_pow, div_pow]; field_simp
    have hup := div_le_div_of_nonneg_right up hXk.le
    rw [key] at hup
    set u := (b : ℝ) / X; set v := (a : ℝ) / X
    have hu0 : 0 ≤ u := by positivity
    have hs := hi_aux k hk u v hi lo ε hb1' hu0 ha1' hlo.le hhi hε0.le hε1
    linarith

end

end Riemann

#print axioms Riemann.sum_pow_up
#print axioms Riemann.sum_pow_dn
#print axioms Riemann.bandS_eq
#print axioms Riemann.bandS_bounds
