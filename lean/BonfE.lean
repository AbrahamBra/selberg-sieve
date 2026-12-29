import Bonf

/-! # Lemme 4.1 (b), (c) : poids et moyennes de Poisson des masques -/

open Finset Harmonique PolyA Bonf Real

namespace Bonf

variable {K : ℕ}

/-- Série alternée de exp(−x), 0 ≤ x ≤ 3, ordre pair 2k+2. -/
lemma exp_alt (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 3) (k : ℕ) :
    exp (-x) ≤ ∑ l ∈ range (2 * k + 3), (-x) ^ l / (l.factorial : ℝ) ∧
    ∑ l ∈ range (2 * k + 3), (-x) ^ l / (l.factorial : ℝ) ≤
      exp (-x) + x ^ (2 * k + 3) / ((2 * k + 3).factorial : ℝ) := by
  set g : ℕ → ℝ := fun i => x ^ (i + 2) / ((i + 2).factorial : ℝ) with hg
  have hs : HasSum (fun n => (-x) ^ n / (n.factorial : ℝ)) (exp (-x)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-x)
  have hs2 : HasSum (fun i => (-1) ^ i * g i) (exp (-x) - (1 - x)) := by
    have := (hasSum_nat_add_iff' 2).mpr hs
    convert this using 1
    · funext i; simp only [hg]; rw [neg_pow x (i + 2), pow_add (-1 : ℝ) i 2]; ring
    · simp [sum_range_succ]; ring
  have anti : Antitone g := by
    refine antitone_nat_of_succ_le fun i => ?_
    simp only [hg]
    rw [show i + 1 + 2 = (i + 2) + 1 by ring, Nat.factorial_succ, pow_succ]
    push_cast
    have hf : (0 : ℝ) < ((i + 2).factorial : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) hf]
    have hp : 0 ≤ x ^ (i + 2) := by positivity
    have : x ≤ ((i + 2 : ℕ) : ℝ) + 1 := by push_cast; linarith
    calc x ^ (i + 2) * x * ((i + 2).factorial : ℝ) ≤ x ^ (i + 2) * (((i + 2 : ℕ) : ℝ) + 1) * ((i + 2).factorial : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hf.le; exact mul_le_mul_of_nonneg_left this hp
      _ = _ := by push_cast; ring
  have summ : Summable g := by
    have := (Real.summable_pow_div_factorial x).comp_injective (add_left_injective 2)
    simpa [hg, Function.comp_def] using this
  have hl := Antitone.tendsto_le_alternating_series hs2.tendsto_sum_nat anti k
  have he := alternating_series_error_bound g anti summ (2 * k + 1)
  rw [hs2.tsum_eq] at he
  have split : ∑ l ∈ range (2 * k + 3), (-x) ^ l / (l.factorial : ℝ) =
      1 - x + ∑ i ∈ range (2 * k + 1), (-1) ^ i * g i := by
    rw [show 2 * k + 3 = 2 + (2 * k + 1) by ring, Finset.sum_range_add]
    congr 1
    · simp [sum_range_succ]; ring
    · apply sum_congr rfl; intro i _; simp only [hg]
      rw [neg_pow x (2 + i), pow_add (-1 : ℝ) 2 i, add_comm 2 i]; ring
  rw [split]
  have hgk : g (2 * k + 1) = x ^ (2 * k + 3) / ((2 * k + 3).factorial : ℝ) := by simp only [hg]
  rw [abs_le] at he
  constructor <;> linarith [he.1, he.2, hgk]

/-- Bornes sur un bloc : e^{-λ} ≤ π(U_i) ≤ e^{-λ} + λ^{s+1}/(s+1)!. -/
lemma E_Uc_bounds (κ : ℝ) (B : ℕ → Finset (Fin K)) (s : ℕ → ℕ) (i : ℕ) (hs : Even (s i))
    (hs2 : 2 ≤ s i) (hl0 : 0 ≤ lamS κ (B i)) (hl : lamS κ (B i) ≤ 3) :
    exp (-lamS κ (B i)) ≤ E κ (Uc B s i) ∧
    E κ (Uc B s i) ≤ exp (-lamS κ (B i)) + lamS κ (B i) ^ (s i + 1) / ((s i + 1).factorial : ℝ) := by
  obtain ⟨k, hk⟩ : ∃ k, s i = 2 * k + 2 := by
    obtain ⟨r, hr⟩ := hs; exact ⟨r - 1, by omega⟩
  have hE : E κ (Uc B s i) = ∑ l ∈ range (2 * k + 3), (-lamS κ (B i)) ^ l / (l.factorial : ℝ) := by
    rw [E_Uc, hk]; apply sum_congr rfl; intro l _; rw [neg_pow]; ring
  rw [hE, hk]
  exact exp_alt _ hl0 hl k

/-- Lemme 4.1 (c), forme abstraite. -/
theorem masque_E (κ : ℝ) (B : ℕ → Finset (Fin K)) (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (s : ℕ → ℕ) (hs : ∀ i, Even (s i)) (hs2 : ∀ i, 2 ≤ s i) (N : ℕ)
    (hl0 : ∀ i, 0 ≤ lamS κ (B i)) (hl : ∀ i, lamS κ (B i) ≤ 2) :
    let Λ := ∑ i ∈ range N, lamS κ (B i)
    let Z := ∑ i ∈ range N, exp 2 * 2 ^ (s i) / ((s i).factorial : ℝ)
    1 ≤ exp Λ * E κ (Up B s N) ∧ exp Λ * E κ (Up B s N) ≤ exp Z ∧
      1 - Z * exp Z ≤ exp Λ * E κ (Um B s N) := by
  intro Λ Z
  set lm : ℕ → ℝ := fun i => lamS κ (B i)
  set z : ℕ → ℝ := fun i => exp 2 * 2 ^ (s i) / ((s i).factorial : ℝ)
  set a : ℕ → ℝ := fun i => exp (lm i) * E κ (Uc B s i)
  set c : ℕ → ℝ := fun i => exp (lm i) * E κ (Dc B s i)
  have hz0 : ∀ i, 0 ≤ z i := fun i => by positivity
  have ha : ∀ i, 1 ≤ a i ∧ a i ≤ 1 + z i := by
    intro i
    obtain ⟨h1, h2⟩ := E_Uc_bounds κ B s i (hs i) (hs2 i) (hl0 i) (by linarith [hl i])
    have hel : 0 < exp (lm i) := exp_pos _
    constructor
    · have := mul_le_mul_of_nonneg_left h1 hel.le
      rw [← exp_add, add_neg_cancel, exp_zero] at this; exact this
    · have := mul_le_mul_of_nonneg_left h2 hel.le
      rw [mul_add, ← exp_add, add_neg_cancel, exp_zero] at this
      refine le_trans this (add_le_add_right ?_ 1)
      -- e^λ λ^{s+1}/(s+1)! ≤ e^2 2^s/s!
      have hpow : lm i ^ (s i + 1) ≤ 2 ^ (s i + 1) := pow_le_pow_left₀ (hl0 i) (hl i) _
      have hexp : exp (lm i) ≤ exp 2 := exp_le_exp.mpr (hl i)
      have hf : ((s i + 1).factorial : ℝ) = ((s i) + 1 : ℝ) * (s i).factorial := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hsf : (0 : ℝ) < (s i).factorial := by positivity
      rw [hf]; simp only [z, lm]
      set L := lamS κ (B i)
      have hL0 := hl0 i; have hL2 := hl i
      have hs' : (2 : ℝ) ≤ (s i : ℝ) + 1 := by
        have : (2:ℝ) ≤ s i := by exact_mod_cast hs2 i
        linarith
      have key : exp L * (L ^ s i * L) ≤ exp 2 * 2 ^ s i * ((s i : ℝ) + 1) := by
        have h1 : L ^ s i * L ≤ 2 ^ s i * ((s i : ℝ) + 1) :=
          mul_le_mul (pow_le_pow_left₀ hL0 hL2 _) (by linarith) hL0 (by positivity)
        calc exp L * (L ^ s i * L) ≤ exp 2 * (2 ^ s i * ((s i : ℝ) + 1)) :=
              mul_le_mul (exp_le_exp.mpr hL2) h1 (by positivity) (exp_pos 2).le
          _ = _ := by ring
      have hpos : (0:ℝ) < ((s i : ℝ) + 1) * (s i).factorial := by positivity
      rw [show exp L * (L ^ (s i + 1) / (((s i : ℝ) + 1) * (s i).factorial)) =
          exp L * (L ^ s i * L) / (((s i : ℝ) + 1) * (s i).factorial) by rw [pow_succ]; ring,
        div_le_div_iff₀ hpos hsf]
      calc exp L * (L ^ s i * L) * ((s i).factorial : ℝ)
          ≤ exp 2 * 2 ^ s i * ((s i : ℝ) + 1) * ((s i).factorial : ℝ) :=
            mul_le_mul_of_nonneg_right key hsf.le
        _ = _ := by ring
  have hc : ∀ i, 0 ≤ c i ∧ c i ≤ z i := by
    intro i
    simp only [c, z, Dc, E_cP]
    have hel := exp_pos (lm i)
    refine ⟨by have := hl0 i; positivity, ?_⟩
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul (exp_le_exp.mpr (hl i)) (pow_le_pow_left₀ (hl0 i) (hl i) _) (by have := hl0 i; positivity) (exp_pos 2).le
  have hspec := fun F hF => (prodD_spec (K := K) B hdisj F hF κ N).2.2
  have hExpΛ : exp Λ = ∏ i ∈ range N, exp (lm i) := by simp only [Λ, lm]; rw [exp_sum]
  have hUp : exp Λ * E κ (Up B s N) = ∏ i ∈ range N, a i := by
    unfold Up; rw [hspec _ (Supp_Uc B s), hExpΛ, ← prod_mul_distrib]
  have hupd : ∀ i, exp Λ * E κ (prodD (Function.update (Uc B s) i (Dc B s i)) N) =
      ∏ h ∈ range N, Function.update a i (c i) h := by
    intro i; rw [hspec _ (Supp_upd B s i), hExpΛ, ← prod_mul_distrib]
    apply prod_congr rfl; intro h _
    by_cases hh : h = i
    · subst hh; simp [c]
    · simp [Function.update_of_ne hh, a]
  have hZ : ∏ i ∈ range N, (1 + z i) ≤ exp Z := by
    simp only [Z]; rw [exp_sum]
    apply prod_le_prod₀ (fun i _ => by linarith [hz0 i]); intro i _
    have := add_one_le_exp (z i); simp only [z] at this ⊢; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hUp]; exact one_le_prod₀ (fun i _ => (ha i).1)
  · rw [hUp]; exact le_trans (prod_le_prod₀ (fun i _ => by linarith [(ha i).1]) (fun i _ => (ha i).2)) hZ
  · unfold Um; rw [E_sub, mul_sub, E_sum, mul_sum]; simp_rw [hupd]
    rw [show exp Λ * E κ (prodD (Uc B s) N) = ∏ i ∈ range N, a i from hUp]
    have h1 : 1 ≤ ∏ i ∈ range N, a i := one_le_prod₀ (fun i _ => (ha i).1)
    have h2 : ∀ i ∈ range N, ∏ h ∈ range N, Function.update a i (c i) h ≤ z i * exp Z := by
      intro i hi
      calc ∏ h ∈ range N, Function.update a i (c i) h
          ≤ ∏ h ∈ range N, Function.update (fun h => 1 + z h) i (z i) h := by
            apply prod_le_prod₀
            · intro h _; by_cases hh : h = i
              · subst hh; rw [Function.update_self]; exact (hc h).1
              · rw [Function.update_of_ne hh]; linarith [(ha h).1]
            · intro h _; by_cases hh : h = i
              · subst hh; rw [Function.update_self, Function.update_self]; exact (hc h).2
              · rw [Function.update_of_ne hh, Function.update_of_ne hh]; exact (ha h).2
        _ ≤ z i * ∏ h ∈ range N, (1 + z h) := by
            rw [prod_update_of_mem hi, ← mul_prod_erase _ _ hi]
            apply mul_le_mul_of_nonneg_left _ (hz0 i)
            calc ∏ h ∈ range N \ {i}, (1 + z h) = ∏ h ∈ (range N).erase i, (1 + z h) := by
                  rw [sdiff_singleton_eq_erase]
              _ ≤ (1 + z i) * ∏ h ∈ (range N).erase i, (1 + z h) := by
                  have : 0 ≤ ∏ h ∈ (range N).erase i, (1 + z h) := prod_nonneg (fun h _ => by linarith [hz0 h])
                  nlinarith [hz0 i]
        _ ≤ z i * exp Z := mul_le_mul_of_nonneg_left hZ (hz0 i)
    have := sum_le_sum h2
    rw [← sum_mul] at this
    simp only [Z, z] at this ⊢
    linarith

/-- Lemme 4.1 (b) : poids des masques. -/
lemma Wt_Up_Um (B : ℕ → Finset (Fin K)) (s : ℕ → ℕ) (m : ℕ → ℕ)
    (hm : ∀ i, ∀ j ∈ B i, (j : ℕ) + 1 ≤ m i) (N : ℕ) :
    Wt (Up B s N) (∑ i ∈ range N, s i * m i) ∧ Wt (Um B s N) (∑ i ∈ range N, s i * m i) := by
  have hU : ∀ i, Wt (Uc B s i) (s i * m i) := by
    intro i; unfold Uc; apply Wt_sum; intro l hl
    exact Wt_smul _ (Wt_mono (Wt_cP _ l _ (hm i)) (Nat.mul_le_mul_right _ (by simp at hl; omega)))
  have hD : ∀ i, Wt (Dc B s i) (s i * m i) := fun i => Wt_cP _ _ _ (hm i)
  have hupd : ∀ i h, Wt (Function.update (Uc B s) i (Dc B s i) h) (s h * m h) := by
    intro i h; by_cases hh : h = i
    · subst hh; rw [Function.update_self]; exact hD h
    · rw [Function.update_of_ne hh]; exact hU h
  refine ⟨Wt_prodD _ _ hU N, ?_⟩
  unfold Um; exact Wt_sub (Wt_prodD _ _ hU N) (Wt_sum _ _ (fun i _ => Wt_prodD _ _ (hupd i) N))

end Bonf

#print axioms Bonf.masque_E
#print axioms Bonf.Wt_Up_Um
