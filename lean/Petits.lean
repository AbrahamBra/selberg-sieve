import Prof
open Finset

/-!
# Théorème B, § 10.3 : les petits premiers (masques de Bonferroni par blocs)
U_B,s(S) = Σ_{l ≤ s} (−1)^l C(|S ∩ B|, l) = Σ_{T ⊆ S ∩ B, |T| ≤ s} (−1)^{|T|}.
Pour s pair : U ≥ 0, U ≥ 1_{S ∩ B = ∅}, et U − 1_{S∩B=∅} ≤ C(|S ∩ B|, s).
En moyenne sous des Bernoulli g : V_B ≤ E U ≤ V_B + e_s(g sur B), V_B = ∏_B (1 − g).
-/

namespace CribleB

lemma alt_choose (n s : ℕ) :
    ∑ l ∈ range (s + 1), (-1 : ℝ) ^ l * ((n + 1).choose l : ℝ) = (-1) ^ s * (n.choose s : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ']
    push_cast; ring

lemma sum_range_ext (n s : ℕ) :
    ∑ m ∈ range (n + 1), (n.choose m) • (if m ≤ s then (-1 : ℝ) ^ m else 0) =
      ∑ l ∈ range (s + 1), (-1 : ℝ) ^ l * (n.choose l : ℝ) := by
  have e1 : ∑ m ∈ range (n + 1), (n.choose m) • (if m ≤ s then (-1 : ℝ) ^ m else 0) =
      ∑ m ∈ range (n + s + 1), (if m ≤ s then (-1 : ℝ) ^ m * (n.choose m : ℝ) else 0) := by
    apply sum_subset_zero_on_sdiff (range_subset_range.2 (by omega))
    · intro m hm
      simp only [mem_sdiff, mem_range] at hm
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · intro m _; rw [nsmul_eq_mul]; split_ifs <;> ring
  have e2 : ∑ l ∈ range (s + 1), (-1 : ℝ) ^ l * (n.choose l : ℝ) =
      ∑ m ∈ range (n + s + 1), (if m ≤ s then (-1 : ℝ) ^ m * (n.choose m : ℝ) else 0) := by
    apply sum_subset_zero_on_sdiff (range_subset_range.2 (by omega))
    · intro m hm
      simp only [mem_sdiff, mem_range] at hm
      rw [if_neg (by omega)]
    · intro m hm; simp only [mem_range] at hm; rw [if_pos (by omega)]
  rw [e1, e2]

section Bl
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cU (B : Finset ι) (s : ℕ) (T : Finset ι) : ℝ :=
  if T ⊆ B ∧ T.card ≤ s then (-1) ^ T.card else 0

def U (B : Finset ι) (s : ℕ) (S : Finset ι) : ℝ := ∑ T ∈ S.powerset, cU B s T

lemma U_eq (B : Finset ι) (s : ℕ) (S : Finset ι) :
    U B s S = ∑ l ∈ range (s + 1), (-1 : ℝ) ^ l * ((S ∩ B).card.choose l : ℝ) := by
  calc U B s S = ∑ T ∈ (S ∩ B).powerset, cU B s T := by
        unfold U
        symm; apply sum_subset (powerset_mono.2 inter_subset_left)
        intro T hT hT'
        simp only [mem_powerset] at hT hT'
        have : ¬ T ⊆ B := fun h => hT' (subset_inter hT h)
        simp [cU, this]
    _ = ∑ T ∈ (S ∩ B).powerset, (fun m : ℕ => if m ≤ s then (-1 : ℝ) ^ m else 0) T.card := by
        apply sum_congr rfl; intro T hT
        simp only [mem_powerset] at hT
        have : T ⊆ B := hT.trans inter_subset_right
        simp [cU, this]
    _ = _ := (sum_powerset_apply_card (fun m : ℕ => if m ≤ s then (-1 : ℝ) ^ m else 0)).trans
          (sum_range_ext _ s)

variable (B : Finset ι) (s : ℕ)

lemma U_zero (S : Finset ι) (h : S ∩ B = ∅) : U B s S = 1 := by
  rw [U_eq, h]; simp [sum_range_succ']

/-- Indicatrice de « aucun premier du bloc présent ». -/
def ind (S : Finset ι) : ℝ := if S ∩ B = ∅ then 1 else 0

lemma ind_eq_U (S : Finset ι) : ind B S = U B B.card S := by
  unfold ind
  split_ifs with h
  · rw [U_zero B _ S h]
  · rw [U_eq]
    have hpos : 0 < (S ∩ B).card := card_pos.2 (nonempty_iff_ne_empty.2 h)
    obtain ⟨n, hn⟩ : ∃ n, (S ∩ B).card = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hle : n + 1 ≤ B.card := hn ▸ card_le_card inter_subset_right
    rw [hn, alt_choose, Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- Représentation multilinéaire, support, borne 1, niveau. -/
theorem ML_U (lev φ : ι → ℝ) (lmax : ℝ) (hl0 : 0 ≤ lmax) (hlev : ∀ p ∈ B, lev p ≤ lmax) :
    ML lev φ (U B s) B 1 (s * lmax) (∑ T, cU B s T * ∏ i ∈ T, φ i) := by
  refine ⟨cU B s, fun S => rfl, ?_, ?_, rfl⟩
  · intro T hT
    unfold cU at hT
    split_ifs at hT with h
    · refine ⟨h.1, ?_⟩
      calc ∑ i ∈ T, lev i ≤ ∑ i ∈ T, lmax := sum_le_sum fun i hi => hlev i (h.1 hi)
        _ = T.card * lmax := by rw [sum_const, nsmul_eq_mul]
        _ ≤ s * lmax := mul_le_mul_of_nonneg_right (by exact_mod_cast h.2) hl0
    · exact absurd rfl hT
  · intro T; unfold cU; split_ifs <;> simp

lemma esum_ind (g : ι → ℝ) : ∑ R, wt g R * ind B R = ∏ i ∈ B, (1 - g i) := by
  simp_rw [ind_eq_U, U]
  rw [sum_wt_multi, prod_sub]
  simp only [prod_const_one, mul_one]
  rw [← powerset_univ, ← sum_subset (powerset_mono.2 (subset_univ B))]
  · apply sum_congr rfl; intro T hT
    simp only [mem_powerset] at hT
    simp [cU, hT, card_le_card hT]
  · intro T _ hT
    simp only [mem_powerset] at hT
    simp [cU, hT]

lemma esum_choose (g : ι → ℝ) :
    ∑ R, wt g R * (((R ∩ B).card.choose s : ℕ) : ℝ) = es B g s := by
  have h : ∀ R : Finset ι, (((R ∩ B).card.choose s : ℕ) : ℝ) =
      ∑ T ∈ R.powerset, (if T ⊆ B ∧ T.card = s then (1 : ℝ) else 0) := by
    intro R
    rw [← card_powersetCard, sum_boole]
    congr 2; ext T; simp only [mem_powersetCard, mem_filter, mem_powerset, subset_inter_iff]; tauto
  simp_rw [h]
  rw [sum_wt_multi]
  unfold es
  rw [← sum_filter_add_sum_filter_not univ (fun T => T ⊆ B ∧ T.card = s)]
  rw [sum_eq_zero (s := univ.filter (fun T => ¬ (T ⊆ B ∧ T.card = s)))
    (fun T hT => by simp only [mem_filter] at hT; simp [hT.2])]
  rw [add_zero]
  apply sum_congr
  · ext T; simp [mem_powersetCard]
  · intro T hT; rw [mem_powersetCard] at hT; simp [hT.1, hT.2]

variable (hs : Even s)
include hs

lemma U_nonneg (S : Finset ι) : 0 ≤ U B s S := by
  rw [U_eq]
  rcases Nat.eq_zero_or_pos (S ∩ B).card with h | h
  · rw [h]; simp [sum_range_succ']
  · obtain ⟨n, hn⟩ : ∃ n, (S ∩ B).card = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    rw [hn, alt_choose, hs.neg_one_pow, one_mul]; positivity

lemma U_ge_ind (S : Finset ι) : ind B S ≤ U B s S := by
  unfold ind; split_ifs with h
  · rw [U_zero B s S h]
  · exact U_nonneg B s hs S

lemma U_sub_le (S : Finset ι) : U B s S - ind B S ≤ (((S ∩ B).card.choose s : ℕ) : ℝ) := by
  unfold ind; split_ifs with h
  · rw [U_zero B s S h]; simp
  · rw [U_eq]
    have hpos : 0 < (S ∩ B).card := card_pos.2 (nonempty_iff_ne_empty.2 h)
    obtain ⟨n, hn⟩ : ∃ n, (S ∩ B).card = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hn, alt_choose, hs.neg_one_pow, one_mul, sub_zero]
    exact_mod_cast Nat.choose_le_choose s (Nat.le_succ n)

/-- Moyenne d'un masque de Bonferroni : V_B ≤ E U ≤ V_B + e_s. -/
theorem EU_bounds (g : ι → ℝ) (h0 : ∀ i, 0 ≤ g i) (h1 : ∀ i, g i ≤ 1) :
    ∏ i ∈ B, (1 - g i) ≤ ∑ T, cU B s T * ∏ i ∈ T, g i ∧
      ∑ T, cU B s T * ∏ i ∈ T, g i ≤ ∏ i ∈ B, (1 - g i) + es B g s := by
  have hE : ∑ T, cU B s T * ∏ i ∈ T, g i = ∑ R, wt g R * U B s R := (sum_wt_multi g _).symm
  rw [hE, ← esum_ind B g, ← esum_choose B s g]
  constructor
  · apply sum_le_sum; intro R _
    exact mul_le_mul_of_nonneg_left (U_ge_ind B s hs R) (wt_nonneg g h0 h1 R)
  · rw [← sum_add_distrib]; apply sum_le_sum; intro R _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (wt_nonneg g h0 h1 R)
    linarith [U_sub_le B s hs R]

end Bl
end CribleB
