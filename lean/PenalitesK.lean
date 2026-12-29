import Densite
import Moments
import SelbergN

/-!
# Pénalités R₁ … R₄ (§ 4.4) et leur coût (§ 5.6), forme générique
Y-coordonnées : S (longueurs > J). Poids normalisé T(u)/X. n = m + 1 cellules.
R₃ est écrite comme somme sur des triplets de sous-listes disjointes (p, q, s) = (signes −1, 1, 2) :
le compte de ces triplets est A_p(x) A_q(x−p) A_s(x−p−q), soit le polynôme A_p ⋆ (A_q ⋆ A_s).
(Le texte compte des l-uplets ordonnés ; ce compte non ordonné joue le même rôle.)
-/

open Finset Harmonique PolyA Bonf LinA Real Densite

namespace PenalK

variable {K : ℕ}

open Classical

section
variable (S : Finset (Fin K)) (X a α : ℝ) (m M k : ℕ)

noncomputable def vis (u : Fin K → ℕ) : Prop := (T u : ℝ) / X ≤ 1 - a

noncomputable def cell (i : ℕ) : Set ℝ :=
  Set.Ico (a + i * (1 - 2 * a) / (m + 1)) (a + (i + 1) * (1 - 2 * a) / (m + 1))

noncomputable def c2 (u : Fin K → ℕ) : Prop :=
  u ≠ 0 ∧ vis X a u ∧ (|(T u : ℝ) / X - 1 / 2| ≤ 2 * α ∨
    ∃ i ≤ m + 1, |(T u : ℝ) / X - (a + i * (1 - 2 * a) / (m + 1))| ≤ (2 * (k : ℝ) + 4) / ((m : ℝ) + 1) ^ 2)

noncomputable def c4 (u : Fin K → ℕ) : Prop :=
  u ≠ 0 ∧ vis X a u ∧ ∃ i, SelbergN.Suspect m M α i ∧
    ((T u : ℝ) / X ∈ cell a m i ∨ (T u : ℝ) / X ∈ cell a m (m - i))

noncomputable def c3 (y : (Fin K → ℕ) × (Fin K → ℕ) × (Fin K → ℕ) × ℕ) : Prop :=
  y.1 + y.2.1 + y.2.2.1 ≠ 0 ∧ ((T y.1 + T y.2.1 + T y.2.2.1 : ℕ) : ℝ) / X ≤ 1 - a ∧
    |((T y.2.1 : ℝ) + 2 * T y.2.2.1 - T y.1) / X - y.2.2.2| ≤ 10 / ((m : ℝ) + 1)

noncomputable def R1 : Pol K := (1 / (M : ℝ)) • ∑ u ∈ (Pf S K).filter (vis X a), Finsupp.single u 1
noncomputable def R2 : Pol K := ∑ u ∈ (Pf S K).filter (c2 X a α m k), Finsupp.single u 1
noncomputable def R4 : Pol K := ∑ u ∈ (Pf S K).filter (c4 X a α m M), Finsupp.single u 1
noncomputable def I3 : Finset ((Fin K → ℕ) × (Fin K → ℕ) × (Fin K → ℕ) × ℕ) :=
  (Pf S K ×ˢ Pf S K ×ˢ Pf S K ×ˢ range 2).filter (c3 X a m)
noncomputable def R3 : Pol K := ∑ y ∈ I3 S X a m, sh y.1 (sh y.2.1 (Finsupp.single y.2.2.1 1))

noncomputable def R : Pol K := R1 S X a M + R2 S X a α m k + R3 S X a m + R4 S X a α m M

end

/-! ### Moyennes -/

lemma sum_filter_le_cover {α ι : Type*} (F : Finset α) (f : α → ℝ) (hf : ∀ a ∈ F, 0 ≤ f a)
    (P : α → Prop) [DecidablePred P] (Qs : ι → α → Prop) [∀ i, DecidablePred (Qs i)] (I : Finset ι) (h : ∀ a ∈ F, P a → ∃ i ∈ I, Qs i a) :
    ∑ a ∈ F.filter P, f a ≤ ∑ i ∈ I, ∑ a ∈ F.filter (Qs i), f a := by
  simp_rw [sum_filter]; rw [sum_comm]
  apply sum_le_sum; intro a ha
  split_ifs with hP
  · obtain ⟨i, hi, hq⟩ := h a ha hP
    calc f a = if Qs i a then f a else 0 := by rw [if_pos hq]
      _ ≤ _ := single_le_sum (f := fun i => if Qs i a then f a else 0)
          (fun j _ => by split_ifs; exact hf a ha; rfl) hi
  · exact sum_nonneg (fun j _ => by split_ifs; exact hf a ha; rfl)

lemma E_count (κ : ℝ) (F : Finset (Fin K → ℕ)) : E κ (∑ u ∈ F, Finsupp.single u 1) = ∑ u ∈ F, b κ u := by
  rw [E_sum]; apply sum_congr rfl; intro u _; rw [E_single, one_mul]

lemma E_R3 (κ : ℝ) (S : Finset (Fin K)) (X a : ℝ) (m : ℕ) :
    E κ (R3 S X a m) = ∑ y ∈ I3 S X a m, b κ y.1 * b κ y.2.1 * b κ y.2.2.1 := by
  unfold R3; rw [E_sum]; apply sum_congr rfl; intro y _; rw [E_sh, E_sh, E_single]; ring

section bornes
variable (κ : ℝ) (hκ : 0 ≤ κ) (S : Finset (Fin K)) (J : ℕ) (hS : ∀ j ∈ S, J < (j : ℕ) + 1)
  (X a α : ℝ) (m M : ℕ) (hX : 0 < X)

include hκ in
/-- Coût de R₁ : π(R₁) ≤ e^{λ_S} / M. -/
lemma E_R1_le : E κ (R1 S X a M) ≤ exp (lamS κ S) / M := by
  unfold R1; rw [E_smul, E_count]
  have hb : ∀ w : Fin K → ℕ, 0 ≤ b κ w := fun w => by unfold b; positivity
  have h := sum_b_le κ hκ S K
  have : ∑ u ∈ (Pf S K).filter (vis X a), b κ u ≤ exp (lamS κ S) :=
    le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun w _ _ => hb w)) h
  rw [one_div, div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left this (by positivity)

include hκ hS hX in
/-- Une fenêtre de poids normalisé [c − δ, c + δ] coûte ≤ (2δX + 1) β*. -/
lemma fen_norm (c δ : ℝ) (hδ : 0 ≤ δ) (P : (Fin K → ℕ) → Prop) [DecidablePred P]
    (hP : ∀ u, P u → u ≠ 0 ∧ |(T u : ℝ) / X - c| ≤ δ) :
    ∑ u ∈ (Pf S K).filter P, b κ u ≤ (2 * δ * X + 1) * (κ * exp (lamS κ S) / (J + 1)) := by
  have hb : ∀ w : Fin K → ℕ, 0 ≤ b κ w := fun w => by unfold b; positivity
  have h := fenetre' κ hκ S J K hS ((c - δ) * X) ((c + δ) * X) (by nlinarith)
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => hb w)) (le_trans h (le_of_eq (by ring)))
  intro u hu; simp only [mem_filter] at hu ⊢
  obtain ⟨hne, habs⟩ := hP u hu.2
  rw [abs_le] at habs
  refine ⟨hu.1, hne, ?_, ?_⟩
  · have := habs.1; rw [le_sub_iff_add_le, le_div_iff₀ hX] at this; nlinarith
  · have := habs.2; rw [sub_le_iff_le_add, div_le_iff₀ hX] at this; nlinarith

include hκ hS hX in
/-- Coût de R₂ : ≤ β* [(m + 2)(16X/(m+1)² + 1) + (4αX + 1)]. -/
lemma E_R2_le (hα : 0 ≤ α) :
    E κ (R2 S X a α m k) ≤ ((m + 2) * (2 * (2 * (k : ℝ) + 4) * X / ((m : ℝ) + 1) ^ 2 + 1) + (4 * α * X + 1)) *
      (κ * exp (lamS κ S) / (J + 1)) := by
  unfold R2; rw [E_count]
  have hb : ∀ w : Fin K → ℕ, 0 ≤ b κ w := fun w => by unfold b; positivity
  set β := κ * exp (lamS κ S) / (J + 1)
  let ctr : ℕ → ℝ := fun i => if i < m + 2 then a + i * (1 - 2 * a) / (m + 1) else 1 / 2
  let rad : ℕ → ℝ := fun i => if i < m + 2 then (2 * (k : ℝ) + 4) / ((m : ℝ) + 1) ^ 2 else 2 * α
  have hcov := sum_filter_le_cover (Pf S K) (fun u => b κ u) (fun u _ => hb u) (c2 X a α m k)
    (fun i u => u ≠ 0 ∧ |(T u : ℝ) / X - ctr i| ≤ rad i) (range (m + 3)) (by
      intro u _ hu; simp only [c2] at hu
      obtain ⟨hne, _, hcase⟩ := hu
      rcases hcase with h | ⟨i, hi, h⟩
      · exact ⟨m + 2, by simp, hne, by simp only [ctr, rad, lt_irrefl, if_false]; exact h⟩
      · exact ⟨i, by simp; omega, hne, by simp only [ctr, rad, show i < m + 2 by omega, if_true]; exact h⟩)
  refine le_trans hcov ?_
  rw [sum_range_succ]
  refine le_trans (add_le_add (sum_le_sum fun i hi => ?_) ?_)
    (le_of_eq (show ∑ i ∈ range (m + 2), (2 * ((2 * (k : ℝ) + 4) / ((m : ℝ) + 1) ^ 2) * X + 1) * β + (2 * (2 * α) * X + 1) * β = _ from ?_))
  · have hr : rad i = (2 * (k : ℝ) + 4) / ((m : ℝ) + 1) ^ 2 := by simp only [rad, if_pos (mem_range.mp hi)]
    calc _ ≤ (2 * rad i * X + 1) * β :=
          fen_norm κ hκ S J hS X hX (ctr i) (rad i) (by rw [hr]; positivity) _ (fun u h => h)
      _ = _ := by rw [hr]
  · have hr : rad (m + 2) = 2 * α := by simp only [rad, lt_irrefl, if_false]
    calc _ ≤ (2 * rad (m + 2) * X + 1) * β :=
          fen_norm κ hκ S J hS X hX (ctr (m + 2)) (rad (m + 2)) (by rw [hr]; linarith) _ (fun u h => h)
      _ = _ := by rw [hr]
  · simp only [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

include hκ hS hX in
/-- Une cellule : poids dans cell i ⇒ fenêtre de centre a + (i + 1/2)d/(m+1), rayon d/(2(m+1)). -/
lemma E_cell (ha : 2 * a ≤ 1) (i : ℕ) :
    ∑ u ∈ (Pf S K).filter (fun u => u ≠ 0 ∧ (T u : ℝ) / X ∈ cell a m i), b κ u ≤
      ((1 - 2 * a) * X / ((m : ℝ) + 1) + 1) * (κ * exp (lamS κ S) / (J + 1)) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h := fen_norm κ hκ S J hS X hX (a + ((i : ℝ) + 1 / 2) * (1 - 2 * a) / (m + 1))
    ((1 - 2 * a) / (2 * ((m : ℝ) + 1))) (by apply div_nonneg <;> [linarith; positivity])
    (fun u => u ≠ 0 ∧ (T u : ℝ) / X ∈ cell a m i) (by
      intro u ⟨hne, hc⟩; refine ⟨hne, ?_⟩
      simp only [cell, Set.mem_Ico] at hc
      rw [abs_le]; constructor
      · have : a + ((i : ℝ) + 1 / 2) * (1 - 2 * a) / (m + 1) - (1 - 2 * a) / (2 * ((m : ℝ) + 1)) =
            a + i * (1 - 2 * a) / (m + 1) := by field_simp; ring
        linarith
      · have : a + ((i : ℝ) + 1 / 2) * (1 - 2 * a) / (m + 1) + (1 - 2 * a) / (2 * ((m : ℝ) + 1)) =
            a + (i + 1) * (1 - 2 * a) / (m + 1) := by field_simp; ring
        linarith)
  refine le_trans h (le_of_eq ?_)
  congr 1; field_simp

lemma not_suspect_zero (M : ℕ) (α : ℝ) : ¬ SelbergN.Suspect m M α 0 := by
  rintro ⟨_, d, hd, _, hsum⟩
  simp at hsum; exact hd hsum

include hκ hS hX in
/-- Coût de R₄ : ≤ 2 σ (dX/(m+1) + 1) β*, σ = nombre d'indices suspects dans [1, m]. -/
lemma E_R4_le (ha : 2 * a ≤ 1) (hα : 0 ≤ α) :
    E κ (R4 S X a α m M) ≤ 2 * ((range (m + 1)).filter (fun i => 1 ≤ i ∧ SelbergN.Suspect m M α i)).card *
      (((1 - 2 * a) * X / ((m : ℝ) + 1) + 1) * (κ * exp (lamS κ S) / (J + 1))) := by
  unfold R4; rw [E_count]
  have hb : ∀ w : Fin K → ℕ, 0 ≤ b κ w := fun w => by unfold b; positivity
  set I := (range (m + 1)).filter (fun i => 1 ≤ i ∧ SelbergN.Suspect m M α i)
  set W := ((1 - 2 * a) * X / ((m : ℝ) + 1) + 1) * (κ * exp (lamS κ S) / (J + 1))
  have hcov := sum_filter_le_cover (Pf S K) (fun u => b κ u) (fun u _ => hb u) (c4 X a α m M)
    (fun p u => u ≠ 0 ∧ (T u : ℝ) / X ∈ cell a m (if p.2 then p.1 else m - p.1)) (I ×ˢ (univ : Finset Bool)) (by
      intro u _ hu; simp only [c4] at hu
      obtain ⟨hne, _, i, hsus, hcase⟩ := hu
      have hi1 : 1 ≤ i := by
        by_contra h; push Not at h; have : i = 0 := by omega
        subst this; exact not_suspect_zero m M α hsus
      have him : i ≤ m := by
        obtain ⟨hle, _⟩ := hsus
        have hm0 : (0:ℝ) ≤ m := by positivity
        have : (i : ℝ) ≤ m := by nlinarith
        exact_mod_cast this
      have hiI : i ∈ I := by simp only [I, mem_filter, mem_range]; exact ⟨by omega, hi1, hsus⟩
      rcases hcase with hc | hc
      · exact ⟨(i, true), by simp [hiI], hne, by simpa using hc⟩
      · exact ⟨(i, false), by simp [hiI], hne, by simpa using hc⟩)
  refine le_trans hcov ?_
  calc _ ≤ ∑ p ∈ I ×ˢ (univ : Finset Bool), W := sum_le_sum (fun p _ => E_cell κ hκ S J hS X a m hX ha _)
    _ = _ := by rw [sum_const, card_product, card_univ, Fintype.card_bool, nsmul_eq_mul]; push_cast; ring

include hκ hS hX in
/-- Somme pondérée sur une fenêtre de centre variable. -/
lemma fen_poids (δ : ℝ) (hδ : 0 ≤ δ) (c : ℝ) (w : ℝ) (hw : 0 ≤ w) :
    ∑ q ∈ Pf S K, (if q ≠ 0 ∧ |(T q : ℝ) / X - c| ≤ δ then w * b κ q else 0) ≤
      w * ((2 * δ * X + 1) * (κ * exp (lamS κ S) / (J + 1))) := by
  rw [← sum_filter, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (fen_norm κ hκ S J hS X hX c δ hδ _ (fun u h => h)) hw

include hκ hS hX in
/-- Coût de R₃ : ≤ 6 e^{2λ} (20X/(m+1) + 1) β* (avec e^λ ≥ 1). -/
lemma E_R3_le (hlam : 0 ≤ lamS κ S) :
    E κ (R3 S X a m) ≤ 6 * exp (lamS κ S) ^ 2 * ((20 * X / ((m : ℝ) + 1) + 1) * (κ * exp (lamS κ S) / (J + 1))) := by
  rw [E_R3]
  have hb : ∀ w : Fin K → ℕ, 0 ≤ b κ w := fun w => by unfold b; positivity
  set β := κ * exp (lamS κ S) / (J + 1)
  set E0 := exp (lamS κ S)
  have hE0 : ∑ w ∈ Pf S K, b κ w ≤ E0 := sum_b_le κ hκ S K
  have hE1 : 1 ≤ E0 := one_le_exp hlam
  have hβ : 0 ≤ β := by positivity
  set n1 : ℝ := (m : ℝ) + 1
  have hn : 0 < n1 := by positivity
  set δ := 10 / n1
  have hδ : 0 ≤ δ := by positivity
  set g : (Fin K → ℕ) × (Fin K → ℕ) × (Fin K → ℕ) × ℕ → ℝ := fun y => b κ y.1 * b κ y.2.1 * b κ y.2.2.1
  have hg : ∀ y, 0 ≤ g y := fun y => by simp only [g]; have := hb y.1; have := hb y.2.1; have := hb y.2.2.1; positivity
  set big := Pf S K ×ˢ Pf S K ×ˢ Pf S K ×ˢ range 2
  let A : (Fin K → ℕ) × (Fin K → ℕ) × (Fin K → ℕ) × ℕ → Prop := fun y =>
    y.2.1 ≠ 0 ∧ |(T y.2.1 : ℝ) / X - (y.2.2.2 + ((T y.1 : ℝ) - 2 * T y.2.2.1) / X)| ≤ δ
  let B : (Fin K → ℕ) × (Fin K → ℕ) × (Fin K → ℕ) × ℕ → Prop := fun y =>
    y.2.1 = 0 ∧ y.2.2.1 ≠ 0 ∧ |(T y.2.2.1 : ℝ) / X - (y.2.2.2 + (T y.1 : ℝ) / X) / 2| ≤ δ / 2
  let C : (Fin K → ℕ) × (Fin K → ℕ) × (Fin K → ℕ) × ℕ → Prop := fun y =>
    y.2.1 = 0 ∧ y.2.2.1 = 0 ∧ y.1 ≠ 0 ∧ |(T y.1 : ℝ) / X - (-(y.2.2.2 : ℝ))| ≤ δ
  have hcov : ∑ y ∈ I3 S X a m, g y ≤
      ∑ y ∈ big, ((if A y then g y else 0) + (if B y then g y else 0) + (if C y then g y else 0)) := by
    unfold I3; rw [sum_filter]
    apply sum_le_sum; intro y _
    have hT0 : ∀ u : Fin K → ℕ, u = 0 → (T u : ℝ) = 0 := by intro u hu; subst hu; simp [T]
    by_cases h3 : c3 X a m y
    · rw [if_pos h3]
      obtain ⟨hne, _, habs⟩ := h3
      have hX0 : X ≠ 0 := hX.ne'
      have key : A y ∨ B y ∨ C y := by
        by_cases hq : y.2.1 = 0
        · by_cases hs : y.2.2.1 = 0
          · right; right
            refine ⟨hq, hs, ?_, ?_⟩
            · intro hp; apply hne; rw [hp, hq, hs]; simp
            · rw [hT0 _ hq, hT0 _ hs] at habs
              rw [show (T y.1 : ℝ) / X - -(y.2.2.2 : ℝ) = -((0 + 2 * 0 - (T y.1 : ℝ)) / X - y.2.2.2) by
                field_simp; ring, abs_neg]; exact habs
          · right; left
            refine ⟨hq, hs, ?_⟩
            rw [hT0 _ hq] at habs
            rw [show (T y.2.2.1 : ℝ) / X - (y.2.2.2 + (T y.1 : ℝ) / X) / 2 =
              ((0 + 2 * (T y.2.2.1 : ℝ) - T y.1) / X - y.2.2.2) / 2 by field_simp; ring, abs_div,
              abs_of_pos (show (0:ℝ) < 2 by norm_num)]
            linarith
        · left
          refine ⟨hq, ?_⟩
          rw [show (T y.2.1 : ℝ) / X - (y.2.2.2 + ((T y.1 : ℝ) - 2 * T y.2.2.1) / X) =
            ((T y.2.1 : ℝ) + 2 * T y.2.2.1 - T y.1) / X - y.2.2.2 by field_simp; ring]; exact habs
      rcases key with h | h | h
      · rw [if_pos h]; have := hg y; split_ifs <;> linarith
      · rw [if_pos h]; have := hg y; split_ifs <;> linarith
      · rw [if_pos h]; have := hg y; split_ifs <;> linarith
    · rw [if_neg h3]; have := hg y; split_ifs <;> linarith
  refine le_trans hcov ?_
  rw [sum_add_distrib, sum_add_distrib]
  -- trois cas
  have hA : ∑ y ∈ big, (if A y then g y else 0) ≤ 2 * E0 ^ 2 * ((2 * δ * X + 1) * β) := by
    simp only [big, sum_product]
    calc ∑ p ∈ Pf S K, ∑ q ∈ Pf S K, ∑ s ∈ Pf S K, ∑ t ∈ range 2, (if A (p, q, s, t) then g (p, q, s, t) else 0)
        = ∑ p ∈ Pf S K, ∑ s ∈ Pf S K, ∑ t ∈ range 2, ∑ q ∈ Pf S K,
            (if q ≠ 0 ∧ |(T q : ℝ) / X - (t + ((T p : ℝ) - 2 * T s) / X)| ≤ δ then (b κ p * b κ s) * b κ q else 0) := by
          apply sum_congr rfl; intro p _
          rw [sum_comm]; apply sum_congr rfl; intro s _
          rw [sum_comm]; apply sum_congr rfl; intro t _
          apply sum_congr rfl; intro q _
          simp only [A, g]; split_ifs <;> ring
      _ ≤ ∑ p ∈ Pf S K, ∑ s ∈ Pf S K, ∑ t ∈ range 2, (b κ p * b κ s) * ((2 * δ * X + 1) * β) := by
          apply sum_le_sum; intro p _; apply sum_le_sum; intro s _; apply sum_le_sum; intro t _
          exact fen_poids κ hκ S J hS X hX δ hδ _ _ (by have := hb p; have := hb s; positivity)
      _ = 2 * (∑ p ∈ Pf S K, b κ p) * (∑ s ∈ Pf S K, b κ s) * ((2 * δ * X + 1) * β) := by
          simp only [sum_const, card_range, nsmul_eq_mul, sum_mul, mul_sum]; push_cast
          apply sum_congr rfl; intro p _; apply sum_congr rfl; intro s _; ring
      _ ≤ 2 * E0 * E0 * ((2 * δ * X + 1) * β) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul (mul_le_mul_of_nonneg_left hE0 (by norm_num)) hE0
            (sum_nonneg (fun s _ => hb s)) (by positivity)
      _ = _ := by ring
  have hB : ∑ y ∈ big, (if B y then g y else 0) ≤ 2 * E0 * ((2 * (δ / 2) * X + 1) * β) := by
    simp only [big, sum_product]
    calc ∑ p ∈ Pf S K, ∑ q ∈ Pf S K, ∑ s ∈ Pf S K, ∑ t ∈ range 2, (if B (p, q, s, t) then g (p, q, s, t) else 0)
        ≤ ∑ p ∈ Pf S K, ∑ t ∈ range 2, ∑ s ∈ Pf S K,
            (if s ≠ 0 ∧ |(T s : ℝ) / X - (t + (T p : ℝ) / X) / 2| ≤ δ / 2 then b κ p * b κ s else 0) := by
          apply sum_le_sum; intro p _
          rw [sum_eq_single (0 : Fin K → ℕ)]
          · rw [sum_comm]; apply sum_le_sum; intro t _; apply sum_le_sum; intro s _
            simp only [B, g]; split_ifs with h1 h2 h2
            · simp [b]
            · exact absurd ⟨h1.2.1, h1.2.2⟩ h2
            · have := hb p; have := hb s; positivity
            · rfl
          · intro q _ hq; apply sum_eq_zero; intro s _; apply sum_eq_zero; intro t _
            simp only [B]; rw [if_neg (fun h => hq h.1)]
          · intro h0; exfalso; apply h0; rw [mem_Pf]; exact ⟨fun _ _ => rfl, by simp [T]⟩
      _ ≤ ∑ p ∈ Pf S K, ∑ t ∈ range 2, b κ p * ((2 * (δ / 2) * X + 1) * β) := by
          apply sum_le_sum; intro p _; apply sum_le_sum; intro t _
          exact fen_poids κ hκ S J hS X hX (δ / 2) (by positivity) _ _ (hb p)
      _ = 2 * (∑ p ∈ Pf S K, b κ p) * ((2 * (δ / 2) * X + 1) * β) := by
          simp only [sum_const, card_range, nsmul_eq_mul, sum_mul, mul_sum]; push_cast
          apply sum_congr rfl; intro p _; ring
      _ ≤ 2 * E0 * ((2 * (δ / 2) * X + 1) * β) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
  have hC : ∑ y ∈ big, (if C y then g y else 0) ≤ 2 * ((2 * δ * X + 1) * β) := by
    simp only [big, sum_product]
    calc ∑ p ∈ Pf S K, ∑ q ∈ Pf S K, ∑ s ∈ Pf S K, ∑ t ∈ range 2, (if C (p, q, s, t) then g (p, q, s, t) else 0)
        ≤ ∑ t ∈ range 2, ∑ p ∈ Pf S K, (if p ≠ 0 ∧ |(T p : ℝ) / X - (-(t : ℝ))| ≤ δ then 1 * b κ p else 0) := by
          refine le_trans ?_ (le_of_eq sum_comm); apply sum_le_sum; intro p _
          rw [sum_eq_single (0 : Fin K → ℕ)]
          · rw [sum_eq_single (0 : Fin K → ℕ)]
            · apply sum_le_sum; intro t _
              simp only [C, g]; split_ifs with h1 h2 h2
              · simp [b]
              · exact absurd ⟨h1.2.2.1, h1.2.2.2⟩ h2
              · have := hb p; positivity
              · rfl
            · intro s' _ hs; apply sum_eq_zero; intro t _
              simp only [C]; rw [if_neg (fun h => hs h.2.1)]
            · intro h0; exfalso; apply h0; rw [mem_Pf]; exact ⟨fun _ _ => rfl, by simp [T]⟩
          · intro q _ hq; apply sum_eq_zero; intro s' _; apply sum_eq_zero; intro t _
            simp only [C]; rw [if_neg (fun h => hq h.1)]
          · intro h0; exfalso; apply h0; rw [mem_Pf]; exact ⟨fun _ _ => rfl, by simp [T]⟩
      _ ≤ ∑ t ∈ range 2, 1 * ((2 * δ * X + 1) * β) := by
          apply sum_le_sum; intro t _; exact fen_poids κ hκ S J hS X hX δ hδ _ _ (by norm_num)
      _ = _ := by simp
  have hfin : 2 * E0 ^ 2 * ((2 * δ * X + 1) * β) + 2 * E0 * ((2 * (δ / 2) * X + 1) * β) +
      2 * ((2 * δ * X + 1) * β) ≤ 6 * E0 ^ 2 * ((20 * X / n1 + 1) * β) := by
    have h1 : 2 * δ * X = 20 * X / n1 := by simp only [δ]; field_simp; ring
    have h2 : (2 * (δ / 2) * X + 1) ≤ (2 * δ * X + 1) := by nlinarith
    rw [h1] at h2 ⊢
    set P := (20 * X / n1 + 1) * β
    have hp : 0 ≤ P := by positivity
    have h3 : (2 * (δ / 2) * X + 1) * β ≤ P := mul_le_mul_of_nonneg_right h2 hβ
    have h4 : E0 * ((2 * (δ / 2) * X + 1) * β) ≤ E0 ^ 2 * P := by
      calc E0 * ((2 * (δ / 2) * X + 1) * β) ≤ E0 * P := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ ≤ E0 ^ 2 * P := by apply mul_le_mul_of_nonneg_right _ hp; nlinarith
    have h5 : P ≤ E0 ^ 2 * P := by
      have : 1 ≤ E0 ^ 2 := by nlinarith
      nlinarith
    linarith
  linarith

end bornes

/-! ### Propriétés ponctuelles -/

lemma A_pos_of_le (u x : Fin K → ℕ) (h : u ≤ x) : 1 ≤ A u x := by
  unfold A; apply Finset.one_le_prod'; intro j _; exact Nat.choose_pos (h j)

lemma ev_count_nonneg (F : Finset (Fin K → ℕ)) (x : Fin K → ℕ) :
    0 ≤ ev (∑ u ∈ F, Finsupp.single u (1 : ℝ)) x := by
  rw [ev_sum]; exact sum_nonneg (fun u _ => by rw [ev_single]; positivity)

lemma ev_count_ge (F : Finset (Fin K → ℕ)) (x u : Fin K → ℕ) (hu : u ∈ F) (hux : u ≤ x) :
    1 ≤ ev (∑ u ∈ F, Finsupp.single u (1 : ℝ)) x := by
  rw [ev_sum]
  calc (1 : ℝ) ≤ ev (Finsupp.single u 1) x := by rw [ev_single, one_mul]; exact_mod_cast A_pos_of_le u x hux
    _ ≤ _ := single_le_sum (f := fun u => ev (Finsupp.single u (1:ℝ)) x)
        (fun w _ => by rw [ev_single]; positivity) hu

lemma ev_sh_nonneg (v : Fin K → ℕ) (P : Pol K) (hP : ∀ y, 0 ≤ ev P y) (x : Fin K → ℕ) :
    0 ≤ ev (sh v P) x := by
  rw [ev_sh]; split_ifs
  · exact mul_nonneg (by positivity) (hP _)
  · rfl

lemma ev_R3_term_nonneg (y : (Fin K → ℕ) × (Fin K → ℕ) × (Fin K → ℕ) × ℕ) (x : Fin K → ℕ) :
    0 ≤ ev (sh y.1 (sh y.2.1 (Finsupp.single y.2.2.1 (1 : ℝ)))) x :=
  ev_sh_nonneg _ _ (fun z => ev_sh_nonneg _ _ (fun w => by rw [ev_single]; positivity) z) x

section ponct
variable (S : Finset (Fin K)) (X a α : ℝ) (m M k : ℕ)

lemma R_nonneg (x : Fin K → ℕ) :
    0 ≤ ev (R1 S X a M) x ∧ 0 ≤ ev (R2 S X a α m k) x ∧ 0 ≤ ev (R3 S X a m) x ∧ 0 ≤ ev (R4 S X a α m M) x := by
  refine ⟨?_, ev_count_nonneg _ x, ?_, ev_count_nonneg _ x⟩
  · unfold R1; rw [ev_smul]; exact mul_nonneg (by positivity) (ev_count_nonneg _ x)
  · unfold R3; rw [ev_sum]; exact sum_nonneg (fun y _ => ev_R3_term_nonneg y x)

lemma R2_witness (x u : Fin K → ℕ) (hu : u ∈ Pf S K) (hc : c2 X a α m k u) (hux : u ≤ x) :
    1 ≤ ev (R2 S X a α m k) x := ev_count_ge _ x u (by rw [mem_filter]; exact ⟨hu, hc⟩) hux

lemma R4_witness (x u : Fin K → ℕ) (hu : u ∈ Pf S K) (hc : c4 X a α m M u) (hux : u ≤ x) :
    1 ≤ ev (R4 S X a α m M) x := ev_count_ge _ x u (by rw [mem_filter]; exact ⟨hu, hc⟩) hux

lemma R3_witness (x : Fin K → ℕ) (y : (Fin K → ℕ) × (Fin K → ℕ) × (Fin K → ℕ) × ℕ)
    (hy : y ∈ I3 S X a m) (hle : y.1 + y.2.1 + y.2.2.1 ≤ x) : 1 ≤ ev (R3 S X a m) x := by
  unfold R3; rw [ev_sum]
  have hterm : 1 ≤ ev (sh y.1 (sh y.2.1 (Finsupp.single y.2.2.1 (1 : ℝ)))) x := by
    have hj : ∀ j, y.1 j + y.2.1 j + y.2.2.1 j ≤ x j := fun j => by
      have := hle j; simpa only [Pi.add_apply] using this
    have h1 : y.1 ≤ x := fun j => by show y.1 j ≤ x j; have := hj j; omega
    have h2 : y.2.1 ≤ x - y.1 := fun j => by
      show y.2.1 j ≤ x j - y.1 j; have := hj j; omega
    have h3 : y.2.2.1 ≤ x - y.1 - y.2.1 := fun j => by
      show y.2.2.1 j ≤ x j - y.1 j - y.2.1 j; have := hj j; omega
    rw [ev_sh, if_pos h1, ev_sh, if_pos h2, ev_single, one_mul]
    have a1 : (1 : ℝ) ≤ A y.1 x := by exact_mod_cast A_pos_of_le _ _ h1
    have a2 : (1 : ℝ) ≤ A y.2.1 (x - y.1) := by exact_mod_cast A_pos_of_le _ _ h2
    have a3 : (1 : ℝ) ≤ A y.2.2.1 (x - y.1 - y.2.1) := by exact_mod_cast A_pos_of_le _ _ h3
    calc (1 : ℝ) = 1 * (1 * 1) := by ring
      _ ≤ _ := mul_le_mul a1 (mul_le_mul a2 a3 (by norm_num) (by linarith)) (by norm_num) (by linarith)
  refine le_trans hterm ?_
  apply single_le_sum (f := fun y => ev (sh y.1 (sh y.2.1 (Finsupp.single y.2.2.1 (1 : ℝ)))) x) _ hy
  intro z _; exact ev_R3_term_nonneg z x

/-- Supports : toutes les pénalités ne regardent que les coordonnées de S. -/
lemma Supp_R : Supp (R S X a α m M k) (S : Set (Fin K)) := by
  have hcnt : ∀ F : Finset (Fin K → ℕ), F ⊆ Pf S K → Supp (∑ u ∈ F, Finsupp.single u (1 : ℝ)) (S : Set (Fin K)) := by
    intro F hF; apply Supp_sum; intro u hu w hw j hj
    have := Finsupp.support_single_subset hw; rw [Finset.mem_singleton] at this; subst this
    exact ((mem_Pf S K w).mp (hF hu)).1 j hj
  unfold R
  refine Supp_add (Supp_add (Supp_add ?_ (hcnt _ (filter_subset _ _))) ?_) (hcnt _ (filter_subset _ _))
  · unfold R1; exact Supp_smul _ (hcnt _ (filter_subset _ _))
  · unfold R3; apply Supp_sum; intro y hy
    simp only [I3, mem_filter, mem_product] at hy
    obtain ⟨⟨h1, h2, h3, _⟩, _⟩ := hy
    apply Selecteur.Supp_sh _ _ _ ((mem_Pf S K _).mp h1).1
    apply Selecteur.Supp_sh _ _ _ ((mem_Pf S K _).mp h2).1
    intro w hw j hj
    have := Finsupp.support_single_subset hw; rw [Finset.mem_singleton] at this; subst this
    exact ((mem_Pf S K _).mp h3).1 j hj

/-- Poids : ≤ K dès que (1 − a)X ≤ K. -/
lemma Wt_R (hX : 0 < X) (hK : (1 - a) * X ≤ K) : Wt (R S X a α m M k) K := by
  have hcnt : ∀ F : Finset (Fin K → ℕ), F ⊆ Pf S K → Wt (∑ u ∈ F, Finsupp.single u (1 : ℝ)) K := by
    intro F hF; apply Wt_sum; intro u hu; exact Wt_single _ _ ((mem_Pf S K u).mp (hF hu)).2
  unfold R
  refine Wt_add (Wt_add (Wt_add ?_ (hcnt _ (filter_subset _ _))) ?_) (hcnt _ (filter_subset _ _))
  · unfold R1; exact Wt_smul _ (hcnt _ (filter_subset _ _))
  · unfold R3; apply Wt_sum; intro y hy
    simp only [I3, mem_filter] at hy
    obtain ⟨_, _, hv, _⟩ := hy
    have hT : T y.1 + T y.2.1 + T y.2.2.1 ≤ K := by
      rw [div_le_iff₀ hX] at hv
      have : ((T y.1 + T y.2.1 + T y.2.2.1 : ℕ) : ℝ) ≤ K := by linarith
      exact_mod_cast this
    have := Wt_sh y.1 (Wt_sh y.2.1 (Wt_single y.2.2.1 (1 : ℝ) (le_refl (T y.2.2.1))))
    exact Wt_mono this (by omega)

end ponct

end PenalK

#print axioms PenalK.E_R2_le
#print axioms PenalK.E_R4_le
#print axioms PenalK.E_R3_le
#print axioms PenalK.R3_witness
#print axioms PenalK.Wt_R
#print axioms PenalK.Supp_R
