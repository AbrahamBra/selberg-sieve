import Mathlib
open Finset

/-!
# Théorème B, noyau combinatoire (1) : espérances de Bernoulli et polynômes multilinéaires
Univers fini α ; R : Finset α = ensemble des indices « présents ».
wt q R = ∏_{R} q · ∏_{Rᶜ} (1 − q) : loi produit de Bernoulli de paramètres q.
Une fonction F sur les parties est « multilinéaire » de coefficients c si F S = Σ_{T ⊆ S} c T
(c'est l'écriture Σ_{d | m} λ_d d'un crible linéaire).
-/

namespace CribleB

section Bern
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Poids de la loi produit de Bernoulli de paramètres q. -/
def wt (q : α → ℝ) (R : Finset α) : ℝ := (∏ i ∈ R, q i) * ∏ i ∈ Rᶜ, (1 - q i)

lemma wt_nonneg (q : α → ℝ) (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1) (R : Finset α) :
    0 ≤ wt q R :=
  mul_nonneg (prod_nonneg fun i _ => h0 i) (prod_nonneg fun i _ => sub_nonneg.2 (h1 i))

/-- Σ_{R ⊇ T} wt q R = ∏_{T} q. -/
lemma sum_wt_sup (q : α → ℝ) (T : Finset α) :
    ∑ R, (if T ⊆ R then wt q R else 0) = ∏ i ∈ T, q i := by
  have h := Fintype.prod_add q (fun i => if i ∈ T then 0 else 1 - q i)
  have hl : ∏ i, (q i + (if i ∈ T then 0 else 1 - q i)) = ∏ i ∈ T, q i := by
    have e : ∀ i, q i + (if i ∈ T then 0 else 1 - q i) = if i ∈ T then q i else 1 := by
      intro i; split_ifs <;> ring
    simp_rw [e]; exact Fintype.prod_ite_mem T q
  rw [hl] at h; rw [h]
  apply sum_congr rfl; intro t _
  split_ifs with hT
  · unfold wt; congr 1; apply prod_congr rfl; intro i hi
    have : i ∉ T := fun h' => (mem_compl.1 hi) (hT h')
    simp [this]
  · obtain ⟨i, hiT, hit⟩ := not_subset.1 hT
    have : ∏ a ∈ tᶜ, (if a ∈ T then (0:ℝ) else 1 - q a) = 0 :=
      prod_eq_zero (mem_compl.2 hit) (by simp [hiT])
    rw [this, mul_zero]

lemma sum_wt (q : α → ℝ) : ∑ R, wt q R = 1 := by
  have := sum_wt_sup q ∅; simpa using this

lemma sum_powerset_eq_ite (R : Finset α) (f : Finset α → ℝ) :
    ∑ T ∈ R.powerset, f T = ∑ T, if T ⊆ R then f T else 0 := by
  rw [← sum_filter]; congr 1; ext T; simp

/-- Espérance d'une fonction multilinéaire : E[Σ_{T ⊆ R} c T] = Σ_T c T ∏_T q. -/
lemma sum_wt_multi (q : α → ℝ) (c : Finset α → ℝ) :
    ∑ R, wt q R * ∑ T ∈ R.powerset, c T = ∑ T, c T * ∏ i ∈ T, q i := by
  calc ∑ R, wt q R * ∑ T ∈ R.powerset, c T
      = ∑ R, ∑ T, (if T ⊆ R then wt q R else 0) * c T := by
        apply sum_congr rfl; intro R _
        rw [sum_powerset_eq_ite, mul_sum]; apply sum_congr rfl; intro T _
        split_ifs <;> ring
    _ = ∑ T, ∑ R, (if T ⊆ R then wt q R else 0) * c T := sum_comm
    _ = ∑ T, c T * ∏ i ∈ T, q i := by
        apply sum_congr rfl; intro T _; rw [← sum_mul, sum_wt_sup]; ring

/-! ### Fonctions multilinéaires : coefficients portés, bornés, niveau, moyenne -/

/-- F S = Σ_{T ⊆ S} c T avec c porté par les parties de P, |c| ≤ M, niveau Σ_T lev ≤ L
sur le support, et Σ_T c T ∏_T φ = E (moyenne sous des Bernoulli de paramètres φ). -/
def ML (lev φ : α → ℝ) (F : Finset α → ℝ) (P : Finset α) (M L E : ℝ) : Prop :=
  ∃ c : Finset α → ℝ, (∀ S, F S = ∑ T ∈ S.powerset, c T) ∧
    (∀ T, c T ≠ 0 → T ⊆ P ∧ ∑ i ∈ T, lev i ≤ L) ∧ (∀ T, |c T| ≤ M) ∧
    ∑ T, c T * ∏ i ∈ T, φ i = E

/-- Identité de produit pour deux coefficients à supports disjoints, avec un poids multiplicatif. -/
lemma prod_multi (P₁ P₂ : Finset α) (hd : Disjoint P₁ P₂) (c₁ c₂ : Finset α → ℝ)
    (h₁ : ∀ T, c₁ T ≠ 0 → T ⊆ P₁) (h₂ : ∀ T, c₂ T ≠ 0 → T ⊆ P₂) (ψ : α → ℝ) (S : Finset α) :
    (∑ T ∈ S.powerset, c₁ T * ∏ i ∈ T, ψ i) * (∑ T ∈ S.powerset, c₂ T * ∏ i ∈ T, ψ i) =
      ∑ T ∈ S.powerset, (if T ⊆ P₁ ∪ P₂ then c₁ (T ∩ P₁) * c₂ (T ∩ P₂) else 0) *
        ∏ i ∈ T, ψ i := by
  -- restreindre les sommes
  have r1 : ∀ (c : Finset α → ℝ) (P : Finset α), (∀ T, c T ≠ 0 → T ⊆ P) →
      ∑ T ∈ S.powerset, c T * ∏ i ∈ T, ψ i = ∑ T ∈ (S ∩ P).powerset, c T * ∏ i ∈ T, ψ i := by
    intro c P hc
    symm; apply sum_subset
    · intro T hT; simp only [mem_powerset] at *; exact hT.trans inter_subset_left
    · intro T hT hT'
      simp only [mem_powerset] at hT hT'
      by_cases h0 : c T = 0
      · simp [h0]
      · exact absurd (subset_inter hT (hc T h0)) hT'
  rw [r1 c₁ P₁ h₁, r1 c₂ P₂ h₂]
  rw [r1 _ (P₁ ∪ P₂) (by intro T hT; by_contra h; simp [h] at hT)]
  rw [sum_mul_sum, ← sum_product']
  apply sum_nbij' (fun p => p.1 ∪ p.2) (fun T => (T ∩ P₁, T ∩ P₂))
  · intro p hp
    simp only [mem_product, mem_powerset] at hp ⊢
    exact union_subset (hp.1.trans (inter_subset_inter_left subset_union_left))
      (hp.2.trans (inter_subset_inter_left subset_union_right))
  · intro T hT
    simp only [mem_product, mem_powerset] at hT ⊢
    exact ⟨inter_subset_inter_right (hT.trans inter_subset_left),
      inter_subset_inter_right (hT.trans inter_subset_left)⟩
  · intro p hp
    simp only [mem_product, mem_powerset, subset_inter_iff] at hp
    have e1 : (p.1 ∪ p.2) ∩ P₁ = p.1 := by
      rw [union_inter_distrib_right, inter_eq_left.2 hp.1.2,
        disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hp.2.2 hd.symm), union_empty]
    have e2 : (p.1 ∪ p.2) ∩ P₂ = p.2 := by
      rw [union_inter_distrib_right, inter_eq_left.2 hp.2.2,
        disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hp.1.2 hd), empty_union]
    simp [e1, e2]
  · intro T hT
    simp only [mem_powerset, subset_inter_iff] at hT
    rw [← inter_union_distrib_left, inter_eq_left.2 hT.2]
  · intro p hp
    simp only [mem_product, mem_powerset, subset_inter_iff] at hp
    have e1 : (p.1 ∪ p.2) ∩ P₁ = p.1 := by
      rw [union_inter_distrib_right, inter_eq_left.2 hp.1.2,
        disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hp.2.2 hd.symm), union_empty]
    have e2 : (p.1 ∪ p.2) ∩ P₂ = p.2 := by
      rw [union_inter_distrib_right, inter_eq_left.2 hp.2.2,
        disjoint_iff_inter_eq_empty.1 (disjoint_of_subset_left hp.1.2 hd), empty_union]
    have hsub : p.1 ∪ p.2 ⊆ P₁ ∪ P₂ := union_subset_union hp.1.2 hp.2.2
    have hdis : Disjoint p.1 p.2 := disjoint_of_subset_left hp.1.2 (disjoint_of_subset_right hp.2.2 hd)
    simp only [hsub, ite_true, e1, e2, prod_union hdis]; ring

lemma ML_mul {lev φ : α → ℝ} {F₁ F₂ : Finset α → ℝ} {P₁ P₂ : Finset α} {M₁ M₂ L₁ L₂ E₁ E₂ : ℝ}
    (hd : Disjoint P₁ P₂) (h₁ : ML lev φ F₁ P₁ M₁ L₁ E₁) (h₂ : ML lev φ F₂ P₂ M₂ L₂ E₂) :
    ML lev φ (fun S => F₁ S * F₂ S) (P₁ ∪ P₂) (M₁ * M₂) (L₁ + L₂) (E₁ * E₂) := by
  obtain ⟨c₁, hF₁, hs₁, hb₁, hE₁⟩ := h₁
  obtain ⟨c₂, hF₂, hs₂, hb₂, hE₂⟩ := h₂
  refine ⟨fun T => if T ⊆ P₁ ∪ P₂ then c₁ (T ∩ P₁) * c₂ (T ∩ P₂) else 0, ?_, ?_, ?_, ?_⟩
  · intro S
    have := prod_multi P₁ P₂ hd c₁ c₂ (fun T h => (hs₁ T h).1) (fun T h => (hs₂ T h).1)
      (fun _ => 1) S
    simp only [prod_const_one, mul_one] at this
    show F₁ S * F₂ S = _
    rw [hF₁, hF₂, this]
  · intro T hT
    by_cases hsub : T ⊆ P₁ ∪ P₂
    · simp only [hsub, ite_true] at hT
      have n1 : c₁ (T ∩ P₁) ≠ 0 := left_ne_zero_of_mul hT
      have n2 : c₂ (T ∩ P₂) ≠ 0 := right_ne_zero_of_mul hT
      refine ⟨hsub, ?_⟩
      have hT' : T = T ∩ P₁ ∪ T ∩ P₂ := by rw [← inter_union_distrib_left, inter_eq_left.2 hsub]
      have hdis : Disjoint (T ∩ P₁) (T ∩ P₂) :=
        disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right hd)
      rw [hT', sum_union hdis]
      exact add_le_add (hs₁ _ n1).2 (hs₂ _ n2).2
    · simp [hsub] at hT
  · intro T
    have hM₂ : 0 ≤ M₂ := le_trans (abs_nonneg _) (hb₂ ∅)
    show |(if T ⊆ P₁ ∪ P₂ then c₁ (T ∩ P₁) * c₂ (T ∩ P₂) else 0)| ≤ _
    split_ifs
    · rw [abs_mul]; exact mul_le_mul (hb₁ _) (hb₂ _) (abs_nonneg _) (le_trans (abs_nonneg _) (hb₁ ∅))
    · simp only [abs_zero]; exact mul_nonneg (le_trans (abs_nonneg _) (hb₁ ∅)) hM₂
  · have := prod_multi P₁ P₂ hd c₁ c₂ (fun T h => (hs₁ T h).1) (fun T h => (hs₂ T h).1) φ univ
    rw [powerset_univ] at this
    rw [← this, hE₁, hE₂]

lemma ML_one (lev φ : α → ℝ) : ML lev φ (fun _ => 1) ∅ 1 0 1 := by
  refine ⟨fun T => if T = ∅ then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro S; rw [sum_ite_eq' ]; simp
  · intro T hT; by_cases h : T = ∅
    · subst h; simp
    · simp [h] at hT
  · intro T; show |(if T = ∅ then (1:ℝ) else 0)| ≤ 1; split_ifs <;> simp
  · simp

lemma ML_prod {ι : Type*} [DecidableEq ι] (lev φ : α → ℝ) (I : Finset ι) (F : ι → Finset α → ℝ)
    (P : ι → Finset α) (L E : ι → ℝ)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (P i) (P j))
    (h : ∀ i ∈ I, ML lev φ (F i) (P i) 1 (L i) (E i)) :
    ML lev φ (fun S => ∏ i ∈ I, F i S) (I.biUnion P) 1 (∑ i ∈ I, L i) (∏ i ∈ I, E i) := by
  induction I using Finset.induction_on with
  | empty => simpa using ML_one lev φ
  | insert a I ha ih =>
    have ih' := ih (fun i hi j hj hij => hd i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
      (fun i hi => h i (mem_insert_of_mem hi))
    have hdis : Disjoint (P a) (I.biUnion P) := by
      rw [disjoint_biUnion_right]; intro i hi
      exact hd a (mem_insert_self a I) i (mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have := ML_mul hdis (h a (mem_insert_self a I)) ih'
    simp only [one_mul] at this
    rw [biUnion_insert, sum_insert ha, prod_insert ha]
    convert this using 2
    rw [prod_insert ha]

end Bern

end CribleB
