import Mathlib
open Finset

/-! # Lemme 1.2(a) de PREUVE_CONSTANTE : la forme quadratique de Selberg est ≥ 1/J

Cadre fini : un ensemble fini ι de « premiers », g : ι → ]0,1[. Un sans-facteur-carré d est une
partie T de ι ; g(T) = ∏ g, h(T) = ∏ g/(1−g), [d₁,d₂] = T₁ ∪ T₂. Pour tout λ avec λ(∅) = 1,
à support dans 𝒮, on a G(λ) · Σ_{E ∈ 𝒮̄} h(E) ≥ 1, où 𝒮̄ = parties d'éléments de 𝒮.
C'est le cœur algébrique du théorème 1 (« Λ² ne fait pas mieux »). -/

namespace FormeSelberg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def gT (g : ι → ℝ) (T : Finset ι) : ℝ := ∏ i ∈ T, g i
noncomputable def hT (g : ι → ℝ) (T : Finset ι) : ℝ := ∏ i ∈ T, g i / (1 - g i)
noncomputable def f1 (g : ι → ℝ) (T : Finset ι) : ℝ := ∏ i ∈ T, (1 / g i - 1)

/-- La forme quadratique de Selberg G(λ) = Σ λ(T₁)λ(T₂) g(T₁ ∪ T₂). -/
noncomputable def G (g : ι → ℝ) (lam : Finset ι → ℝ) : ℝ :=
  ∑ T₁, ∑ T₂, lam T₁ * lam T₂ * gT g (T₁ ∪ T₂)

noncomputable def y (g : ι → ℝ) (lam : Finset ι → ℝ) (E : Finset ι) : ℝ :=
  ∑ T, if E ⊆ T then lam T * gT g T else 0

variable (g : ι → ℝ) (hg0 : ∀ i, 0 < g i) (hg1 : ∀ i, g i < 1)
include hg0

lemma gT_pos (T : Finset ι) : 0 < gT g T := prod_pos fun i _ => hg0 i

/-- g(T₁ ∪ T₂) = g(T₁) g(T₂) Σ_{E ⊆ T₁ ∩ T₂} f₁(E). -/
lemma gT_union (T₁ T₂ : Finset ι) :
    gT g (T₁ ∪ T₂) = gT g T₁ * gT g T₂ * ∑ E ∈ (T₁ ∩ T₂).powerset, f1 g E := by
  have h := prod_union_inter (s₁ := T₁) (s₂ := T₂) (f := g)
  have hI : ∑ E ∈ (T₁ ∩ T₂).powerset, f1 g E = 1 / gT g (T₁ ∩ T₂) := by
    unfold f1 gT
    rw [← prod_add_one (f := fun i => 1 / g i - 1)]
    simp only [sub_add_cancel]
    rw [prod_div_distrib, prod_const_one]
  rw [hI]
  have hp := gT_pos g hg0 (T₁ ∩ T₂)
  unfold gT at *
  field_simp
  linarith [h]

lemma G_eq (lam : Finset ι → ℝ) :
    G g lam = ∑ E, f1 g E * y g lam E ^ 2 := by
  unfold G
  simp_rw [gT_union g hg0]
  have step : ∀ T₁ T₂ : Finset ι,
      lam T₁ * lam T₂ * (gT g T₁ * gT g T₂ * ∑ E ∈ (T₁ ∩ T₂).powerset, f1 g E) =
      ∑ E, f1 g E * ((if E ⊆ T₁ then lam T₁ * gT g T₁ else 0) *
        (if E ⊆ T₂ then lam T₂ * gT g T₂ else 0)) := by
    intro T₁ T₂
    have hpt : ∀ E : Finset ι, f1 g E * ((if E ⊆ T₁ then lam T₁ * gT g T₁ else 0) *
        (if E ⊆ T₂ then lam T₂ * gT g T₂ else 0)) =
        if E ⊆ T₁ ∩ T₂ then lam T₁ * lam T₂ * (gT g T₁ * gT g T₂ * f1 g E) else 0 := by
      intro E
      by_cases h1 : E ⊆ T₁ <;> by_cases h2 : E ⊆ T₂ <;> simp [h1, h2, subset_inter_iff] <;> ring
    simp_rw [hpt]
    rw [← sum_filter]
    have hpow : (T₁ ∩ T₂).powerset = univ.filter (fun E => E ⊆ T₁ ∩ T₂) := by
      ext E; simp
    rw [← hpow, mul_sum, mul_sum]
  simp_rw [step]
  conv_lhs => arg 2; ext T₁; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl; intro E _
  unfold y; rw [sq, sum_mul_sum, mul_sum]
  apply sum_congr rfl; intro T₁ _
  rw [mul_sum]

lemma alt_sum_y (lam : Finset ι → ℝ) :
    ∑ E, (-1 : ℝ) ^ E.card * y g lam E = lam ∅ := by
  unfold y
  simp_rw [mul_sum]
  rw [sum_comm]
  have : ∀ T : Finset ι, ∑ E, (-1 : ℝ) ^ E.card * (if E ⊆ T then lam T * gT g T else 0) =
      if T = ∅ then lam T * gT g T else 0 := by
    intro T
    have hs : ∑ E, (-1 : ℝ) ^ E.card * (if E ⊆ T then lam T * gT g T else 0) =
        (∑ E ∈ T.powerset, (-1 : ℝ) ^ E.card) * (lam T * gT g T) := by
      rw [sum_mul, ← sum_filter_add_sum_filter_not univ (fun E => E ⊆ T)]
      have hpow : T.powerset = univ.filter (fun E => E ⊆ T) := by ext E; simp
      rw [hpow, add_comm, sum_eq_zero (fun E hE => by
        simp only [mem_filter, mem_univ, true_and] at hE; simp [hE]), zero_add]
      apply sum_congr rfl; intro E hE
      simp only [mem_filter, mem_univ, true_and] at hE; rw [ite_eq_left_iff.mpr (fun h => absurd hE h)]
    rw [hs]
    have hz : (∑ E ∈ T.powerset, (-1 : ℝ) ^ E.card) = if T = ∅ then 1 else 0 := by
      have := sum_powerset_neg_one_pow_card (x := T)
      have h' : ((∑ m ∈ T.powerset, (-1 : ℤ) ^ m.card : ℤ) : ℝ) =
          ((if T = ∅ then 1 else 0 : ℤ) : ℝ) := by rw [this]
      push_cast at h'; exact h'
    rw [hz]; split_ifs <;> ring
  simp_rw [this]
  rw [sum_ite_eq' univ ∅]; simp [gT]

include hg1

/-- **Lemme 1.2(a)** : si λ(∅) = 1 et λ est à support dans 𝒮, alors
G(λ) · Σ_{E ∈ 𝒮̄} h(E) ≥ 1, avec 𝒮̄ = {E : ∃ T ∈ 𝒮, E ⊆ T}. -/
theorem selberg_ge (lam : Finset ι → ℝ) (S : Finset (Finset ι)) (h0 : lam ∅ = 1)
    (hsupp : ∀ T, lam T ≠ 0 → T ∈ S) :
    1 ≤ G g lam * ∑ E ∈ univ.filter (fun E => ∃ T ∈ S, E ⊆ T), hT g E := by
  set Sb := univ.filter (fun E : Finset ι => ∃ T ∈ S, E ⊆ T)
  have hf1 : ∀ E : Finset ι, 0 < f1 g E := fun E =>
    prod_pos fun i _ => by
      have a0 := hg0 i; have a1 := hg1 i
      rw [sub_pos, lt_div_iff₀ a0]; linarith
  have hh : ∀ E : Finset ι, 0 < hT g E := fun E =>
    prod_pos fun i _ => div_pos (hg0 i) (by linarith [hg1 i])
  have hfh : ∀ E : Finset ι, hT g E = 1 / f1 g E := by
    intro E; unfold hT f1; rw [one_div, ← prod_inv_distrib]
    apply prod_congr rfl; intro i _
    have := hg0 i; have := hg1 i
    field_simp
  -- y_E = 0 hors de 𝒮̄
  have hy0 : ∀ E, E ∉ Sb → y g lam E = 0 := by
    intro E hE
    unfold y; apply sum_eq_zero; intro T _
    split_ifs with hET
    · by_cases hl : lam T = 0
      · rw [hl, zero_mul]
      · exact absurd (mem_filter.2 ⟨mem_univ _, T, hsupp T hl, hET⟩) hE
    · rfl
  have hsum1 : ∑ E ∈ Sb, (-1 : ℝ) ^ E.card * y g lam E = 1 := by
    have halt := alt_sum_y g hg0 lam
    rw [h0] at halt
    have hsplit := sum_filter_add_sum_filter_not univ (fun E : Finset ι => ∃ T ∈ S, E ⊆ T)
      (fun E => (-1 : ℝ) ^ E.card * y g lam E)
    have hz : ∑ E ∈ univ.filter (fun E : Finset ι => ¬ ∃ T ∈ S, E ⊆ T),
        (-1 : ℝ) ^ E.card * y g lam E = 0 := sum_eq_zero (fun E hE => by
      rw [hy0 E (by simpa [Sb] using (mem_filter.1 hE).2), mul_zero])
    have : ∑ E ∈ Sb, (-1 : ℝ) ^ E.card * y g lam E = ∑ E, (-1 : ℝ) ^ E.card * y g lam E := by
      rw [← hsplit, hz, add_zero]
    rw [this, halt]
  have hG : G g lam = ∑ E ∈ Sb, f1 g E * y g lam E ^ 2 := by
    rw [G_eq g hg0, ← sum_filter_add_sum_filter_not univ (fun E => ∃ T ∈ S, E ⊆ T)]
    rw [sum_eq_zero (s := univ.filter (fun E => ¬ ∃ T ∈ S, E ⊆ T)) (fun E hE => by
      rw [hy0 E (by simpa [Sb] using (mem_filter.1 hE).2)]; ring), add_zero]
  have hSpos : 0 < ∑ E ∈ Sb, hT g E := by
    -- ∅ ∈ 𝒮̄ car λ(∅) = 1 ≠ 0
    have hmem : (∅ : Finset ι) ∈ Sb :=
      mem_filter.2 ⟨mem_univ _, ∅, hsupp ∅ (by rw [h0]; norm_num), empty_subset _⟩
    exact sum_pos (fun E _ => hh E) ⟨∅, hmem⟩
  have cs := sq_sum_div_le_sum_sq_div Sb (fun E => (-1 : ℝ) ^ E.card * y g lam E)
    (g := fun E => hT g E) (fun E _ => hh E)
  rw [hsum1, one_pow] at cs
  have hterm : ∀ E ∈ Sb, ((-1 : ℝ) ^ E.card * y g lam E) ^ 2 / hT g E = f1 g E * y g lam E ^ 2 := by
    intro E _
    rw [hfh E, mul_pow, ← pow_mul, mul_comm E.card 2, pow_mul]
    have := hf1 E; field_simp; ring
  rw [sum_congr rfl hterm, ← hG] at cs
  rw [div_le_iff₀ hSpos] at cs
  linarith

end FormeSelberg

#print axioms FormeSelberg.selberg_ge
