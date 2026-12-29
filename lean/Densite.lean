import LinA
import Masque41

/-!
# Lemme 5.3 (densité des poids des sous-listes), version finie, et somme harmonique ≤ log
-/

open Finset Harmonique PolyA Bonf LinA Real

namespace Densite

variable {K : ℕ}

/-- Σ_{a < ℓ ≤ b} 1/ℓ ≤ log(b/a). -/
lemma harm_log (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ l ∈ Ioc a b, (1 : ℝ) / l ≤ log ((b : ℝ) / a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ioc_succ_top hab]
    have hb : (0:ℝ) < b := by have : (1:ℝ) ≤ a := by exact_mod_cast ha
                              have : (a:ℝ) ≤ b := by exact_mod_cast hab
                              linarith
    have ha' : (0:ℝ) < a := by exact_mod_cast ha
    have key : (1 : ℝ) / ((b + 1 : ℕ) : ℝ) ≤ log (((b + 1 : ℕ) : ℝ) / b) := by
      push_cast
      have h := log_le_sub_one_of_pos (show (0:ℝ) < b / (b + 1) by positivity)
      rw [log_div (by positivity) (by positivity)] at h ⊢
      have : (b : ℝ) / (b + 1) - 1 = -(1 / (b + 1)) := by field_simp; ring
      linarith
    have hsplit : log (((b + 1 : ℕ) : ℝ) / a) = log ((b : ℝ) / a) + log (((b + 1 : ℕ) : ℝ) / b) := by
      rw [← log_mul (by positivity) (by positivity)]; congr 1; field_simp
    linarith

/-- Profils portés par S, de poids ≤ L. -/
noncomputable def Pf (S : Finset (Fin K)) (L : ℕ) : Finset (Fin K → ℕ) :=
  (Fintype.piFinset (fun j : Fin K => if j ∈ S then range (L + 1) else {0})).filter (fun w => T w ≤ L)

lemma mem_Pf (S : Finset (Fin K)) (L : ℕ) (w : Fin K → ℕ) :
    w ∈ Pf S L ↔ (∀ j, j ∉ S → w j = 0) ∧ T w ≤ L := by
  unfold Pf; rw [mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨fun j hj => ?_, h2⟩; have := h1 j; rw [if_neg hj] at this; simpa using this
  · rintro ⟨h1, h2⟩; refine ⟨fun j => ?_, h2⟩
    split_ifs with hj
    · rw [mem_range]
      have : w j ≤ T w := by
        unfold T; calc w j ≤ ((j : ℕ) + 1) * w j := Nat.le_mul_of_pos_left _ (by omega)
          _ ≤ _ := single_le_sum (f := fun i : Fin K => ((i : ℕ) + 1) * w i) (fun _ _ => Nat.zero_le _) (mem_univ j)
      omega
    · rw [h1 j hj]; simp

/-- (a) Σ_{w ∈ Pf S L} b_w ≤ exp(Σ_{j∈S} λ_j). -/
lemma sum_b_le (κ : ℝ) (hκ : 0 ≤ κ) (S : Finset (Fin K)) (L : ℕ) :
    ∑ w ∈ Pf S L, b κ w ≤ exp (lamS κ S) := by
  have hb : ∀ w : Fin K → ℕ, 0 ≤ b κ w := fun w => by unfold b; positivity
  calc ∑ w ∈ Pf S L, b κ w
      ≤ ∑ w ∈ Fintype.piFinset (fun j : Fin K => if j ∈ S then range (L + 1) else {0}), b κ w :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun w _ _ => hb w)
    _ = ∏ j : Fin K, ∑ k ∈ (if j ∈ S then range (L + 1) else {0}),
          (κ / ((j : ℕ) + 1 : ℝ)) ^ k / (k.factorial : ℝ) := by
        unfold b; rw [prod_univ_sum]
    _ ≤ ∏ j : Fin K, (if j ∈ S then exp (κ / ((j : ℕ) + 1 : ℝ)) else 1) := by
        apply prod_le_prod₀
        · intro j _; split_ifs <;> exact sum_nonneg (fun k _ => by positivity)
        · intro j _; split_ifs
          · exact sum_le_exp_of_nonneg (by positivity) _
          · simp
    _ = exp (lamS κ S) := by
        unfold lamS; rw [exp_sum, prod_ite_mem univ]; simp

noncomputable def dn (w : Fin K → ℕ) (j : Fin K) : Fin K → ℕ := Function.update w j (w j - 1)

lemma up_dn (w : Fin K → ℕ) (j : Fin K) (h : 1 ≤ w j) : up (dn w j) j = w := by
  unfold up dn; funext i; by_cases hi : i = j
  · subst hi; simp; omega
  · simp [Function.update_of_ne hi]

lemma T_dn (w : Fin K → ℕ) (j : Fin K) (h : 1 ≤ w j) : T (dn w j) + ((j : ℕ) + 1) = T w := by
  have := T_up (dn w j) j; rw [up_dn w j h] at this; omega

/-- (b) Pour t ≥ 1 : t · β_t ≤ κ · Σ_{Pf} b. -/
lemma t_beta (κ : ℝ) (hκ : 0 ≤ κ) (S : Finset (Fin K)) (L t : ℕ) (ht : 1 ≤ t) :
    (t : ℝ) * ∑ w ∈ (Pf S L).filter (fun w => T w = t), b κ w ≤ κ * ∑ w ∈ Pf S L, b κ w := by
  have hb : ∀ w : Fin K → ℕ, 0 ≤ b κ w := fun w => by unfold b; positivity
  set F := (Pf S L).filter (fun w => T w = t)
  -- t b_w = Σ_j (j+1) w_j b_w = κ Σ_{j, w_j ≥ 1} b_{dn w j}
  have hw : ∀ w ∈ F, (t : ℝ) * b κ w = κ * ∑ j ∈ univ.filter (fun j : Fin K => 1 ≤ w j), b κ (dn w j) := by
    intro w hw
    rw [mem_filter] at hw
    have hT : (t : ℝ) = ∑ j : Fin K, ((j : ℕ) + 1 : ℝ) * w j := by rw [← hw.2]; unfold T; push_cast; rfl
    rw [hT, sum_mul, mul_sum, sum_filter]
    apply sum_congr rfl; intro j _
    split_ifs with h
    · have := b_up κ (dn w j) j
      rw [up_dn w j h] at this
      have hdn : ((dn w j j : ℕ) : ℝ) + 1 = w j := by
        unfold dn; simp; push_cast [Nat.cast_sub h]; ring
      rw [hdn] at this
      unfold lamv at this
      have hj : ((j : ℕ) + 1 : ℝ) ≠ 0 := by positivity
      calc ((j : ℕ) + 1 : ℝ) * w j * b κ w = ((j : ℕ) + 1 : ℝ) * ((w j : ℝ) * b κ w) := by ring
        _ = ((j : ℕ) + 1 : ℝ) * (κ / ((j : ℕ) + 1 : ℝ) * b κ (dn w j)) := by rw [this]
        _ = κ * b κ (dn w j) := by field_simp
    · push Not at h; have : w j = 0 := by omega
      simp [this]
  rw [mul_sum, sum_congr rfl hw, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hκ
  -- injection (w, j) ↦ dn w j
  rw [Finset.sum_sigma']
  set P := F.sigma (fun w => univ.filter (fun j : Fin K => 1 ≤ w j))
  have hinj : Set.InjOn (fun p : (_ : Fin K → ℕ) × Fin K => dn p.1 p.2) (P : Set _) := by
    rintro ⟨w, j⟩ hp ⟨w', j'⟩ hp' heq
    simp only [P, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_univ, true_and, F] at hp hp'
    simp only at heq
    have h1 := T_dn w j hp.2; have h2 := T_dn w' j' hp'.2
    have hjj : j = j' := by
      apply Fin.ext; rw [heq] at h1; omega
    subst hjj
    have := congrArg (fun u => up u j) heq
    rw [up_dn w j hp.2, up_dn w' j hp'.2] at this
    rw [this]
  rw [← sum_image (f := fun u => b κ u) hinj]
  apply sum_le_sum_of_subset_of_nonneg _ (fun w _ _ => hb w)
  intro u hu
  rw [mem_image] at hu
  obtain ⟨⟨w, j⟩, hp, rfl⟩ := hu
  simp only [P, mem_sigma, mem_filter, mem_univ, true_and, F] at hp
  rw [mem_Pf] at hp ⊢
  obtain ⟨⟨⟨hS, hL⟩, _⟩, hj⟩ := hp
  refine ⟨fun i hi => ?_, ?_⟩
  · unfold dn; by_cases hij : i = j
    · subst hij; simp [hS i hi]
    · simp [Function.update_of_ne hij, hS i hi]
  · have := T_dn w j hj; simp only; omega

/-- Nombre d'entiers dans [lo, hi]. -/
lemma card_Icc_real (lo hi : ℝ) (h : lo ≤ hi) (hhi : 0 ≤ hi) :
    ((Icc ⌈lo⌉₊ ⌊hi⌋₊).card : ℝ) ≤ hi - lo + 1 := by
  rw [Nat.card_Icc]
  have h1 := Nat.floor_le hhi
  by_cases hc : ⌈lo⌉₊ ≤ ⌊hi⌋₊ + 1
  · rw [Nat.cast_sub hc]; push_cast
    by_cases hlo : 0 ≤ lo
    · have h2 := Nat.le_ceil lo; linarith
    · push Not at hlo; rw [Nat.ceil_eq_zero.mpr hlo.le]; push_cast; linarith
  · push Not at hc; rw [Nat.sub_eq_zero_of_le hc.le]; simp; linarith

/-- Fenêtre : la masse des sous-listes non vides (portées par S ⊆ longueurs > J) de poids dans
[lo, hi] est ≤ (hi − lo + 1) κ e^{λ_S} / (J+1). -/
lemma fenetre (κ : ℝ) (hκ : 0 ≤ κ) (S : Finset (Fin K)) (J L : ℕ) (hS : ∀ j ∈ S, J < (j : ℕ) + 1)
    (lo hi : ℝ) (h : lo ≤ hi) (hhi : 0 ≤ hi) :
    ∑ u ∈ (Pf S L).filter (fun u => u ≠ 0 ∧ lo ≤ (T u : ℝ) ∧ (T u : ℝ) ≤ hi), b κ u ≤
      (hi - lo + 1) * (κ * exp (lamS κ S) / (J + 1)) := by
  have hb : ∀ w : Fin K → ℕ, 0 ≤ b κ w := fun w => by unfold b; positivity
  set F := (Pf S L).filter (fun u => u ≠ 0 ∧ lo ≤ (T u : ℝ) ∧ (T u : ℝ) ≤ hi)
  have hmaps : ∀ u ∈ F, T u ∈ (Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun τ => J + 1 ≤ τ) := by
    intro u hu
    simp only [F, mem_filter] at hu
    obtain ⟨hP, hne, hl, hh⟩ := hu
    rw [mem_Pf] at hP
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨Nat.ceil_le.mpr hl, Nat.le_floor hh⟩, ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by by_contra hc; push Not at hc; exact hne (funext hc)
    have hjS : j ∈ S := by by_contra hc; exact hj (hP.1 j hc)
    have := hS j hjS
    unfold T
    calc J + 1 ≤ ((j : ℕ) + 1) * u j := by
          calc J + 1 ≤ (j : ℕ) + 1 := this
            _ ≤ ((j : ℕ) + 1) * u j := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hj)
      _ ≤ _ := single_le_sum (f := fun i : Fin K => ((i : ℕ) + 1) * u i) (fun _ _ => Nat.zero_le _) (mem_univ j)
  rw [← sum_fiberwise_of_maps_to hmaps]
  set E0 := ∑ w ∈ Pf S L, b κ w
  have hE0 : E0 ≤ exp (lamS κ S) := sum_b_le κ hκ S L
  have hfib : ∀ τ ∈ (Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun τ => J + 1 ≤ τ),
      ∑ u ∈ F.filter (fun u => T u = τ), b κ u ≤ κ * exp (lamS κ S) / (J + 1) := by
    intro τ hτ
    simp only [mem_filter] at hτ
    have hτ1 : 1 ≤ τ := by omega
    have hsub : ∑ u ∈ F.filter (fun u => T u = τ), b κ u ≤ ∑ u ∈ (Pf S L).filter (fun u => T u = τ), b κ u := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun w _ _ => hb w)
      intro u hu; simp only [F, mem_filter] at hu ⊢; exact ⟨hu.1.1, hu.2⟩
    have htb := t_beta κ hκ S L τ hτ1
    have hτpos : (0 : ℝ) < τ := by exact_mod_cast hτ1
    have hJτ : ((J : ℝ) + 1) ≤ τ := by exact_mod_cast hτ.2
    have hβ : ∑ u ∈ (Pf S L).filter (fun u => T u = τ), b κ u ≤ κ * E0 / τ := by
      rw [le_div_iff₀ hτpos, mul_comm]; exact htb
    calc _ ≤ κ * E0 / τ := le_trans hsub hβ
      _ ≤ κ * exp (lamS κ S) / τ := by
          apply div_le_div_of_nonneg_right _ hτpos.le; exact mul_le_mul_of_nonneg_left hE0 hκ
      _ ≤ κ * exp (lamS κ S) / (J + 1) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hJτ
  calc _ ≤ ∑ τ ∈ (Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun τ => J + 1 ≤ τ), κ * exp (lamS κ S) / (J + 1) :=
        sum_le_sum hfib
    _ = ((Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun τ => J + 1 ≤ τ)).card * (κ * exp (lamS κ S) / (J + 1)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (hi - lo + 1) * (κ * exp (lamS κ S) / (J + 1)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact le_trans (by exact_mod_cast card_filter_le _ _) (card_Icc_real lo hi h hhi)

/-- Fenêtre sans hypothèse de signe sur hi. -/
lemma fenetre' (κ : ℝ) (hκ : 0 ≤ κ) (S : Finset (Fin K)) (J L : ℕ) (hS : ∀ j ∈ S, J < (j : ℕ) + 1)
    (lo hi : ℝ) (h : lo ≤ hi) :
    ∑ u ∈ (Pf S L).filter (fun u => u ≠ 0 ∧ lo ≤ (T u : ℝ) ∧ (T u : ℝ) ≤ hi), b κ u ≤
      (hi - lo + 1) * (κ * exp (lamS κ S) / (J + 1)) := by
  by_cases hhi : 0 ≤ hi
  · exact fenetre κ hκ S J L hS lo hi h hhi
  · push Not at hhi
    rw [sum_eq_zero]
    · have : 0 ≤ κ * exp (lamS κ S) / (J + 1) := by positivity
      nlinarith
    · intro u hu; simp only [mem_filter] at hu
      have : (0:ℝ) ≤ T u := by positivity
      linarith [hu.2.2.2]

end Densite

#print axioms Densite.harm_log
#print axioms Densite.sum_b_le
#print axioms Densite.t_beta
#print axioms Densite.fenetre
