import Mathlib

/-!
# § 6 de PREUVE_DIM2 : petites valeurs des polynômes creux (lemme 6.2)
On utilise la règle des signes de Descartes de Mathlib (`Polynomial.RuleOfSigns`).
-/

open Polynomial Finset

namespace Creux

/-- (F1) Un polynôme non nul a au plus (nombre de monômes − 1) changements de signe. -/
lemma sv_add_one_le (P : ℝ[X]) (hP : P ≠ 0) : P.signVariations + 1 ≤ P.support.card := by
  induction h : P.support.card using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  rw [signVariations_eq_eraseLead_add_ite hP]
  by_cases he : P.eraseLead = 0
  · have : P.support.card ≥ 1 := card_pos.mpr (support_nonempty.mpr hP)
    simp [he, hP]; omega
  · have hc := card_support_eraseLead_add_one hP
    have := ih _ (by omega) P.eraseLead he rfl
    split_ifs <;> omega

/-- (F2) Sans changement de signe, tous les coefficients ont le signe du coefficient dominant. -/
lemma sv_zero_sign (P : ℝ[X]) (h0 : P.signVariations = 0) :
    ∀ i, 0 ≤ P.coeff i * P.leadingCoeff := by
  induction h : P.support.card using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  by_cases hP : P = 0
  · intro i; simp [hP]
  have hdec := signVariations_eq_eraseLead_add_ite hP
  rw [h0] at hdec
  by_cases he : P.eraseLead = 0
  · intro i
    by_cases hi : i = P.natDegree
    · rw [hi, ← leadingCoeff]; exact mul_self_nonneg _
    · have : P.coeff i = P.eraseLead.coeff i := (eraseLead_coeff_of_ne i hi).symm
      rw [this, he]; simp
  · have hc := card_support_eraseLead_add_one hP
    have hE0 : P.eraseLead.signVariations = 0 := by omega
    have ihE := ih _ (by omega) P.eraseLead hE0 rfl
    have hsg : ¬ (SignType.sign P.leadingCoeff = -SignType.sign P.eraseLead.leadingCoeff) := by
      intro hs; rw [if_pos hs] at hdec; omega
    have hlP : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
    have hlE : P.eraseLead.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr he
    have hprod : 0 < P.leadingCoeff * P.eraseLead.leadingCoeff := by
      rcases lt_or_gt_of_ne hlP with h1 | h1 <;> rcases lt_or_gt_of_ne hlE with h2 | h2
      · nlinarith
      · exfalso; apply hsg; simp [sign_neg h1, sign_pos h2]
      · exfalso; apply hsg; simp [sign_pos h1, sign_neg h2]
      · nlinarith
    intro i
    by_cases hi : i = P.natDegree
    · rw [hi, ← leadingCoeff]; exact mul_self_nonneg _
    · have : P.coeff i = P.eraseLead.coeff i := (eraseLead_coeff_of_ne i hi).symm
      rw [this]
      have h1 := ihE i
      by_contra hneg
      push Not at hneg
      have : P.eraseLead.coeff i * P.leadingCoeff * (P.leadingCoeff * P.eraseLead.leadingCoeff) < 0 :=
        mul_neg_of_neg_of_pos hneg hprod
      nlinarith [mul_nonneg h1 (mul_self_nonneg P.leadingCoeff)]

/-- Sans changement de signe, |R(0)| ≤ |R(τ)| pour τ > 0. -/
lemma abs_eval_zero_le (R : ℝ[X]) (h0 : R.signVariations = 0) (τ : ℝ) (hτ : 0 < τ) :
    |R.eval 0| ≤ |R.eval τ| := by
  by_cases hR : R = 0
  · simp [hR]
  have hl : R.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hR
  have hs := sv_zero_sign R h0
  have key : R.leadingCoeff * R.eval 0 ≤ R.leadingCoeff * R.eval τ := by
    rw [eval_eq_sum_range, eval_eq_sum_range, mul_sum, mul_sum]
    rw [sum_range_succ' (fun i => R.leadingCoeff * (R.coeff i * 0 ^ i)),
      sum_range_succ' (fun i => R.leadingCoeff * (R.coeff i * τ ^ i))]
    simp only [pow_zero, mul_one]
    have : ∀ i ∈ range R.natDegree, R.leadingCoeff * (R.coeff (i + 1) * 0 ^ (i + 1)) = 0 := by
      intro i _; simp
    rw [sum_eq_zero this, zero_add]
    have : 0 ≤ ∑ i ∈ range R.natDegree, R.leadingCoeff * (R.coeff (i + 1) * τ ^ (i + 1)) := by
      apply sum_nonneg; intro i _
      have := hs (i + 1)
      have : 0 ≤ τ ^ (i + 1) := by positivity
      nlinarith
    linarith
  have h0' : 0 ≤ R.leadingCoeff * R.eval 0 := by
    rw [← coeff_zero_eq_eval_zero]; linarith [hs 0, mul_comm (R.coeff 0) R.leadingCoeff]
  have habs : |R.leadingCoeff| * |R.eval 0| ≤ |R.leadingCoeff| * |R.eval τ| := by
    rw [← abs_mul, ← abs_mul, abs_of_nonneg h0', abs_of_nonneg (le_trans h0' key)]; exact key
  exact le_of_mul_le_mul_left habs (abs_pos.mpr hl)

/-- Descartes, points distincts : si P ≠ 0 s'annule sur un ensemble fini Z de réels > 0,
alors #Z ≤ V(P). -/
lemma card_le_sv (P : ℝ[X]) (hP : P ≠ 0) (Z : Finset ℝ) (hZ : ∀ z ∈ Z, 0 < z)
    (hroot : ∀ z ∈ Z, P.eval z = 0) : Z.card ≤ P.signVariations := by
  have hle : Z.val ≤ P.roots := by
    rw [Multiset.le_iff_subset Z.nodup]
    intro z hz; exact (mem_roots hP).mpr (hroot z hz)
  calc Z.card = Z.val.countP (0 < ·) := by
        rw [Multiset.countP_eq_card.mpr (fun z hz => hZ z hz)]; rfl
    _ ≤ P.roots.countP (0 < ·) := Multiset.countP_le_of_le _ hle
    _ ≤ P.signVariations := roots_countP_pos_le_signVariations P

/-- Chaque racine positive ajoutée augmente V d'au moins 1. -/
lemma sv_prod_mul (s : Multiset ℝ) (hs : ∀ q ∈ s, 0 < q) (R : ℝ[X]) (hR : R ≠ 0) :
    R.signVariations + Multiset.card s ≤ ((s.map (fun q => X - C q)).prod * R).signVariations := by
  induction s using Multiset.induction with
  | zero => simp
  | cons a s ih =>
    have ha : 0 < a := hs a (Multiset.mem_cons_self a s)
    have ih' := ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq))
    have hne : (s.map (fun q => X - C q)).prod * R ≠ 0 := by
      apply mul_ne_zero _ hR
      apply Multiset.prod_ne_zero
      intro h; rw [Multiset.mem_map] at h; obtain ⟨q, _, hq⟩ := h; exact X_sub_C_ne_zero q hq
    have := succ_signVariations_le_X_sub_C_mul ha hne
    rw [Multiset.map_cons, Multiset.prod_cons, mul_assoc, Multiset.card_cons]
    omega

section Lagrange

variable (S : Finset ℕ)

/-- Polynôme à exposants dans S. -/
noncomputable def poly (c : S → ℝ) : ℝ[X] := ∑ e : S, C (c e) * X ^ (e : ℕ)

lemma coeff_poly (c : S → ℝ) (e : S) : (poly S c).coeff e = c e := by
  unfold poly
  rw [finsetSum_coeff]
  rw [sum_eq_single e]
  · simp
  · intro b _ hb
    rw [coeff_C_mul, coeff_X_pow, if_neg (fun h => hb (Subtype.ext h.symm)), mul_zero]
  · simp

lemma support_poly (c : S → ℝ) : (poly S c).support ⊆ S := by
  intro n hn
  rw [mem_support_iff] at hn
  by_contra h
  apply hn
  unfold poly
  rw [finsetSum_coeff]
  apply sum_eq_zero
  intro e _
  rw [coeff_C_mul, coeff_X_pow, if_neg (fun (h' : n = (e : ℕ)) => h (h' ▸ e.2)), mul_zero]

lemma eval_poly (c : S → ℝ) (z : ℝ) : (poly S c).eval z = ∑ e : S, c e * z ^ (e : ℕ) := by
  simp [poly, eval_finsetSum]

/-- Évaluation sur Z, linéaire en les coefficients. -/
noncomputable def ev (Z : Finset ℝ) : (S → ℝ) →ₗ[ℝ] (Z → ℝ) where
  toFun c z := (poly S c).eval z
  map_add' c d := by funext z; simp [eval_poly, add_mul, sum_add_distrib]
  map_smul' a c := by funext z; simp [eval_poly, mul_sum, mul_assoc]

lemma poly_eq_zero_of_ev (Z : Finset ℝ) (hZ : ∀ z ∈ Z, 0 < z) (hcard : Z.card = S.card)
    (c : S → ℝ) (hc : ∀ z ∈ Z, (poly S c).eval z = 0) : poly S c = 0 := by
  by_contra hP
  have h1 := card_le_sv _ hP Z hZ hc
  have h2 := sv_add_one_le _ hP
  have h3 := card_le_card (support_poly S c)
  omega

lemma ev_injective (Z : Finset ℝ) (hZ : ∀ z ∈ Z, 0 < z) (hcard : Z.card = S.card) :
    Function.Injective (ev S Z) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  have hP : poly S c = 0 := poly_eq_zero_of_ev S Z hZ hcard c (fun z hz => by
    have := congrFun hc ⟨z, hz⟩; simpa [ev] using this)
  funext e
  have := coeff_poly S c e
  rw [hP] at this; simpa using this.symm

lemma ev_surjective (Z : Finset ℝ) (hZ : ∀ z ∈ Z, 0 < z) (hcard : Z.card = S.card) :
    Function.Surjective (ev S Z) := by
  have := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := ev S Z) (by simp [Module.finrank_fintype_fun_eq_card, hcard])
  exact this.mp (ev_injective S Z hZ hcard)

end Lagrange

/-- **Lemme 6.2 (forme séparée)** : si A a l monômes, |A(0)| ≥ 1, 0 < β ≤ 1 et l ε < β^{l−1},
alors un ensemble de points de (0, 1] deux à deux distants d'au moins β, où |A| ≤ ε, a au plus
l − 1 éléments. -/
theorem lemme_6_2 (A : ℝ[X]) (hA0 : 1 ≤ |A.coeff 0|) (β ε : ℝ) (hβ0 : 0 < β) (_hβ1 : β ≤ 1)
    (hε : (A.support.card : ℝ) * ε < β ^ (A.support.card - 1))
    (Z : Finset ℝ) (hZ : ∀ z ∈ Z, 0 < z ∧ z ≤ 1) (hsmall : ∀ z ∈ Z, |A.eval z| ≤ ε)
    (hsep : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → β ≤ |z - z'|) :
    Z.card < A.support.card := by
  classical
  set S := A.support with hSdef
  set l := S.card with hl
  by_contra hcon
  push Not at hcon
  obtain ⟨Z', hZ'Z, hZ'c⟩ := exists_subset_card_eq hcon
  have hpos : ∀ z ∈ Z', 0 < z := fun z hz => (hZ z (hZ'Z hz)).1
  have hle1 : ∀ z ∈ Z', z ≤ 1 := fun z hz => (hZ z (hZ'Z hz)).2
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hsmall _ (hZ'Z (Classical.choose_spec
    (card_pos.mp (by
      have : 0 < l := by
        rw [hl, card_pos]; exact support_nonempty.mpr (by intro h; rw [h] at hA0; norm_num at hA0)
      omega)))))
  -- base de Lagrange dans l'espace creux
  have hsurj := ev_surjective S Z' hpos hZ'c
  choose cL hcL using fun k : Z' => hsurj (fun z => if z = k then 1 else 0)
  set L : Z' → ℝ[X] := fun k => poly S (cL k)
  have hLz : ∀ k : Z', ∀ z : Z', (L k).eval (z : ℝ) = if z = k then 1 else 0 := by
    intro k z; have := congrFun (hcL k) z; simpa [ev] using this
  -- A = Σ_k A(z_k) L_k
  have hAeq : poly S (fun e => A.coeff e) = A := by
    ext n
    by_cases hn : n ∈ S
    · exact coeff_poly S _ ⟨n, hn⟩
    · rw [notMem_support_iff.mp hn]
      by_contra h; exact hn (support_poly S _ (mem_support_iff.mpr h))
  have hcomb : (fun e : S => A.coeff e) = ∑ k : Z', A.eval (k : ℝ) • cL k := by
    apply ev_injective S Z' hpos hZ'c
    funext z
    rw [map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [hcL]
    rw [sum_eq_single z]
    · show (poly S (fun e => A.coeff e)).eval (z : ℝ) = _
      rw [hAeq]; simp
    · intro b _ hb; rw [if_neg (fun h => hb h.symm), mul_zero]
    · simp
  have hA0eval : A.coeff 0 = ∑ k : Z', A.eval (k : ℝ) * (L k).eval 0 := by
    have h0mem : (0 : ℝ) ∈ ({0} : Finset ℝ) := mem_singleton_self 0
    have e1 : A.coeff 0 = (ev S {0} (fun e : S => A.coeff e)) ⟨0, h0mem⟩ := by
      show A.coeff 0 = (poly S (fun e => A.coeff e)).eval 0
      rw [hAeq, coeff_zero_eq_eval_zero]
    rw [e1, hcomb, map_sum, Finset.sum_apply]
    apply sum_congr rfl; intro k _
    rw [map_smul, Pi.smul_apply, smul_eq_mul]; rfl
  -- borne |L_k(0)| ≤ β^{−(l−1)}
  have hLk : ∀ k : Z', |(L k).eval 0| * β ^ (l - 1) ≤ 1 := by
    intro k
    set D : ℝ[X] := ((Z'.erase k).val.map (fun q => X - C q)).prod with hD
    have hLne : L k ≠ 0 := by
      intro h; have := hLz k k; rw [h] at this; simp at this
    have hdvd : D ∣ L k := by
      rw [hD, Multiset.prod_X_sub_C_dvd_iff_le_roots hLne, Multiset.le_iff_subset (Z'.erase k).nodup]
      intro q hq
      have hq' : q ∈ Z'.erase k := hq
      rw [mem_roots hLne, IsRoot]
      have := hLz k ⟨q, (mem_erase.mp hq').2⟩
      rw [this, if_neg (fun h => (mem_erase.mp hq').1 (congrArg Subtype.val h))]
    obtain ⟨R, hR⟩ := hdvd
    have hRne : R ≠ 0 := by intro h; rw [h, mul_zero] at hR; exact hLne hR
    have hV := sv_prod_mul (Z'.erase k).val (fun q hq => hpos q (mem_of_mem_erase hq)) R hRne
    rw [← hD, ← hR] at hV
    have h1 := sv_add_one_le _ hLne
    have h2 := card_le_card (support_poly S (cL k))
    have hcardE : Multiset.card (Z'.erase k).val = l - 1 := by
      rw [card_val, card_erase_of_mem k.2, hZ'c]
    have hR0 : R.signVariations = 0 := by
      have : (L k).support.card ≤ l := h2
      omega
    have hRle := abs_eval_zero_le R hR0 k (hpos k k.2)
    have hDk : (L k).eval (k : ℝ) = D.eval (k : ℝ) * R.eval (k : ℝ) := by rw [hR, eval_mul]
    rw [hLz k k, if_pos rfl] at hDk
    have hD0 : (L k).eval 0 = D.eval 0 * R.eval 0 := by rw [hR, eval_mul]
    have hD0abs : |D.eval 0| ≤ 1 := by
      rw [hD, eval_multiset_prod, Multiset.map_map]
      rw [show (Z'.erase k).val = (Z'.erase k).val from rfl]
      have : ((Z'.erase k).val.map (eval 0 ∘ fun q => X - C q)).prod = ∏ q ∈ Z'.erase k, (0 - q) := by
        simp [Finset.prod_eq_multiset_prod]
      rw [this, abs_prod]
      apply prod_le_one₀ (fun q _ => abs_nonneg _)
      intro q hq; rw [zero_sub, abs_neg, abs_of_pos (hpos q (mem_of_mem_erase hq))]
      exact hle1 q (mem_of_mem_erase hq)
    have hDkabs : β ^ (l - 1) ≤ |D.eval (k : ℝ)| := by
      rw [hD, eval_multiset_prod, Multiset.map_map]
      have : ((Z'.erase k).val.map (eval (k : ℝ) ∘ fun q => X - C q)).prod = ∏ q ∈ Z'.erase k, ((k : ℝ) - q) := by
        simp [Finset.prod_eq_multiset_prod]
      rw [this, abs_prod, ← hcardE, card_val, ← prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ => hβ0.le)
      intro q hq
      exact hsep k (hZ'Z k.2) q (hZ'Z (mem_of_mem_erase hq)) (fun h => (mem_erase.mp hq).1 h.symm)
    have hβpow : 0 < β ^ (l - 1) := by positivity
    have hRk : |R.eval (k : ℝ)| * |D.eval (k : ℝ)| = 1 := by rw [← abs_mul, mul_comm, ← hDk, abs_one]
    calc |(L k).eval 0| * β ^ (l - 1) = |D.eval 0| * |R.eval 0| * β ^ (l - 1) := by
          rw [hD0, abs_mul]
      _ ≤ 1 * |R.eval (k : ℝ)| * |D.eval (k : ℝ)| := by
          apply mul_le_mul (mul_le_mul hD0abs hRle (abs_nonneg _) zero_le_one) hDkabs hβpow.le
            (by positivity)
      _ = 1 := by rw [one_mul, hRk]
  -- conclusion
  have hβpow : 0 < β ^ (l - 1) := by positivity
  have : |A.coeff 0| * β ^ (l - 1) ≤ l * ε := by
    rw [hA0eval]
    calc |∑ k : Z', A.eval (k : ℝ) * (L k).eval 0| * β ^ (l - 1)
        ≤ (∑ k : Z', |A.eval (k : ℝ)| * |(L k).eval 0|) * β ^ (l - 1) := by
          apply mul_le_mul_of_nonneg_right _ hβpow.le
          refine le_trans (abs_sum_le_sum_abs _ _) (le_of_eq ?_)
          apply sum_congr rfl; intro k _; rw [abs_mul]
      _ = ∑ k : Z', |A.eval (k : ℝ)| * (|(L k).eval 0| * β ^ (l - 1)) := by
          rw [sum_mul]; apply sum_congr rfl; intro k _; ring
      _ ≤ ∑ k : Z', ε * 1 := by
          apply sum_le_sum; intro k _
          exact mul_le_mul (hsmall k (hZ'Z k.2)) (hLk k) (by positivity) hε0
      _ = l * ε := by simp [hZ'c, mul_comm]
  have : β ^ (l - 1) ≤ l * ε := by nlinarith
  linarith

end Creux

#print axioms Creux.card_le_sv
#print axioms Creux.lemme_6_2
