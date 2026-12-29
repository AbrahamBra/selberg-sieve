import Mathlib
open Finset

namespace SelbergN

/-- h_k(N) = C(N+k, k) si N ≥ 0, 0 sinon : coefficient de u^N dans (1−u)^{−k−1}. -/
def h (k : ℕ) (N : ℤ) : ℤ := if 0 ≤ N then ((N.toNat + k).choose k : ℤ) else 0

/-- Différences sur une famille de lettres : Σ_{S ⊆ s} (−1)^{|S|} f(N − w(S)). -/
def Del {ι : Type*} (s : Finset ι) (ℓ : ι → ℕ) (f : ℤ → ℤ) (N : ℤ) : ℤ :=
  ∑ S ∈ s.powerset, (-1) ^ S.card * f (N - ∑ i ∈ S, (ℓ i : ℤ))

variable {ι : Type*}

lemma Del_empty (ℓ : ι → ℕ) (f : ℤ → ℤ) (N : ℤ) : Del ∅ ℓ f N = f N := by simp [Del]

lemma Del_insert [DecidableEq ι] (s : Finset ι) (a : ι) (ha : a ∉ s) (ℓ : ι → ℕ) (f : ℤ → ℤ) (N : ℤ) :
    Del (insert a s) ℓ f N = Del s ℓ f N - Del s ℓ f (N - ℓ a) := by
  unfold Del
  rw [sum_powerset_insert ha, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro S hS
  have haS : a ∉ S := fun h => ha (mem_powerset.mp hS h)
  rw [card_insert_of_notMem haS, sum_insert haS, pow_succ]
  ring_nf

lemma Del_union [DecidableEq ι] (s t : Finset ι) (hst : Disjoint s t) (ℓ : ι → ℕ) (f : ℤ → ℤ) (N : ℤ) :
    Del (s ∪ t) ℓ f N = Del s ℓ (Del t ℓ f) N := by
  induction s using Finset.induction_on generalizing N with
  | empty => simp [Del_empty]
  | insert a s ha ih =>
    have hat : a ∉ t := fun h => (disjoint_left.mp hst) (mem_insert_self a s) h
    have hst' : Disjoint s t := disjoint_of_subset_left (subset_insert a s) hst
    rw [insert_union, Del_insert _ _ (by simp [ha, hat]), ih hst', ih hst', Del_insert _ _ ha]

lemma Del_sum (s : Finset ι) (ℓ : ι → ℕ) {α : Type*} (e : Finset α) (F : α → ℤ → ℤ) (N : ℤ) :
    Del s ℓ (fun M => ∑ x ∈ e, F x M) N = ∑ x ∈ e, Del s ℓ (F x) N := by
  unfold Del; simp_rw [mul_sum]; rw [sum_comm]

lemma Del_shift (s : Finset ι) (ℓ : ι → ℕ) (f : ℤ → ℤ) (c N : ℤ) :
    Del s ℓ (fun M => f (M - c)) N = Del s ℓ f (N - c) := by
  unfold Del; apply sum_congr rfl; intro S _; congr 2; ring

lemma h_step (k : ℕ) (N : ℤ) : h (k + 1) N - h (k + 1) (N - 1) = h k N := by
  unfold h
  by_cases h0 : 0 ≤ N
  · by_cases h1 : 0 ≤ N - 1
    · rw [if_pos h0, if_pos h1, if_pos h0]
      obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = (M : ℤ) + 1 := ⟨(N - 1).toNat, by omega⟩
      have e1 : ((M : ℤ) + 1).toNat = M + 1 := by omega
      have e2 : ((M : ℤ) + 1 - 1).toNat = M := by omega
      rw [e1, e2, show M + 1 + (k + 1) = (M + k + 1) + 1 by ring, Nat.choose_succ_succ]
      push_cast; simp only [Nat.succ_eq_add_one]; ring
    · have : N = 0 := by omega
      subst this; simp
  · rw [if_neg h0, if_neg (by omega), if_neg h0]; simp

lemma h_tele (k ℓ : ℕ) (N : ℤ) :
    h (k + 1) N - h (k + 1) (N - ℓ) = ∑ e ∈ range ℓ, h k (N - e) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [sum_range_succ, ← ih, ← h_step k (N - ℓ)]
    push_cast; ring_nf

lemma h_neg (k : ℕ) (N : ℤ) (hN : N < 0) : h k N = 0 := by simp [h, not_le.mpr hN]

/-- Noyau du préfixe, partie « nul aux indices négatifs ». -/
lemma noyau_neg [DecidableEq ι] (s : Finset ι) (p : ι → ℕ) (k0 : ℕ) (N : ℤ) (hN : N < 0) :
    Del s p (h (k0 + s.card)) N = 0 := by
  induction s using Finset.induction_on generalizing N k0 with
  | empty => simp [Del_empty, h_neg _ _ hN]
  | insert a s ha ih =>
    rw [Del_insert _ _ ha, card_insert_of_notMem ha, ← add_assoc,
      show Del s p (h (k0 + s.card + 1)) N - Del s p (h (k0 + s.card + 1)) (N - p a)
        = Del s p (fun M => h (k0 + s.card + 1) M - h (k0 + s.card + 1) (M - p a)) N by
          unfold Del; rw [← sum_sub_distrib]; apply sum_congr rfl; intro S _; ring_nf]
    simp_rw [h_tele]
    rw [Del_sum]
    apply sum_eq_zero; intro e _
    rw [Del_shift, show k0 + s.card = k0 + s.card from rfl]
    exact ih k0 _ (by omega)

/-- Noyau du préfixe, partie « plateau » : avec k = |s| différences, la valeur vaut ∏ p_j dès que
N ≥ Σ (p_j − 1). -/
lemma noyau_plateau [DecidableEq ι] (s : Finset ι) (p : ι → ℕ) (hp : ∀ i ∈ s, 1 ≤ p i) (N : ℤ)
    (hN : ∑ i ∈ s, ((p i : ℤ) - 1) ≤ N) :
    Del s p (h s.card) N = ∏ i ∈ s, (p i : ℤ) := by
  induction s using Finset.induction_on generalizing N with
  | empty =>
    simp only [sum_empty] at hN
    simp [Del_empty, h, hN]
  | insert a s ha ih =>
    have hps : ∀ i ∈ s, 1 ≤ p i := fun i hi => hp i (mem_insert_of_mem hi)
    rw [Del_insert _ _ ha, card_insert_of_notMem ha,
      show Del s p (h (s.card + 1)) N - Del s p (h (s.card + 1)) (N - p a)
        = Del s p (fun M => h (s.card + 1) M - h (s.card + 1) (M - p a)) N by
          unfold Del; rw [← sum_sub_distrib]; apply sum_congr rfl; intro S _; ring_nf]
    simp_rw [h_tele]
    rw [Del_sum, prod_insert ha]
    rw [sum_insert ha] at hN
    have hpa := hp a (mem_insert_self a s)
    rw [sum_congr rfl (g := fun _ => ∏ i ∈ s, (p i : ℤ))]
    · simp
    intro e he
    rw [mem_range] at he
    rw [Del_shift]
    apply ih hps
    omega


/-- φ_n(L) = Σ_{l ≤ min(n, L)} (−1)^l C(n, l). -/
def phi (n : ℕ) (L : ℤ) : ℤ := ∑ l ∈ range (n + 1), if (l : ℤ) ≤ L then (-1) ^ l * (n.choose l : ℤ) else 0

lemma phi_neg (n : ℕ) (L : ℤ) (hL : L < 0) : phi n L = 0 := by
  unfold phi; apply sum_eq_zero; intro l _; rw [if_neg (by omega)]

lemma phi_ge (m : ℕ) (L : ℤ) (hL : (m : ℤ) + 1 ≤ L) : phi (m + 1) L = 0 := by
  unfold phi
  rw [sum_congr rfl (g := fun l => (-1) ^ l * ((m + 1).choose l : ℤ))]
  · rw [Int.alternating_sum_range_choose_eq_choose, Nat.choose_eq_zero_of_lt (by omega)]; simp
  · intro l hl; rw [mem_range] at hl; rw [if_pos (by omega)]

lemma phi_mid (m i : ℕ) (hi : i ≤ m) :
    phi (m + 1) ((m : ℤ) - i) = (-1) ^ (m - i) * (m.choose i : ℤ) := by
  unfold phi
  rw [← Nat.choose_symm hi, ← Int.alternating_sum_range_choose_eq_choose, ← sum_filter]
  congr 1
  ext l; simp; omega

/-- Évaluation du second paquet, au-dessus du noyau du préfixe, avec un seuil L. -/
lemma packet_eval [DecidableEq ι] (Pk Pn : Finset ι) (ℓ : ι → ℕ) (hp : ∀ i ∈ Pk, 1 ≤ ℓ i)
    (N : ℤ) (L : ℤ)
    (h1 : ∀ T ⊆ Pn, (T.card : ℤ) ≤ L → ∑ i ∈ Pk, ((ℓ i : ℤ) - 1) ≤ N - ∑ i ∈ T, (ℓ i : ℤ))
    (h2 : ∀ T ⊆ Pn, L < T.card → N - ∑ i ∈ T, (ℓ i : ℤ) < 0) :
    Del Pn ℓ (Del Pk ℓ (h Pk.card)) N = (∏ i ∈ Pk, (ℓ i : ℤ)) * phi Pn.card L := by
  unfold Del
  rw [sum_congr rfl (g := fun T => (∏ i ∈ Pk, (ℓ i : ℤ)) *
      (if (T.card : ℤ) ≤ L then (-1) ^ T.card else 0))]
  · rw [← mul_sum, sum_powerset_apply_card (fun c => if (c : ℤ) ≤ L then (-1 : ℤ) ^ c else 0), phi]
    congr 1; apply sum_congr rfl; intro l _
    split_ifs <;> simp [mul_comm]
  · intro T hT
    rw [mem_powerset] at hT
    by_cases hc : (T.card : ℤ) ≤ L
    · rw [if_pos hc]
      have := noyau_plateau Pk ℓ hp _ (h1 T hT hc)
      unfold Del at this; rw [this]; ring
    · rw [if_neg hc, mul_zero]
      have := noyau_neg Pk ℓ 0 _ (h2 T hT (by omega))
      rw [zero_add] at this
      unfold Del at this; rw [this, mul_zero]


/-! ### Inégalités de fenêtre (réelles) -/

lemma fen_bas (k : ℕ) (a X nr s0 wS wT l c : ℝ) (hX : 0 < X) (hnr : 1 ≤ nr)
    (hd : 0 ≤ 1 - 2 * a) (hc : c + l ≤ nr) (hl0 : 0 ≤ l) (hl : l ≤ nr)
    (hS : wS ≤ (a + c * (1 - 2 * a) / nr - (2 * k + 4) / nr ^ 2) * X)
    (hT : wT ≤ l * ((1 - 2 * a) * X / nr + X / nr ^ 3))
    (hs0 : s0 ≤ k * (2 * X / nr ^ 2)) :
    s0 ≤ (1 - a) * X - wS - wT := by
  have hnr0 : 0 < nr := by linarith
  have A1 : (c + l) * (1 - 2 * a) / nr ≤ 1 - 2 * a := by
    rw [div_le_iff₀ hnr0]; nlinarith
  have A2 : l / nr ^ 3 ≤ 1 / nr ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos hnr0 2]
  have key : a + c * (1 - 2 * a) / nr - (2 * k + 4) / nr ^ 2 + (l * (1 - 2 * a) / nr + l / nr ^ 3)
      + k * 2 / nr ^ 2 ≤ 1 - a := by
    have : c * (1 - 2 * a) / nr + l * (1 - 2 * a) / nr = (c + l) * (1 - 2 * a) / nr := by ring
    have h3 : (0:ℝ) ≤ 3 / nr ^ 2 := by positivity
    have : (2 * k + 4) / nr ^ 2 = k * 2 / nr ^ 2 + 1 / nr ^ 2 + 3 / nr ^ 2 := by ring
    linarith
  have e1 : l * ((1 - 2 * a) * X / nr + X / nr ^ 3) = (l * (1 - 2 * a) / nr + l / nr ^ 3) * X := by
    ring
  have e2 : k * (2 * X / nr ^ 2) = (k * 2 / nr ^ 2) * X := by ring
  rw [e1] at hT; rw [e2] at hs0
  nlinarith

lemma fen_haut (k : ℕ) (a X nr wS wT l c : ℝ) (hX : 0 < X) (hnr : 0 < nr)
    (hd : 0 ≤ 1 - 2 * a) (hc : nr ≤ c + l)
    (hS : (a + c * (1 - 2 * a) / nr + (2 * k + 4) / nr ^ 2) * X ≤ wS)
    (hT : l * ((1 - 2 * a) * X / nr) ≤ wT) :
    (1 - a) * X - wS - wT < 0 := by
  have A1 : 1 - 2 * a ≤ (c + l) * (1 - 2 * a) / nr := by
    rw [le_div_iff₀ hnr]; nlinarith
  have h4 : 0 < (2 * k + 4) / nr ^ 2 := by positivity
  have e1 : l * ((1 - 2 * a) * X / nr) = (l * (1 - 2 * a) / nr) * X := by ring
  rw [e1] at hT
  have : (1 - 2 * a) * X ≤ (c * (1 - 2 * a) / nr + l * (1 - 2 * a) / nr) * X := by
    apply mul_le_mul_of_nonneg_right _ hX.le
    have : c * (1 - 2 * a) / nr + l * (1 - 2 * a) / nr = (c + l) * (1 - 2 * a) / nr := by ring
    linarith
  nlinarith

lemma fen_vide (k : ℕ) (a X nr s0 wT l : ℝ) (hX : 0 < X) (hnr : 1 ≤ nr)
    (hd : 0 ≤ 1 - 2 * a) (hl0 : 0 ≤ l) (hl : l ≤ nr) (ha : (2 * k + 1) / nr ^ 2 ≤ a)
    (hT : wT ≤ l * ((1 - 2 * a) * X / nr + X / nr ^ 3))
    (hs0 : s0 ≤ k * (2 * X / nr ^ 2)) :
    s0 ≤ (1 - a) * X - 0 - wT := by
  have hnr0 : 0 < nr := by linarith
  have A1 : l * (1 - 2 * a) / nr ≤ 1 - 2 * a := by
    rw [div_le_iff₀ hnr0]; nlinarith
  have A2 : l / nr ^ 3 ≤ 1 / nr ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos hnr0 2]
  have e1 : l * ((1 - 2 * a) * X / nr + X / nr ^ 3) = (l * (1 - 2 * a) / nr + l / nr ^ 3) * X := by
    ring
  have e2 : k * (2 * X / nr ^ 2) = (k * 2 / nr ^ 2) * X := by ring
  rw [e1] at hT; rw [e2] at hs0
  have : (2 * k + 1) / nr ^ 2 = k * 2 / nr ^ 2 + 1 / nr ^ 2 := by ring
  have key : l * (1 - 2 * a) / nr + l / nr ^ 3 + k * 2 / nr ^ 2 ≤ 1 - a := by linarith
  nlinarith


/-! ### Le plateau du § 4 -/

open Classical in
/-- Compte signé par parité des sous-listes non vides de Y dont le poids normalisé est dans la
cellule i : [a + i d/n, a + (i+1) d/n), d = 1 − 2a, n = m + 1. -/
noncomputable def Pcell (Y : Finset ι) (ℓ : ι → ℕ) (X a : ℝ) (m i : ℕ) : ℤ :=
  ∑ S ∈ Y.powerset.filter (fun S => S.Nonempty ∧
      a + i * (1 - 2 * a) / (m + 1) ≤ (∑ j ∈ S, (ℓ j : ℝ)) / X ∧
      (∑ j ∈ S, (ℓ j : ℝ)) / X < a + (i + 1) * (1 - 2 * a) / (m + 1)),
    (-1) ^ S.card

/-- **Plateau (§ 4)**. Profil = Y ∪ second paquet (n = m+1 lettres de poids dans [d/n, d/n + n⁻³])
∪ préfixe (k lettres de poids dans [n⁻², 2n⁻²]) ; poids normalisé = longueur / X, K = (1−a) X.
Hypothèse d'exclusion (pénalité 2 du § 3 et lettres de Y au-dessus de J) : toute sous-liste non vide
de Y est soit invisible (poids > 1 − a), soit dans une cellule i à distance ≥ (2k+4)/n² des bords.
Alors Q = (∏ p_j) · Σ_i (−1)^{m−i} C(m, i) P_i. -/
theorem plateau [DecidableEq ι] (k m K : ℕ) (a X : ℝ) (Y Pk Pn : Finset ι) (ℓ : ι → ℕ)
    (hYn : Disjoint Y Pn) (hYk : Disjoint Y Pk) (hnk : Disjoint Pn Pk)
    (hk : Pk.card = k) (hn : Pn.card = m + 1)
    (hX : 0 < X) (ha0 : 0 < a) (ha1 : a < 1 / 2) (hK : (K : ℝ) = (1 - a) * X)
    (ha : (2 * k + 1) / ((m : ℝ) + 1) ^ 2 ≤ a)
    (hpre : ∀ i ∈ Pk, X / ((m : ℝ) + 1) ^ 2 ≤ ℓ i ∧ (ℓ i : ℝ) ≤ 2 * X / ((m : ℝ) + 1) ^ 2)
    (hpaq : ∀ i ∈ Pn, (1 - 2 * a) * X / ((m : ℝ) + 1) ≤ ℓ i ∧
      (ℓ i : ℝ) ≤ (1 - 2 * a) * X / ((m : ℝ) + 1) + X / ((m : ℝ) + 1) ^ 3)
    (hY : ∀ S ⊆ Y, S.Nonempty → 1 - a < (∑ j ∈ S, (ℓ j : ℝ)) / X ∨
      ∃ i < m + 1, a + i * (1 - 2 * a) / (m + 1) + (2 * k + 4) / ((m : ℝ) + 1) ^ 2
          ≤ (∑ j ∈ S, (ℓ j : ℝ)) / X ∧
        (∑ j ∈ S, (ℓ j : ℝ)) / X ≤ a + (i + 1) * (1 - 2 * a) / (m + 1) - (2 * k + 4) / ((m : ℝ) + 1) ^ 2) :
    Del (Y ∪ Pn ∪ Pk) ℓ (h k) K =
      (∏ i ∈ Pk, (ℓ i : ℤ)) * ∑ i ∈ range (m + 1), (-1) ^ (m - i) * (m.choose i : ℤ) * Pcell Y ℓ X a m i := by
  classical
  set nr : ℝ := (m : ℝ) + 1 with hnr
  have hnr1 : 1 ≤ nr := by rw [hnr]; linarith [(m.cast_nonneg : (0:ℝ) ≤ m)]
  have hnr0 : 0 < nr := by linarith
  have hd : 0 ≤ 1 - 2 * a := by linarith
  set A : ℤ := ∏ i ∈ Pk, (ℓ i : ℤ)
  -- lettres du préfixe ≥ 1
  have hp1 : ∀ i ∈ Pk, 1 ≤ ℓ i := by
    intro i hi
    have h1 := (hpre i hi).1
    have : (0 : ℝ) < ℓ i := lt_of_lt_of_le (by positivity) h1
    exact_mod_cast this
  -- borne sur s0
  have hs0 : ((∑ i ∈ Pk, ((ℓ i : ℤ) - 1) : ℤ) : ℝ) ≤ k * (2 * X / nr ^ 2) := by
    push_cast
    calc ∑ i ∈ Pk, ((ℓ i : ℝ) - 1) ≤ ∑ i ∈ Pk, (2 * X / nr ^ 2) := by
          apply sum_le_sum; intro i hi; linarith [(hpre i hi).2]
      _ = k * (2 * X / nr ^ 2) := by rw [sum_const, hk, nsmul_eq_mul]
  -- bornes sur le paquet
  have hTb : ∀ T ⊆ Pn, (T.card : ℝ) * ((1 - 2 * a) * X / nr) ≤ ∑ i ∈ T, (ℓ i : ℝ) ∧
      ∑ i ∈ T, (ℓ i : ℝ) ≤ T.card * ((1 - 2 * a) * X / nr + X / nr ^ 3) := by
    intro T hT
    constructor
    · rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ (fun i hi => (hpaq i (hT hi)).1)
    · rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ (fun i hi => (hpaq i (hT hi)).2)
  have hTc : ∀ T ⊆ Pn, (T.card : ℝ) ≤ nr := by
    intro T hT; have := card_le_card hT; rw [hn] at this; rw [hnr]; exact_mod_cast this
  -- décomposition
  have hsplit : Del (Y ∪ Pn ∪ Pk) ℓ (h k) K = Del Y ℓ (Del Pn ℓ (Del Pk ℓ (h Pk.card))) K := by
    rw [union_assoc, Del_union _ _ (disjoint_union_right.mpr ⟨hYn, hYk⟩), hk]
    congr 1; funext N; exact Del_union _ _ hnk _ _ _
  rw [hsplit]
  -- valeur pour chaque S
  set coef : ℕ → ℤ := fun i => (-1) ^ (m - i) * (m.choose i : ℤ)
  let cell : ℕ → Finset ι → Prop := fun i S => S.Nonempty ∧
      a + i * (1 - 2 * a) / (m + 1) ≤ (∑ j ∈ S, (ℓ j : ℝ)) / X ∧
      (∑ j ∈ S, (ℓ j : ℝ)) / X < a + (i + 1) * (1 - 2 * a) / (m + 1)
  have hval : ∀ S ⊆ Y, Del Pn ℓ (Del Pk ℓ (h Pk.card)) ((K : ℤ) - ∑ i ∈ S, (ℓ i : ℤ)) =
      A * ∑ i ∈ range (m + 1), if cell i S then coef i else 0 := by
    intro S hS
    rcases S.eq_empty_or_nonempty with h0 | hne
    · -- sous-liste vide : seuil L = m + 1
      subst h0
      rw [packet_eval Pk Pn ℓ hp1 _ ((m : ℤ) + 1), hn, phi_ge m _ le_rfl]
      · rw [mul_zero]; symm; rw [mul_eq_zero]; right; apply sum_eq_zero; intro i _
        rw [if_neg]; rintro ⟨hne, _⟩; exact not_nonempty_empty hne
      · intro T hT _
        have hb := hTb T hT
        have := fen_vide k a X nr _ (∑ i ∈ T, (ℓ i : ℝ)) T.card hX hnr1 hd (by positivity)
          (hTc T hT) ha hb.2 hs0
        rw [← hK] at this
        have h' : ((∑ i ∈ Pk, ((ℓ i : ℤ) - 1) : ℤ) : ℝ) ≤
            (((K : ℤ) - ∑ i ∈ (∅ : Finset ι), (ℓ i : ℤ) - ∑ i ∈ T, (ℓ i : ℤ) : ℤ) : ℝ) := by
          push_cast at this ⊢; simpa using this
        exact_mod_cast h'
      · intro T hT hlt
        have := card_le_card hT; rw [hn] at this; omega
    · rcases hY S hS hne with hinv | ⟨i0, hi0, hlo, hhi⟩
      · -- invisible : seuil −1
        rw [packet_eval Pk Pn ℓ hp1 _ (-1), phi_neg _ _ (by norm_num)]
        · rw [mul_zero, sum_eq_zero, mul_zero]
          intro i hi; rw [mem_range] at hi
          rw [if_neg]; rintro ⟨_, _, hlt⟩
          have : a + (i + 1) * (1 - 2 * a) / (m + 1) ≤ 1 - a := by
            have hi' : (i : ℝ) + 1 ≤ m + 1 := by exact_mod_cast hi
            have : (i + 1) * (1 - 2 * a) / (m + 1) ≤ 1 - 2 * a := by
              rw [div_le_iff₀ (by positivity)]; nlinarith
            linarith
          linarith
        · intro T _ hT; omega
        · intro T hT _
          have hwT : 0 ≤ ∑ i ∈ T, (ℓ i : ℝ) := by positivity
          have : (1 - a) * X < ∑ j ∈ S, (ℓ j : ℝ) := by
            have := (lt_div_iff₀ hX).mp hinv; linarith
          have h' : (((K : ℤ) - ∑ i ∈ S, (ℓ i : ℤ) - ∑ i ∈ T, (ℓ i : ℤ) : ℤ) : ℝ) < 0 := by
            push_cast; rw [hK]; linarith
          exact_mod_cast h'
      · -- cellule i0 : seuil m − i0
        have hi0m : i0 ≤ m := by omega
        rw [packet_eval Pk Pn ℓ hp1 _ ((m : ℤ) - i0), hn, phi_mid m i0 hi0m]
        · congr 1
          rw [sum_eq_single_of_mem i0 (mem_range.mpr hi0)]
          · rw [if_pos]
            refine ⟨hne, ?_, ?_⟩
            · have : (0:ℝ) ≤ (2 * k + 4) / nr ^ 2 := by positivity
              rw [← hnr]; linarith
            · have : (0:ℝ) < (2 * k + 4) / nr ^ 2 := by positivity
              rw [← hnr]; linarith
          · intro j _ hj
            rw [if_neg]; rintro ⟨_, hjlo, hjhi⟩
            rw [← hnr] at hjlo hjhi
            have h4 : (0:ℝ) < (2 * k + 4) / nr ^ 2 := by positivity
            have c1 : (i0 : ℝ) * (1 - 2 * a) / nr < (j + 1) * (1 - 2 * a) / nr := by linarith
            have c2 : (j : ℝ) * (1 - 2 * a) / nr < (i0 + 1) * (1 - 2 * a) / nr := by linarith
            have hpos : (0:ℝ) < (1 - 2 * a) / nr := by apply div_pos <;> linarith
            rw [mul_div_assoc, mul_div_assoc] at c1 c2
            have d1 := lt_of_mul_lt_mul_right c1 hpos.le
            have d2 := lt_of_mul_lt_mul_right c2 hpos.le
            have : (i0 : ℝ) < j + 1 := d1
            have : (j : ℝ) < i0 + 1 := d2
            have : i0 < j + 1 := by exact_mod_cast d1
            have : j < i0 + 1 := by exact_mod_cast d2
            omega
        · intro T hT hc
          have hb := hTb T hT
          have hcR : (T.card : ℝ) ≤ m - i0 := by
            have : (T.card : ℤ) ≤ m - i0 := hc
            have : T.card ≤ m - i0 := by omega
            have : (T.card : ℝ) ≤ ((m - i0 : ℕ) : ℝ) := by exact_mod_cast this
            rwa [Nat.cast_sub hi0m] at this
          have hS' : ∑ j ∈ S, (ℓ j : ℝ) ≤ (a + ((i0 : ℝ) + 1) * (1 - 2 * a) / nr - (2 * k + 4) / nr ^ 2) * X := by
            rwa [div_le_iff₀ hX] at hhi
          have := fen_bas k a X nr _ (∑ j ∈ S, (ℓ j : ℝ)) (∑ i ∈ T, (ℓ i : ℝ)) T.card ((i0 : ℝ) + 1) hX hnr1 hd
            (by rw [hnr]; linarith) (by positivity) (hTc T hT) hS' hb.2 hs0
          rw [← hK] at this
          have h' : ((∑ i ∈ Pk, ((ℓ i : ℤ) - 1) : ℤ) : ℝ) ≤
              (((K : ℤ) - ∑ i ∈ S, (ℓ i : ℤ) - ∑ i ∈ T, (ℓ i : ℤ) : ℤ) : ℝ) := by
            push_cast at this ⊢; linarith
          exact_mod_cast h'
        · intro T hT hc
          have hb := hTb T hT
          have hcR : (m : ℝ) - i0 + 1 ≤ T.card := by
            have : (m : ℤ) - i0 + 1 ≤ T.card := by omega
            exact_mod_cast this
          have hS' : (a + (i0 : ℝ) * (1 - 2 * a) / nr + (2 * k + 4) / nr ^ 2) * X ≤ ∑ j ∈ S, (ℓ j : ℝ) := by
            rwa [le_div_iff₀ hX] at hlo
          have := fen_haut k a X nr (∑ j ∈ S, (ℓ j : ℝ)) (∑ i ∈ T, (ℓ i : ℝ)) T.card (i0 : ℝ) hX hnr0 hd
            (by rw [hnr]; linarith) hS' hb.1
          rw [← hK] at this
          have h' : (((K : ℤ) - ∑ i ∈ S, (ℓ i : ℤ) - ∑ i ∈ T, (ℓ i : ℤ) : ℤ) : ℝ) < 0 := by
            push_cast; linarith
          exact_mod_cast h'
  -- regroupement
  have hD : ∀ F : ℤ → ℤ, Del Y ℓ F K = ∑ S ∈ Y.powerset, (-1) ^ S.card * F ((K : ℤ) - ∑ i ∈ S, (ℓ i : ℤ)) :=
    fun F => rfl
  rw [hD, sum_congr rfl (g := fun S => (-1) ^ S.card * (A * ∑ i ∈ range (m + 1), if cell i S then coef i else 0))]
  · simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    unfold Pcell
    rw [sum_filter, mul_sum, mul_sum]
    apply sum_congr rfl
    intro S _
    by_cases hc : cell i S
    · rw [if_pos hc, if_pos hc]; ring
    · rw [if_neg hc, if_neg hc]; ring
  · intro S hS
    rw [hval S (mem_powerset.mp hS)]


/-! ### Réflexion (§ 4) -/

/-- Indice suspect (§ 4) : i ≤ (1/2 − α) m et il existe des entiers d_0, …, d_i, d_i ≠ 0,
Σ |d_j| ≤ M, avec Σ_{j ≤ i} d_j C(m, j) = 0. -/
def Suspect (m M : ℕ) (α : ℝ) (i : ℕ) : Prop :=
  (i : ℝ) ≤ (1 / 2 - α) * m ∧ ∃ d : ℕ → ℤ, d i ≠ 0 ∧ ∑ j ∈ range (i + 1), |d j| ≤ M ∧
    ∑ j ∈ range (i + 1), d j * (m.choose j : ℤ) = 0

/-- **Réflexion (§ 4)**. m pair (n impair). Si Q/A = Σ (−1)^{m−i} C(m,i) P_i est nul, si les
cellules à distance ≤ αm du milieu sont de compte nul (exclusion du demi), si Σ|P_i| ≤ M
(pénalité 1) et si les cellules suspectes et leurs réfléchies sont de compte nul (pénalité 4),
alors P_i = −P_{m−i} pour tout i. -/
theorem reflexion (m M : ℕ) (hm : Even m) (α : ℝ) (hα : 0 ≤ α) (P : ℕ → ℤ)
    (hQ : ∑ i ∈ range (m + 1), (-1) ^ (m - i) * (m.choose i : ℤ) * P i = 0)
    (hmid : ∀ i ≤ m, (1 / 2 - α) * m ≤ (i : ℝ) → (i : ℝ) ≤ (1 / 2 + α) * m → P i = 0)
    (hnorm : ∑ i ∈ range (m + 1), |P i| ≤ M)
    (hsusp : ∀ i, Suspect m M α i → P i = 0 ∧ P (m - i) = 0) :
    ∀ i ≤ m, P i = -P (m - i) := by
  obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t := by obtain ⟨t, ht⟩ := hm; exact ⟨t, by omega⟩
  set m := 2 * t with hmdef
  have hmR : (m : ℝ) = 2 * t := by rw [hmdef]; push_cast; ring
  -- e_j = (−1)^j (P_j + P_{m−j})
  set e : ℕ → ℤ := fun j => (-1) ^ j * (P j + P (m - j)) with he
  have hPt : P t = 0 := hmid t (by omega) (by rw [hmR]; nlinarith [(t.cast_nonneg : (0:ℝ) ≤ t)])
    (by rw [hmR]; nlinarith [(t.cast_nonneg : (0:ℝ) ≤ t)])
  -- Σ_{j<t} e_j C(m,j) = 0
  have hsum : ∑ j ∈ range t, e j * (m.choose j : ℤ) = 0 := by
    set f : ℕ → ℤ := fun i => (-1) ^ (m - i) * (m.choose i : ℤ) * P i
    have hf : ∀ i ≤ m, f i = (-1) ^ i * (m.choose i : ℤ) * P i := by
      intro i hi
      simp only [f]
      congr 2
      rw [show m - i = (m - i) from rfl]
      have : (-1 : ℤ) ^ (m - i) * (-1) ^ i = 1 := by
        rw [← pow_add, show m - i + i = 2 * t by omega, pow_mul]; simp
      have h2 : (-1 : ℤ) ^ i * (-1) ^ i = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
      calc (-1 : ℤ) ^ (m - i) = (-1) ^ (m - i) * ((-1) ^ i * (-1) ^ i) := by rw [h2, mul_one]
        _ = ((-1) ^ (m - i) * (-1) ^ i) * (-1) ^ i := by ring
        _ = (-1) ^ i := by rw [this, one_mul]
    have hsplit : ∑ i ∈ range (m + 1), f i =
        ∑ j ∈ range t, f j + f t + ∑ j ∈ range t, f (m - j) := by
      rw [show m + 1 = (t + 1) + t by omega, sum_range_add, sum_range_succ]
      congr 1
      rw [← sum_range_reflect]
      apply sum_congr rfl; intro j hj; rw [mem_range] at hj
      congr 1; omega
    have hft : f t = 0 := by simp [f, hPt]
    rw [hsplit, hft, add_zero, ← sum_add_distrib] at hQ
    rw [← hQ]
    apply sum_congr rfl; intro j hj; rw [mem_range] at hj
    rw [hf j (by omega), hf (m - j) (by omega), Nat.choose_symm (by omega)]
    simp only [he]
    have : (-1 : ℤ) ^ (m - j) = (-1) ^ j := by
      have h1 : (-1 : ℤ) ^ (m - j) * (-1) ^ j = 1 := by
        rw [← pow_add, show m - j + j = 2 * t by omega, pow_mul]; simp
      have h2 : (-1 : ℤ) ^ j * (-1) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
      calc (-1 : ℤ) ^ (m - j) = (-1) ^ (m - j) * ((-1) ^ j * (-1) ^ j) := by rw [h2, mul_one]
        _ = ((-1) ^ (m - j) * (-1) ^ j) * (-1) ^ j := by ring
        _ = (-1) ^ j := by rw [h1, one_mul]
    rw [this]; ring
  -- tous les e_j (j < t) sont nuls
  have hzero : ∀ j < t, e j = 0 := by
    by_contra hc
    push Not at hc
    set F := (range t).filter (fun j => e j ≠ 0)
    have hF : F.Nonempty := by
      obtain ⟨j, hj, hej⟩ := hc; exact ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, hej⟩⟩
    set i := F.max' hF
    have hiF : i ∈ F := max'_mem F hF
    have hit : i < t := mem_range.mp (mem_filter.mp hiF).1
    have hei : e i ≠ 0 := (mem_filter.mp hiF).2
    have habove : ∀ j, i < j → j < t → e j = 0 := by
      intro j hij hjt
      by_contra hej
      have : j ∈ F := mem_filter.mpr ⟨mem_range.mpr hjt, hej⟩
      have := le_max' F j this
      omega
    -- i est sous la fenêtre du milieu
    have hiw : (i : ℝ) < (1 / 2 - α) * m := by
      by_contra hw
      push Not at hw
      have h1 : P i = 0 := hmid i (by omega) hw (by
        have : (i : ℝ) ≤ t := by exact_mod_cast hit.le
        rw [hmR]; nlinarith [(t.cast_nonneg : (0:ℝ) ≤ t)])
      have h2 : P (m - i) = 0 := hmid (m - i) (by omega)
        (by rw [Nat.cast_sub (by omega), hmR]
            have : (i : ℝ) ≤ t := by exact_mod_cast hit.le
            nlinarith [(t.cast_nonneg : (0:ℝ) ≤ t)])
        (by rw [Nat.cast_sub (by omega)]; rw [hmR] at hw ⊢; linarith)
      exact hei (by simp [he, h1, h2])
    -- i serait suspect
    have hS : Suspect m M α i := by
      refine ⟨hiw.le, fun j => if j ≤ i then e j else 0, by simp [hei], ?_, ?_⟩
      · calc ∑ j ∈ range (i + 1), |(if j ≤ i then e j else 0)|
            = ∑ j ∈ range (i + 1), |P j + P (m - j)| := by
              apply sum_congr rfl; intro j hj; rw [mem_range] at hj
              rw [if_pos (by omega)]; simp [he, abs_mul]
          _ ≤ ∑ j ∈ range (i + 1), (|P j| + |P (m - j)|) := sum_le_sum fun j _ => abs_add_le _ _
          _ = ∑ j ∈ range (i + 1) ∪ (range (i + 1)).image (fun j => m - j), |P j| := by
              rw [sum_add_distrib, sum_union, sum_image]
              · intro x hx y hy hxy; simp only [coe_range, Set.mem_Iio] at hx hy
                dsimp only at hxy; omega
              · rw [disjoint_left]; intro x hx hx'
                rw [mem_image] at hx'; obtain ⟨y, hy, rfl⟩ := hx'
                rw [mem_range] at hx hy; omega
          _ ≤ ∑ j ∈ range (m + 1), |P j| := by
              apply sum_le_sum_of_subset_of_nonneg
              · intro x hx; rw [mem_union, mem_image] at hx; rw [mem_range]
                rcases hx with hx | ⟨y, _, rfl⟩
                · rw [mem_range] at hx; omega
                · omega
              · intro _ _ _; exact abs_nonneg _
          _ ≤ M := hnorm
      · have h1 : ∑ j ∈ range (i + 1), (if j ≤ i then e j else 0) * (m.choose j : ℤ) =
            ∑ j ∈ range (i + 1), e j * (m.choose j : ℤ) := by
          apply sum_congr rfl; intro j hj; rw [mem_range] at hj; rw [if_pos (by omega)]
        rw [h1, ← hsum, ← sum_range_add_sum_Ico _ (show i + 1 ≤ t by omega)]
        rw [sum_eq_zero (s := Ico (i + 1) t), add_zero]
        intro j hj; rw [mem_Ico] at hj
        rw [habove j (by omega) hj.2, zero_mul]
    obtain ⟨h1, h2⟩ := hsusp i hS
    exact hei (by simp [he, h1, h2])
  -- conclusion
  intro i hi
  rcases lt_trichotomy i t with h | h | h
  · have := hzero i h
    simp only [he] at this
    have : P i + P (m - i) = 0 := by
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 (pow_ne_zero _ (by norm_num))
      · exact h0
    linarith
  · subst h; rw [show 2 * i - i = i by omega, hPt]; simp
  · have := hzero (m - i) (by omega)
    simp only [he] at this
    have : P (m - i) + P (m - (m - i)) = 0 := by
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 (pow_ne_zero _ (by norm_num))
      · exact h0
    rw [show m - (m - i) = i by omega] at this
    linarith


/-- Lien entre l'exclusion du demi (en poids) et la fenêtre d'indices de `reflexion` :
une sous-liste de la cellule i avec |i − m/2| ≤ αm pèse à moins de 2α du demi dès que
1/(2n) ≤ α (n = m + 1). -/
lemma cellule_pres_du_demi (m i : ℕ) (a α y : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1 / 2)
    (hα : 1 / (2 * ((m : ℝ) + 1)) ≤ α)
    (hlo : (1 / 2 - α) * m ≤ (i : ℝ)) (hhi : (i : ℝ) ≤ (1 / 2 + α) * m)
    (hy1 : a + i * (1 - 2 * a) / (m + 1) ≤ y) (hy2 : y < a + (i + 1) * (1 - 2 * a) / (m + 1)) :
    |y - 1 / 2| ≤ 2 * α := by
  have hn : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  set d := 1 - 2 * a
  have hd0 : 0 ≤ d := by simp only [d]; linarith
  have hd1 : d ≤ 1 := by simp only [d]; linarith
  -- 1/2 = a + (m/2 + 1/2) d / (m+1)
  have hhalf : (1 : ℝ) / 2 = a + ((m : ℝ) / 2 + 1 / 2) * d / (m + 1) := by
    field_simp; simp only [d]; ring
  have hα0 : 0 ≤ α := le_trans (by positivity) hα
  have key1 : |(i : ℝ) - m / 2| ≤ α * m := by
    rw [abs_le]; constructor <;> nlinarith
  have hm1 : (m : ℝ) / (m + 1) ≤ 1 := by rw [div_le_one hn]; linarith
  rw [abs_le]
  constructor
  · -- y − 1/2 ≥ (i − m/2 − 1/2) d/(m+1)
    have : y - 1 / 2 ≥ ((i : ℝ) - m / 2 - 1 / 2) * d / (m + 1) := by
      have e : a + i * d / (m + 1) - (a + ((m : ℝ) / 2 + 1 / 2) * d / (m + 1))
          = ((i : ℝ) - m / 2 - 1 / 2) * d / (m + 1) := by ring
      linarith
    have h2 : ((i : ℝ) - m / 2 - 1 / 2) * d / (m + 1) ≥ -(α * m + 1 / 2) / (m + 1) := by
      rw [ge_iff_le, div_le_div_iff_of_pos_right hn]
      have := (abs_le.mp key1).1
      nlinarith
    have h3 : (α * m + 1 / 2) / (m + 1) ≤ 2 * α := by
      rw [div_le_iff₀ hn]
      have : 1 / 2 ≤ α * ((m : ℝ) + 1) := by
        rw [div_le_iff₀ (by positivity)] at hα; linarith
      nlinarith
    have : -(α * m + 1 / 2) / (m + 1) = -((α * m + 1 / 2) / (m + 1)) := by ring
    linarith
  · have : y - 1 / 2 ≤ ((i : ℝ) - m / 2 + 1 / 2) * d / (m + 1) := by
      have e : a + ((i : ℝ) + 1) * d / (m + 1) - (a + ((m : ℝ) / 2 + 1 / 2) * d / (m + 1))
          = ((i : ℝ) - m / 2 + 1 / 2) * d / (m + 1) := by ring
      linarith
    have h2 : ((i : ℝ) - m / 2 + 1 / 2) * d / (m + 1) ≤ (α * m + 1 / 2) / (m + 1) := by
      rw [div_le_div_iff_of_pos_right hn]
      have := (abs_le.mp key1).2
      nlinarith
    have h3 : (α * m + 1 / 2) / (m + 1) ≤ 2 * α := by
      rw [div_le_iff₀ hn]
      have : 1 / 2 ≤ α * ((m : ℝ) + 1) := by
        rw [div_le_iff₀ (by positivity)] at hα; linarith
      nlinarith
    linarith


/-! ### Fin du § 4 et § 5 : poids réels normalisés w -/

section Recouvrement

variable [DecidableEq ι]

/-- Pénalité 3 (§ 3) comme exclusion absolue (R < 1) : aucune combinaison non vide de lettres
distinctes de Y, à coefficients dans {−1, 1, 2}, de poids total (support) visible ≤ 1 − a,
n'approche t ∈ {0, 1} à 10/n près. -/
def Penal3 (Y : Finset ι) (w : ι → ℝ) (a nr : ℝ) : Prop :=
  ∀ c : ι → ℤ, (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1 ∨ c i = 2) → (∀ i, i ∉ Y → c i = 0) →
    (∃ i ∈ Y, c i ≠ 0) → ∑ i ∈ Y.filter (fun i => c i ≠ 0), w i ≤ 1 - a →
    ∀ t : ℝ, (t = 0 ∨ t = 1) → 10 / nr < |∑ i ∈ Y, (c i : ℝ) * w i - t|

/-- Deux sous-listes disjointes, pas toutes deux vides, de poids total visible, sont écartées
de plus de 10/n (pénalité 3 avec c = ±1, t = 0). -/
lemma ecart_disjoint (Y : Finset ι) (w : ι → ℝ) (a nr : ℝ) (hP : Penal3 Y w a nr)
    (A B : Finset ι) (hA : A ⊆ Y) (hB : B ⊆ Y) (hAB : Disjoint A B) (hne : (A ∪ B).Nonempty)
    (hvis : ∑ i ∈ A, w i + ∑ i ∈ B, w i ≤ 1 - a) :
    10 / nr < |∑ i ∈ A, w i - ∑ i ∈ B, w i| := by
  classical
  set c : ι → ℤ := fun i => if i ∈ A then 1 else if i ∈ B then -1 else 0
  have hc : ∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1 ∨ c i = 2 := by
    intro i; simp only [c]; split_ifs <;> simp
  have hcY : ∀ i, i ∉ Y → c i = 0 := by
    intro i hi; simp only [c]
    rw [if_neg (fun h => hi (hA h)), if_neg (fun h => hi (hB h))]
  have hsupp : Y.filter (fun i => c i ≠ 0) = A ∪ B := by
    ext i; simp only [mem_filter, mem_union, c]
    constructor
    · rintro ⟨_, h⟩; split_ifs at h with h1 h2 <;> tauto
    · rintro (h | h)
      · exact ⟨hA h, by rw [if_pos h]; norm_num⟩
      · have : i ∉ A := fun h' => disjoint_left.mp hAB h' h
        exact ⟨hB h, by rw [if_neg this, if_pos h]; norm_num⟩
  have hsum : ∑ i ∈ Y, (c i : ℝ) * w i = ∑ i ∈ A, w i - ∑ i ∈ B, w i := by
    have hpt : ∀ i, (c i : ℝ) * w i = (if i ∈ A then w i else 0) - (if i ∈ B then w i else 0) := by
      intro i; simp only [c]
      by_cases h1 : i ∈ A
      · have : i ∉ B := fun h' => disjoint_left.mp hAB h1 h'
        simp [h1, this]
      · by_cases h2 : i ∈ B <;> simp [h1, h2]
    simp_rw [hpt]
    rw [sum_sub_distrib, sum_ite_mem, sum_ite_mem, inter_eq_right.mpr hA, inter_eq_right.mpr hB]
  have hne' : ∃ i ∈ Y, c i ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, ?_, ?_⟩
    · rcases mem_union.mp hi with h | h; exact hA h; exact hB h
    · rw [← hsupp] at hi; exact (mem_filter.mp hi).2
  have hw : ∑ i ∈ Y.filter (fun i => c i ≠ 0), w i ≤ 1 - a := by
    rw [hsupp, sum_union hAB]; exact hvis
  have := hP c hc hcY hne' hw 0 (Or.inl rfl)
  rwa [hsum, sub_zero] at this

/-- Deux sous-listes qui se chevauchent, de réunion visible, ont une somme écartée de 1 de plus
de 10/n (pénalité 3 avec c = 2 sur l'intersection, 1 ailleurs, t = 1). -/
lemma ecart_chevauche (Y : Finset ι) (w : ι → ℝ) (a nr : ℝ) (hP : Penal3 Y w a nr)
    (S T : Finset ι) (hS : S ⊆ Y) (hT : T ⊆ Y) (hST : (S ∩ T).Nonempty)
    (hvis : ∑ i ∈ S ∪ T, w i ≤ 1 - a) :
    10 / nr < |∑ i ∈ S, w i + ∑ i ∈ T, w i - 1| := by
  classical
  set c : ι → ℤ := fun i => (if i ∈ S then 1 else 0) + (if i ∈ T then 1 else 0)
  have hc : ∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1 ∨ c i = 2 := by
    intro i; simp only [c]; split_ifs <;> simp
  have hcY : ∀ i, i ∉ Y → c i = 0 := by
    intro i hi; simp only [c]
    rw [if_neg (fun h => hi (hS h)), if_neg (fun h => hi (hT h))]; rfl
  have hsupp : Y.filter (fun i => c i ≠ 0) = S ∪ T := by
    ext i; simp only [mem_filter, mem_union, c]
    constructor
    · rintro ⟨_, h⟩; by_contra hh; push Not at hh; simp [hh.1, hh.2] at h
    · rintro (h | h)
      · refine ⟨hS h, ?_⟩; rw [if_pos h]; split_ifs <;> norm_num
      · refine ⟨hT h, ?_⟩; rw [if_pos h]; split_ifs <;> norm_num
  have hsum : ∑ i ∈ Y, (c i : ℝ) * w i = ∑ i ∈ S, w i + ∑ i ∈ T, w i := by
    have hpt : ∀ i, (c i : ℝ) * w i = (if i ∈ S then w i else 0) + (if i ∈ T then w i else 0) := by
      intro i; simp only [c]; push_cast; split_ifs <;> ring
    simp_rw [hpt]
    rw [sum_add_distrib, sum_ite_mem, sum_ite_mem, inter_eq_right.mpr hS, inter_eq_right.mpr hT]
  have hne' : ∃ i ∈ Y, c i ≠ 0 := by
    obtain ⟨i, hi⟩ := hST
    have hiS := (mem_inter.mp hi).1
    refine ⟨i, hS hiS, ?_⟩
    have : i ∈ Y.filter (fun i => c i ≠ 0) := by rw [hsupp]; exact mem_union_left _ hiS
    exact (mem_filter.mp this).2
  have hw : ∑ i ∈ Y.filter (fun i => c i ≠ 0), w i ≤ 1 - a := by rw [hsupp]; exact hvis
  have := hP c hc hcY hne' hw 1 (Or.inr rfl)
  rwa [hsum] at this

open Classical in
/-- Compte signé des sous-listes non vides de Y dans la cellule i, en poids normalisés w. -/
noncomputable def PcW (Y : Finset ι) (w : ι → ℝ) (a : ℝ) (m i : ℕ) : ℤ :=
  ∑ S ∈ Y.powerset.filter (fun S => S.Nonempty ∧
      a + i * (1 - 2 * a) / (m + 1) ≤ ∑ j ∈ S, w j ∧
      ∑ j ∈ S, w j < a + (i + 1) * (1 - 2 * a) / (m + 1)), (-1) ^ S.card

/-- `Pcell` (longueurs entières ℓ, échelle X) est `PcW` pour les poids w = ℓ / X. -/
lemma Pcell_eq_PcW (Y : Finset ι) (ℓ : ι → ℕ) (X a : ℝ) (m i : ℕ) :
    Pcell Y ℓ X a m i = PcW Y (fun j => (ℓ j : ℝ) / X) a m i := by
  unfold Pcell PcW; simp_rw [← sum_div]

lemma sum_mono_sub {S T : Finset ι} (w : ι → ℝ) (hST : S ⊆ T) (h0 : ∀ i ∈ T, 0 ≤ w i) :
    ∑ i ∈ S, w i ≤ ∑ i ∈ T, w i :=
  sum_le_sum_of_subset_of_nonneg hST (fun i hi _ => h0 i hi)

/-- **Fin du § 4 : unicité dans la cellule et complément disjoint.** Si Q = 0 (sous la forme
P_i = −P_{m−i}), toute sous-liste S de Y de poids dans [1/2 − 0,7ρ, 1/2 − 0,3ρ] possède un
complément T ⊆ Y disjoint, avec |w(S) + w(T) − 1| ≤ 1/n, et toutes les lettres de S ∪ T sont
sous le demi (H = 0). -/
theorem complement (Y : Finset ι) (w : ι → ℝ) (a ρ η : ℝ) (m : ℕ)
    (hP : Penal3 Y w a ((m : ℝ) + 1))
    (hη0 : 0 < η) (hwη : ∀ i ∈ Y, η ≤ w i)
    (hrefl : ∀ i ≤ m, PcW Y w a m i = -PcW Y w a m (m - i))
    (ha0 : 0 < a) (haρ : a ≤ ρ / 5) (hnρ : 1 / ((m : ℝ) + 1) ≤ ρ / 10)
    (haη : 1 / ((m : ℝ) + 1) + a ≤ η) (hρ : ρ ≤ 1 / 10)
    (hH : ∀ i ∈ Y, ¬ (1 / 2 ≤ w i ∧ w i ≤ 1 / 2 + ρ))
    (S : Finset ι) (hSY : S ⊆ Y) (hS1 : 1 / 2 - 7 * ρ / 10 ≤ ∑ i ∈ S, w i)
    (hS2 : ∑ i ∈ S, w i ≤ 1 / 2 - 3 * ρ / 10) :
    ∃ T ⊆ Y, Disjoint S T ∧ |∑ i ∈ S, w i + ∑ i ∈ T, w i - 1| ≤ 1 / ((m : ℝ) + 1) ∧
      ∀ i ∈ S ∪ T, w i < 1 / 2 := by
  classical
  set nr : ℝ := (m : ℝ) + 1 with hnr
  have hnr0 : 0 < nr := by positivity
  have hρ0 : 0 < ρ := by linarith
  have hw0 : ∀ i ∈ Y, 0 ≤ w i := fun i hi => le_trans hη0.le (hwη i hi)
  set d := 1 - 2 * a with hd
  have hd0 : 0 < d := by simp only [d]; linarith
  have hd1 : d ≤ 1 := by simp only [d]; linarith
  have hdn : d / nr ≤ 1 / nr := div_le_div_of_nonneg_right hd1 hnr0.le
  set wS := ∑ i ∈ S, w i with hwS
  -- indice de cellule
  set i := ⌊(wS - a) * nr / d⌋₊ with hi
  have hwa : 0 ≤ wS - a := by linarith
  have hq0 : 0 ≤ (wS - a) * nr / d := by positivity
  have hfl := Nat.floor_le hq0
  have hfl2 := Nat.lt_floor_add_one ((wS - a) * nr / d)
  rw [← hi] at hfl hfl2
  have hlo : a + i * d / nr ≤ wS := by
    have : (i : ℝ) * d / nr ≤ wS - a := by
      rw [div_le_iff₀ hnr0]; rw [le_div_iff₀ hd0] at hfl; nlinarith
    linarith
  have hhi : wS < a + (i + 1) * d / nr := by
    have : wS - a < ((i : ℝ) + 1) * d / nr := by
      rw [lt_div_iff₀ hnr0]; rw [div_lt_iff₀ hd0] at hfl2; nlinarith
    linarith
  have him : i ≤ m := by
    have : (i : ℝ) < nr := by
      have h1 : (wS - a) * nr / d < nr := by
        rw [div_lt_iff₀ hd0]
        have : wS - a < d := by simp only [d]; linarith
        nlinarith
      linarith
    rw [hnr] at this
    have h2 : (i : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast; exact this
    have h3 : i < m + 1 := by exact_mod_cast h2
    omega
  -- unicité dans la cellule
  have hSne : S.Nonempty := by
    by_contra hc; rw [not_nonempty_iff_eq_empty] at hc; subst hc; simp [wS] at hS1; linarith
  have hfilt : Y.powerset.filter (fun S' => S'.Nonempty ∧
      a + i * (1 - 2 * a) / (m + 1) ≤ ∑ j ∈ S', w j ∧
      ∑ j ∈ S', w j < a + (i + 1) * (1 - 2 * a) / (m + 1)) = {S} := by
    ext S'
    simp only [mem_filter, mem_powerset, mem_singleton]
    constructor
    · rintro ⟨hS'Y, _, h1, h2⟩
      by_contra hne
      rw [← hnr, ← hd] at h1 h2
      have hA := sdiff_subset (s := S) (t := S')
      have hB := sdiff_subset (s := S') (t := S)
      have hdis : Disjoint (S \ S') (S' \ S) := disjoint_sdiff_sdiff
      have hun : (S \ S' ∪ S' \ S).Nonempty := by
        by_contra hc
        rw [not_nonempty_iff_eq_empty, union_eq_empty, sdiff_eq_empty_iff_subset,
          sdiff_eq_empty_iff_subset] at hc
        exact hne (Subset.antisymm hc.2 hc.1)
      have e1 : ∑ j ∈ S \ S', w j = wS - ∑ j ∈ S ∩ S', w j := by
        rw [hwS, ← sum_inter_add_sum_sdiff S S']; ring
      have e2 : ∑ j ∈ S' \ S, w j = ∑ j ∈ S', w j - ∑ j ∈ S ∩ S', w j := by
        rw [← sum_inter_add_sum_sdiff S' S, inter_comm]; ring
      have hI : 0 ≤ ∑ j ∈ S ∩ S', w j := sum_nonneg fun j hj => hw0 j (hSY (mem_inter.mp hj).1)
      have hS'w : ∑ j ∈ S', w j < wS + d / nr := by
        have : a + (i + 1) * d / nr = a + i * d / nr + d / nr := by ring
        linarith
      have hS'w2 : wS - d / nr < ∑ j ∈ S', w j := by
        have : a + (i + 1) * d / nr = a + i * d / nr + d / nr := by ring
        linarith
      have := ecart_disjoint Y w a nr hP (S \ S') (S' \ S) (hA.trans hSY) (hB.trans hS'Y) hdis hun
        (by rw [e1, e2]; linarith)
      rw [e1, e2] at this
      have h10 : 1 / nr ≤ 10 / nr := div_le_div_of_nonneg_right (by norm_num) hnr0.le
      have : |wS - ∑ j ∈ S ∩ S', w j - (∑ j ∈ S', w j - ∑ j ∈ S ∩ S', w j)| < 10 / nr := by
        rw [abs_lt]; constructor <;> linarith
      linarith
    · rintro rfl
      refine ⟨hSY, hSne, ?_, ?_⟩
      · rw [← hnr, ← hd]; exact hlo
      · rw [← hnr, ← hd]; exact hhi
  have hPi : PcW Y w a m i = (-1) ^ S.card := by unfold PcW; rw [hfilt, sum_singleton]
  have hPmi : PcW Y w a m (m - i) ≠ 0 := by
    rw [← neg_ne_zero, ← hrefl i him, hPi]; exact pow_ne_zero _ (by norm_num)
  obtain ⟨T, hTf, _⟩ := exists_ne_zero_of_sum_ne_zero hPmi
  simp only [mem_filter, mem_powerset] at hTf
  obtain ⟨hTY, hTne, hT1, hT2⟩ := hTf
  rw [← hnr, ← hd, Nat.cast_sub him] at hT1 hT2
  set wT := ∑ j ∈ T, w j with hwT
  have hsum1 : |wS + wT - 1| ≤ 1 / nr := by
    have e1 : a + i * d / nr + (a + ((m : ℝ) - i) * d / nr) = 1 - d / nr := by
      rw [hnr]; field_simp; simp only [d]; ring
    have e2 : a + (i + 1) * d / nr + (a + ((m : ℝ) - i + 1) * d / nr) = 1 + d / nr := by
      rw [hnr]; field_simp; simp only [d]; ring
    rw [abs_le]; constructor <;> linarith
  have hT0 : 0 ≤ wT := sum_nonneg fun j hj => hw0 j (hTY hj)
  refine ⟨T, hTY, ?_, hsum1, ?_⟩
  · -- disjoint, sinon pénalité 3 avec c = 2 sur l'intersection
    by_contra hc
    rw [not_disjoint_iff_nonempty_inter] at hc
    obtain ⟨x, hx⟩ := hc
    have hxI : η ≤ ∑ j ∈ S ∩ T, w j := by
      calc η ≤ w x := hwη x (hSY (mem_inter.mp hx).1)
        _ ≤ ∑ j ∈ S ∩ T, w j := single_le_sum (fun j hj => hw0 j (hSY (mem_inter.mp hj).1)) hx
    have hU : ∑ j ∈ S ∪ T, w j = wS + wT - ∑ j ∈ S ∩ T, w j := by
      rw [← sum_union_inter]; ring
    have := ecart_chevauche Y w a nr hP S T hSY hTY ⟨x, hx⟩ (by
      rw [hU]; have := (abs_le.mp hsum1).2; linarith)
    have h10 : 1 / nr ≤ 10 / nr := div_le_div_of_nonneg_right (by norm_num) hnr0.le
    linarith
  · intro x hx
    rcases mem_union.mp hx with hxS | hxT
    · have := single_le_sum (fun j hj => hw0 j (hSY hj)) hxS
      linarith
    · have h1 := single_le_sum (fun j hj => hw0 j (hTY hj)) hxT
      have h2 : wT ≤ 1 / 2 + 7 * ρ / 10 + 1 / nr := by
        have := (abs_le.mp hsum1).2; linarith
      by_contra hge
      push Not at hge
      exact hH x (hTY hxT) ⟨hge, by linarith⟩

/-- Groupe (§ 4–5) : sous-liste de Y formée de lettres sous le demi, de poids 1 ± 1/n. -/
def IsGroup (Y : Finset ι) (w : ι → ℝ) (nr : ℝ) (G : Finset ι) : Prop :=
  G ⊆ Y ∧ (∀ i ∈ G, w i < 1 / 2) ∧ |∑ i ∈ G, w i - 1| ≤ 1 / nr

/-- § 5 : deux groupes distincts ne partagent pas un poids ≥ 1/2 + ρ/5. -/
lemma groupes_egaux (Y : Finset ι) (w : ι → ℝ) (a ρ nr : ℝ) (hP : Penal3 Y w a nr)
    (hnr : 0 < nr) (hw0 : ∀ i ∈ Y, 0 ≤ w i) (haρ : a ≤ ρ / 5) (hnρ : 1 / nr ≤ ρ / 10)
    (G1 G2 : Finset ι) (h1 : IsGroup Y w nr G1) (h2 : IsGroup Y w nr G2)
    (hI : 1 / 2 + ρ / 5 ≤ ∑ i ∈ G1 ∩ G2, w i) : G1 = G2 := by
  by_contra hne
  have hun : (G1 \ G2 ∪ G2 \ G1).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty, union_eq_empty, sdiff_eq_empty_iff_subset,
      sdiff_eq_empty_iff_subset] at hc
    exact hne (Subset.antisymm hc.1 hc.2)
  have e1 : ∑ j ∈ G1 \ G2, w j = ∑ j ∈ G1, w j - ∑ j ∈ G1 ∩ G2, w j := by
    rw [← sum_inter_add_sum_sdiff G1 G2]; ring
  have e2 : ∑ j ∈ G2 \ G1, w j = ∑ j ∈ G2, w j - ∑ j ∈ G1 ∩ G2, w j := by
    rw [← sum_inter_add_sum_sdiff G2 G1, inter_comm]; ring
  have a1 := abs_le.mp h1.2.2
  have a2 := abs_le.mp h2.2.2
  have := ecart_disjoint Y w a nr hP (G1 \ G2) (G2 \ G1) (sdiff_subset.trans h1.1)
    (sdiff_subset.trans h2.1) disjoint_sdiff_sdiff hun (by rw [e1, e2]; linarith)
  rw [e1, e2] at this
  have h10 : 2 / nr ≤ 10 / nr := div_le_div_of_nonneg_right (by norm_num) hnr.le
  have h2n : 2 / nr = 1 / nr + 1 / nr := by ring
  have : |∑ j ∈ G1, w j - ∑ j ∈ G1 ∩ G2, w j - (∑ j ∈ G2, w j - ∑ j ∈ G1 ∩ G2, w j)| ≤ 2 / nr := by
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  linarith

/-- C(s, l) / C(r, l) ≤ (s/r)^l pour s ≤ r. -/
lemma choose_ratio (s r l : ℕ) (hsr : s ≤ r) :
    (s.choose l : ℝ) * (r : ℝ) ^ l ≤ (r.choose l : ℝ) * (s : ℝ) ^ l := by
  have hd : s.descFactorial l * r ^ l ≤ r.descFactorial l * s ^ l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
      have h2 : (s - l) * r ≤ (r - l) * s := by
        rcases le_or_gt l s with h | h
        · have : (s - l) * r + l * r = s * r := by rw [← add_mul, Nat.sub_add_cancel h]
          have h' : (r - l) * s + l * s = r * s := by rw [← add_mul, Nat.sub_add_cancel (h.trans hsr)]
          have : l * s ≤ l * r := Nat.mul_le_mul_left _ hsr
          nlinarith
        · rw [Nat.sub_eq_zero_of_le h.le]; simp
      calc (s - l) * s.descFactorial l * (r ^ l * r)
          = (s.descFactorial l * r ^ l) * ((s - l) * r) := by ring
        _ ≤ (r.descFactorial l * s ^ l) * ((r - l) * s) := Nat.mul_le_mul ih h2
        _ = (r - l) * r.descFactorial l * (s ^ l * s) := by ring
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hd
  have hf : (0 : ℝ) < l.factorial := by positivity
  have : (l.factorial : ℝ) * ((s.choose l : ℝ) * (r : ℝ) ^ l) ≤
      (l.factorial : ℝ) * ((r.choose l : ℝ) * (s : ℝ) ^ l) := by
    have := (Nat.cast_le (α := ℝ)).mpr hd; push_cast at this; linarith
  exact le_of_mul_le_mul_left this hf

/-- § 5 : choix de l pour une paire de W ; tout choix de l places de U tombe dans la fenêtre
[1/2 − 0,7ρ, 1/2 − 0,3ρ], et 0,03 r < l ≤ r. -/
lemma fenetre_paire (ρ r wx wy wL : ℝ) (l : ℕ) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 1000)
    (hr : 3 / ρ ≤ r) (hxy1 : 2 / 100 ≤ wx + wy) (hxy2 : wx + wy ≤ 48 / 100)
    (hl : l = ⌊(1 / 2 - ρ / 2 - wx - wy) * r / (1 / 2 - 2 * ρ)⌋₊)
    (hL1 : l * ((1 / 2 - 2 * ρ) / r) ≤ wL) (hL2 : wL ≤ l * ((1 / 2 - 199 * ρ / 100) / r)) :
    1 / 2 - 7 * ρ / 10 ≤ wx + wy + wL ∧ wx + wy + wL ≤ 1 / 2 - 3 * ρ / 10 ∧
      (3 / 100) * r < l ∧ (l : ℝ) ≤ r := by
  set c := 1 / 2 - 2 * ρ with hc
  have hc0 : 0 < c := by simp only [c]; linarith
  have hc1 : c ≤ 1 / 2 := by simp only [c]; linarith
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hrρ : 3 ≤ ρ * r := by rw [div_le_iff₀ hρ0] at hr; linarith
  set D := 1 / 2 - ρ / 2 - wx - wy with hD
  have hD0 : 0 ≤ D := by simp only [D]; linarith
  set q := D * r / c with hq
  have hq0 : 0 ≤ q := by positivity
  have hfl : (l : ℝ) ≤ q := by rw [hl]; exact Nat.floor_le hq0
  have hfl2 : q < l + 1 := by rw [hl]; exact Nat.lt_floor_add_one q
  have hqc : q * c = D * r := by simp only [q]; field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- minorant
    have h1 : (l : ℝ) * (c / r) ≥ (q - 1) * (c / r) := by
      apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (q - 1) * (c / r) = D - c / r := by
      field_simp; linarith [hqc]
    have h3 : c / r ≤ ρ / 5 := by
      rw [div_le_iff₀ hr0]; nlinarith
    simp only [c] at h1 h2 h3 hL1
    simp only [D] at h2
    linarith
  · -- majorant
    have hL2' : wL ≤ q * ((1 / 2 - 199 * ρ / 100) / r) := by
      refine hL2.trans (mul_le_mul_of_nonneg_right hfl ?_)
      apply div_nonneg (by linarith) hr0.le
    have e : q * ((1 / 2 - 199 * ρ / 100) / r) = D + D * (ρ / 100) / c := by
      have : (1 / 2 - 199 * ρ / 100) = c + ρ / 100 := by simp only [c]; ring
      rw [this, hq]
      field_simp
    have hDle : D ≤ 48 / 100 := by simp only [D]; linarith
    have h4 : D * (ρ / 100) / c ≤ ρ / 50 := by
      rw [div_le_iff₀ hc0]
      have : c ≥ 498 / 1000 := by simp only [c]; linarith
      nlinarith
    simp only [D] at e h4
    linarith
  · -- l > 0,03 r
    have hq1 : 2 * D * r ≤ q := by
      rw [hq, le_div_iff₀ hc0]
      have := mul_nonneg (mul_nonneg hD0 hr0.le) (sub_nonneg.mpr hc1); nlinarith
    have hD1 : 195 / 10000 ≤ D := by simp only [D]; linarith
    have : (3 : ℝ) / 100 * r + 1 < 2 * D * r := by
      have hr1 : 3000 ≤ r := by
        have : 3 / ρ ≥ 3000 := by rw [ge_iff_le, le_div_iff₀ hρ0]; linarith
        linarith
      nlinarith
    linarith
  · -- l ≤ r
    have : q ≤ r := by
      rw [hq, div_le_iff₀ hc0]
      have : D ≤ 48 / 100 := by simp only [D]; linarith
      have : c ≥ 498 / 1000 := by simp only [c]; linarith
      nlinarith
    linarith

/-- **§ 5 : recouvrement.** Hypothèses = ce que Φ_v > 0 impose (R < 1 donc pénalité 3 absolue ;
f > 0 donc W > 0,51, H = 0, C ≤ Cmax) plus Q = 0 sous la forme P_i = −P_{m−i}, et la condition
numérique 2^Cmax · 0,995^l < 1 pour l > 0,03 r. Conclusion : contradiction, donc Q ≠ 0. -/
theorem recouvrement (Y U Wl : Finset ι) (w : ι → ℝ) (a ρ η : ℝ) (m r Cmax : ℕ)
    (hP : Penal3 Y w a ((m : ℝ) + 1))
    (hη0 : 0 < η) (hwη : ∀ i ∈ Y, η ≤ w i)
    (hrefl : ∀ i ≤ m, PcW Y w a m i = -PcW Y w a m (m - i))
    (ha0 : 0 < a) (haρ : a ≤ ρ / 5) (hnρ : 1 / ((m : ℝ) + 1) ≤ ρ / 10)
    (haη : 1 / ((m : ℝ) + 1) + a ≤ η) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 1000)
    (hH : ∀ i ∈ Y, ¬ (1 / 2 ≤ w i ∧ w i ≤ 1 / 2 + ρ))
    (hUY : U ⊆ Y) (hUc : U.card = r)
    (hUw : ∀ u ∈ U, (1 / 2 - 2 * ρ) / r ≤ w u ∧ w u ≤ (1 / 2 - 199 * ρ / 100) / r)
    (hr : 3 / ρ ≤ r)
    (hWY : Wl ⊆ Y \ U) (hWw : ∀ x ∈ Wl, 1 / 100 ≤ w x ∧ w x ≤ 24 / 100)
    (hWs : 51 / 100 < ∑ x ∈ Wl, w x)
    (hC : ((Y \ U).filter (fun i => w i < 1 / 2)).card ≤ Cmax)
    (hcount : ∀ l : ℕ, 3 / 100 * (r : ℝ) < l → (2 : ℝ) ^ Cmax * (995 / 1000) ^ l < 1) :
    False := by
  classical
  set nr : ℝ := (m : ℝ) + 1 with hnr
  have hnr0 : 0 < nr := by positivity
  have hw0 : ∀ i ∈ Y, 0 ≤ w i := fun i hi => le_trans hη0.le (hwη i hi)
  have hr0 : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) hr
  have hc0 : 0 < 1 / 2 - 2 * ρ := by linarith
  have hWU : ∀ x ∈ Wl, x ∈ Y ∧ x ∉ U := fun x hx => mem_sdiff.mp (hWY hx)
  -- poids de U ∩ G
  have hUlow : ∀ G : Finset ι, ((G ∩ U).card : ℝ) * ((1 / 2 - 2 * ρ) / r) ≤ ∑ i ∈ G ∩ U, w i := by
    intro G; rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ (fun i hi => (hUw i (mem_inter.mp hi).2).1)
  -- groupes
  set 𝒢 := Y.powerset.filter (fun G => IsGroup Y w nr G) with h𝒢
  -- A : chaque paire et chaque choix de l places donne un groupe
  set lp : ι → ι → ℕ := fun x y =>
    ⌊(1 / 2 - ρ / 2 - w x - w y) * r / (1 / 2 - 2 * ρ)⌋₊ with hlp
  have hpair : ∀ x ∈ Wl, ∀ y ∈ Wl, x ≠ y →
      (3 / 100 * (r : ℝ) < lp x y ∧ (lp x y : ℝ) ≤ r) ∧
      ∀ L ⊆ U, L.card = lp x y → ∃ G ∈ 𝒢, x ∈ G ∧ y ∈ G ∧ L ⊆ G := by
    intro x hx y hy hxy
    have hxy1 : 2 / 100 ≤ w x + w y := by linarith [(hWw x hx).1, (hWw y hy).1]
    have hxy2 : w x + w y ≤ 48 / 100 := by linarith [(hWw x hx).2, (hWw y hy).2]
    have hfen0 := fenetre_paire ρ r (w x) (w y) (lp x y * ((1 / 2 - 2 * ρ) / r)) (lp x y) hρ0 hρ hr
      hxy1 hxy2 rfl le_rfl (by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply div_le_div_of_nonneg_right (by linarith) hr0.le)
    refine ⟨⟨hfen0.2.2.1, hfen0.2.2.2⟩, ?_⟩
    intro L hLU hLc
    have hxL : x ∉ L := fun h => (hWU x hx).2 (hLU h)
    have hyL : y ∉ L := fun h => (hWU y hy).2 (hLU h)
    set S := insert x (insert y L)
    have hSY : S ⊆ Y := by
      intro z hz; rcases mem_insert.mp hz with rfl | hz
      · exact (hWU _ hx).1
      rcases mem_insert.mp hz with rfl | hz
      · exact (hWU _ hy).1
      · exact hUY (hLU hz)
    have hwS : ∑ i ∈ S, w i = w x + w y + ∑ i ∈ L, w i := by
      rw [sum_insert (by simp [hxy, hxL]), sum_insert hyL]; ring
    have hL1 : (lp x y : ℝ) * ((1 / 2 - 2 * ρ) / r) ≤ ∑ i ∈ L, w i := by
      rw [← hLc, ← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ (fun i hi => (hUw i (hLU hi)).1)
    have hL2 : ∑ i ∈ L, w i ≤ (lp x y : ℝ) * ((1 / 2 - 199 * ρ / 100) / r) := by
      rw [← hLc, ← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ (fun i hi => (hUw i (hLU hi)).2)
    have hfen := fenetre_paire ρ r (w x) (w y) (∑ i ∈ L, w i) (lp x y) hρ0 hρ hr hxy1 hxy2 rfl hL1 hL2
    obtain ⟨T, hTY, hST, hsum, hlt⟩ := complement Y w a ρ η m hP hη0 hwη hrefl ha0 haρ hnρ haη
      (by linarith) hH S hSY (by rw [hwS]; exact hfen.1) (by rw [hwS]; exact hfen.2.1)
    refine ⟨S ∪ T, ?_, mem_union_left _ (mem_insert_self _ _),
      mem_union_left _ (mem_insert_of_mem (mem_insert_self _ _)),
      fun z hz => mem_union_left _ (mem_insert_of_mem (mem_insert_of_mem hz))⟩
    rw [h𝒢, mem_filter, mem_powerset]
    refine ⟨union_subset hSY hTY, union_subset hSY hTY, hlt, ?_⟩
    rw [sum_union hST]; exact hsum
  -- B : au plus 2^Cmax groupes (traces hors U distinctes)
  have hcard𝒢 : 𝒢.card ≤ 2 ^ Cmax := by
    set Cs := (Y \ U).filter (fun i => w i < 1 / 2)
    have : 𝒢.card ≤ Cs.powerset.card := by
      apply card_le_card_of_injOn (fun G => G \ U)
      · intro G hG
        rw [coe_filter] at hG
        obtain ⟨_, hGY, hGlt, _⟩ := hG
        simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset]
        intro z hz
        rw [mem_sdiff] at hz
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hGY hz.1, hz.2⟩, hGlt z hz.1⟩
      · intro G1 hG1 G2 hG2 heq
        rw [coe_filter] at hG1 hG2
        obtain ⟨_, h1⟩ := hG1
        obtain ⟨_, h2⟩ := hG2
        simp only at heq
        apply groupes_egaux Y w a ρ nr hP hnr0 hw0 haρ hnρ G1 G2 h1 h2
        -- w(G1 ∩ G2) ≥ w(G1 \ U) ≥ 1 − 1/n − w(U)
        have hsub : G1 \ U ⊆ G1 ∩ G2 := by
          intro z hz
          have hz2 : z ∈ G2 \ U := by rw [← heq]; exact hz
          exact mem_inter.mpr ⟨(mem_sdiff.mp hz).1, (mem_sdiff.mp hz2).1⟩
        have e1 : ∑ i ∈ G1 \ U, w i = ∑ i ∈ G1, w i - ∑ i ∈ G1 ∩ U, w i := by
          rw [← sum_inter_add_sum_sdiff G1 U]; ring
        have hU1 : ∑ i ∈ G1 ∩ U, w i ≤ ∑ i ∈ U, w i :=
          sum_mono_sub w inter_subset_right (fun i hi => hw0 i (hUY hi))
        have hU2 : ∑ i ∈ U, w i ≤ r * ((1 / 2 - 199 * ρ / 100) / r) := by
          have := sum_le_card_nsmul U w _ (fun i hi => (hUw i hi).2)
          rw [nsmul_eq_mul, hUc] at this; exact this
        have hU3 : (r : ℝ) * ((1 / 2 - 199 * ρ / 100) / r) = 1 / 2 - 199 * ρ / 100 := by
          field_simp
        have hG1 := (abs_le.mp h1.2.2).1
        have hmono := sum_mono_sub w hsub (fun i hi => hw0 i (h1.1 (mem_inter.mp hi).1))
        linarith
    rw [card_powerset] at this
    exact this.trans (Nat.pow_le_pow_right (by norm_num) hC)
  -- C : chaque paire a un groupe avec plus de 0,995 r places de U
  have hbig : ∀ x ∈ Wl, ∀ y ∈ Wl, x ≠ y →
      ∃ G ∈ 𝒢, x ∈ G ∧ y ∈ G ∧ 995 / 1000 * (r : ℝ) < ((G ∩ U).card : ℝ) := by
    intro x hx y hy hxy
    obtain ⟨⟨hl1, hl2⟩, hcov⟩ := hpair x hx y hy hxy
    set l := lp x y
    by_contra hno
    push Not at hno
    set 𝒢xy := 𝒢.filter (fun G => x ∈ G ∧ y ∈ G)
    set s' := ⌊995 / 1000 * (r : ℝ)⌋₊
    have hsub : powersetCard l U ⊆ 𝒢xy.biUnion (fun G => powersetCard l (G ∩ U)) := by
      intro L hL
      rw [mem_powersetCard] at hL
      obtain ⟨G, hG, hxG, hyG, hLG⟩ := hcov L hL.1 hL.2
      rw [mem_biUnion]
      exact ⟨G, mem_filter.mpr ⟨hG, hxG, hyG⟩,
        mem_powersetCard.mpr ⟨subset_inter hLG hL.1, hL.2⟩⟩
    have h1 : (r.choose l : ℝ) ≤ 𝒢.card * (s'.choose l : ℝ) := by
      have := (card_le_card hsub).trans card_biUnion_le
      rw [card_powersetCard, hUc] at this
      have h2 : ∑ G ∈ 𝒢xy, (powersetCard l (G ∩ U)).card ≤ ∑ G ∈ 𝒢xy, s'.choose l := by
        apply sum_le_sum; intro G hG
        rw [card_powersetCard]
        apply Nat.choose_le_choose
        apply Nat.le_floor
        exact hno G (mem_filter.mp hG).1 (mem_filter.mp hG).2.1 (mem_filter.mp hG).2.2
      rw [sum_const, smul_eq_mul] at h2
      have h3 : 𝒢xy.card ≤ 𝒢.card := card_le_card (filter_subset _ _)
      have : r.choose l ≤ 𝒢.card * s'.choose l :=
        (this.trans h2).trans (Nat.mul_le_mul_right _ h3)
      exact_mod_cast this
    have hs'r : s' ≤ r := by
      apply Nat.floor_le_of_le; nlinarith
    have hs'R : (s' : ℝ) ≤ 995 / 1000 * r := Nat.floor_le (by positivity)
    have hrat := choose_ratio s' r l hs'r
    have hlr : l ≤ r := by exact_mod_cast hl2
    have hpos : (0 : ℝ) < (r.choose l : ℝ) * (r : ℝ) ^ l := by
      have : 0 < r.choose l := Nat.choose_pos hlr
      positivity
    have hG2 : (𝒢.card : ℝ) ≤ 2 ^ Cmax := by exact_mod_cast hcard𝒢
    have hpow : (s' : ℝ) ^ l ≤ (995 / 1000 * r) ^ l := pow_le_pow_left₀ (by positivity) hs'R l
    have hcnt := hcount l hl1
    have : (r.choose l : ℝ) * (r : ℝ) ^ l ≤
        (2 : ℝ) ^ Cmax * (995 / 1000) ^ l * ((r.choose l : ℝ) * (r : ℝ) ^ l) := by
      calc (r.choose l : ℝ) * (r : ℝ) ^ l ≤ 𝒢.card * (s'.choose l : ℝ) * (r : ℝ) ^ l :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 𝒢.card * ((s'.choose l : ℝ) * (r : ℝ) ^ l) := by ring
        _ ≤ 𝒢.card * ((r.choose l : ℝ) * (s' : ℝ) ^ l) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
        _ ≤ 2 ^ Cmax * ((r.choose l : ℝ) * (995 / 1000 * r) ^ l) := by
            apply mul_le_mul hG2 (mul_le_mul_of_nonneg_left hpow (by positivity))
              (by positivity) (by positivity)
        _ = (2 : ℝ) ^ Cmax * (995 / 1000) ^ l * ((r.choose l : ℝ) * (r : ℝ) ^ l) := by
            rw [mul_pow]; ring
    nlinarith
  -- D : un seul groupe contient tout W, trop lourd
  obtain ⟨x0, hx0⟩ : Wl.Nonempty := by
    by_contra hc; rw [not_nonempty_iff_eq_empty] at hc; subst hc; simp at hWs; linarith
  obtain ⟨y0, hy0, hxy0⟩ : ∃ y ∈ Wl, y ≠ x0 := by
    by_contra hc; push Not at hc
    have : Wl ⊆ {x0} := fun z hz => mem_singleton.mpr (hc z hz)
    have hWe : Wl = {x0} := Subset.antisymm this (singleton_subset_iff.mpr hx0)
    have h24 := (hWw x0 hx0).2
    rw [hWe, sum_singleton] at hWs
    linarith
  obtain ⟨G0, hG0, hx0G, _, hG0U⟩ := hbig x0 hx0 y0 hy0 (Ne.symm hxy0)
  have hG0g : IsGroup Y w nr G0 := (mem_filter.mp hG0).2
  have hWG : Wl ⊆ G0 := by
    intro y hy
    by_cases hyx : y = x0
    · rw [hyx]; exact hx0G
    obtain ⟨Gy, hGy, hx0y, hyGy, hGyU⟩ := hbig x0 hx0 y hy (Ne.symm hyx)
    have hGyg : IsGroup Y w nr Gy := (mem_filter.mp hGy).2
    have heq : Gy = G0 := by
      apply groupes_egaux Y w a ρ nr hP hnr0 hw0 haρ hnρ Gy G0 hGyg hG0g
      set I := (Gy ∩ G0) ∩ U
      have hIc : (Gy ∩ U).card + (G0 ∩ U).card ≤ r + I.card := by
        have h1 := card_union_add_card_inter (Gy ∩ U) (G0 ∩ U)
        have h2 : (Gy ∩ U ∪ G0 ∩ U).card ≤ r := by
          rw [← hUc]; exact card_le_card (union_subset inter_subset_right inter_subset_right)
        have h3 : Gy ∩ U ∩ (G0 ∩ U) = I := by ext z; simp [I]
        rw [h3] at h1; omega
      have hIc' : 99 / 100 * (r : ℝ) < I.card := by
        have : ((Gy ∩ U).card : ℝ) + (G0 ∩ U).card ≤ r + I.card := by exact_mod_cast hIc
        linarith
      have hIw : (I.card : ℝ) * ((1 / 2 - 2 * ρ) / r) ≤ ∑ i ∈ I, w i := hUlow (Gy ∩ G0)
      have hx0I : x0 ∉ I := fun h => (hWU x0 hx0).2 (mem_inter.mp h).2
      have hsub : insert x0 I ⊆ Gy ∩ G0 := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact mem_inter.mpr ⟨hx0y, hx0G⟩
        · exact (mem_inter.mp hz).1
      have hmono := sum_mono_sub w hsub (fun i hi => hw0 i (hGyg.1 (mem_inter.mp hi).1))
      rw [sum_insert hx0I] at hmono
      have hx0w := (hWw x0 hx0).1
      have hcalc : 99 / 100 * (r : ℝ) * ((1 / 2 - 2 * ρ) / r) = 99 / 100 * (1 / 2 - 2 * ρ) := by
        field_simp
      have : 99 / 100 * (r : ℝ) * ((1 / 2 - 2 * ρ) / r) ≤ (I.card : ℝ) * ((1 / 2 - 2 * ρ) / r) :=
        mul_le_mul_of_nonneg_right hIc'.le (by positivity)
      linarith
    rw [← heq]; exact hyGy
  -- poids du groupe unique
  have hdisj : Disjoint Wl (G0 ∩ U) := by
    rw [disjoint_left]; intro z hz hz'; exact (hWU z hz).2 (mem_inter.mp hz').2
  have hsub : Wl ∪ (G0 ∩ U) ⊆ G0 := union_subset hWG inter_subset_left
  have hmono := sum_mono_sub w hsub (fun i hi => hw0 i (hG0g.1 hi))
  rw [sum_union hdisj] at hmono
  have hUl := hUlow G0
  have hcalc : 995 / 1000 * (r : ℝ) * ((1 / 2 - 2 * ρ) / r) = 995 / 1000 * (1 / 2 - 2 * ρ) := by
    field_simp
  have : 995 / 1000 * (r : ℝ) * ((1 / 2 - 2 * ρ) / r) ≤ ((G0 ∩ U).card : ℝ) * ((1 / 2 - 2 * ρ) / r) :=
    mul_le_mul_of_nonneg_right hG0U.le (by positivity)
  have hG := (abs_le.mp hG0g.2.2).2
  linarith

/-- Condition numérique du § 5 : si r ≥ 10⁴·Cmax, alors 2^Cmax · 0,995^l < 1 pour tout l > 0,03 r. -/
lemma condition_comptage (r Cmax : ℕ) (h : 10000 * Cmax ≤ r) :
    ∀ l : ℕ, 3 / 100 * (r : ℝ) < l → (2 : ℝ) ^ Cmax * (995 / 1000) ^ l < 1 := by
  intro l hl
  have hC : (10000 : ℝ) * Cmax ≤ r := by exact_mod_cast h
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h995 : (995 / 1000 : ℝ) ≤ Real.exp (-(5 / 1000)) := by
    linarith [Real.add_one_le_exp (-(5 / 1000) : ℝ)]
  calc (2 : ℝ) ^ Cmax * (995 / 1000) ^ l ≤ Real.exp 1 ^ Cmax * Real.exp (-(5 / 1000)) ^ l := by
        apply mul_le_mul (pow_le_pow_left₀ (by norm_num) h2 _)
          (pow_le_pow_left₀ (by norm_num) h995 _) (by positivity) (by positivity)
    _ = Real.exp (Cmax - 5 / 1000 * l) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    _ < 1 := by
        rw [Real.exp_lt_one_iff]
        have : (0 : ℝ) ≤ Cmax := Cmax.cast_nonneg
        nlinarith

/-- Les paramètres de dimension 2 (Ordre_3_2_N § 2 : r = 10¹⁸, ρ = 10⁻¹², C < 10¹²)
satisfont les conditions numériques de `recouvrement`. -/
example : (10000 * 10 ^ 12 ≤ 10 ^ 18) ∧ ((10 : ℝ) ^ (-12 : ℤ) ≤ 1 / 1000) ∧
    (3 / (10 : ℝ) ^ (-12 : ℤ) ≤ (10 : ℝ) ^ 18) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

end Recouvrement

end SelbergN
