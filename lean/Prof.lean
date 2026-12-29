import Bern
open Finset

/-!
# Théorème B, noyau combinatoire (2) : fonctions symétriques élémentaires et profils
es B q k = Σ_{T ⊆ B, |T| = k} ∏_T q (fonction symétrique élémentaire).
Profil d'une partie T d'un univers typé (τ : α → Option (Fin K)) : nombre d'éléments de chaque type.
Lemme de factorisation : Σ_{T ⊆ I, profil w, sans élément de type none} ∏_T q = ∏_j es(I_j, q, w_j).
Bornes de Maclaurin : (s − (k−1)m)₊^k / k! ≤ es ≤ s^k / k! (s = Σ q, 0 ≤ q ≤ m).
-/

namespace CribleB

section ES
variable {α : Type*} [DecidableEq α]

def es (B : Finset α) (q : α → ℝ) (k : ℕ) : ℝ := ∑ T ∈ B.powersetCard k, ∏ i ∈ T, q i

lemma es_zero (B : Finset α) (q : α → ℝ) : es B q 0 = 1 := by simp [es]

lemma es_one_val (B : Finset α) (k : ℕ) : es B (fun _ => 1) k = (B.card.choose k : ℝ) := by
  simp [es, card_powersetCard]

lemma es_insert {a : α} {B : Finset α} (ha : a ∉ B) (q : α → ℝ) (k : ℕ) :
    es (insert a B) q (k + 1) = es B q (k + 1) + q a * es B q k := by
  unfold es
  rw [powersetCard_succ_insert ha, sum_union]
  · congr 1
    rw [sum_image]
    · rw [mul_sum]; apply sum_congr rfl; intro T hT
      have : a ∉ T := fun h => ha (mem_powersetCard.1 hT |>.1 h)
      rw [prod_insert this]
    · intro T₁ h₁ T₂ h₂ h
      have n1 : a ∉ T₁ := fun h' => ha ((mem_powersetCard.1 h₁).1 h')
      have n2 : a ∉ T₂ := fun h' => ha ((mem_powersetCard.1 h₂).1 h')
      have := congrArg (fun T => T.erase a) h
      simpa [erase_insert n1, erase_insert n2] using this
  · rw [disjoint_left]; intro T h1 h2
    obtain ⟨U, _, rfl⟩ := mem_image.1 h2
    exact ha ((mem_powersetCard.1 h1).1 (mem_insert_self a U))

lemma es_nonneg (B : Finset α) (q : α → ℝ) (h0 : ∀ i ∈ B, 0 ≤ q i) (k : ℕ) : 0 ≤ es B q k :=
  sum_nonneg fun T hT => prod_nonneg fun i hi => h0 i ((mem_powersetCard.1 hT).1 hi)

lemma pow_add_ge (s x : ℝ) (hs : 0 ≤ s) (hx : 0 ≤ x) (n : ℕ) :
    s ^ (n + 1) + (n + 1) * x * s ^ n ≤ (s + x) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ s ^ n := pow_nonneg hs n
    have h2 : 0 ≤ x * s ^ n := mul_nonneg hx h1
    calc s ^ (n + 1 + 1) + ((n + 1 : ℕ) + 1 : ℝ) * x * s ^ (n + 1)
        ≤ (s + x) * (s ^ (n + 1) + (n + 1) * x * s ^ n) := by
          push_cast; ring_nf; nlinarith [mul_nonneg h2 hx, mul_nonneg (mul_nonneg h2 hx) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      _ ≤ (s + x) * (s + x) ^ (n + 1) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (s + x) ^ (n + 1 + 1) := by ring

/-- Maclaurin, côté majorant : es B q k ≤ (Σ_B q)^k / k!. -/
lemma es_le (B : Finset α) (q : α → ℝ) (h0 : ∀ i ∈ B, 0 ≤ q i) (k : ℕ) :
    es B q k ≤ (∑ i ∈ B, q i) ^ k / k.factorial := by
  induction B using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [es]
    | succ k => simp [es, powersetCard_eq_empty.2 (by simp : (∅ : Finset α).card < k + 1)]
  | insert a B ha ih =>
    have h0' : ∀ i ∈ B, 0 ≤ q i := fun i hi => h0 i (mem_insert_of_mem hi)
    have hqa : 0 ≤ q a := h0 a (mem_insert_self a B)
    cases k with
    | zero => simp [es_zero]
    | succ k =>
      rw [es_insert ha, sum_insert ha]
      have i1 := ih h0' (k + 1)
      have i2 := ih h0' k
      set s := ∑ i ∈ B, q i
      have hs : 0 ≤ s := sum_nonneg h0'
      have hb := pow_add_ge s (q a) hs hqa k
      have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      have hf' : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
        push_cast [Nat.factorial_succ]; ring
      calc es B q (k + 1) + q a * es B q k
          ≤ s ^ (k + 1) / (k + 1).factorial + q a * (s ^ k / k.factorial) :=
            add_le_add i1 (mul_le_mul_of_nonneg_left i2 hqa)
        _ = (s ^ (k + 1) + (k + 1) * q a * s ^ k) / (k + 1).factorial := by
            rw [hf']; field_simp
        _ ≤ (q a + s) ^ (k + 1) / (k + 1).factorial := by
            apply div_le_div_of_nonneg_right _ (by positivity); rw [add_comm (q a)]; exact hb

lemma pow_sub_pow_le (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) (n : ℕ) :
    a ^ (n + 1) - b ^ (n + 1) ≤ (n + 1) * (a - b) * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha : 0 ≤ a := le_trans hb hab
    have hbn : b ^ (n + 1) ≤ a ^ (n + 1) := pow_le_pow_left₀ hb hab _
    have e : a ^ (n + 1 + 1) - b ^ (n + 1 + 1) = a * (a ^ (n + 1) - b ^ (n + 1)) + b ^ (n + 1) * (a - b) := by ring
    rw [e]
    have : a * (a ^ (n + 1) - b ^ (n + 1)) ≤ a * ((n + 1) * (a - b) * a ^ n) := mul_le_mul_of_nonneg_left ih ha
    have : b ^ (n + 1) * (a - b) ≤ a ^ (n + 1) * (a - b) := mul_le_mul_of_nonneg_right hbn (by linarith)
    have e2 : a * ((n + 1) * (a - b) * a ^ n) = (n + 1) * (a - b) * a ^ (n + 1) := by ring
    push_cast
    nlinarith

/-- Maclaurin, côté minorant : si 0 ≤ q ≤ m sur B, (Σ_B q − (k−1)m)₊^k / k! ≤ es B q k. -/
lemma es_ge (B : Finset α) (q : α → ℝ) (m : ℝ) (hm0 : 0 ≤ m) (h0 : ∀ i ∈ B, 0 ≤ q i)
    (hm : ∀ i ∈ B, q i ≤ m) (k : ℕ) :
    max (∑ i ∈ B, q i - ((k : ℝ) - 1) * m) 0 ^ k / k.factorial ≤ es B q k := by
  induction B using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [es]
    | succ k =>
      have e0 : es (∅ : Finset α) q (k + 1) = 0 := by
        simp [es, powersetCard_eq_empty.2 (by simp : (∅ : Finset α).card < k + 1)]
      rw [e0]
      have : max (∑ i ∈ (∅ : Finset α), q i - (((k + 1 : ℕ) : ℝ) - 1) * m) 0 = 0 := by
        apply max_eq_right; simp only [sum_empty]; push_cast
        nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      rw [this]; simp
  | insert a B ha ih =>
    have h0' : ∀ i ∈ B, 0 ≤ q i := fun i hi => h0 i (mem_insert_of_mem hi)
    have hm' : ∀ i ∈ B, q i ≤ m := fun i hi => hm i (mem_insert_of_mem hi)
    have hqa : 0 ≤ q a := h0 a (mem_insert_self a B)
    have hqm : q a ≤ m := hm a (mem_insert_self a B)
    cases k with
    | zero => simp [es_zero]
    | succ k =>
      rw [es_insert ha, sum_insert ha]
      have i1 := ih h0' hm' (k + 1)
      have i2 := ih h0' hm' k
      set s := ∑ i ∈ B, q i
      push_cast at i1 ⊢
      set Y := max (s - ((k:ℝ) + 1 - 1) * m) 0 with hY
      set Y' := max (q a + s - ((k:ℝ) + 1 - 1) * m) 0 with hY'
      set Z := max (s - ((k:ℝ) - 1) * m) 0 with hZ
      have hY0 : 0 ≤ Y := le_max_right _ _
      have hYY' : Y ≤ Y' := max_le_max (by linarith) le_rfl
      have hY'Y : Y' - Y ≤ q a := by
        rw [hY', hY]
        rcases le_total 0 (s - ((k:ℝ) + 1 - 1) * m) with h | h
        · rw [max_eq_left h]; exact sub_le_iff_le_add.2 (max_le (by linarith) (by linarith))
        · rw [max_eq_right h]; exact sub_le_iff_le_add.2 (max_le (by linarith) (by linarith))
      have hY'Z : Y' ≤ Z := max_le_max (by nlinarith) le_rfl
      have hps := pow_sub_pow_le Y' Y hY0 hYY' k
      have hZk : Y' ^ k ≤ Z ^ k := pow_le_pow_left₀ (le_trans hY0 hYY') hY'Z k
      have hf : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
      have hf' : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
        push_cast [Nat.factorial_succ]; ring
      have key : Y' ^ (k + 1) ≤ Y ^ (k + 1) + (k + 1) * q a * Z ^ k := by
        have : (k + 1 : ℝ) * (Y' - Y) * Y' ^ k ≤ (k + 1) * q a * Z ^ k := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hY'Y (by positivity)) hZk
            (pow_nonneg (le_trans hY0 hYY') _) (by positivity)
        linarith
      calc Y' ^ (k + 1) / ((k + 1).factorial : ℝ)
          ≤ (Y ^ (k + 1) + (k + 1) * q a * Z ^ k) / ((k + 1).factorial : ℝ) :=
            div_le_div_of_nonneg_right key (by positivity)
        _ = Y ^ (k + 1) / ((k + 1).factorial : ℝ) + q a * (Z ^ k / k.factorial) := by
            rw [hf']; field_simp
        _ ≤ es B q (k + 1) + q a * es B q k := add_le_add i1 (mul_le_mul_of_nonneg_left i2 hqa)

end ES

section Profil
variable {α : Type*} [DecidableEq α] {K : ℕ} (τ : α → Option (Fin K))

/-- Éléments de I de type j. -/
def Ity (I : Finset α) (j : Fin K) : Finset α := I.filter (fun a => τ a = some j)

/-- Profil d'une partie : nombre d'éléments de chaque type. -/
def prof (T : Finset α) : Fin K → ℕ := fun j => (Ity τ T j).card

/-- Partie « bonne » : aucun élément de type none. -/
def bon (T : Finset α) : Prop := ∀ a ∈ T, τ a ≠ none

instance (T : Finset α) : Decidable (bon τ T) := by unfold bon; infer_instance

/-- Σ sur les parties bonnes de I de profil w de ∏ q. -/
def PS (q : α → ℝ) (I : Finset α) (w : Fin K → ℕ) : ℝ :=
  ∑ T ∈ I.powerset with bon τ T ∧ prof τ T = w, ∏ i ∈ T, q i

lemma Ity_biUnion (x : Fin K → Finset α) (hx : ∀ j, ∀ a ∈ x j, τ a = some j) (j : Fin K) :
    Ity τ (univ.biUnion x) j = x j := by
  ext a; simp only [Ity, mem_filter, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, hi⟩, ht⟩
    have := hx i a hi; rw [this] at ht; cases ht; exact hi
  · intro h; exact ⟨⟨j, h⟩, hx j a h⟩

/-- Factorisation par types. -/
theorem PS_eq_prod (q : α → ℝ) (I : Finset α) (w : Fin K → ℕ) :
    PS τ q I w = ∏ j, es (Ity τ I j) q (w j) := by
  unfold PS es
  rw [prod_univ_sum]
  symm
  apply sum_nbij' (fun x => univ.biUnion x) (fun T j => Ity τ T j)
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    have hx' : ∀ j, ∀ a ∈ x j, τ a = some j := fun j a ha =>
      (mem_filter.1 ((mem_powersetCard.1 (hx j)).1 ha)).2
    simp only [mem_filter, mem_powerset]
    refine ⟨?_, ?_, ?_⟩
    · intro a ha; obtain ⟨j, _, hj⟩ := mem_biUnion.1 ha
      exact (mem_filter.1 ((mem_powersetCard.1 (hx j)).1 hj)).1
    · intro a ha; obtain ⟨j, _, hj⟩ := mem_biUnion.1 ha; rw [hx' j a hj]; simp
    · funext j; unfold prof; rw [Ity_biUnion τ x hx' j]; exact (mem_powersetCard.1 (hx j)).2
  · intro T hT
    simp only [mem_filter, mem_powerset] at hT
    rw [Fintype.mem_piFinset]; intro j
    rw [mem_powersetCard]
    refine ⟨filter_subset_filter _ hT.1, ?_⟩
    have := congrFun hT.2.2 j; unfold prof at this; exact this
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    have hx' : ∀ j, ∀ a ∈ x j, τ a = some j := fun j a ha =>
      (mem_filter.1 ((mem_powersetCard.1 (hx j)).1 ha)).2
    funext j; exact Ity_biUnion τ x hx' j
  · intro T hT
    simp only [mem_filter, mem_powerset] at hT
    ext a; simp only [mem_biUnion, mem_univ, true_and, Ity, mem_filter]
    constructor
    · rintro ⟨j, h, _⟩; exact h
    · intro h
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hT.2.1 a h)
      exact ⟨j, h, hj⟩
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    have hx' : ∀ j, ∀ a ∈ x j, τ a = some j := fun j a ha =>
      (mem_filter.1 ((mem_powersetCard.1 (hx j)).1 ha)).2
    rw [prod_biUnion]
    intro i _ j _ hij
    simp only [Function.onFun]
    rw [disjoint_left]; intro a ha hb
    have := (hx' i a ha).symm.trans (hx' j a hb)
    exact hij (Option.some_injective _ this)

/-- Nombre de parties bonnes de profil w = A_w(profil). -/
lemma PS_one (R : Finset α) (w : Fin K → ℕ) :
    PS τ (fun _ => 1) R w = ∏ j, ((prof τ R j).choose (w j) : ℝ) := by
  rw [PS_eq_prod]; apply prod_congr rfl; intro j _; rw [es_one_val]; rfl

end Profil

end CribleB
