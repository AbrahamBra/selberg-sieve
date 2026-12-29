import Creux
import SelbergN

/-! # § 6 de PREUVE_DIM2 : proposition 6.3 (nombre d'indices suspects) -/

open Finset Polynomial

namespace Suspects

/-- Télescopage : |b^l − ∏ a_t| ≤ Σ |b − a_t| pour des valeurs dans [0, 1]. -/
lemma telescope (a : ℕ → ℝ) (b : ℝ) (ha : ∀ t, 0 ≤ a t ∧ a t ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (l : ℕ) : |b ^ l - ∏ t ∈ range l, a t| ≤ ∑ t ∈ range l, |b - a t| := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [prod_range_succ, sum_range_succ, pow_succ]
    have hP0 : 0 ≤ ∏ t ∈ range l, a t := prod_nonneg (fun t _ => (ha t).1)
    have hP1 : ∏ t ∈ range l, a t ≤ 1 := prod_le_one₀ (fun t _ => (ha t).1) (fun t _ => (ha t).2)
    have e : b ^ l * b - (∏ t ∈ range l, a t) * a l =
        (b ^ l - ∏ t ∈ range l, a t) * b + (∏ t ∈ range l, a t) * (b - a l) := by ring
    rw [e]
    calc |(b ^ l - ∏ t ∈ range l, a t) * b + (∏ t ∈ range l, a t) * (b - a l)|
        ≤ |b ^ l - ∏ t ∈ range l, a t| * b + 1 * |b - a l| := by
          refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg hb0]
          · rw [abs_mul, abs_of_nonneg hP0]
            exact mul_le_mul_of_nonneg_right hP1 (abs_nonneg _)
      _ ≤ (∑ t ∈ range l, |b - a t|) * 1 + 1 * |b - a l| := by
          have := mul_le_mul ih hb1 hb0 (sum_nonneg (fun _ _ => abs_nonneg _))
          linarith
      _ = _ := by ring

/-- C(m, i−l) = C(m, i) · ∏_{t<l} (i−t)/(m−i+t+1). -/
lemma choose_ratio (m i l : ℕ) (hl : l ≤ i) (hi : i ≤ m) :
    ((m.choose (i - l) : ℕ) : ℝ) =
      (m.choose i : ℝ) * ∏ t ∈ range l, (((i : ℝ) - t) / ((m : ℝ) - i + t + 1)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih (by omega)]
    -- C(m, k+1)·(k+1) = C(m, k)·(m−k) avec k = i − l − 1
    have key := Nat.choose_succ_right_eq m (i - (l + 1))
    have e1 : i - (l + 1) + 1 = i - l := by omega
    rw [e1] at key
    have hden : (0 : ℝ) < (m : ℝ) - i + l + 1 := by
      have : (i : ℝ) ≤ m := by exact_mod_cast hi
      linarith [(l.cast_nonneg : (0:ℝ) ≤ l)]
    have k2 : ((m.choose (i - l) * (i - l) : ℕ) : ℝ) = ((m.choose (i - (l + 1)) * (m - (i - (l + 1))) : ℕ) : ℝ) := by
      rw [key]
    push_cast [Nat.cast_sub (show l ≤ i by omega), Nat.cast_sub (show l + 1 ≤ i by omega),
      Nat.cast_sub (show i - (l + 1) ≤ m by omega)] at k2
    push_cast at k2
    rw [← mul_div_assoc, eq_div_iff hden.ne']
    linarith

/-- Bornes sur les facteurs a_t = (i−t)/(m−i+t+1) avec u = i/(m−i), 2i ≤ m. -/
lemma facteur (m i t : ℕ) (hm : 0 < m) (h2i : 2 * i ≤ m) (ht : t < i) :
    0 ≤ ((i : ℝ) - t) / ((m : ℝ) - i + t + 1) ∧
    ((i : ℝ) - t) / ((m : ℝ) - i + t + 1) ≤ (i : ℝ) / ((m : ℝ) - i) ∧
    (i : ℝ) / ((m : ℝ) - i) - ((i : ℝ) - t) / ((m : ℝ) - i + t + 1) ≤ 4 * ((t : ℝ) + 1) / m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h2iR : 2 * (i : ℝ) ≤ m := by exact_mod_cast h2i
  have htR : (t : ℝ) < i := by exact_mod_cast ht
  have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
  have hmi : (0 : ℝ) < (m : ℝ) - i := by linarith
  have hd : (0 : ℝ) < (m : ℝ) - i + t + 1 := by linarith
  refine ⟨div_nonneg (by linarith) hd.le, ?_, ?_⟩
  · rw [div_le_div_iff₀ hd hmi]; nlinarith
  · rw [div_sub_div _ _ hmi.ne' hd.ne', div_le_div_iff₀ (mul_pos hmi hd) hmR]
    have e : (i : ℝ) * ((m : ℝ) - i + t + 1) - ((m : ℝ) - i) * ((i : ℝ) - t) =
        (i : ℝ) * (t + 1) + t * ((m : ℝ) - i) := by ring
    rw [e]
    have h1 : (i : ℝ) * (t + 1) + t * ((m : ℝ) - i) ≤ ((t : ℝ) + 1) * m := by nlinarith
    have h2 : (m : ℝ) * m ≤ 4 * (((m : ℝ) - i) * ((m : ℝ) - i + t + 1)) := by nlinarith
    nlinarith

/-- Polynôme à coefficients entiers c_0, …, c_H. -/
noncomputable def polyZ {H : ℕ} (c : Fin (H + 1) → ℤ) : ℝ[X] := ∑ l : Fin (H + 1), C ((c l : ℝ)) * X ^ (l : ℕ)

lemma eval_polyZ {H : ℕ} (c : Fin (H + 1) → ℤ) (z : ℝ) :
    (polyZ c).eval z = ∑ l : Fin (H + 1), (c l : ℝ) * z ^ (l : ℕ) := by
  simp [polyZ, eval_finsetSum]

lemma coeff0_polyZ {H : ℕ} (c : Fin (H + 1) → ℤ) : (polyZ c).coeff 0 = c 0 := by
  unfold polyZ; rw [finsetSum_coeff, sum_eq_single 0]
  · simp
  · intro b _ hb; rw [coeff_C_mul, coeff_X_pow, if_neg (fun h => hb (Fin.ext h.symm)), mul_zero]
  · simp

lemma support_polyZ {H : ℕ} (c : Fin (H + 1) → ℤ) :
    (polyZ c).support.card ≤ ∑ l, |c l|.toNat := by
  have hsub : (polyZ c).support ⊆ (univ.filter (fun l : Fin (H + 1) => c l ≠ 0)).image (fun l : Fin (H + 1) => (l : ℕ)) := by
    intro n hn
    rw [mem_support_iff] at hn
    by_contra h
    apply hn
    unfold polyZ; rw [finsetSum_coeff]; apply sum_eq_zero
    intro l _
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs with hnl
    · have : c l = 0 := by
        by_contra hc; apply h; rw [mem_image]; exact ⟨l, by simp [hc], hnl.symm⟩
      simp [this]
    · simp
  refine le_trans (card_le_card hsub) (le_trans card_image_le ?_)
  rw [card_filter]
  apply sum_le_sum; intro l _
  split_ifs with h
  · have : 0 < |c l| := abs_pos.mpr h
    omega
  · omega

/-- Ensemble des vecteurs de coefficients avec Σ|c| ≤ M. -/
def Tset (n M : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset (fun _ => Icc (-(M : ℤ)) M)).filter (fun c => ∑ l, |c l| ≤ M)

lemma card_Tset (n M : ℕ) : (Tset n M).card ≤ (2 * n + 1) ^ M := by
  classical
  induction M with
  | zero =>
    have : Tset n 0 ⊆ {0} := by
      intro c hc
      simp only [Tset, mem_filter] at hc
      rw [mem_singleton]; funext l
      have := hc.2; push_cast at this
      have h1 := single_le_sum (f := fun l => |c l|) (fun _ _ => abs_nonneg _) (mem_univ l)
      have : |c l| = 0 := le_antisymm (by linarith) (abs_nonneg _)
      simpa using this
    simpa using card_le_card this
  | succ M ih =>
    set S := (univ ×ˢ ({1, -1} : Finset ℤ)).biUnion
      (fun p : Fin n × ℤ => (Tset n M).image (fun c => c + Pi.single p.1 p.2))
    have hsub : Tset n (M + 1) ⊆ insert 0 S := by
      intro c hc
      by_cases h0 : c = 0
      · rw [h0]; exact mem_insert_self _ _
      apply mem_insert_of_mem
      obtain ⟨l, hl⟩ : ∃ l, c l ≠ 0 := by
        by_contra h; push Not at h; exact h0 (funext h)
      simp only [Tset, mem_filter, Fintype.mem_piFinset] at hc
      set sg : ℤ := if 0 < c l then 1 else -1
      have hsg : |c l - sg| = |c l| - 1 := by
        simp only [sg]; split_ifs with hp
        · rw [abs_of_pos hp, abs_of_nonneg (by omega)]
        · have : c l < 0 := lt_of_le_of_ne (not_lt.mp hp) hl
          rw [abs_of_neg this, abs_of_nonpos (by omega)]; ring
      set c' := c - Pi.single l sg
      have hsum : ∑ j, |c' j| = ∑ j, |c j| - 1 := by
        rw [← sum_erase_add _ _ (mem_univ l), ← sum_erase_add _ _ (mem_univ l)]
        have : ∑ j ∈ univ.erase l, |c' j| = ∑ j ∈ univ.erase l, |c j| := by
          apply sum_congr rfl; intro j hj
          simp [c', Pi.single_apply, (mem_erase.mp hj).1]
        rw [this]
        have : |c' l| = |c l| - 1 := by simp [c', hsg]
        rw [this]; ring
      simp only [S, mem_biUnion, mem_product, mem_univ, true_and, mem_image]
      refine ⟨(l, sg), by simp only [sg]; split_ifs <;> simp, c', ?_, by simp [c']⟩
      simp only [Tset, mem_filter, Fintype.mem_piFinset, mem_Icc]
      have hle : ∑ j, |c' j| ≤ M := by push_cast at hc; linarith [hc.2]
      refine ⟨fun j => ?_, hle⟩
      have := single_le_sum (f := fun j => |c' j|) (fun _ _ => abs_nonneg _) (mem_univ j)
      constructor <;> [have := neg_abs_le (c' j); have := le_abs_self (c' j)] <;> linarith
    calc (Tset n (M + 1)).card ≤ (insert 0 S).card := card_le_card hsub
      _ ≤ S.card + 1 := card_insert_le _ _
      _ ≤ 2 * n * (Tset n M).card + 1 := by
          refine Nat.add_le_add_right (le_trans card_biUnion_le ?_) 1
          refine le_trans (sum_le_sum (fun p _ => card_image_le)) ?_
          rw [sum_const, card_product, card_univ, Fintype.card_fin, smul_eq_mul]
          have : ({1, -1} : Finset ℤ).card = 2 := by decide
          rw [this]; ring_nf; rfl
      _ ≤ (2 * n + 1) * (Tset n M).card := by
          have : 1 ≤ (Tset n M).card := by
            apply card_pos.mpr; refine ⟨0, ?_⟩
            simp [Tset]
          nlinarith
      _ ≤ (2 * n + 1) * (2 * n + 1) ^ M := Nat.mul_le_mul_left _ ih
      _ = (2 * n + 1) ^ (M + 1) := by ring

/-- Une fenêtre [x₀, x₀ + β) contient au plus β/δ + 1 points δ-espacés. -/
lemma fenetre (δ β x0 : ℝ) (hδ : 0 < δ) (hβ : 0 ≤ β) (P : Finset ℝ)
    (hsp : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ |x - y|) :
    ((P.filter (fun x => x0 ≤ x ∧ x < x0 + β)).card : ℝ) ≤ β / δ + 1 := by
  classical
  set W := P.filter (fun x => x0 ≤ x ∧ x < x0 + β)
  have hmaps : ∀ x ∈ W, ⌊(x - x0) / δ⌋₊ ∈ range (⌊β / δ⌋₊ + 1) := by
    intro x hx
    simp only [W, mem_filter] at hx
    rw [mem_range, Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    exact div_le_div_of_nonneg_right (by linarith) hδ.le
  have hinj : Set.InjOn (fun x => ⌊(x - x0) / δ⌋₊) W := by
    intro x hx y hy hxy
    simp only [W, coe_filter, Set.mem_setOf_eq] at hx hy
    by_contra hne
    have h := hsp x hx.1 y hy.1 hne
    simp only at hxy
    have hx0 : 0 ≤ (x - x0) / δ := div_nonneg (by linarith) hδ.le
    have hy0 : 0 ≤ (y - x0) / δ := div_nonneg (by linarith) hδ.le
    have a1 := Nat.floor_le hx0
    have a2 := Nat.lt_floor_add_one ((x - x0) / δ)
    have b1 := Nat.floor_le hy0
    have b2 := Nat.lt_floor_add_one ((y - x0) / δ)
    rw [hxy] at a1 a2
    have hlt : |(x - x0) / δ - (y - x0) / δ| < 1 := by rw [abs_lt]; constructor <;> linarith
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at hlt
    have e : x - x0 - (y - x0) = x - y := by ring
    rw [e] at hlt
    linarith
  have := card_le_card_of_injOn _ hmaps hinj
  rw [card_range] at this
  have h2 : ((⌊β / δ⌋₊ : ℕ) : ℝ) ≤ β / δ := Nat.floor_le (div_nonneg hβ hδ.le)
  calc (W.card : ℝ) ≤ ((⌊β / δ⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast this
    _ ≤ β / δ + 1 := by push_cast; linarith

/-- Glouton : si toute partie β-séparée de P a au plus N points, P a au plus N(β/δ+1) points. -/
lemma glouton (δ β : ℝ) (hδ : 0 < δ) (hβ' : 0 < β) (N : ℕ) :
    ∀ P : Finset ℝ, (∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ |x - y|) →
      (∀ G ⊆ P, (∀ x ∈ G, ∀ y ∈ G, x ≠ y → β ≤ |x - y|) → G.card ≤ N) →
      (P.card : ℝ) ≤ N * (β / δ + 1) := by
  classical
  have hβ : 0 ≤ β := hβ'.le
  induction N with
  | zero =>
    intro P _ hG
    by_cases hP : P.Nonempty
    · obtain ⟨p, hp⟩ := hP
      have := hG {p} (singleton_subset_iff.mpr hp) (by intro x hx y hy hxy; simp at hx hy; subst hx; subst hy; exact absurd rfl hxy)
      simp at this
    · rw [not_nonempty_iff_eq_empty.mp hP]; simp
  | succ N ih =>
    intro P hsp hG
    by_cases hP : P.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hP]; simp; positivity
    set p := P.min' hP
    set W := P.filter (fun x => p ≤ x ∧ x < p + β)
    set P' := P.filter (fun x => p + β ≤ x)
    have hcov : P ⊆ W ∪ P' := by
      intro x hx
      have : p ≤ x := min'_le P x hx
      by_cases h : x < p + β
      · exact mem_union_left _ (mem_filter.mpr ⟨hx, this, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx, not_lt.mp h⟩)
    have hW := fenetre δ β p hδ hβ P hsp
    have hP' : (P'.card : ℝ) ≤ N * (β / δ + 1) := by
      apply ih P' (fun x hx y hy => hsp x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
      intro G hGP' hGsep
      have hpG : p ∉ G := by
        intro h; have := (mem_filter.mp (hGP' h)).2
        linarith
      have := hG (insert p G) (insert_subset (min'_mem P hP) (fun x hx => (mem_filter.mp (hGP' hx)).1)) ?_
      · rw [card_insert_of_notMem hpG] at this; omega
      · intro x hx y hy hxy
        rw [mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · have := (mem_filter.mp (hGP' hy)).2
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        · have := (mem_filter.mp (hGP' hx)).2
          rw [abs_of_nonneg (by linarith)]; linarith
        · exact hGsep x hx y hy hxy
    calc (P.card : ℝ) ≤ ((W ∪ P').card : ℝ) := by exact_mod_cast card_le_card hcov
      _ ≤ W.card + P'.card := by exact_mod_cast card_union_le _ _
      _ ≤ (β / δ + 1) + N * (β / δ + 1) := add_le_add hW hP'
      _ = ((N + 1 : ℕ) : ℝ) * (β / δ + 1) := by push_cast; ring

lemma gauss (m l : ℕ) : ∑ t ∈ range l, 4 * ((t : ℝ) + 1) / m = 2 * l * (l + 1) / m := by
  induction l with
  | zero => simp
  | succ l ih => rw [sum_range_succ, ih]; push_cast; ring

/-- **Estimation par indice suspect** (preuve de la proposition 6.3) : avec u = i/(m−i) et
A(τ) = Σ_{l ≤ H} d_{i−l} τ^l, on a |A(u)| ≤ M·2H(H+1)/m + M q^{H+1}. -/
lemma estimation (m H M : ℕ) (α : ℝ) (hm : 0 < m) (hα : 0 < α) (i : ℕ)
    (hi : (i : ℝ) ≤ (1 / 2 - α) * m) (d : ℕ → ℤ)
    (hd : ∑ j ∈ range (i + 1), |d j| ≤ M)
    (hrel : ∑ j ∈ range (i + 1), d j * (m.choose j : ℤ) = 0) :
    |(polyZ (fun l : Fin (H + 1) => if (l : ℕ) ≤ i then d (i - l) else 0)).eval ((i : ℝ) / ((m : ℝ) - i))|
      ≤ M * (2 * H * (H + 1) / m) + M * ((1 / 2 - α) / (1 / 2 + α)) ^ (H + 1) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h2iR : 2 * (i : ℝ) ≤ m := by nlinarith
  have h2i : 2 * i ≤ m := by exact_mod_cast h2iR
  have hmi : (0 : ℝ) < (m : ℝ) - i := by nlinarith
  set u := (i : ℝ) / ((m : ℝ) - i) with hu
  set q := (1 / 2 - α) / (1 / 2 + α) with hq
  have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hmi.le
  have hu1 : u ≤ 1 := by rw [div_le_one hmi]; linarith
  have huq : u ≤ q := by
    rw [hu, hq, div_le_div_iff₀ hmi (by linarith)]; nlinarith
  have hq1 : q ≤ 1 := le_trans' hu1 (le_of_eq rfl) |>.trans' (le_of_eq rfl) |> fun _ => by
    rw [hq, div_le_one (by linarith)]; linarith
  have hq0 : 0 ≤ q := le_trans hu0 huq
  set a : ℕ → ℝ := fun t => if t < i then ((i : ℝ) - t) / ((m : ℝ) - i + t + 1) else 0 with ha
  have haf : ∀ t, t < i → 0 ≤ a t ∧ a t ≤ u ∧ u - a t ≤ 4 * ((t : ℝ) + 1) / m := by
    intro t ht; simp only [ha, if_pos ht]; exact facteur m i t hm h2i ht
  have ha01 : ∀ t, 0 ≤ a t ∧ a t ≤ 1 := by
    intro t; by_cases ht : t < i
    · have := haf t ht; exact ⟨this.1, le_trans this.2.1 hu1⟩
    · simp [ha, if_neg ht]
  set r : ℕ → ℝ := fun l => ∏ t ∈ range l, a t with hr
  -- relation divisée : Σ_{l ≤ i} d_{i−l} r_l = 0
  have hCi : (0 : ℝ) < m.choose i := by exact_mod_cast Nat.choose_pos (by omega)
  have hrel' : ∑ l ∈ range (i + 1), (d (i - l) : ℝ) * r l = 0 := by
    have h1 : ∑ l ∈ range (i + 1), (d (i - l) : ℝ) * (m.choose (i - l) : ℝ) = 0 := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hrel
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_zero] at this
      rw [← sum_range_reflect] at this
      rw [← this]
      apply sum_congr rfl; intro l hl
      rw [mem_range] at hl
      simp only [show i + 1 - 1 - l = i - l by omega]
    have h2 : ∀ l ∈ range (i + 1), (d (i - l) : ℝ) * (m.choose (i - l) : ℝ) =
        (m.choose i : ℝ) * ((d (i - l) : ℝ) * r l) := by
      intro l hl
      rw [mem_range] at hl
      rw [choose_ratio m i l (by omega) (by omega)]
      have : ∏ t ∈ range l, (((i : ℝ) - t) / ((m : ℝ) - i + t + 1)) = r l := by
        simp only [hr, ha]; apply prod_congr rfl; intro t ht
        rw [mem_range] at ht; rw [if_pos (by omega)]
      rw [this]; ring
    rw [sum_congr rfl h2, ← mul_sum] at h1
    exact (mul_eq_zero.mp h1).resolve_left hCi.ne'
  -- forme de A(u)
  have heval : (polyZ (fun l : Fin (H + 1) => if (l : ℕ) ≤ i then d (i - l) else 0)).eval u =
      ∑ l ∈ range (i + 1), (d (i - l) : ℝ) * ((if l ≤ H then u ^ l else 0) - r l) := by
    rw [eval_polyZ, Fin.sum_univ_eq_sum_range (fun l => ((if l ≤ i then d (i - l) else 0 : ℤ) : ℝ) * u ^ l)]
    simp only [mul_sub, sum_sub_distrib, hrel', sub_zero]
    have e1 : ∑ l ∈ range (H + 1), ((if l ≤ i then d (i - l) else 0 : ℤ) : ℝ) * u ^ l =
        ∑ l ∈ (range (H + 1)).filter (fun l => l ≤ i), (d (i - l) : ℝ) * u ^ l := by
      rw [sum_filter]; apply sum_congr rfl; intro l _; split_ifs <;> simp
    have e2 : ∑ l ∈ range (i + 1), (d (i - l) : ℝ) * (if l ≤ H then u ^ l else 0) =
        ∑ l ∈ (range (i + 1)).filter (fun l => l ≤ H), (d (i - l) : ℝ) * u ^ l := by
      rw [sum_filter]; apply sum_congr rfl; intro l _; split_ifs <;> simp
    rw [e1, e2]
    apply sum_congr _ (fun _ _ => rfl)
    ext l; simp only [mem_filter, mem_range]; omega
  -- borne terme à terme
  set Bd := 2 * (H : ℝ) * (H + 1) / m + q ^ (H + 1) with hBd
  have hg : ∀ l ∈ range (i + 1), |(if l ≤ H then u ^ l else 0) - r l| ≤ Bd := by
    intro l hl
    rw [mem_range] at hl
    have hr0 : 0 ≤ r l := prod_nonneg (fun t _ => (ha01 t).1)
    have hrl : r l ≤ u ^ l := by
      have : ∏ t ∈ range l, a t ≤ ∏ t ∈ range l, u := by
        apply prod_le_prod₀ (fun t _ => (ha01 t).1)
        intro t ht; rw [mem_range] at ht; exact (haf t (by omega)).2.1
      simpa [hr, prod_const, card_range] using this
    have hqpos : 0 ≤ q ^ (H + 1) := pow_nonneg hq0 _
    have hHm : 0 ≤ 2 * (H : ℝ) * (H + 1) / m := by positivity
    split_ifs with hlH
    · have ht := telescope a u ha01 hu0 hu1 l
      have hsum : ∑ t ∈ range l, |u - a t| ≤ ∑ t ∈ range l, 4 * ((t : ℝ) + 1) / m := by
        apply sum_le_sum; intro t ht'; rw [mem_range] at ht'
        have := haf t (by omega)
        rw [abs_of_nonneg (by linarith)]; exact this.2.2
      rw [gauss] at hsum
      have hlH' : (l : ℝ) ≤ H := by exact_mod_cast hlH
      have : 2 * (l : ℝ) * (l + 1) / m ≤ 2 * (H : ℝ) * (H + 1) / m := by
        apply div_le_div_of_nonneg_right _ hmR.le
        have : (0 : ℝ) ≤ l := l.cast_nonneg
        nlinarith
      linarith
    · rw [zero_sub, abs_neg, abs_of_nonneg hr0]
      have h1 : u ^ l ≤ q ^ l := pow_le_pow_left₀ hu0 huq l
      have h2 : q ^ l ≤ q ^ (H + 1) := pow_le_pow_of_le_one hq0 hq1 (by omega)
      linarith
  rw [heval]
  calc |∑ l ∈ range (i + 1), (d (i - l) : ℝ) * ((if l ≤ H then u ^ l else 0) - r l)|
      ≤ ∑ l ∈ range (i + 1), |(d (i - l) : ℝ)| * Bd := by
        refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
        intro l hl; rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hg l hl) (abs_nonneg _)
    _ = (∑ j ∈ range (i + 1), (|d j| : ℝ)) * Bd := by
        rw [← sum_mul, ← sum_range_reflect]
        congr 1; apply sum_congr rfl; intro l hl
        rw [mem_range] at hl; simp only [Int.cast_abs, show i + 1 - 1 - l = i - l by omega,
          show i - (i - l) = l by omega]
    _ ≤ M * Bd := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have := congrArg (fun z : ℤ => (z : ℝ)) (rfl : ∑ j ∈ range (i + 1), |d j| = _)
        have h : ((∑ j ∈ range (i + 1), |d j| : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd
        push_cast at h; exact h
    _ = _ := by rw [hBd]; ring

/-- Les points u_i = i/(m−i) (2i ≤ m, 2i' ≤ m... ici i, i' < m) sont espacés d'au moins 1/m. -/
lemma espacement (m i i' : ℕ) (hm : 0 < m) (hi : 2 * i ≤ m) (hi' : 2 * i' ≤ m) (h : i < i') :
    1 / (m : ℝ) ≤ (i' : ℝ) / ((m : ℝ) - i') - (i : ℝ) / ((m : ℝ) - i) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have a1 : 2 * (i : ℝ) ≤ m := by exact_mod_cast hi
  have a2 : 2 * (i' : ℝ) ≤ m := by exact_mod_cast hi'
  have a3 : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
  have h1 : (0 : ℝ) < (m : ℝ) - i' := by
    have : (i' : ℝ) < m := by
      have : (0:ℝ) ≤ i := i.cast_nonneg
      linarith
    linarith
  have h2 : (0 : ℝ) < (m : ℝ) - i := by linarith
  rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ hmR (mul_pos h1 h2)]
  have e : (i' : ℝ) * ((m : ℝ) - i) - ((m : ℝ) - i') * i = m * ((i' : ℝ) - i) := by ring
  rw [e]
  have : ((m : ℝ) - i') * ((m : ℝ) - i) ≤ m * m := by
    have : (0:ℝ) ≤ i := i.cast_nonneg
    nlinarith
  nlinarith

open Classical in
/-- **Proposition 6.3 de PREUVE_DIM2.** Avec q = (1/2−α)/(1/2+α) et la condition
M·2H(H+1)/m + M q^{H+1} ≤ β^{M−1}/(2M), le nombre d'indices suspects i ≥ 1 est au plus
(2H+3)^M · M(βm + 1)  (le texte annonce M(2H+3)^M(2βm+1), plus faible). -/
theorem prop_6_3 (m M H : ℕ) (α β : ℝ) (hm : 0 < m) (hα : 0 < α) (hα2 : α < 1 / 2) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hM : 1 ≤ M)
    (hcond : M * (2 * H * (H + 1) / m) + M * ((1 / 2 - α) / (1 / 2 + α)) ^ (H + 1)
      ≤ β ^ (M - 1) / (2 * M)) :
    (((range (m + 1)).filter (fun i => 1 ≤ i ∧ SelbergN.Suspect m M α i)).card : ℝ)
      ≤ (2 * H + 3) ^ M * (M * (β * m + 1)) := by
  classical
  set Su := (range (m + 1)).filter (fun i => 1 ≤ i ∧ SelbergN.Suspect m M α i) with hSu
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  -- témoins
  have hw : ∀ i ∈ Su, ∃ d : ℕ → ℤ, d i ≠ 0 ∧ ∑ j ∈ range (i + 1), |d j| ≤ M ∧
      ∑ j ∈ range (i + 1), d j * (m.choose j : ℤ) = 0 := fun i hi => (mem_filter.mp hi).2.2.2
  choose! dw hdw using hw
  set cf : ℕ → (Fin (H + 1) → ℤ) := fun i l => if (l : ℕ) ≤ i then dw i (i - l) else 0 with hcf
  have hi2 : ∀ i ∈ Su, 2 * i ≤ m ∧ 1 ≤ i ∧ (i : ℝ) ≤ (1 / 2 - α) * m := by
    intro i hi
    have h := (mem_filter.mp hi).2
    refine ⟨?_, h.1, h.2.1⟩
    have : 2 * (i : ℝ) ≤ m := by nlinarith [h.2.1]
    exact_mod_cast this
  -- Σ |c| ≤ Σ |d| ≤ M
  have hsumc : ∀ i ∈ Su, ∑ l, |cf i l| ≤ M := by
    intro i hi
    have hle : ∑ l : Fin (H + 1), |cf i l| ≤ ∑ j ∈ range (i + 1), |dw i j| := by
      rw [Fin.sum_univ_eq_sum_range (fun l => |if l ≤ i then dw i (i - l) else 0|)]
      calc ∑ l ∈ range (H + 1), |if l ≤ i then dw i (i - l) else 0|
          = ∑ l ∈ (range (H + 1)).filter (fun l => l ≤ i), |dw i (i - l)| := by
            rw [sum_filter]; apply sum_congr rfl; intro l _; split_ifs <;> simp
        _ ≤ ∑ l ∈ range (i + 1), |dw i (i - l)| := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro l hl; simp only [mem_filter, mem_range] at hl ⊢; omega
            · intro _ _ _; exact abs_nonneg _
        _ = ∑ j ∈ range (i + 1), |dw i j| := by
            rw [← sum_range_reflect]; apply sum_congr rfl; intro l hl
            rw [mem_range] at hl; simp only [show i + 1 - 1 - l = i - l by omega, show i - (i - l) = l by omega]
    exact le_trans hle (hdw i hi).2.1
  have hcT : ∀ i ∈ Su, cf i ∈ Tset (H + 1) M := by
    intro i hi
    simp only [Tset, mem_filter, Fintype.mem_piFinset, mem_Icc]
    refine ⟨fun l => ?_, hsumc i hi⟩
    have := single_le_sum (f := fun l => |cf i l|) (fun _ _ => abs_nonneg _) (mem_univ l)
    have h := hsumc i hi
    constructor <;> [have := neg_abs_le (cf i l); have := le_abs_self (cf i l)] <;> linarith
  -- découpage par polynôme
  rw [card_eq_sum_card_fiberwise hcT]
  push_cast
  set u : ℕ → ℝ := fun i => (i : ℝ) / ((m : ℝ) - i) with hu
  set ε := M * (2 * H * (H + 1) / m) + M * ((1 / 2 - α) / (1 / 2 + α)) ^ (H + 1) with hε
  have hfib : ∀ c ∈ Tset (H + 1) M, ((Su.filter (fun i => cf i = c)).card : ℝ) ≤ M * (β * m + 1) := by
    intro c _
    set F := Su.filter (fun i => cf i = c)
    have huinj : Set.InjOn u F := by
      intro i hi i' hi' h
      have a := hi2 i (mem_filter.mp hi).1; have b := hi2 i' (mem_filter.mp hi').1
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · have := espacement m i i' hm a.1 b.1 hl
        simp only [hu] at h; rw [h] at this; simp at this; linarith [one_div_pos.mpr hmR]
      · have := espacement m i' i hm b.1 a.1 hl
        simp only [hu] at h; rw [h] at this; simp at this; linarith [one_div_pos.mpr hmR]
    rw [← card_image_of_injOn huinj]
    have hδ : (0 : ℝ) < 1 / m := one_div_pos.mpr hmR
    have hg := glouton (1 / m) β hδ hβ0 M (F.image u) ?_ ?_
    · rw [div_div_eq_mul_div, div_one] at hg
      simpa [mul_comm] using hg
    · intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨i', hi', rfl⟩ := mem_image.mp hy
      have a := hi2 i (mem_filter.mp hi).1; have b := hi2 i' (mem_filter.mp hi').1
      have hne : i ≠ i' := fun h => hxy (by rw [h])
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · have := espacement m i i' hm a.1 b.1 hl
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact this
      · have := espacement m i' i hm b.1 a.1 hl
        rw [abs_of_nonneg (by linarith)]; exact this
    · intro G hGF hGsep
      by_cases hFe : F.Nonempty
      swap
      · rw [not_nonempty_iff_eq_empty.mp hFe, image_empty, subset_empty] at hGF
        rw [hGF]; simp
      obtain ⟨i0, hi0⟩ := hFe
      have hi0S := (mem_filter.mp hi0).1
      have hc0 : c = cf i0 := (mem_filter.mp hi0).2.symm
      set A := polyZ c
      have hA0 : 1 ≤ |A.coeff 0| := by
        rw [coeff0_polyZ, hc0]
        simp only [hcf, Fin.val_zero, Nat.zero_le, if_true, Nat.sub_zero]
        have := (hdw i0 hi0S).1
        have : (1 : ℤ) ≤ |dw i0 i0| := Int.one_le_abs this
        exact_mod_cast this
      have hl1 : 1 ≤ A.support.card := by
        apply card_pos.mpr; apply support_nonempty.mpr
        intro h; rw [h] at hA0; norm_num at hA0
      have hlM : A.support.card ≤ M := by
        refine le_trans (support_polyZ c) ?_
        have := hsumc i0 hi0S
        rw [← hc0] at this
        have : ((∑ l, |c l|.toNat : ℕ) : ℤ) ≤ M := by
          push_cast; rw [show ∑ l, ((|c l|.toNat : ℕ) : ℤ) = ∑ l, |c l| from
            sum_congr rfl (fun l _ => Int.toNat_of_nonneg (abs_nonneg _))]; exact this
        exact_mod_cast this
      have hεpos : 0 ≤ ε := by
        have : 0 ≤ (1 / 2 - α) / (1 / 2 + α) := div_nonneg (by linarith) (by linarith)
        rw [hε]; positivity
      have hβpow : 0 < β ^ (M - 1) := by positivity
      have hlε : (A.support.card : ℝ) * ε < β ^ (A.support.card - 1) := by
        have h1 : (A.support.card : ℝ) * ε ≤ M * (β ^ (M - 1) / (2 * M)) := by
          apply mul_le_mul (by exact_mod_cast hlM) hcond hεpos (by positivity)
        have h2 : (M : ℝ) * (β ^ (M - 1) / (2 * M)) = β ^ (M - 1) / 2 := by
          have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
          have : (M : ℝ) ≠ 0 := by linarith
          field_simp
        have h3 : β ^ (M - 1) ≤ β ^ (A.support.card - 1) :=
          pow_le_pow_of_le_one hβ0.le hβ1 (by omega)
        linarith
      have := Creux.lemme_6_2 A hA0 β ε hβ0 hβ1 hlε G ?_ ?_ hGsep
      · omega
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp (hGF hz)
        have a := hi2 i (mem_filter.mp hi).1
        have hmi : (0 : ℝ) < (m : ℝ) - i := by
          have : 2 * (i : ℝ) ≤ m := by exact_mod_cast a.1
          have : (1 : ℝ) ≤ i := by exact_mod_cast a.2.1
          linarith
        constructor
        · apply div_pos _ hmi; exact_mod_cast a.2.1
        · rw [div_le_one hmi]; have : 2 * (i : ℝ) ≤ m := by exact_mod_cast a.1
          linarith
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp (hGF hz)
        have hiS := (mem_filter.mp hi).1
        have hcc : c = cf i := (mem_filter.mp hi).2.symm
        have a := hi2 i hiS
        have := estimation m H M α hm hα i a.2.2 (dw i) (hdw i hiS).2.1 (hdw i hiS).2.2
        show |(polyZ c).eval (u i)| ≤ ε
        rw [hcc]; exact this
  calc ∑ c ∈ Tset (H + 1) M, ((Su.filter (fun i => cf i = c)).card : ℝ)
      ≤ ∑ c ∈ Tset (H + 1) M, (M * (β * m + 1)) := sum_le_sum hfib
    _ = (Tset (H + 1) M).card * (M * (β * m + 1)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * H + 3) ^ M * (M * (β * m + 1)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have := card_Tset (H + 1) M
        have : ((Tset (H + 1) M).card : ℝ) ≤ ((2 * (H + 1) + 1) ^ M : ℕ) := by exact_mod_cast this
        push_cast at this
        have e : (2 * ((H : ℝ) + 1) + 1) = 2 * H + 3 := by ring
        rw [e] at this; exact this

end Suspects

#print axioms Suspects.prop_6_3
