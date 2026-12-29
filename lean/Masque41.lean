import BonfE

/-! # Lemme 4.1 de PREUVE_DIM2 : masques dyadiques, s = 32, b = 68, κ = 2 -/

open Finset Harmonique PolyA Bonf Real

namespace Bonf

variable {K : ℕ}

lemma Supp_add {P Q : Pol K} {S : Set (Fin K)} (hP : Supp P S) (hQ : Supp Q S) : Supp (P + Q) S := by
  classical
  intro u hu; rcases Finset.mem_union.mp (Finsupp.support_add hu) with h | h
  · exact hP u h
  · exact hQ u h
lemma Supp_smul {P : Pol K} {S : Set (Fin K)} (a : ℝ) (hP : Supp P S) : Supp (a • P) S :=
  fun u hu => hP u (Finsupp.support_smul hu)
lemma Supp_sub {P Q : Pol K} {S : Set (Fin K)} (hP : Supp P S) (hQ : Supp Q S) : Supp (P - Q) S := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ Q]; exact Supp_add hP (Supp_smul _ hQ)
lemma Supp_sum {ι : Type*} (s : Finset ι) (P : ι → Pol K) {S : Set (Fin K)}
    (h : ∀ i ∈ s, Supp (P i) S) : Supp (∑ i ∈ s, P i) S := by
  classical
  induction s using Finset.induction_on with
  | empty => intro u hu; simp at hu
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact Supp_add (h a (mem_insert_self a s)) (ih (fun i hi => h i (mem_insert_of_mem hi)))

/-- Bloc dyadique i : longueurs ℓ = j+1 avec L0/2^{i+1} < ℓ ≤ L0/2^i. -/
def blk (K L0 : ℕ) (i : ℕ) : Finset (Fin K) :=
  univ.filter (fun j => L0 < 2 ^ (i + 1) * ((j : ℕ) + 1) ∧ 2 ^ i * ((j : ℕ) + 1) ≤ L0)

def sB (i : ℕ) : ℕ := 32 + 2 * i
def NB (L0 : ℕ) : ℕ := Nat.log 2 L0 + 1

noncomputable def Mp (K L0 : ℕ) : Pol K := Up (blk K L0) sB (NB L0)
noncomputable def Mm (K L0 : ℕ) : Pol K := Um (blk K L0) sB (NB L0)

lemma blk_disj (L0 : ℕ) : ∀ i i', i ≠ i' → Disjoint (blk K L0 i) (blk K L0 i') := by
  intro i i' hii
  rw [Finset.disjoint_left]; intro j h1 h2
  simp only [blk, mem_filter, mem_univ, true_and] at h1 h2
  rcases lt_or_gt_of_ne hii with h | h
  · have : 2 ^ (i + 1) ≤ 2 ^ i' := Nat.pow_le_pow_right (by norm_num) h
    have := Nat.mul_le_mul_right ((j : ℕ) + 1) this; omega
  · have : 2 ^ (i' + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
    have := Nat.mul_le_mul_right ((j : ℕ) + 1) this; omega

/-- Toute longueur ℓ ≤ L0 tombe dans un bloc d'indice < NB L0. -/
lemma blk_cover (L0 : ℕ) (j : Fin K) (hj : (j : ℕ) + 1 ≤ L0) : ∃ i < NB L0, j ∈ blk K L0 i := by
  set ℓ := (j : ℕ) + 1
  have hℓ : 0 < ℓ := by omega
  set q := L0 / ℓ
  have hq : 1 ≤ q := (Nat.one_le_div_iff hℓ).mpr hj
  refine ⟨Nat.log 2 q, ?_, ?_⟩
  · unfold NB; have : Nat.log 2 q ≤ Nat.log 2 L0 := Nat.log_mono_right (Nat.div_le_self _ _); omega
  · simp only [blk, mem_filter, mem_univ, true_and]
    have h1 := Nat.pow_log_le_self 2 (show q ≠ 0 by omega)
    have h2 := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) q
    constructor
    · have := (Nat.div_lt_iff_lt_mul hℓ).mp h2; exact this
    · calc 2 ^ Nat.log 2 q * ℓ ≤ q * ℓ := Nat.mul_le_mul_right _ h1
        _ ≤ L0 := Nat.div_mul_le_self L0 ℓ

lemma blk_le (L0 i : ℕ) (j : Fin K) (hj : j ∈ blk K L0 i) : (j : ℕ) + 1 ≤ L0 / 2 ^ i := by
  simp only [blk, mem_filter, mem_univ, true_and] at hj
  rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]; exact hj.2

lemma blk_le' (L0 i : ℕ) (j : Fin K) (hj : j ∈ blk K L0 i) : (j : ℕ) + 1 ≤ L0 := by
  have := blk_le L0 i j hj; have := Nat.div_le_self L0 (2 ^ i); omega

/-- λ_i = Σ_{j ∈ bloc} 2/(j+1) ≤ 2. -/
lemma lam_blk (L0 i : ℕ) : 0 ≤ lamS 2 (blk K L0 i) ∧ lamS 2 (blk K L0 i) ≤ 2 := by
  unfold lamS
  refine ⟨sum_nonneg (fun j _ => by positivity), ?_⟩
  by_cases hne : (blk K L0 i).Nonempty
  · obtain ⟨j0, hj0, hmin⟩ : ∃ j0 ∈ blk K L0 i, ∀ j ∈ blk K L0 i, (j0 : ℕ) ≤ j :=
      ⟨_, (blk K L0 i).min'_mem hne, fun j hj => (blk K L0 i).min'_le j hj⟩
    have hmax : ∀ j ∈ blk K L0 i, (j : ℕ) ≤ 2 * (j0 : ℕ) := by
      intro j hj
      simp only [blk, mem_filter, mem_univ, true_and] at hj hj0
      have h := lt_of_le_of_lt hj.2 hj0.1
      rw [pow_succ] at h
      have : (j : ℕ) + 1 < 2 * ((j0 : ℕ) + 1) := by
        by_contra hc; push Not at hc
        have := Nat.mul_le_mul_left (2 ^ i) hc; nlinarith
      omega
    have hcard : (blk K L0 i).card ≤ (j0 : ℕ) + 1 := by
      have := Finset.card_le_card_of_injOn (fun j : Fin K => (j : ℕ)) (t := Finset.Icc (j0 : ℕ) (2 * j0))
        (fun j hj => by simp only [coe_Icc, Set.mem_Icc]; exact ⟨hmin j hj, hmax j hj⟩)
        (fun a _ b _ h => Fin.ext h)
      simp at this; omega
    calc ∑ j ∈ blk K L0 i, (2 : ℝ) / ((j : ℕ) + 1 : ℝ) ≤ ∑ j ∈ blk K L0 i, (2 : ℝ) / ((j0 : ℕ) + 1 : ℝ) := by
          apply sum_le_sum; intro j hj
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          have := hmin j hj; exact_mod_cast (by omega : (j0 : ℕ) + 1 ≤ (j : ℕ) + 1)
      _ = (blk K L0 i).card * (2 / ((j0 : ℕ) + 1 : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((j0 : ℕ) + 1 : ℝ) * (2 / ((j0 : ℕ) + 1 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); exact_mod_cast hcard
      _ = 2 := by field_simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Σ_i λ_i = 2 h_{L0} (restreint aux longueurs ≤ K). -/
lemma sum_lam_blk (L0 : ℕ) :
    ∑ i ∈ range (NB L0), lamS 2 (blk K L0 i) =
      ∑ j ∈ univ.filter (fun j : Fin K => (j : ℕ) + 1 ≤ L0), (2 : ℝ) / ((j : ℕ) + 1 : ℝ) := by
  unfold lamS
  rw [← Finset.sum_biUnion]
  · apply sum_congr _ (fun _ _ => rfl)
    ext j; simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, _, hj⟩; exact blk_le' L0 i j hj
    · intro hj; obtain ⟨i, hi, h⟩ := blk_cover L0 j hj; exact ⟨i, hi, h⟩
  · intro i _ i' _ h; exact blk_disj L0 i i' h

/-- Σ_{i<N} (s+2i)·⌊L0/2^i⌋ ≤ (2s+4) L0 = 68 L0. -/
lemma poids_blk (L0 N : ℕ) : ∑ i ∈ range N, sB i * (L0 / 2 ^ i) ≤ 68 * L0 := by
  have key : ∀ N, ∑ i ∈ range N, ((sB i : ℝ) / 2 ^ i) + (68 + 4 * N) / 2 ^ N = 68 := by
    intro N; induction N with
    | zero => norm_num
    | succ N ih =>
      rw [sum_range_succ]; simp only [sB] at ih ⊢; push_cast at ih ⊢
      rw [pow_succ]; field_simp at ih ⊢; linarith
  have hr : ((∑ i ∈ range N, sB i * (L0 / 2 ^ i) : ℕ) : ℝ) ≤ ((68 * L0 : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    calc (∑ i ∈ range N, ((sB i * (L0 / 2 ^ i) : ℕ) : ℝ))
        ≤ ∑ i ∈ range N, (sB i : ℝ) / 2 ^ i * L0 := by
          apply sum_le_sum; intro i _; push_cast
          have : ((L0 / 2 ^ i : ℕ) : ℝ) ≤ (L0 : ℝ) / 2 ^ i := by
            rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self L0 (2 ^ i)
          calc (sB i : ℝ) * ((L0 / 2 ^ i : ℕ) : ℝ) ≤ (sB i : ℝ) * ((L0 : ℝ) / 2 ^ i) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := by ring
      _ = (∑ i ∈ range N, (sB i : ℝ) / 2 ^ i) * L0 := by rw [sum_mul]
      _ ≤ ((68 * L0 : ℕ) : ℝ) := by
          push_cast
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := key N; have : (0:ℝ) ≤ (68 + 4 * N) / 2 ^ N := by positivity
          linarith
  exact_mod_cast hr

/-- z = Σ e² 2^{s_i}/s_i! ≤ 1,3·10^{-25} (P10). -/
lemma z_le (N : ℕ) : ∑ i ∈ range N, exp 2 * 2 ^ (sB i) / ((sB i).factorial : ℝ) ≤ 13 / 10 ^ 26 := by
  have he : exp 2 ≤ 7.3891 := by
    have := Real.exp_one_lt_d9
    rw [show (2:ℝ) = 1 + 1 by norm_num, exp_add]; nlinarith [exp_pos 1]
  set t0 : ℝ := 2 ^ 32 / ((32).factorial : ℝ)
  have hterm : ∀ i, (2 : ℝ) ^ (sB i) / ((sB i).factorial : ℝ) ≤ t0 * (1 / 100) ^ i := by
    intro i; induction i with
    | zero => simp [sB, t0]
    | succ i ih =>
      have hs : sB (i + 1) = sB i + 2 := by simp [sB]; ring
      rw [hs, Nat.factorial_succ, Nat.factorial_succ, pow_add, pow_succ (1/100 : ℝ)]
      push_cast
      have hsi : (32 : ℝ) ≤ sB i := by simp [sB]
      have hf : (0:ℝ) < (sB i).factorial := by positivity
      have hratio : (2:ℝ) ^ 2 / (((sB i : ℝ) + 1 + 1) * ((sB i : ℝ) + 1)) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      calc (2:ℝ) ^ sB i * 2 ^ 2 / (((sB i : ℝ) + 1 + 1) * (((sB i : ℝ) + 1) * (sB i).factorial))
          = (2 ^ sB i / (sB i).factorial) * (2 ^ 2 / (((sB i : ℝ) + 1 + 1) * ((sB i : ℝ) + 1))) := by
            field_simp
        _ ≤ (t0 * (1 / 100) ^ i) * (1 / 100) :=
            mul_le_mul ih hratio (by positivity) (by positivity)
        _ = _ := by ring
  have hgeo : ∑ i ∈ range N, ((1:ℝ) / 100) ^ i ≤ 100 / 99 := by
    rw [geom_sum_eq (by norm_num)]
    have : (0:ℝ) ≤ (1/100) ^ N := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    nlinarith
  calc ∑ i ∈ range N, exp 2 * 2 ^ (sB i) / ((sB i).factorial : ℝ)
      = exp 2 * ∑ i ∈ range N, (2 : ℝ) ^ (sB i) / ((sB i).factorial : ℝ) := by
        rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    _ ≤ 7.3891 * (t0 * (100 / 99)) := by
        apply mul_le_mul he _ (sum_nonneg (fun i _ => by positivity)) (by norm_num)
        calc ∑ i ∈ range N, (2 : ℝ) ^ (sB i) / ((sB i).factorial : ℝ)
            ≤ ∑ i ∈ range N, t0 * (1 / 100) ^ i := sum_le_sum (fun i _ => hterm i)
          _ = t0 * ∑ i ∈ range N, ((1:ℝ) / 100) ^ i := by rw [mul_sum]
          _ ≤ t0 * (100 / 99) := mul_le_mul_of_nonneg_left hgeo (by positivity)
    _ ≤ 13 / 10 ^ 26 := by simp only [t0]; norm_num [Nat.factorial]

/-- LEMME 4.1 (PREUVE_DIM2), κ = 2, s = 32, b = 68. Avec H = Σ_{ℓ ≤ L0, ℓ ≤ K} 2/ℓ (= 2 h_{L0}) :
(a) U⁻ ≤ 1_{x_{≤L0} = 0} ≤ U⁺ et U⁺ ≥ 0 ; (b) poids ≤ 68·L0, supports dans les longueurs ≤ L0 ;
(c) 1 ≤ e^H π(U⁺) ≤ e^z, 1 − z e^z ≤ e^H π(U⁻), z ≤ 1,3·10^{-25}. -/
theorem lemme_4_1 (K L0 : ℕ) :
    (∀ x : Fin K → ℕ,
      ev (Mm K L0) x ≤ (if ∀ j : Fin K, (j : ℕ) + 1 ≤ L0 → x j = 0 then 1 else 0) ∧
      (if ∀ j : Fin K, (j : ℕ) + 1 ≤ L0 → x j = 0 then (1:ℝ) else 0) ≤ ev (Mp K L0) x ∧
      0 ≤ ev (Mp K L0) x) ∧
    Wt (Mp K L0) (68 * L0) ∧ Wt (Mm K L0) (68 * L0) ∧
    Supp (Mp K L0) {j | (j : ℕ) + 1 ≤ L0} ∧ Supp (Mm K L0) {j | (j : ℕ) + 1 ≤ L0} ∧
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 13 / 10 ^ 26 ∧
      (let H := ∑ j ∈ univ.filter (fun j : Fin K => (j : ℕ) + 1 ≤ L0), (2 : ℝ) / ((j : ℕ) + 1 : ℝ)
       1 ≤ exp H * E 2 (Mp K L0) ∧ exp H * E 2 (Mp K L0) ≤ exp z ∧
       1 - z * exp z ≤ exp H * E 2 (Mm K L0)) := by
  have hcov : ∀ x : Fin K → ℕ, (∀ i < NB L0, ∀ j ∈ blk K L0 i, x j = 0) ↔
      (∀ j : Fin K, (j : ℕ) + 1 ≤ L0 → x j = 0) := by
    intro x; constructor
    · intro h j hj; obtain ⟨i, hi, hji⟩ := blk_cover L0 j hj; exact h i hi j hji
    · intro h i _ j hj; exact h j (blk_le' L0 i j hj)
  have hsE : ∀ i, Even (sB i) := fun i => by simp only [sB]; exact ⟨16 + i, by ring⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have := masque_point (blk K L0) (blk_disj L0) sB hsE (fun i => by simp only [sB]; omega) (NB L0) x
    simp only [hcov] at this; exact this
  · have := (Wt_Up_Um (blk K L0) sB (fun i => L0 / 2 ^ i) (fun i j hj => blk_le L0 i j hj) (NB L0)).1
    exact Wt_mono this (poids_blk L0 _)
  · have := (Wt_Up_Um (blk K L0) sB (fun i => L0 / 2 ^ i) (fun i j hj => blk_le L0 i j hj) (NB L0)).2
    exact Wt_mono this (poids_blk L0 _)
  · have hS : SetU (blk K L0) (NB L0) ⊆ {j | (j : ℕ) + 1 ≤ L0} := by
      rintro j ⟨i, _, hj⟩; exact blk_le' L0 i j hj
    have := (prodD_spec (blk K L0) (blk_disj L0) (Uc (blk K L0) sB) (Supp_Uc _ _) 2 (NB L0)).1
    exact Supp_mono this hS
  · have hS : SetU (blk K L0) (NB L0) ⊆ {j | (j : ℕ) + 1 ≤ L0} := by
      rintro j ⟨i, _, hj⟩; exact blk_le' L0 i j hj
    unfold Mm Um
    apply Supp_sub
    · exact Supp_mono (prodD_spec (blk K L0) (blk_disj L0) (Uc (blk K L0) sB) (Supp_Uc _ _) 2 (NB L0)).1 hS
    · apply Supp_sum; intro i _
      exact Supp_mono (prodD_spec (blk K L0) (blk_disj L0) _ (Supp_upd _ _ i) 2 (NB L0)).1 hS
  · refine ⟨_, sum_nonneg (fun i _ => by positivity), z_le (NB L0), ?_⟩
    intro H
    have := masque_E 2 (blk K L0) (blk_disj L0) sB hsE (fun i => by simp only [sB]; omega) (NB L0)
      (fun i => (lam_blk L0 i).1) (fun i => (lam_blk L0 i).2)
    simp only [sum_lam_blk] at this
    exact this

end Bonf

#print axioms Bonf.lemme_4_1
