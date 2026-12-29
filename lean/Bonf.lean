import PolyA

/-!
# Masques de Bonferroni (lemme 4.1 de PREUVE_DIM2), partie abstraite
cP S l = C(X_S, l) avec X_S = Σ_{j∈S} x_j, en base A (Vandermonde) ; moyenne de Poisson (Σ λ_j)^l / l!.
-/

open Finset Harmonique PolyA

namespace Bonf

variable {K : ℕ}

noncomputable def cP (S : Finset (Fin K)) (l : ℕ) : Pol K :=
  ∑ v ∈ piAntidiag S l, Finsupp.single v 1

/-- Décomposition d'une somme multiplicative sur piAntidiag (cons i s). -/
lemma sum_cons (φ : Fin K → ℕ → ℝ) (h0 : ∀ j, φ j 0 = 1) (i : Fin K) (s : Finset (Fin K))
    (hi : i ∉ s) (n : ℕ) :
    ∑ v ∈ piAntidiag (cons i s hi) n, ∏ j, φ j (v j) =
      ∑ p ∈ antidiagonal n, φ i p.1 * ∑ g ∈ piAntidiag s p.2, ∏ j, φ j (g j) := by
  rw [piAntidiag_cons, sum_disjiUnion]
  apply sum_congr rfl; intro p _
  rw [sum_map, mul_sum]; apply sum_congr rfl; intro g hg
  rw [mem_piAntidiag] at hg
  have hgi : g i = 0 := by
    by_contra h; exact hi (hg.2 i h)
  simp only [addRightEmbedding_apply, Pi.add_apply]
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), ← Finset.mul_prod_erase univ _ (mem_univ i)]
  simp only [if_pos rfl, hgi, zero_add, h0, one_mul]
  congr 1; apply prod_congr rfl; intro j hj
  rw [if_neg (ne_of_mem_erase hj), add_zero]

lemma ev_cP (S : Finset (Fin K)) (l : ℕ) (x : Fin K → ℕ) :
    ev (cP S l) x = ((∑ j ∈ S, x j).choose l : ℝ) := by
  unfold cP; rw [ev_sum]; simp_rw [ev_single, one_mul]
  unfold A; push_cast
  induction S using Finset.cons_induction generalizing l with
  | empty =>
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    · rw [piAntidiag_empty_of_ne_zero hl.ne']; simp [Nat.choose_eq_zero_of_lt hl]
  | cons i s hi ih =>
    rw [sum_cons (fun j k => ((x j).choose k : ℝ)) (by simp) i s hi l, Finset.sum_cons, Nat.add_choose_eq]
    push_cast; apply sum_congr rfl; intro p _; rw [ih]

noncomputable def lamS (κ : ℝ) (S : Finset (Fin K)) : ℝ := ∑ j ∈ S, κ / ((j : ℕ) + 1 : ℝ)

lemma E_cP (κ : ℝ) (S : Finset (Fin K)) (l : ℕ) :
    E κ (cP S l) = (lamS κ S) ^ l / (l.factorial : ℝ) := by
  unfold cP; rw [E_sum]; simp_rw [E_single, one_mul]
  unfold b lamS
  induction S using Finset.cons_induction generalizing l with
  | empty =>
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp
    · rw [piAntidiag_empty_of_ne_zero hl.ne']; simp [zero_pow hl.ne']
  | cons i s hi ih =>
    rw [sum_cons (fun j k => (κ / ((j : ℕ) + 1 : ℝ)) ^ k / (k.factorial : ℝ)) (by simp) i s hi l,
      Finset.sum_cons, add_pow']
    simp_rw [ih]
    rw [sum_div]; apply sum_congr rfl; intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    have h := Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
    rw [← Nat.choose_symm_add, hp] at h
    have h1 : ((p.1).factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((p.2).factorial : ℝ) ≠ 0 := by positivity
    have h3 : ((l).factorial : ℝ) ≠ 0 := by positivity
    have h' : ((l.choose p.1 : ℕ) : ℝ) * (p.1).factorial * (p.2).factorial = l.factorial := by
      exact_mod_cast h
    rw [nsmul_eq_mul]
    field_simp
    rw [← h']; ring

lemma Supp_cP (S : Finset (Fin K)) (l : ℕ) : Supp (cP S l) (S : Set (Fin K)) := by
  classical
  intro u hu j hj
  unfold cP at hu
  obtain ⟨v, hv, hu'⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu)
  have := Finsupp.support_single_subset hu'
  rw [Finset.mem_singleton] at this; subst this
  rw [mem_piAntidiag] at hv
  by_contra h; exact hj (hv.2 j h)

lemma Wt_cP (S : Finset (Fin K)) (l m : ℕ) (hm : ∀ j ∈ S, (j : ℕ) + 1 ≤ m) : Wt (cP S l) (l * m) := by
  classical
  unfold cP; apply Wt_sum; intro v hv; apply Wt_single
  rw [mem_piAntidiag] at hv
  unfold T
  calc ∑ j : Fin K, ((j : ℕ) + 1) * v j = ∑ j ∈ S, ((j : ℕ) + 1) * v j := by
        rw [← sum_subset (subset_univ S)]; intro j _ hj
        have : v j = 0 := by by_contra h; exact hj (hv.2 j h)
        simp [this]
    _ ≤ ∑ j ∈ S, m * v j := sum_le_sum (fun j hj => Nat.mul_le_mul_right _ (hm j hj))
    _ = l * m := by rw [← mul_sum, hv.1, mul_comm]

/-! ### Produits sur des blocs disjoints -/

noncomputable def one : Pol K := Finsupp.single 0 1

lemma ev_one (x : Fin K → ℕ) : ev (one (K := K)) x = 1 := by
  unfold one; rw [ev_single]; simp [A]
lemma E_one (κ : ℝ) : E κ (one (K := K)) = 1 := by
  unfold one; rw [E_single]; simp [b]

noncomputable def prodD (F : ℕ → Pol K) : ℕ → Pol K
  | 0 => one
  | N + 1 => mulD (prodD F N) (F N)

def SetU (B : ℕ → Finset (Fin K)) (N : ℕ) : Set (Fin K) := {j | ∃ i < N, j ∈ B i}

lemma Supp_mono {P : Pol K} {S S' : Set (Fin K)} (h : Supp P S) (hS : S ⊆ S') : Supp P S' :=
  fun u hu j hj => h u hu j (fun h' => hj (hS h'))

lemma prodD_spec (B : ℕ → Finset (Fin K)) (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (F : ℕ → Pol K) (hF : ∀ i, Supp (F i) (B i : Set (Fin K))) (κ : ℝ) (N : ℕ) :
    Supp (prodD F N) (SetU B N) ∧ (∀ x, ev (prodD F N) x = ∏ i ∈ range N, ev (F i) x) ∧
      E κ (prodD F N) = ∏ i ∈ range N, E κ (F i) := by
  induction N with
  | zero =>
    refine ⟨?_, fun x => by simp [prodD, ev_one], by simp [prodD, E_one]⟩
    intro u hu j _
    simp only [prodD, one] at hu
    have := Finsupp.support_single_subset hu
    rw [Finset.mem_singleton] at this; subst this; rfl
  | succ N ih =>
    obtain ⟨hS, hev, hE⟩ := ih
    have hc : Supp (F N) (SetU B N)ᶜ := by
      apply Supp_mono (hF N); intro j hj ⟨i, hi, hji⟩
      exact Finset.disjoint_left.mp (hdisj i N (by omega)) hji hj
    refine ⟨?_, fun x => ?_, ?_⟩
    · apply Supp_mulD
      · exact Supp_mono hS (fun j ⟨i, hi, h⟩ => ⟨i, by omega, h⟩)
      · exact Supp_mono (hF N) (fun j h => ⟨N, by omega, h⟩)
    · simp only [prodD]; rw [ev_mulD _ _ _ hS hc, hev, prod_range_succ]
    · simp only [prodD]; rw [E_mulD _ _ _ _ hS hc, hE, prod_range_succ]

lemma Wt_prodD (F : ℕ → Pol K) (w : ℕ → ℕ) (hF : ∀ i, Wt (F i) (w i)) (N : ℕ) :
    Wt (prodD F N) (∑ i ∈ range N, w i) := by
  induction N with
  | zero =>
    intro u hu; simp only [prodD, one] at hu
    have := Finsupp.support_single_subset hu
    rw [Finset.mem_singleton] at this; subst this; simp [T]
  | succ N ih => simp only [prodD]; rw [sum_range_succ]; exact Wt_mulD ih (hF N)

/-! ### Les masques -/

noncomputable def Uc (B : ℕ → Finset (Fin K)) (s : ℕ → ℕ) (i : ℕ) : Pol K :=
  ∑ l ∈ range (s i + 1), ((-1 : ℝ) ^ l) • cP (B i) l
noncomputable def Dc (B : ℕ → Finset (Fin K)) (s : ℕ → ℕ) (i : ℕ) : Pol K := cP (B i) (s i)

noncomputable def Up (B : ℕ → Finset (Fin K)) (s : ℕ → ℕ) (N : ℕ) : Pol K := prodD (Uc B s) N
noncomputable def Um (B : ℕ → Finset (Fin K)) (s : ℕ → ℕ) (N : ℕ) : Pol K :=
  prodD (Uc B s) N - ∑ i ∈ range N, prodD (Function.update (Uc B s) i (Dc B s i)) N

lemma Supp_Uc (B : ℕ → Finset (Fin K)) (s : ℕ → ℕ) (i : ℕ) : Supp (Uc B s i) (B i : Set (Fin K)) := by
  classical
  intro u hu j hj
  unfold Uc at hu
  obtain ⟨l, _, hu'⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu)
  exact Supp_cP (B i) l u (Finsupp.support_smul hu') j hj

lemma Supp_upd (B : ℕ → Finset (Fin K)) (s : ℕ → ℕ) (i h : ℕ) :
    Supp (Function.update (Uc B s) i (Dc B s i) h) (B h : Set (Fin K)) := by
  by_cases hh : h = i
  · subst hh; rw [Function.update_self]; exact Supp_cP _ _
  · rw [Function.update_of_ne hh]; exact Supp_Uc B s h

/-- valeur ponctuelle de U_i : Σ_{l≤s} (−1)^l C(X,l). -/
lemma ev_Uc (B : ℕ → Finset (Fin K)) (s : ℕ → ℕ) (i : ℕ) (x : Fin K → ℕ) :
    ev (Uc B s i) x = ∑ l ∈ range (s i + 1), (-1 : ℝ) ^ l * ((∑ j ∈ B i, x j).choose l : ℝ) := by
  unfold Uc; rw [ev_sum]; apply sum_congr rfl; intro l _; rw [ev_smul, ev_cP]

lemma E_Uc (κ : ℝ) (B : ℕ → Finset (Fin K)) (s : ℕ → ℕ) (i : ℕ) :
    E κ (Uc B s i) = ∑ l ∈ range (s i + 1), (-1 : ℝ) ^ l * (lamS κ (B i) ^ l / (l.factorial : ℝ)) := by
  unfold Uc; rw [E_sum]; apply sum_congr rfl; intro l _; rw [E_smul, E_cP]

/-- Identité de Bonferroni : pour s pair ≥ 1, 0 ≤ U − 1_{X=0} ≤ C(X,s). -/
lemma bonf_point (X s : ℕ) (hs : Even s) (hs1 : 1 ≤ s) :
    (if X = 0 then (1:ℝ) else 0) ≤ ∑ l ∈ range (s + 1), (-1 : ℝ) ^ l * (X.choose l : ℝ) ∧
    ∑ l ∈ range (s + 1), (-1 : ℝ) ^ l * (X.choose l : ℝ) - (if X = 0 then (1:ℝ) else 0)
      ≤ (X.choose s : ℝ) := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp only [if_true]
    rw [sum_eq_single 0]
    · simp [Nat.choose_eq_zero_of_lt (show 0 < s by omega)]
    · intro l _ hl; simp [Nat.choose_eq_zero_of_lt (show 0 < l by omega)]
    · simp
  · obtain ⟨n, rfl⟩ : ∃ n, X = n + 1 := ⟨X - 1, by omega⟩
    have key := Int.alternating_sum_range_choose_eq_choose (n := n) (m := s)
    have key' : ∑ l ∈ range (s + 1), (-1 : ℝ) ^ l * ((n + 1).choose l : ℝ) = (n.choose s : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) key
      push_cast at this; rw [this, hs.neg_one_pow, one_mul]
    rw [key', if_neg (by omega), sub_zero]
    exact ⟨by positivity, by exact_mod_cast Nat.choose_le_choose s (Nat.le_succ n)⟩

/-- Lemme réel : produit de Bonferroni. -/
lemma bonf_real (N : ℕ) (u d e : ℕ → ℝ) (he : ∀ i, e i = 0 ∨ e i = 1)
    (hu : ∀ i, e i ≤ u i ∧ u i - e i ≤ d i) (hd0 : ∀ i, e i = 1 → d i = 0) :
    ∏ i ∈ range N, u i - ∑ i ∈ range N, ∏ h ∈ range N, Function.update u i (d i) h
      ≤ ∏ i ∈ range N, e i ∧ ∏ i ∈ range N, e i ≤ ∏ i ∈ range N, u i := by
  have he0 : ∀ i, 0 ≤ e i := fun i => by rcases he i with h | h <;> rw [h] <;> norm_num
  have hu0 : ∀ i, 0 ≤ u i := fun i => le_trans (he0 i) (hu i).1
  have hd : ∀ i, 0 ≤ d i := fun i => le_trans (by linarith [(hu i).1]) (hu i).2
  refine ⟨?_, prod_le_prod₀ (fun i _ => he0 i) (fun i _ => (hu i).1)⟩
  by_cases hall : ∀ i ∈ range N, e i = 1
  · have hu1 : ∀ i ∈ range N, u i = 1 := fun i hi => by
      have := hu i; rw [hall i hi, hd0 i (hall i hi)] at this; linarith [this.1, this.2]
    rw [prod_congr rfl hu1, prod_congr rfl hall]
    have : ∀ i ∈ range N, ∏ h ∈ range N, Function.update u i (d i) h = 0 := by
      intro i hi; apply prod_eq_zero hi; rw [Function.update_self, hd0 i (hall i hi)]
    rw [sum_eq_zero this]; simp
  · push Not at hall
    obtain ⟨i0, hi0, hne⟩ := hall
    have he0' : e i0 = 0 := by rcases he i0 with h | h; exact h; exact absurd h hne
    rw [prod_eq_zero hi0 he0', sub_nonpos]
    have hupd : ∀ i ∈ range N, 0 ≤ ∏ h ∈ range N, Function.update u i (d i) h := by
      intro i _; apply prod_nonneg; intro h _
      by_cases hh : h = i
      · subst hh; rw [Function.update_self]; exact hd h
      · rw [Function.update_of_ne hh]; exact hu0 h
    calc ∏ i ∈ range N, u i ≤ ∏ h ∈ range N, Function.update u i0 (d i0) h := by
          apply prod_le_prod₀ (fun i _ => hu0 i); intro h _
          by_cases hh : h = i0
          · subst hh; rw [Function.update_self]; have := hu h; rw [he0'] at this; linarith [this.2]
          · rw [Function.update_of_ne hh]
      _ ≤ _ := single_le_sum hupd hi0

/-- Lemme 4.1 (a), version abstraite : U^- ≤ 1_{tous les blocs vides} ≤ U^+, U^+ ≥ 0. -/
theorem masque_point (B : ℕ → Finset (Fin K)) (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (s : ℕ → ℕ) (hs : ∀ i, Even (s i)) (hs1 : ∀ i, 1 ≤ s i) (N : ℕ) (x : Fin K → ℕ) :
    ev (Um B s N) x ≤ (if ∀ i < N, ∀ j ∈ B i, x j = 0 then 1 else 0) ∧
    (if ∀ i < N, ∀ j ∈ B i, x j = 0 then (1:ℝ) else 0) ≤ ev (Up B s N) x ∧
    0 ≤ ev (Up B s N) x := by
  set e : ℕ → ℝ := fun i => if ∑ j ∈ B i, x j = 0 then 1 else 0
  set u : ℕ → ℝ := fun i => ev (Uc B s i) x
  set d : ℕ → ℝ := fun i => ev (Dc B s i) x
  have hspec := fun F hF => (prodD_spec (K := K) B hdisj F hF 0 N).2.1 x
  have hUp : ev (Up B s N) x = ∏ i ∈ range N, u i := hspec _ (Supp_Uc B s)
  have hupd : ∀ i, ev (prodD (Function.update (Uc B s) i (Dc B s i)) N) x =
      ∏ h ∈ range N, Function.update u i (d i) h := by
    intro i; rw [hspec _ (Supp_upd B s i)]; apply prod_congr rfl; intro h _
    by_cases hh : h = i
    · subst hh; simp [u, d]
    · simp [Function.update_of_ne hh, u]
  have hUm : ev (Um B s N) x = ∏ i ∈ range N, u i - ∑ i ∈ range N, ∏ h ∈ range N, Function.update u i (d i) h := by
    unfold Um; rw [ev_sub, ev_sum]; simp_rw [hupd]
    rw [show ev (prodD (Uc B s) N) x = ∏ i ∈ range N, u i from hUp]
  have hind : (if ∀ i < N, ∀ j ∈ B i, x j = 0 then (1:ℝ) else 0) = ∏ i ∈ range N, e i := by
    split_ifs with h
    · symm; apply prod_eq_one; intro i hi
      simp only [e]; rw [if_pos]; exact sum_eq_zero (h i (mem_range.mp hi))
    · push Not at h; obtain ⟨i, hi, j, hj, hx⟩ := h
      symm; apply prod_eq_zero (mem_range.mpr hi); simp only [e]; rw [if_neg]
      intro h0; exact hx ((sum_eq_zero_iff.mp h0) j hj)
  have hbp : ∀ i, e i ≤ u i ∧ u i - e i ≤ d i := by
    intro i
    have := bonf_point (∑ j ∈ B i, x j) (s i) (hs i) (hs1 i)
    simp only [e, u, d, ev_Uc, Dc, ev_cP]; exact this
  have hd0 : ∀ i, e i = 1 → d i = 0 := by
    intro i hi; simp only [e] at hi; simp only [d, Dc, ev_cP]
    split_ifs at hi with h
    · rw [h, Nat.choose_eq_zero_of_lt (hs1 i)]; simp
    · norm_num at hi
  have he : ∀ i, e i = 0 ∨ e i = 1 := fun i => by simp only [e]; split_ifs <;> simp
  obtain ⟨h1, h2⟩ := bonf_real N u d e he hbp hd0
  rw [hUm, hUp, hind]
  refine ⟨h1, h2, le_trans ?_ h2⟩
  apply prod_nonneg; intro i _; rcases he i with h | h <;> rw [h] <;> norm_num

end Bonf
#print axioms Bonf.masque_point
#print axioms Bonf.E_cP
