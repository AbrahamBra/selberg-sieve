import Harmonique

/-!
# Polynômes en base A_u et moyenne de Poisson algébrique
P = Σ_u P(u) A_u ; ev P x = Σ P(u) A_u(x) ; E κ P = Σ P(u) b_u (= π(P) sous Poisson).
Translation (lemme 2.1 / 2.2(b) de PREUVE_DIM2) et produit à supports disjoints (indépendance).
-/

open Finset Harmonique

namespace PolyA

variable {K : ℕ}

abbrev Pol (K : ℕ) := (Fin K → ℕ) →₀ ℝ

noncomputable def ev (P : Pol K) (x : Fin K → ℕ) : ℝ := P.sum fun u c => c * (A u x : ℝ)
noncomputable def E (κ : ℝ) (P : Pol K) : ℝ := P.sum fun u c => c * b κ u
def Wt (P : Pol K) (L : ℕ) : Prop := ∀ u ∈ P.support, T u ≤ L

lemma ev_add (P Q : Pol K) (x) : ev (P + Q) x = ev P x + ev Q x := by
  unfold ev; rw [Finsupp.sum_add_index'] <;> intros <;> ring
lemma ev_smul (a : ℝ) (P : Pol K) (x) : ev (a • P) x = a * ev P x := by
  unfold ev; rw [Finsupp.sum_smul_index'] <;> simp [Finsupp.mul_sum, mul_assoc]
lemma ev_single (u : Fin K → ℕ) (c : ℝ) (x) : ev (Finsupp.single u c) x = c * A u x := by
  unfold ev; rw [Finsupp.sum_single_index]; simp
lemma ev_sub (P Q : Pol K) (x) : ev (P - Q) x = ev P x - ev Q x := by
  rw [sub_eq_add_neg, ev_add, ← neg_one_smul ℝ Q, ev_smul]; ring
lemma ev_sum {ι : Type*} (s : Finset ι) (P : ι → Pol K) (x) :
    ev (∑ i ∈ s, P i) x = ∑ i ∈ s, ev (P i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ev_add, ih]

lemma E_add (κ : ℝ) (P Q : Pol K) : E κ (P + Q) = E κ P + E κ Q := by
  unfold E; rw [Finsupp.sum_add_index'] <;> intros <;> ring
lemma E_smul (κ a : ℝ) (P : Pol K) : E κ (a • P) = a * E κ P := by
  unfold E; rw [Finsupp.sum_smul_index'] <;> simp [Finsupp.mul_sum, mul_assoc]
lemma E_single (κ : ℝ) (u : Fin K → ℕ) (c : ℝ) : E κ (Finsupp.single u c) = c * b κ u := by
  unfold E; rw [Finsupp.sum_single_index]; simp
lemma E_sub (κ : ℝ) (P Q : Pol K) : E κ (P - Q) = E κ P - E κ Q := by
  rw [sub_eq_add_neg, E_add, ← neg_one_smul ℝ Q, E_smul]; ring
lemma E_sum {ι : Type*} (κ : ℝ) (s : Finset ι) (P : ι → Pol K) :
    E κ (∑ i ∈ s, P i) = ∑ i ∈ s, E κ (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [E]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, E_add, ih]

lemma Wt_add {P Q : Pol K} {L : ℕ} (hP : Wt P L) (hQ : Wt Q L) : Wt (P + Q) L := by
  classical
  intro u hu; rcases Finset.mem_union.mp (Finsupp.support_add hu) with h | h
  · exact hP u h
  · exact hQ u h
lemma Wt_smul {P : Pol K} {L : ℕ} (a : ℝ) (hP : Wt P L) : Wt (a • P) L :=
  fun u hu => hP u (Finsupp.support_smul hu)
lemma Wt_single (u : Fin K → ℕ) (c : ℝ) {L : ℕ} (h : T u ≤ L) : Wt (Finsupp.single u c) L := by
  intro w hw; rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hw
  split_ifs at hw with h'; · subst h'; exact h
  · exact absurd rfl hw
lemma Wt_sub {P Q : Pol K} {L : ℕ} (hP : Wt P L) (hQ : Wt Q L) : Wt (P - Q) L := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ Q]; exact Wt_add hP (Wt_smul _ hQ)
lemma Wt_mono {P : Pol K} {L L' : ℕ} (h : Wt P L) (hL : L ≤ L') : Wt P L' :=
  fun u hu => le_trans (h u hu) hL
lemma Wt_sum {ι : Type*} (s : Finset ι) (P : ι → Pol K) {L : ℕ} (h : ∀ i ∈ s, Wt (P i) L) :
    Wt (∑ i ∈ s, P i) L := by
  classical
  induction s using Finset.induction_on with
  | empty => intro u hu; simp at hu
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact Wt_add (h a (mem_insert_self a s)) (ih (fun i hi => h i (mem_insert_of_mem hi)))

/-! ### Translation -/

/-- Coefficient de translation ∏ C(v_j + u_j, v_j). -/
def cb (v u : Fin K → ℕ) : ℕ := ∏ j, (v j + u j).choose (v j)

/-- Produit décalé A_v ⋆ P. -/
noncomputable def sh (v : Fin K → ℕ) (P : Pol K) : Pol K :=
  P.sum fun u c => Finsupp.single (v + u) (c * (cb v u : ℝ))

lemma A_sh (v u x : Fin K → ℕ) :
    (cb v u : ℝ) * A (v + u) x = if v ≤ x then (A v x : ℝ) * A u (x - v) else 0 := by
  unfold cb A
  split_ifs with h
  · push_cast; rw [← prod_mul_distrib, ← prod_mul_distrib]; apply prod_congr rfl; intro j _
    have hj := h j
    have := Nat.choose_mul (n := x j) (k := v j + u j) (s := v j) (by omega)
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [show v j + u j - v j = u j by omega] at this
    rw [mul_comm]; exact_mod_cast this
  · rw [Pi.le_def] at h; push Not at h
    obtain ⟨j, hj⟩ := h
    push_cast
    rw [← prod_mul_distrib]
    apply prod_eq_zero (mem_univ j)
    simp only [Pi.add_apply]
    rw [Nat.choose_eq_zero_of_lt (n := x j) (by omega)]; simp

lemma ev_sh (v : Fin K → ℕ) (P : Pol K) (x) :
    ev (sh v P) x = if v ≤ x then (A v x : ℝ) * ev P (x - v) else 0 := by
  unfold sh
  induction P using Finsupp.induction_linear with
  | zero => simp [ev]
  | add P Q hP hQ =>
    rw [Finsupp.sum_add_index' (by simp) (by intros; rw [add_mul, Finsupp.single_add]), ev_add, hP, hQ, ev_add]
    split_ifs <;> ring
  | single u c =>
    rw [Finsupp.sum_single_index (by simp), ev_single, ev_single, mul_assoc, A_sh]
    split_ifs <;> ring

lemma b_sh (κ : ℝ) (v u : Fin K → ℕ) : (cb v u : ℝ) * b κ (v + u) = b κ v * b κ u := by
  unfold cb b
  push_cast
  rw [← prod_mul_distrib, ← prod_mul_distrib]; apply prod_congr rfl; intro j _
  simp only [Pi.add_apply]
  have hf := Nat.add_choose_mul_factorial_mul_factorial (v j) (u j)
  rw [← Nat.choose_symm_add] at hf
  have hf' : ((v j + u j).factorial : ℝ) = ((v j + u j).choose (v j) : ℝ) * (v j).factorial * (u j).factorial := by
    exact_mod_cast hf.symm
  rw [hf', pow_add]
  have h1 : ((u j).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((v j).factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((v j + u j).choose (v j) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  field_simp

lemma E_sh (κ : ℝ) (v : Fin K → ℕ) (P : Pol K) : E κ (sh v P) = b κ v * E κ P := by
  unfold sh
  induction P using Finsupp.induction_linear with
  | zero => simp [E]
  | add P Q hP hQ =>
    rw [Finsupp.sum_add_index' (by simp) (by intros; rw [add_mul, Finsupp.single_add]), E_add, hP, hQ, E_add]
    ring
  | single u c =>
    rw [Finsupp.sum_single_index (by simp), E_single, E_single, mul_assoc, b_sh]; ring

lemma Wt_sh (v : Fin K → ℕ) {P : Pol K} {L : ℕ} (h : Wt P L) : Wt (sh v P) (T v + L) := by
  classical
  unfold sh Finsupp.sum
  apply Wt_sum
  intro u hu
  apply Wt_single
  rw [SelbergMaj.T_add]; have := h u hu; omega

/-! ### Produit à supports disjoints (indépendance) -/

noncomputable def mulD (P Q : Pol K) : Pol K :=
  P.sum fun u c => Q.sum fun w d => Finsupp.single (u + w) (c * d)

lemma A_add_disj (u w x : Fin K → ℕ) (h : ∀ j, u j = 0 ∨ w j = 0) :
    A (u + w) x = A u x * A w x := by
  unfold A; rw [← prod_mul_distrib]; apply prod_congr rfl; intro j _
  rcases h j with h | h <;> simp [h]

lemma b_add_disj (κ : ℝ) (u w : Fin K → ℕ) (h : ∀ j, u j = 0 ∨ w j = 0) :
    b κ (u + w) = b κ u * b κ w := by
  unfold b; rw [← prod_mul_distrib]; apply prod_congr rfl; intro j _
  rcases h j with h | h <;> simp [h]

/-- Supports disjoints : coordonnées dans S pour P, hors de S pour Q. -/
def Supp (P : Pol K) (S : Set (Fin K)) : Prop := ∀ u ∈ P.support, ∀ j, j ∉ S → u j = 0

lemma ev_mulD (P Q : Pol K) (S : Set (Fin K)) (hP : Supp P S) (hQ : Supp Q Sᶜ) (x) :
    ev (mulD P Q) x = ev P x * ev Q x := by
  unfold mulD
  simp only [Finsupp.sum]
  rw [ev_sum]; simp_rw [ev_sum, ev_single]
  unfold ev Finsupp.sum
  rw [sum_mul]; apply sum_congr rfl; intro u hu
  rw [mul_sum]; apply sum_congr rfl; intro w hw
  have : (A (u + w) x : ℝ) = A u x * A w x := by
    rw [A_add_disj]; · push_cast; ring
    intro j; by_cases hj : j ∈ S
    · right; exact hQ w hw j (by simpa using hj)
    · left; exact hP u hu j hj
  rw [this]; ring

lemma E_mulD (κ : ℝ) (P Q : Pol K) (S : Set (Fin K)) (hP : Supp P S) (hQ : Supp Q Sᶜ) :
    E κ (mulD P Q) = E κ P * E κ Q := by
  unfold mulD
  simp only [Finsupp.sum]
  rw [E_sum]; simp_rw [E_sum, E_single]
  unfold E Finsupp.sum
  rw [sum_mul]; apply sum_congr rfl; intro u hu
  rw [mul_sum]; apply sum_congr rfl; intro w hw
  have : b κ (u + w) = b κ u * b κ w := by
    apply b_add_disj
    intro j; by_cases hj : j ∈ S
    · right; exact hQ w hw j (by simpa using hj)
    · left; exact hP u hu j hj
  rw [this]; ring

lemma Wt_mulD {P Q : Pol K} {L L' : ℕ} (hP : Wt P L) (hQ : Wt Q L') : Wt (mulD P Q) (L + L') := by
  classical
  unfold mulD Finsupp.sum
  apply Wt_sum; intro u hu; apply Wt_sum; intro w hw
  apply Wt_single; rw [SelbergMaj.T_add]; have := hP u hu; have := hQ w hw; omega

lemma Supp_mulD {P Q : Pol K} {S : Set (Fin K)} (hP : Supp P S) (hQ : Supp Q S) : Supp (mulD P Q) S := by
  classical
  intro u hu j hj
  unfold mulD Finsupp.sum at hu
  -- support d'une somme ⊆ réunion des supports
  have key : ∀ v ∈ (mulD P Q).support, ∀ j, j ∉ S → v j = 0 := by
    intro v hv j hj
    unfold mulD Finsupp.sum at hv
    obtain ⟨u', hu', hv'⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hv)
    obtain ⟨w', hw', hv''⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hv')
    have := Finsupp.support_single_subset hv''
    rw [Finset.mem_singleton] at this
    rw [this]; simp [hP u' hu' j hj, hQ w' hw' j hj]
  exact key u (by unfold mulD Finsupp.sum; exact hu) j hj

end PolyA
