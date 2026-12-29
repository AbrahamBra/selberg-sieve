import PolyA

/-!
# Formes linéaires L_c = Σ c_j x_j et multiplication par L_c en base A
x_j A_u = u_j A_u + (u_j+1) A_{u+e_j} ; sous Poisson : π(L_c P) = π(L_c) π(P) + π(D_c P),
D_c A_u = (Σ_j c_j u_j) A_u. Sert aux moments de W, Z (§ 5.4).
-/

open Finset Harmonique PolyA

namespace LinA

variable {K : ℕ}

noncomputable def up (u : Fin K → ℕ) (j : Fin K) : Fin K → ℕ := Function.update u j (u j + 1)

noncomputable def lin (c : Fin K → ℝ) : Pol K := ∑ j, Finsupp.single (up 0 j) (c j)

noncomputable def mS (c : Fin K → ℝ) (u : Fin K → ℕ) : ℝ →+ Pol K :=
  AddMonoidHom.mk' (fun a => ∑ j, (Finsupp.single u (a * c j * u j) + Finsupp.single (up u j) (a * c j * (u j + 1))))
    (by intro a a'; rw [← sum_add_distrib]; apply sum_congr rfl; intro j _
        simp only [add_mul, Finsupp.single_add]; abel)

noncomputable def dS (c : Fin K → ℝ) (u : Fin K → ℕ) : ℝ →+ Pol K :=
  AddMonoidHom.mk' (fun a => Finsupp.single u (a * ∑ j, c j * u j))
    (by intro a a'; rw [add_mul, Finsupp.single_add])

noncomputable def mulL (c : Fin K → ℝ) : Pol K →+ Pol K := Finsupp.liftAddHom (mS c)
noncomputable def Dop (c : Fin K → ℝ) : Pol K →+ Pol K := Finsupp.liftAddHom (dS c)

lemma mulL_single (c : Fin K → ℝ) (u : Fin K → ℕ) (a : ℝ) :
    mulL c (Finsupp.single u a) =
      ∑ j, (Finsupp.single u (a * c j * u j) + Finsupp.single (up u j) (a * c j * (u j + 1))) := by
  unfold mulL; rw [Finsupp.liftAddHom_apply_single]; rfl
lemma Dop_single (c : Fin K → ℝ) (u : Fin K → ℕ) (a : ℝ) :
    Dop c (Finsupp.single u a) = Finsupp.single u (a * ∑ j, c j * u j) := by
  unfold Dop; rw [Finsupp.liftAddHom_apply_single]; rfl

noncomputable def lamv (κ : ℝ) (j : Fin K) : ℝ := κ / ((j : ℕ) + 1 : ℝ)

noncomputable def Lv (c : Fin K → ℝ) (x : Fin K → ℕ) : ℝ := ∑ j, c j * x j

/-! Identités sur A et b -/

lemma A_up (u x : Fin K → ℕ) (j : Fin K) :
    ((x j : ℝ)) * A u x = (u j : ℝ) * A u x + ((u j : ℝ) + 1) * A (up u j) x := by
  unfold A up
  rw [← Finset.mul_prod_erase univ _ (mem_univ j), ← Finset.mul_prod_erase univ _ (mem_univ j)]
  rw [Function.update_self]
  have hrest : ∏ i ∈ univ.erase j, (x i).choose (Function.update u j (u j + 1) i) =
      ∏ i ∈ univ.erase j, (x i).choose (u i) := by
    apply prod_congr rfl; intro i hi; rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [hrest]; push_cast
  have key : ((x j : ℝ)) * ((x j).choose (u j) : ℝ) =
      (u j : ℝ) * ((x j).choose (u j) : ℝ) + ((u j : ℝ) + 1) * ((x j).choose (u j + 1) : ℝ) := by
    have h := Nat.choose_succ_right_eq (x j) (u j)
    by_cases hle : u j ≤ x j
    · have h' : ((x j).choose (u j + 1) : ℝ) * ((u j : ℝ) + 1) = ((x j).choose (u j) : ℝ) * ((x j : ℝ) - u j) := by
        have := congrArg (fun n : ℕ => (n : ℝ)) h; push_cast [Nat.cast_sub hle] at this; exact this
      nlinarith [h']
    · push Not at hle
      rw [Nat.choose_eq_zero_of_lt hle, Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [← mul_assoc, key]; ring

lemma b_up (κ : ℝ) (u : Fin K → ℕ) (j : Fin K) :
    ((u j : ℝ) + 1) * b κ (up u j) = lamv κ j * b κ u := by
  unfold b up lamv
  rw [← Finset.mul_prod_erase univ _ (mem_univ j), ← Finset.mul_prod_erase univ _ (mem_univ j)]
  rw [Function.update_self]
  have hrest : ∏ i ∈ univ.erase j, (κ / ((i : ℕ) + 1 : ℝ)) ^ (Function.update u j (u j + 1) i) /
        ((Function.update u j (u j + 1) i).factorial : ℝ) =
      ∏ i ∈ univ.erase j, (κ / ((i : ℕ) + 1 : ℝ)) ^ (u i) / ((u i).factorial : ℝ) := by
    apply prod_congr rfl; intro i hi; rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [hrest, Nat.factorial_succ, pow_succ]; push_cast
  have : ((u j).factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma T_up (u : Fin K → ℕ) (j : Fin K) : T (up u j) = T u + ((j : ℕ) + 1) := by
  unfold T up
  rw [← Finset.add_sum_erase univ _ (mem_univ j), ← Finset.add_sum_erase univ _ (mem_univ j)]
  rw [Function.update_self]
  have : ∑ i ∈ univ.erase j, ((i : ℕ) + 1) * Function.update u j (u j + 1) i =
      ∑ i ∈ univ.erase j, ((i : ℕ) + 1) * u i := by
    apply sum_congr rfl; intro i hi; rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [this]; ring

/-! Valeurs ponctuelles et moyennes -/

lemma ev_lin (c : Fin K → ℝ) (x : Fin K → ℕ) : ev (lin c) x = Lv c x := by
  unfold lin Lv; rw [ev_sum]; apply sum_congr rfl; intro j _
  rw [ev_single]
  have := A_up 0 x j; simp [A] at this
  simp only [A]; rw [show ((∏ i, (x i).choose (up 0 j i) : ℕ) : ℝ) = x j from ?_]
  unfold up; push_cast
  rw [← Finset.mul_prod_erase univ _ (mem_univ j), Function.update_self]
  rw [prod_eq_one]; · simp
  intro i hi; rw [Function.update_of_ne (ne_of_mem_erase hi)]; simp

lemma E_lin (κ : ℝ) (c : Fin K → ℝ) : E κ (lin c) = ∑ j, c j * lamv κ j := by
  unfold lin; rw [E_sum]; apply sum_congr rfl; intro j _
  rw [E_single]; have := b_up κ 0 j; simp at this
  rw [this]; simp [b]

lemma ev_mulL (c : Fin K → ℝ) (P : Pol K) (x : Fin K → ℕ) : ev (mulL c P) x = Lv c x * ev P x := by
  induction P using Finsupp.induction_linear with
  | zero => simp [ev]
  | add P Q hP hQ => rw [map_add, ev_add, hP, hQ, ev_add]; ring
  | single u a =>
    rw [mulL_single, ev_single, ev_sum, Lv, sum_mul]
    apply sum_congr rfl; intro j _
    rw [ev_add, ev_single, ev_single]
    have := A_up u x j
    calc a * c j * (u j : ℝ) * (A u x : ℝ) + a * c j * ((u j : ℝ) + 1) * (A (up u j) x : ℝ)
        = a * c j * ((u j : ℝ) * A u x + ((u j : ℝ) + 1) * A (up u j) x) := by ring
      _ = c j * (x j : ℝ) * (a * A u x) := by rw [← this]; ring

lemma E_mulL (κ : ℝ) (c : Fin K → ℝ) (P : Pol K) :
    E κ (mulL c P) = E κ (lin c) * E κ P + E κ (Dop c P) := by
  induction P using Finsupp.induction_linear with
  | zero => simp [E]
  | add P Q hP hQ => rw [map_add, map_add, E_add, hP, hQ, E_add, E_add]; ring
  | single u a =>
    rw [mulL_single, Dop_single, E_single, E_single, E_sum, E_lin, sum_mul, mul_sum, sum_mul,
      ← sum_add_distrib]
    apply sum_congr rfl; intro j _
    rw [E_add, E_single, E_single]
    have := b_up κ u j
    calc a * c j * (u j : ℝ) * b κ u + a * c j * ((u j : ℝ) + 1) * b κ (up u j)
        = a * c j * (u j : ℝ) * b κ u + a * c j * (((u j : ℝ) + 1) * b κ (up u j)) := by ring
      _ = _ := by rw [this]; ring

lemma Dop_lin (c d : Fin K → ℝ) : Dop c (lin d) = lin (c * d) := by
  unfold lin; rw [map_sum]; apply sum_congr rfl; intro j _
  rw [Dop_single]; congr 1
  rw [Fintype.sum_eq_single j]
  · simp [up, mul_comm]
  · intro i hi; simp [up, Function.update_of_ne hi]

lemma Dop_mulL (c d : Fin K → ℝ) (P : Pol K) :
    Dop c (mulL d P) = mulL d (Dop c P) + mulL (c * d) P - Dop (c * d) P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]; abel
  | single u a =>
    rw [mulL_single, Dop_single, mulL_single, mulL_single, Dop_single, map_sum]
    have hupj : ∀ j i, ((up u j i : ℕ) : ℝ) = (u i : ℝ) + if i = j then 1 else 0 := by
      intro j i; unfold up; by_cases h : i = j
      · subst h; simp
      · simp [Function.update_of_ne h, h]
    have hs : ∀ j, ∑ i, c i * ((up u j i : ℕ) : ℝ) = (∑ i, c i * (u i : ℝ)) + c j := by
      intro j; simp_rw [hupj j, mul_add, sum_add_distrib]; simp
    simp only [map_add, Dop_single, hs, Pi.mul_apply]
    rw [show Finsupp.single u (a * ∑ j, c j * d j * (u j : ℝ)) =
        ∑ j, Finsupp.single u (a * (c j * d j * (u j : ℝ))) by rw [← Finsupp.single_finsetSum, mul_sum]]
    rw [← sum_add_distrib, ← sum_sub_distrib]; apply sum_congr rfl; intro j _
    ext w; simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    split_ifs <;> ring

lemma Wt_lin (c : Fin K → ℝ) (m : ℕ) (hc : ∀ j, c j ≠ 0 → (j : ℕ) + 1 ≤ m) : Wt (lin c) m := by
  classical
  unfold lin; apply Wt_sum; intro j _
  by_cases h : c j = 0
  · rw [h, Finsupp.single_zero]; intro u hu; simp at hu
  · apply Wt_single; rw [T_up]; simp [T]; exact hc j h

lemma Wt_mulL (c : Fin K → ℝ) (P : Pol K) (L m : ℕ) (hP : Wt P L)
    (hc : ∀ j, c j ≠ 0 → (j : ℕ) + 1 ≤ m) : Wt (mulL c P) (L + m) := by
  classical
  rw [← Finsupp.sum_single P, map_finsuppSum]
  unfold Finsupp.sum
  apply Wt_sum; intro u hu; show Wt (mulL c (Finsupp.single u (P u))) _
  rw [mulL_single]; apply Wt_sum; intro j _
  apply Wt_add
  · by_cases h : c j = 0
    · simp [h]; intro w hw; simp at hw
    · apply Wt_single; have := hP u hu; omega
  · by_cases h : c j = 0
    · simp [h]; intro w hw; simp at hw
    · apply Wt_single; rw [T_up]; have := hP u hu; have := hc j h; omega

lemma Wt_Dop (c : Fin K → ℝ) (P : Pol K) (L : ℕ) (hP : Wt P L) : Wt (Dop c P) L := by
  classical
  rw [← Finsupp.sum_single P, map_finsuppSum]
  unfold Finsupp.sum
  apply Wt_sum; intro u hu; show Wt (Dop c (Finsupp.single u (P u))) _
  rw [Dop_single]; exact Wt_single _ _ (hP u hu)

end LinA

#print axioms LinA.E_mulL
#print axioms LinA.Dop_mulL
#print axioms LinA.ev_mulL
