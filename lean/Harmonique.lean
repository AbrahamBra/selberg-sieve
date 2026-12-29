import Mathlib
open Finset

/-!
# Modèle harmonique de Selberg : définitions et énoncés

Sources : note « Selberg à l'échelle exponentielle » § 6 ; « Selberg N » (Selberg_compteur_N.md § 2,
§ 5, et l'énoncé à contrôler en tête de Selberg_N_preuve_Claude.md).

Un profil x : Fin K → ℕ donne en x j le nombre de lettres de rang j+1 (j = 0, …, K−1),
c'est-à-dire de longueur (j+1)/K. La référence est π = ⊗_j Pois(κ/(j+1)).
Monôme binomial A_v(x) = ∏_j C(x_j, v_j), de poids T(v) = Σ_j (j+1) v_j ; « poids ≤ 2K » =
niveau 2 dans les unités normalisées. Sous π, E[A_v] = b_v = ∏_j (κ/(j+1))^{v_j} / v_j!.
Une loi admissible est une probabilité sur ℕ^K (support quelconque, AUCUNE borne de hauteur)
qui reproduit ces moments pour tout v de poids ≤ 2K.
-/

namespace Harmonique

variable {K : ℕ}

/-- Monôme binomial A_v(x) = ∏_j C(x_j, v_j). -/
def A (v x : Fin K → ℕ) : ℕ := ∏ j, (x j).choose (v j)

/-- Poids T(v) = Σ_j (j+1) v_j. -/
def T (v : Fin K → ℕ) : ℕ := ∑ j : Fin K, ((j : ℕ) + 1) * v j

/-- Moment de Poisson b_v = ∏_j (κ/(j+1))^{v_j} / v_j!. -/
noncomputable def b (κ : ℝ) (v : Fin K → ℕ) : ℝ :=
  ∏ j : Fin K, ((κ / ((j : ℕ) + 1 : ℝ)) ^ (v j) / ((v j).factorial : ℝ))

/-- Loi admissible : probabilité μ sur ℕ^K (fonction positive sommable de masse 1) qui
reproduit les moments de Poisson de paramètres κ/j jusqu'au poids 2K. -/
structure Admissible (κ : ℝ) (K : ℕ) (μ : (Fin K → ℕ) → ℝ) : Prop where
  pos : ∀ x, 0 ≤ μ x
  sommable : Summable μ
  masse : ∑' x, μ x = 1
  moments : ∀ v : Fin K → ℕ, T v ≤ 2 * K →
    Summable (fun x => μ x * (A v x : ℝ)) ∧ ∑' x, μ x * (A v x : ℝ) = b κ v

/-- B_K = C(K+κ, κ). -/
def B (κ K : ℕ) : ℕ := (K + κ).choose κ

end Harmonique

/-!
## Preuve du majorant (namespace SelbergMaj)
Chemin : Q(x) = Σ_{T(u) ≤ K} (−1)^{|u|} C(K−T(u)+κ, κ) A_u(x), donc Q(0) = B.
1. Formule de produit C(n,a)C(n,b) = Σ_l C(a,b−l) C(a+l,a) C(n,a+l) (Vandermonde + choose_mul),
   d'où E_μ[A_v A_u] = b_v ∏_j g_j(v_j,u_j) dès que T(v)+T(u) ≤ 2K (seuls moments utilisés).
2. Série génératrice : ∏_j exp tronquée(−κ z^{j+1}/(j+1)) ≡ (1−z)^κ mod z^{K+1}
   (équation différentielle F' = −κ(Σ z^j)F, récurrence sur les coefficients).
3. Donc E_μ[A_v Q] = [v = 0] pour T(v) ≤ K, puis E_μ[Q²] = B, et B² μ(0) ≤ E_μ[Q²] = B.
-/

open Polynomial

namespace SelbergMaj

/-- Exponentielle tronquée Σ_{m ≤ N} a^m/m! Y^m. -/
noncomputable def Etr (N : ℕ) (a : ℝ) : ℝ[X] :=
  ∑ m ∈ range (N + 1), C (a ^ m / (m.factorial : ℝ)) * X ^ m

lemma coeff_Etr (N : ℕ) (a : ℝ) (n : ℕ) :
    (Etr N a).coeff n = if n ≤ N then a ^ n / (n.factorial : ℝ) else 0 := by
  simp [Etr, finsetSum_coeff, coeff_C_mul_X_pow, Nat.lt_succ_iff]

lemma deriv_Etr (N : ℕ) (a : ℝ) :
    derivative (Etr N a) = C a * Etr N a - C (a ^ (N + 1) / (N.factorial : ℝ)) * X ^ N := by
  ext n
  rw [coeff_derivative, coeff_sub, coeff_C_mul, coeff_C_mul_X_pow, coeff_Etr, coeff_Etr]
  rcases lt_trichotomy n N with h | h | h
  · rw [if_pos (by omega), if_pos h.le, if_neg h.ne]
    rw [Nat.factorial_succ]; push_cast
    field_simp; ring
  · subst h; simp
    field_simp; ring
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp

/-- Facteur j : exp tronquée de −κ/(j+1) · X^{j+1}. -/
noncomputable def P (κ : ℝ) (K j : ℕ) : ℝ[X] := expand ℝ (j + 1) (Etr K (-(κ / ((j : ℝ) + 1))))

lemma P_deriv (κ : ℝ) (K j : ℕ) :
    derivative (P κ K j) + C κ * X ^ j * P κ K j =
      - C ((-(κ / ((j : ℝ) + 1))) ^ (K + 1) / (K.factorial : ℝ) * ((j : ℝ) + 1)) *
        X ^ ((j + 1) * K + j) := by
  have hj : ((j : ℝ) + 1) ≠ 0 := by positivity
  unfold P
  rw [derivative_expand, deriv_Etr]
  simp only [map_sub, map_mul, map_pow, expand_C, expand_X, Nat.add_sub_cancel]
  have e1 : ((j + 1 : ℕ) : ℝ[X]) = C ((j : ℝ) + 1) := by simp
  rw [e1]
  have e2 : C κ = - (C (-(κ / ((j : ℝ) + 1))) * C ((j : ℝ) + 1)) := by
    rw [← C_mul, ← C_neg]; congr 1; field_simp
  rw [e2, ← pow_mul, pow_add X]
  ring

lemma dvd_P (κ : ℝ) (K j : ℕ) : X ^ K ∣ derivative (P κ K j) + C κ * X ^ j * P κ K j := by
  rw [P_deriv]
  exact Dvd.dvd.mul_left (pow_dvd_pow X (by nlinarith)) _

noncomputable def F (κ : ℝ) (K : ℕ) : ℝ[X] := ∏ j : Fin K, P κ K j

lemma dvd_F (κ : ℝ) (K : ℕ) :
    X ^ K ∣ derivative (F κ K) + C κ * (∑ j : Fin K, X ^ (j : ℕ)) * F κ K := by
  classical
  unfold F
  rw [derivative_prod_finset, mul_sum, sum_mul, ← sum_add_distrib]
  apply dvd_sum
  intro a ha
  have : C κ * X ^ (a : ℕ) * ∏ j : Fin K, P κ K j =
      (∏ b ∈ univ.erase a, P κ K b) * (C κ * X ^ (a : ℕ) * P κ K a) := by
    rw [← mul_prod_erase univ (fun j : Fin K => P κ K j) ha]; ring
  rw [this, ← mul_add]
  exact Dvd.dvd.mul_left (dvd_P κ K a) _

lemma F_coeff_zero (κ : ℝ) (K : ℕ) : (F κ K).coeff 0 = 1 := by
  rw [F, coeff_zero_prod]
  apply prod_eq_one
  intro j _
  rw [P, coeff_expand (by omega), if_pos (dvd_zero _), Nat.zero_div, coeff_Etr]; simp

lemma F_rec (κ : ℝ) (K n : ℕ) (hn : n < K) :
    (F κ K).coeff (n + 1) * ((n : ℝ) + 1) + κ * ∑ i ∈ range (n + 1), (F κ K).coeff (n - i) = 0 := by
  have h := (X_pow_dvd_iff.mp (dvd_F κ K)) n hn
  rw [coeff_add, coeff_derivative, mul_assoc, coeff_C_mul, sum_mul, finsetSum_coeff] at h
  simp only [coeff_X_pow_mul'] at h
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ n then (F κ K).coeff (n - i) else 0) K] at h
  rw [← sum_filter] at h
  have hf : (range K).filter (fun i => i ≤ n) = range (n + 1) := by
    ext i; simp; omega
  rw [hf] at h
  push_cast at h
  linarith

/-- Somme alternée partielle. -/
lemma alt_sum (k n : ℕ) :
    ∑ m ∈ range (n + 1), (-1 : ℝ) ^ m * ((k + 1).choose m : ℝ) = (-1) ^ n * (k.choose n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ]; push_cast; ring

lemma F_coeff (κ K : ℕ) (hκ : 1 ≤ κ) :
    ∀ n ≤ K, (F κ K).coeff n = (-1) ^ n * (κ.choose n : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, κ = k + 1 := ⟨κ - 1, by omega⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | n
    · simp [F_coeff_zero]
    have hr := F_rec ((k + 1 : ℕ) : ℝ) K n (by omega)
    have hs : ∑ i ∈ range (n + 1), (F ((k + 1 : ℕ) : ℝ) K).coeff (n - i)
        = ∑ i ∈ range (n + 1), (-1 : ℝ) ^ i * ((k + 1).choose i : ℝ) := by
      rw [← sum_range_reflect]
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [show n - (n + 1 - 1 - i) = i by omega]
      exact ih i (by omega) (by omega)
    rw [hs, alt_sum] at hr
    have hc : ((k + 1).choose (n + 1) : ℝ) * ((n : ℝ) + 1) = ((k : ℝ) + 1) * (k.choose n : ℝ) := by
      have := Nat.add_one_mul_choose_eq k n
      exact_mod_cast this.symm
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    apply mul_right_cancel₀ hpos
    have : (F ((k + 1 : ℕ) : ℝ) K).coeff (n + 1) * ((n : ℝ) + 1) =
        -(((k + 1 : ℕ) : ℝ) * ((-1) ^ n * (k.choose n : ℝ))) := by linarith
    rw [this, mul_assoc, hc]; push_cast; ring


lemma coeff_one_sub_X_pow (a n : ℕ) :
    ((1 - X : ℝ[X]) ^ a).coeff n = (-1) ^ n * (a.choose n : ℝ) := by
  induction a generalizing n with
  | zero => rcases n with _ | n <;> simp [coeff_one]
  | succ a ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub]
    rcases n with _ | n
    · simp [ih]
    · rw [coeff_mul_X, ih, ih, Nat.choose_succ_succ]; push_cast; ring

/-- g(λ,a,b) = Σ_{l ≤ b} C(a, b−l) λ^l / l!. -/
noncomputable def g (lam : ℝ) (a b : ℕ) : ℝ :=
  ∑ l ∈ range (b + 1), (a.choose (b - l) : ℝ) * lam ^ l / (l.factorial : ℝ)

noncomputable def Gam (K : ℕ) (lam : ℝ) (a : ℕ) : ℝ[X] :=
  ∑ b ∈ range (K + 1), C ((-1) ^ b * g lam a b) * X ^ b

lemma Gam_dvd (K : ℕ) (lam : ℝ) (a : ℕ) :
    X ^ (K + 1) ∣ Gam K lam a - (1 - X) ^ a * Etr K (-lam) := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, Gam, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq, if_pos (mem_range.mpr hd), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, g, mul_sum, ← sum_range_reflect, sub_eq_zero]
  apply sum_congr rfl
  intro l hl
  rw [mem_range] at hl
  simp only [coeff_one_sub_X_pow, coeff_Etr]
  rw [if_pos (by omega), show d - (d + 1 - 1 - l) = l by omega, show d + 1 - 1 - l = d - l by omega]
  have : (-1 : ℝ) ^ d = (-1) ^ (d - l) * (-1) ^ l := by rw [← pow_add]; congr 1; omega
  rw [this, neg_pow lam]; ring

/-- Congruence modulo X^{K+1}, dans le quotient. -/
noncomputable abbrev I (K : ℕ) : Ideal ℝ[X] := Ideal.span {X ^ (K + 1)}

lemma mk_eq_of_dvd {K : ℕ} {f g : ℝ[X]} (h : X ^ (K + 1) ∣ f - g) :
    Ideal.Quotient.mk (I K) f = Ideal.Quotient.mk (I K) g :=
  Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h)

lemma dvd_expand {K p : ℕ} (hp : 0 < p) {f : ℝ[X]} (h : X ^ (K + 1) ∣ f) :
    X ^ (K + 1) ∣ expand ℝ p f := by
  have := map_dvd (expand ℝ p) h
  rw [map_pow, expand_X] at this
  refine dvd_trans ?_ this
  rw [← pow_mul]; exact pow_dvd_pow X (by nlinarith)

lemma F_dvd (κ K : ℕ) (hκ : 1 ≤ κ) : X ^ (K + 1) ∣ F κ K - (1 - X) ^ κ := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, F_coeff κ K hκ d (by omega), coeff_one_sub_X_pow, sub_self]


variable {K : ℕ}

open Harmonique (T A b B Admissible)

def box (K : ℕ) : Finset (Fin K → ℕ) := Fintype.piFinset (fun _ : Fin K => range (K + 1))

noncomputable def lam (κ : ℝ) (j : ℕ) : ℝ := κ / ((j : ℝ) + 1)

noncomputable def Phi (κ : ℝ) (v : Fin K → ℕ) : ℝ[X] :=
  ∏ j : Fin K, expand ℝ ((j : ℕ) + 1) (Gam K (lam κ j) (v j))

noncomputable def Pv (v : Fin K → ℕ) : ℝ[X] := ∏ j : Fin K, (1 - X ^ ((j : ℕ) + 1)) ^ (v j)

lemma Phi_eq_sum (κ : ℝ) (v : Fin K → ℕ) :
    Phi κ v = ∑ u ∈ box K, C (∏ j, (-1) ^ (u j) * g (lam κ j) (v j) (u j)) * X ^ (T u) := by
  classical
  have h1 : ∀ j : Fin K, expand ℝ ((j : ℕ) + 1) (Gam K (lam κ j) (v j)) =
      ∑ b ∈ range (K + 1), C ((-1) ^ b * g (lam κ j) (v j) b) * X ^ (((j : ℕ) + 1) * b) := by
    intro j
    simp only [Gam, map_sum, map_mul, expand_C, map_pow, expand_X, ← pow_mul]
  rw [Phi]; simp_rw [h1]
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro u _
  rw [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum]; rfl

lemma coeff_Phi (κ : ℝ) (v : Fin K → ℕ) (n : ℕ) :
    (Phi κ v).coeff n = ∑ u ∈ (box K).filter (fun u => T u = n),
      ∏ j, (-1) ^ (u j) * g (lam κ j) (v j) (u j) := by
  rw [Phi_eq_sum, finsetSum_coeff, sum_filter]
  apply sum_congr rfl
  intro u _
  rw [coeff_C_mul_X_pow]
  by_cases h : T u = n
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

lemma Phi_mk (κ : ℕ) (hκ : 1 ≤ κ) (v : Fin K → ℕ) :
    Ideal.Quotient.mk (I K) (Phi κ v) = Ideal.Quotient.mk (I K) (Pv v * (1 - X) ^ κ) := by
  have h1 : ∀ j : Fin K, Ideal.Quotient.mk (I K) (expand ℝ ((j : ℕ) + 1) (Gam K (lam κ j) (v j))) =
      Ideal.Quotient.mk (I K) ((1 - X ^ ((j : ℕ) + 1)) ^ (v j)) *
        Ideal.Quotient.mk (I K) (P κ K j) := by
    intro j
    rw [← map_mul]
    apply mk_eq_of_dvd
    have := dvd_expand (p := (j : ℕ) + 1) (by omega) (Gam_dvd K (lam κ j) (v j))
    rw [map_sub, map_mul, map_pow, map_sub, map_one, expand_X] at this
    simpa [P, lam] using this
  rw [Phi, map_prod]; simp_rw [h1]
  rw [prod_mul_distrib, map_mul, Pv, map_prod]
  congr 1
  rw [← map_prod]
  exact mk_eq_of_dvd (F_dvd κ K hκ)

lemma coeff_Phi_eq (κ : ℕ) (hκ : 1 ≤ κ) (v : Fin K → ℕ) (n : ℕ) (hn : n ≤ K) :
    (Phi κ v).coeff n = (Pv v * (1 - X) ^ κ).coeff n := by
  have h := Ideal.Quotient.eq.mp (Phi_mk κ hκ v)
  rw [Ideal.mem_span_singleton, X_pow_dvd_iff] at h
  have := h n (by omega)
  rw [coeff_sub] at this; linarith

lemma natDegree_Pv (v : Fin K → ℕ) : (Pv v).natDegree ≤ T v := by
  unfold Pv Harmonique.T
  refine (natDegree_prod_le _ _).trans (sum_le_sum fun j _ => ?_)
  refine natDegree_pow_le.trans ?_
  rw [mul_comm]
  apply Nat.mul_le_mul_right
  refine (natDegree_sub_le _ _).trans ?_
  simp

lemma eval_Pv (v : Fin K → ℕ) : (Pv v).eval 1 = if v = 0 then 1 else 0 := by
  rw [Pv, eval_prod]
  simp only [eval_pow, eval_sub, eval_one, eval_X, one_pow, sub_self]
  split_ifs with h
  · subst h; simp
  · obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact prod_eq_zero (mem_univ j) (zero_pow hj)

lemma final_sum (κ : ℕ) (v : Fin K → ℕ) (hv : T v ≤ K) :
    ∑ n ∈ range (K + 1), (Pv v * (1 - X) ^ κ).coeff n * ((κ + (K - n)).choose κ : ℝ)
      = if v = 0 then 1 else 0 := by
  set M : PowerSeries ℝ := PowerSeries.mk fun n => ((κ + n).choose κ : ℝ) with hM
  have hinv : ((1 - PowerSeries.X) ^ κ : PowerSeries ℝ) * M = PowerSeries.mk 1 := by
    have h1 := PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℝ κ
    have h2 := PowerSeries.mk_one_mul_one_sub_eq_one ℝ
    rw [← hM] at h1
    linear_combination (PowerSeries.mk 1) * h1 - ((1 - PowerSeries.X) ^ κ * M) * h2
  have hcoe : ((Pv v * (1 - X) ^ κ : ℝ[X]) : PowerSeries ℝ) * M = (Pv v : PowerSeries ℝ) * PowerSeries.mk 1 := by
    rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X,
      mul_assoc, hinv]
  have e1 := congrArg (PowerSeries.coeff K) hcoe
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at e1
  simp only [Polynomial.coeff_coe, hM, PowerSeries.coeff_mk, Pi.one_apply, mul_one] at e1
  rw [e1, ← eval_Pv, eval_eq_sum_range' (n := K + 1) (by have := natDegree_Pv v; omega)]
  simp


lemma key_sum (κ : ℕ) (hκ : 1 ≤ κ) (v : Fin K → ℕ) (hv : T v ≤ K) :
    ∑ u ∈ (box K).filter (fun u => T u ≤ K),
      ((K - T u + κ).choose κ : ℝ) * ∏ j, ((-1) ^ (u j) * g (lam κ j) (v j) (u j))
      = if v = 0 then 1 else 0 := by
  classical
  rw [← final_sum κ v hv,
    ← sum_fiberwise_of_maps_to (g := T) (t := range (K + 1))
      (fun u hu => by rw [mem_filter] at hu; exact mem_range.mpr (by omega))]
  apply sum_congr rfl
  intro n hn
  rw [mem_range] at hn
  rw [← coeff_Phi_eq κ hκ v n (by omega), coeff_Phi, sum_mul]
  rw [filter_filter]
  have : (box K).filter (fun u => T u ≤ K ∧ T u = n) = (box K).filter (fun u => T u = n) := by
    apply filter_congr; intro u _; constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩
  rw [this]
  apply sum_congr rfl
  intro u hu
  rw [mem_filter] at hu
  rw [hu.2, mul_comm, show K - n + κ = κ + (K - n) by omega]


/-- Formule de produit des binomiaux (une coordonnée). -/
lemma choose_prod (n a b : ℕ) :
    n.choose a * n.choose b =
      ∑ l ∈ range (b + 1), a.choose (b - l) * (a + l).choose a * n.choose (a + l) := by
  by_cases h : a ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = a + m := ⟨n - a, by omega⟩
    rw [Nat.add_choose_eq a m b, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum,
      ← sum_range_reflect]
    apply sum_congr rfl
    intro l hl
    rw [mem_range] at hl
    simp only
    rw [show b + 1 - 1 - l = b - l by omega, show b - (b - l) = l by omega]
    have := Nat.choose_mul (n := a + m) (k := a + l) (s := a) (by omega)
    rw [show a + m - a = m by omega, show a + l - a = l by omega] at this
    rw [mul_assoc (a.choose (b - l)), mul_comm ((a + l).choose a), this]; ring
  · push Not at h
    rw [Nat.choose_eq_zero_of_lt h, zero_mul]
    symm; apply sum_eq_zero; intro l _
    rw [Nat.choose_eq_zero_of_lt (n := n) (k := a + l) (by omega), mul_zero]

lemma A_mul (v u x : Fin K → ℕ) :
    A v x * A u x = ∑ l ∈ Fintype.piFinset (fun j => range (u j + 1)),
      (∏ j, (v j).choose (u j - l j) * (v j + l j).choose (v j)) * A (v + l) x := by
  classical
  unfold A
  rw [← prod_mul_distrib]
  simp_rw [choose_prod]
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro l _
  rw [← prod_mul_distrib]; rfl

lemma T_add (v l : Fin K → ℕ) : T (v + l) = T v + T l := by
  unfold Harmonique.T; rw [← sum_add_distrib]; apply sum_congr rfl; intro j _; simp; ring

lemma T_mono {l u : Fin K → ℕ} (h : ∀ j, l j ≤ u j) : T l ≤ T u := by
  unfold Harmonique.T; exact sum_le_sum fun j _ => Nat.mul_le_mul_left _ (h j)

lemma b_comb (κ : ℝ) (v u : Fin K → ℕ) :
    ∑ l ∈ Fintype.piFinset (fun j => range (u j + 1)),
      ((∏ j : Fin K, (v j).choose (u j - l j) * (v j + l j).choose (v j) : ℕ) : ℝ) * b κ (v + l)
      = b κ v * ∏ j : Fin K, g (lam κ j) (v j) (u j) := by
  classical
  unfold b
  rw [← prod_mul_distrib]
  simp only [g, mul_sum]
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro l _
  push_cast
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  simp only [Pi.add_apply, lam]
  have hf := Nat.add_choose_mul_factorial_mul_factorial (l j) (v j)
  rw [add_comm (l j)] at hf
  have hf' : ((v j + l j).factorial : ℝ) = ((v j + l j).choose (v j) : ℝ) * (l j).factorial * (v j).factorial := by
    exact_mod_cast hf.symm
  rw [hf', pow_add]
  have h1 : ((l j).factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((v j).factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((v j + l j).choose (v j) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega)).ne'
  field_simp

/-- Moment mixte E_μ[A_v A_u] = b_v ∏ g. -/
lemma moment_mixte (κ : ℝ) (μ : (Fin K → ℕ) → ℝ) (hμ : Admissible κ K μ) (v u : Fin K → ℕ)
    (h : T v + T u ≤ 2 * K) :
    Summable (fun x => μ x * ((A v x : ℝ) * A u x)) ∧
      ∑' x, μ x * ((A v x : ℝ) * A u x) = b κ v * ∏ j : Fin K, g (lam κ j) (v j) (u j) := by
  classical
  set L := Fintype.piFinset (fun j => range (u j + 1))
  have hT : ∀ l ∈ L, T (v + l) ≤ 2 * K := by
    intro l hl
    rw [Fintype.mem_piFinset] at hl
    have : ∀ j, l j ≤ u j := fun j => Nat.lt_succ_iff.mp (mem_range.mp (hl j))
    rw [T_add]; have := T_mono this; omega
  have hexp : ∀ x, μ x * ((A v x : ℝ) * A u x) = ∑ l ∈ L,
      ((∏ j : Fin K, (v j).choose (u j - l j) * (v j + l j).choose (v j) : ℕ) : ℝ) * (μ x * A (v + l) x) := by
    intro x
    rw [← Nat.cast_mul, A_mul]; push_cast
    rw [mul_sum]; apply sum_congr rfl; intro l _; ring
  simp_rw [hexp]
  have hs : ∀ l ∈ L, Summable (fun x =>
      ((∏ j : Fin K, (v j).choose (u j - l j) * (v j + l j).choose (v j) : ℕ) : ℝ) * (μ x * A (v + l) x)) :=
    fun l hl => ((hμ.moments _ (hT l hl)).1).mul_left _
  refine ⟨summable_sum hs, ?_⟩
  rw [Summable.tsum_finsetSum hs, ← b_comb]
  apply sum_congr rfl
  intro l hl
  rw [tsum_mul_left, (hμ.moments _ (hT l hl)).2]


/-- Coefficients du poids de Selberg : c_u = (−1)^{|u|} C(K − T(u) + κ, κ). -/
noncomputable def cQ (κ K : ℕ) (u : Fin K → ℕ) : ℝ :=
  (∏ j, (-1 : ℝ) ^ (u j)) * ((K - T u + κ).choose κ : ℝ)

/-- Indices de poids ≤ K. -/
def S (K : ℕ) : Finset (Fin K → ℕ) := (box K).filter (fun u => T u ≤ K)

/-- Poids de Selberg Q(x) = Σ_{T(u) ≤ K} c_u A_u(x). -/
noncomputable def Q (κ K : ℕ) (x : Fin K → ℕ) : ℝ := ∑ u ∈ S K, cQ κ K u * A u x

lemma T_le_of_S {u : Fin K → ℕ} (hu : u ∈ S K) : T u ≤ K := (mem_filter.mp hu).2

lemma zero_mem_S : (0 : Fin K → ℕ) ∈ S K := by
  rw [S, mem_filter, box, Fintype.mem_piFinset]
  refine ⟨fun _ => mem_range.mpr (by simp), by simp [Harmonique.T]⟩

lemma moment_AQ (κ : ℕ) (hκ : 1 ≤ κ) (μ : (Fin K → ℕ) → ℝ) (hμ : Admissible κ K μ)
    (v : Fin K → ℕ) (hv : T v ≤ K) :
    Summable (fun x => μ x * ((A v x : ℝ) * Q κ K x)) ∧
      ∑' x, μ x * ((A v x : ℝ) * Q κ K x) = if v = 0 then 1 else 0 := by
  classical
  have hexp : ∀ x, μ x * ((A v x : ℝ) * Q κ K x) =
      ∑ u ∈ S K, cQ κ K u * (μ x * ((A v x : ℝ) * A u x)) := by
    intro x; rw [Q, mul_sum, mul_sum]; apply sum_congr rfl; intro u _; ring
  have hm : ∀ u ∈ S K, Summable (fun x => μ x * ((A v x : ℝ) * A u x)) ∧
      ∑' x, μ x * ((A v x : ℝ) * A u x) = b κ v * ∏ j : Fin K, g (lam κ j) (v j) (u j) :=
    fun u hu => moment_mixte κ μ hμ v u (by have := T_le_of_S hu; omega)
  have hs : ∀ u ∈ S K, Summable (fun x => cQ κ K u * (μ x * ((A v x : ℝ) * A u x))) :=
    fun u hu => (hm u hu).1.mul_left _
  simp_rw [hexp]
  refine ⟨summable_sum hs, ?_⟩
  rw [Summable.tsum_finsetSum hs]
  have : ∀ u ∈ S K, ∑' x, cQ κ K u * (μ x * ((A v x : ℝ) * A u x)) =
      b κ v * (((K - T u + κ).choose κ : ℝ) * ∏ j, ((-1) ^ (u j) * g (lam κ j) (v j) (u j))) := by
    intro u hu
    rw [tsum_mul_left, (hm u hu).2, cQ, prod_mul_distrib]; ring
  rw [sum_congr rfl this, ← mul_sum]
  rw [show S K = (box K).filter (fun u => T u ≤ K) from rfl, key_sum κ hκ v hv]
  split_ifs with h
  · subst h; simp [Harmonique.b]
  · rw [mul_zero]

lemma moment_Q2 (κ : ℕ) (hκ : 1 ≤ κ) (μ : (Fin K → ℕ) → ℝ) (hμ : Admissible κ K μ) :
    Summable (fun x => μ x * Q κ K x ^ 2) ∧ ∑' x, μ x * Q κ K x ^ 2 = cQ κ K 0 := by
  classical
  have hexp : ∀ x, μ x * Q κ K x ^ 2 = ∑ v ∈ S K, cQ κ K v * (μ x * ((A v x : ℝ) * Q κ K x)) := by
    intro x
    rw [sq, show Q κ K x * Q κ K x = (∑ v ∈ S K, cQ κ K v * A v x) * Q κ K x from rfl]
    rw [sum_mul, mul_sum]; apply sum_congr rfl; intro v _; ring
  have hs : ∀ v ∈ S K, Summable (fun x => cQ κ K v * (μ x * ((A v x : ℝ) * Q κ K x))) :=
    fun v hv => (moment_AQ κ hκ μ hμ v (T_le_of_S hv)).1.mul_left _
  simp_rw [hexp]
  refine ⟨summable_sum hs, ?_⟩
  rw [Summable.tsum_finsetSum hs]
  rw [sum_eq_single_of_mem 0 zero_mem_S]
  · rw [tsum_mul_left, (moment_AQ κ hκ μ hμ 0 (by simp [Harmonique.T])).2, if_pos rfl, mul_one]
  · intro v hv hv0
    rw [tsum_mul_left, (moment_AQ κ hκ μ hμ v (T_le_of_S hv)).2, if_neg hv0, mul_zero]

lemma A_at_zero (u : Fin K → ℕ) : (A u 0 : ℝ) = if u = 0 then 1 else 0 := by
  classical
  unfold Harmonique.A
  split_ifs with h
  · subst h; simp
  · obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
      by_contra hc; push Not at hc; exact h (funext hc)
    rw [Nat.cast_eq_zero]
    exact prod_eq_zero (mem_univ j) (Nat.choose_eq_zero_of_lt (by simp; omega))

lemma Q_zero (κ : ℕ) : Q κ K 0 = cQ κ K 0 := by
  classical
  rw [Q, sum_eq_single_of_mem 0 zero_mem_S]
  · rw [A_at_zero, if_pos rfl, mul_one]
  · intro u _ hu; rw [A_at_zero, if_neg hu, mul_zero]

lemma cQ_zero (κ : ℕ) : cQ κ K 0 = ((K + κ).choose κ : ℝ) := by
  simp [cQ, Harmonique.T]

end SelbergMaj

namespace Harmonique

/-- **Majorant de Selberg** (note (b) § 6, « le majorant est le carré de Selberg » ;
Selberg N § 2 « E_π Q² = B ») : pour toute loi admissible, B_K · μ(0) ≤ 1.
PROUVÉ sans sorry (preuve : section SelbergMaj ci-dessus). L'hypothèse hK n'est pas utilisée. -/
theorem selberg_majorant (κ K : ℕ) (hκ : 1 ≤ κ) (hK : 1 ≤ K) (μ : (Fin K → ℕ) → ℝ)
    (hμ : Admissible κ K μ) : (B κ K : ℝ) * μ 0 ≤ 1 := by
  obtain ⟨hs, hq⟩ := SelbergMaj.moment_Q2 κ hκ μ hμ
  have hle : μ 0 * SelbergMaj.Q κ K 0 ^ 2 ≤ ∑' x, μ x * SelbergMaj.Q κ K x ^ 2 :=
    hs.le_tsum 0 (fun x _ => mul_nonneg (hμ.pos x) (sq_nonneg _))
  rw [hq, SelbergMaj.Q_zero, SelbergMaj.cQ_zero] at hle
  have hB : (0 : ℝ) < ((K + κ).choose κ : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  unfold B
  nlinarith [hμ.pos 0]


/-- **Selberg N, dimension 2, énoncé final dans le modèle harmonique**
(Selberg_N_preuve_Claude.md, « Énoncé à contrôler », k = 2) :
∃ c₂ > 0, ∃ K₀, ∀ K ≥ K₀, C(K+2, 2) · sup_μ μ(0) ≤ 1 − c₂,
le sup portant sur les lois admissibles (moments de Poisson de paramètres 2/j jusqu'au poids 2K,
sans borne de hauteur). Écrit ici « pour toute loi admissible μ », ce qui équivaut au sup.
ÉNONCÉ POSÉ, NON PROUVÉ (relecture à l'aveugle en cours). -/
theorem selberg_N_dim2 : ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ μ : (Fin K → ℕ) → ℝ,
    Admissible 2 K μ → ((K + 2).choose 2 : ℝ) * μ 0 ≤ 1 - c := by
  sorry

/-- **Selberg N, toute dimension entière k ≥ 2** (même source). ÉNONCÉ POSÉ, NON PROUVÉ. -/
theorem selberg_N (k : ℕ) (hk : 2 ≤ k) : ∃ c : ℝ, 0 < c ∧ ∃ K₀ : ℕ, ∀ K ≥ K₀,
    ∀ μ : (Fin K → ℕ) → ℝ, Admissible k K μ → ((K + k).choose k : ℝ) * μ 0 ≤ 1 - c := by
  sorry

/-- Contrôle de cohérence de la définition : la masse est le moment v = 0. -/
lemma A_zero (x : Fin K → ℕ) : A 0 x = 1 := by simp [A]
lemma b_zero (κ : ℝ) : b κ (0 : Fin K → ℕ) = 1 := by simp [b]
lemma T_zero : T (0 : Fin K → ℕ) = 0 := by simp [T]

end Harmonique
