import CribleDef
import PolyA
open Finset Harmonique PolyA

/-!
# Théorème B, § 10.2 : le couplage (version de Bernoulli finie)

Écart de MÉTHODE avec le texte (énoncé inchangé) : le texte couple chaque premier présent à un
Poisson(ℓ_p) conditionné à être ≥ 1, aminci, et ajoute des Poisson(a_j). Formaliser cela exige des
sommes infinies sur ℕ^K. On utilise à la place un couplage FINI : chaque premier de bande présent
compte pour 1 avec probabilité θ_j, et on ajoute N Bernoulli(a_j/N) par bande (binomiale au lieu de
Poisson). Tout devient une somme finie ; la positivité, le support et les bornes se prouvent
exactement comme au § 10.2, et l'écart à la loi de Poisson est contrôlé au § 10.4 (bornes de
Maclaurin) quand N → ∞ et max g(p) → 0.

Univers : β = ι ⊕ (Fin K × Fin N) (premiers, puis N « ajouts » par bande).
-/

namespace CribleB

section EV
variable {K : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (τ : α → Option (Fin K))

lemma ev_prof (P : Pol K) (R : Finset α) :
    ev P (prof τ R) = ∑ T ∈ R.powerset, (if bon τ T then P (prof τ T) else 0) := by
  have hA : ∀ u, (A u (prof τ R) : ℝ) = PS τ (fun _ => 1) R u := by
    intro u; rw [PS_one]; unfold A; push_cast; rfl
  calc ev P (prof τ R) = ∑ u ∈ P.support, P u * (A u (prof τ R) : ℝ) := rfl
    _ = ∑ u ∈ P.support, ∑ T ∈ R.powerset, (if bon τ T ∧ prof τ T = u then P u else 0) := by
        apply sum_congr rfl; intro u _; rw [hA u]; unfold PS; rw [sum_filter, mul_sum]
        apply sum_congr rfl; intro T _; split_ifs <;> simp
    _ = ∑ T ∈ R.powerset, ∑ u ∈ P.support, (if bon τ T ∧ prof τ T = u then P u else 0) := sum_comm
    _ = _ := by
        apply sum_congr rfl; intro T _
        by_cases hb : bon τ T
        · simp only [hb, true_and, if_true]
          rw [sum_ite_eq]
          split_ifs with h
          · rfl
          · exact (Finsupp.notMem_support_iff.1 h).symm
        · simp [hb]

/-- Espérance de P(Y) sous le couplage de Bernoulli, forme multilinéaire. -/
lemma EV1 (P : Pol K) (q : α → ℝ) :
    ∑ R, wt q R * ev P (prof τ R) =
      ∑ T, (if bon τ T then P (prof τ T) else 0) * ∏ i ∈ T, q i := by
  simp_rw [ev_prof]; exact sum_wt_multi q _

/-- … et forme factorisée par types : Σ_u P_u ∏_j es_{u_j}. -/
lemma EV2 (P : Pol K) (q : α → ℝ) :
    ∑ T, (if bon τ T then P (prof τ T) else 0) * ∏ i ∈ T, q i =
      ∑ u ∈ P.support, P u * ∏ j, es (Ity τ univ j) q (u j) := by
  simp_rw [← PS_eq_prod]
  unfold PS
  simp_rw [mul_sum, sum_filter]
  rw [sum_comm, powerset_univ]
  apply sum_congr rfl; intro T _
  by_cases hb : bon τ T
  · simp only [hb, true_and, if_true]
    rw [sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [Finsupp.notMem_support_iff.1 h]; ring
  · simp [hb]

lemma EV_nonneg (P : Pol K) (q : α → ℝ) (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ 1)
    (hP : ∀ x, 0 ≤ ev P x) : 0 ≤ ∑ R, wt q R * ev P (prof τ R) :=
  sum_nonneg fun R _ => mul_nonneg (wt_nonneg q h0 h1 R) (hP _)

end EV

/-- Paramètres du couplage : bande de chaque premier, θ_j, a_j, N. -/
structure Cpl (ι : Type*) (K : ℕ) where
  band : ι → Option (Fin K)
  θ : Fin K → ℝ
  a : Fin K → ℝ
  N : ℕ

namespace Cpl
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ} (C : Cpl ι K)

abbrev Bt := ι ⊕ (Fin K × Fin C.N)

def tau : C.Bt → Option (Fin K) := Sum.elim C.band (fun x => some x.1)

/-- θ du premier p (0 hors des bandes). -/
def thp (p : ι) : ℝ := Option.elim (C.band p) 0 C.θ

noncomputable def q1 : C.Bt → ℝ := Sum.elim C.thp (fun x => C.a x.1 / C.N)
noncomputable def qS (S : Finset ι) : C.Bt → ℝ :=
  Sum.elim (fun p => if p ∈ S then C.thp p else 0) (fun x => C.a x.1 / C.N)
noncomputable def q2 (g : ι → ℝ) : C.Bt → ℝ := Sum.elim (fun p => C.thp p * g p) (fun x => C.a x.1 / C.N)

/-- Normalisation : inverse de la probabilité que tous les ajouts soient nuls. -/
noncomputable def cN : ℝ := (∏ x : Fin K × Fin C.N, (1 - C.a x.1 / C.N))⁻¹

/-- G₁(S) = cN · E[P(Y) | ensemble S des premiers présents]. -/
noncomputable def G1 (P : Pol K) (S : Finset ι) : ℝ :=
  C.cN * ∑ R, wt (C.qS S) R * ev P (prof C.tau R)

noncomputable def cT (P : Pol K) (T : Finset C.Bt) : ℝ :=
  C.cN * (if bon C.tau T then P (prof C.tau T) else 0) * ∏ t ∈ T, C.q1 t

/-- Coefficients λ du crible des bandes (coefficient de ∏_{p ∈ T'} ξ_p dans G₁). -/
noncomputable def lamG (P : Pol K) (T' : Finset ι) : ℝ :=
  ∑ T ∈ univ.filter (fun T : Finset C.Bt => T.toLeft = T'), C.cT P T

lemma prod_qS (S : Finset ι) (T : Finset C.Bt) :
    ∏ t ∈ T, C.qS S t = if T.toLeft ⊆ S then ∏ t ∈ T, C.q1 t else 0 := by
  conv_lhs => rw [← toLeft_disjSum_toRight (u := T)]
  rw [prod_disjSum]
  split_ifs with h
  · conv_rhs => rw [← toLeft_disjSum_toRight (u := T)]
    rw [prod_disjSum]; congr 1
    apply prod_congr rfl; intro p hp; simp [qS, q1, h hp]
  · obtain ⟨p, hp, hpS⟩ := not_subset.1 h
    rw [prod_eq_zero hp (by simp [qS, hpS]), zero_mul]

lemma prod_q2 (g : ι → ℝ) (T : Finset C.Bt) :
    (∏ t ∈ T, C.q1 t) * ∏ p ∈ T.toLeft, g p = ∏ t ∈ T, C.q2 g t := by
  conv_lhs => rw [← toLeft_disjSum_toRight (u := T)]
  conv_rhs => rw [← toLeft_disjSum_toRight (u := T)]
  rw [prod_disjSum, prod_disjSum]
  simp only [q1, q2, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, toLeft_disjSum]; ring

/-- G₁ est multilinéaire en les indicatrices ξ_p, de coefficients λ = lamG. -/
theorem G1_eq (P : Pol K) (S : Finset ι) : C.G1 P S = ∑ T' ∈ S.powerset, C.lamG P T' := by
  unfold G1
  rw [EV1, mul_sum]
  simp_rw [prod_qS]
  rw [sum_powerset_eq_ite]
  unfold lamG
  rw [← sum_fiberwise univ (fun T : Finset C.Bt => T.toLeft)
    (fun T => C.cN * ((if bon C.tau T then P (prof C.tau T) else 0) *
      if T.toLeft ⊆ S then ∏ t ∈ T, C.q1 t else 0))]
  apply sum_congr rfl; intro T' _
  split_ifs with h
  · apply sum_congr rfl; intro T hT
    simp only [mem_filter] at hT; rw [hT.2, if_pos h]; unfold cT; ring
  · apply sum_eq_zero; intro T hT
    simp only [mem_filter] at hT; rw [hT.2, if_neg h]; ring

/-- Moyenne de G₁ sous les Bernoulli g : Σ_{T'} λ_{T'} g(T') = cN · E[P(Y)] (couplage complet). -/
theorem lamG_moy (P : Pol K) (g : ι → ℝ) :
    ∑ T', C.lamG P T' * ∏ p ∈ T', g p = C.cN * ∑ R, wt (C.q2 g) R * ev P (prof C.tau R) := by
  rw [EV1, mul_sum]
  unfold lamG
  simp_rw [sum_mul]
  rw [← sum_fiberwise univ (fun T : Finset C.Bt => T.toLeft)
    (fun T => C.cN * ((if bon C.tau T then P (prof C.tau T) else 0) * ∏ t ∈ T, C.q2 g t))]
  apply sum_congr rfl; intro T' _
  apply sum_congr rfl; intro T hT
  simp only [mem_filter] at hT
  rw [← hT.2, ← prod_q2]; unfold cT; ring

/-! ### Positivité, valeur au vide, support, niveau, bornes -/

section Hyp
variable (hθ0 : ∀ j, 0 ≤ C.θ j) (hθ1 : ∀ j, C.θ j ≤ 1) (ha0 : ∀ j, 0 ≤ C.a j)
  (hN : 0 < C.N) (ha1 : ∀ j, C.a j ≤ C.N / 2)

include hθ0 in
lemma thp_nonneg (p : ι) : 0 ≤ C.thp p := by
  unfold thp; cases C.band p <;> simp [hθ0]
include hθ1 in
lemma thp_le_one (p : ι) : C.thp p ≤ 1 := by
  unfold thp; cases C.band p <;> simp [hθ1]

include hN ha1 in
lemma aN_le (j : Fin K) : C.a j / C.N ≤ 1 / 2 := by
  have : (0:ℝ) < C.N := by exact_mod_cast hN
  rw [div_le_iff₀ this]; linarith [ha1 j]

include ha0 in
lemma aN_nonneg (j : Fin K) : 0 ≤ C.a j / C.N := div_nonneg (ha0 j) (Nat.cast_nonneg _)

include hθ0 ha0 in
lemma qS_nonneg (S : Finset ι) (b : C.Bt) : 0 ≤ C.qS S b := by
  cases b with
  | inl p => simp only [qS, Sum.elim_inl]; split_ifs; exact C.thp_nonneg hθ0 p; exact le_rfl
  | inr x => exact C.aN_nonneg ha0 x.1

include hθ1 hN ha1 in
lemma qS_le_one (S : Finset ι) (b : C.Bt) : C.qS S b ≤ 1 := by
  cases b with
  | inl p => simp only [qS, Sum.elim_inl]; split_ifs; exact C.thp_le_one hθ1 p; norm_num
  | inr x => simp only [qS, Sum.elim_inr]; linarith [C.aN_le hN ha1 x.1]

include hN ha1 in
lemma prod_aj_pos : 0 < ∏ x : Fin K × Fin C.N, (1 - C.a x.1 / C.N) :=
  prod_pos fun x _ => by linarith [C.aN_le hN ha1 x.1]

include hN ha1 in
lemma cN_pos : 0 < C.cN := inv_pos.2 (C.prod_aj_pos hN ha1)

include hθ0 hθ1 ha0 hN ha1 in
theorem G1_nonneg (P : Pol K) (hP : ∀ x, 0 ≤ ev P x) (S : Finset ι) : 0 ≤ C.G1 P S :=
  mul_nonneg (C.cN_pos hN ha1).le (EV_nonneg C.tau P _ (C.qS_nonneg hθ0 ha0 S)
    (C.qS_le_one hθ1 hN ha1 S) hP)

include hθ0 hθ1 ha0 hN ha1 in
theorem G1_empty (P : Pol K) (hP : ∀ x, 0 ≤ ev P x) (hP0 : ev P 0 = 1) : 1 ≤ C.G1 P ∅ := by
  unfold G1
  have h0 : wt (C.qS ∅) ∅ * ev P (prof C.tau ∅) ≤ ∑ R, wt (C.qS ∅) R * ev P (prof C.tau R) :=
    single_le_sum (f := fun R => wt (C.qS ∅) R * ev P (prof C.tau R))
      (fun R _ => mul_nonneg (wt_nonneg _ (C.qS_nonneg hθ0 ha0 ∅) (C.qS_le_one hθ1 hN ha1 ∅) R)
        (hP _)) (mem_univ _)
  have hprof : prof C.tau (∅ : Finset C.Bt) = 0 := by funext j; simp [prof, Ity]
  have hwt : wt (C.qS ∅) ∅ = ∏ x : Fin K × Fin C.N, (1 - C.a x.1 / C.N) := by
    unfold wt; simp only [prod_empty, one_mul, compl_empty]
    rw [Fintype.prod_sum_type]; simp [qS]
  rw [hprof, hP0, mul_one, hwt] at h0
  have hc : C.cN * ∏ x : Fin K × Fin C.N, (1 - C.a x.1 / C.N) = 1 := by
    unfold cN; exact inv_mul_cancel₀ (C.prod_aj_pos hN ha1).ne'
  calc (1:ℝ) = C.cN * ∏ x : Fin K × Fin C.N, (1 - C.a x.1 / C.N) := hc.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h0 (C.cN_pos hN ha1).le

end Hyp

/-- Rang (j+1) d'un type. -/
def rk {K : ℕ} (o : Option (Fin K)) : ℕ := Option.elim o 0 (fun j => (j : ℕ) + 1)

lemma sum_rk {α : Type*} [DecidableEq α] (τ : α → Option (Fin K)) (T : Finset α) :
    ∑ t ∈ T, rk (τ t) = Harmonique.T (prof τ T) := by
  rw [← sum_fiberwise T τ (fun t => rk (τ t)), Fintype.sum_option]
  unfold Harmonique.T prof Ity
  simp only [rk]
  rw [show ∑ i ∈ T with τ i = none, Option.elim (τ i) 0 (fun j => (j : ℕ) + 1) = 0 from
    sum_eq_zero (fun i hi => by rw [(mem_filter.1 hi).2]; rfl), zero_add]
  apply sum_congr rfl; intro j _
  rw [sum_congr rfl (g := fun _ => (j : ℕ) + 1) (fun i hi => by rw [(mem_filter.1 hi).2]; rfl)]
  rw [sum_const, smul_eq_mul, mul_comm]

/-- Support et niveau des coefficients λ des bandes : λ_{T'} ≠ 0 ⇒ T' formé de premiers de bande,
et Σ_{p ∈ T'} lev p ≤ 2K ρ dès que lev p ≤ (rang de la bande de p) · ρ. -/
theorem lamG_supp (P : Pol K) (hW : Wt P (2 * K)) (lev : ι → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hlev : ∀ p j, C.band p = some j → lev p ≤ ((j : ℕ) + 1) * ρ) (T' : Finset ι)
    (h : C.lamG P T' ≠ 0) :
    T' ⊆ univ.filter (fun p => C.band p ≠ none) ∧ ∑ p ∈ T', lev p ≤ (2 * K) * ρ := by
  obtain ⟨T, hT, hc⟩ := exists_ne_zero_of_sum_ne_zero h
  simp only [mem_filter, mem_univ, true_and] at hT
  subst hT
  unfold cT at hc
  have hb : bon C.tau T := by by_contra hb; simp [hb] at hc
  have hP : P (prof C.tau T) ≠ 0 := by
    intro h0; simp [hb, h0] at hc
  have hWT : Harmonique.T (prof C.tau T) ≤ 2 * K := hW _ (Finsupp.mem_support_iff.2 hP)
  constructor
  · intro p hp
    simp only [mem_filter, mem_univ, true_and]
    exact hb _ (mem_toLeft.1 hp)
  · have h1 : ∀ p ∈ T.toLeft, lev p ≤ (rk (C.tau (Sum.inl p)) : ℝ) * ρ := by
      intro p hp
      have hne := hb _ (mem_toLeft.1 hp)
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hne
      have hj' : C.band p = some j := hj
      have : (rk (C.tau (Sum.inl p)) : ℝ) = (j : ℕ) + 1 := by simp [tau, hj', rk]
      rw [this]; exact hlev p j hj'
    calc ∑ p ∈ T.toLeft, lev p ≤ ∑ p ∈ T.toLeft, (rk (C.tau (Sum.inl p)) : ℝ) * ρ := sum_le_sum h1
      _ ≤ ∑ t ∈ T, (rk (C.tau t) : ℝ) * ρ := by
          conv_rhs => rw [← toLeft_disjSum_toRight (u := T)]
          rw [sum_disjSum]
          have : 0 ≤ ∑ x ∈ T.toRight, (rk (C.tau (Sum.inr x)) : ℝ) * ρ :=
            sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _) hρ
          linarith
      _ = (Harmonique.T (prof C.tau T) : ℝ) * ρ := by
          rw [← sum_mul, ← sum_rk]; push_cast; rfl
      _ ≤ (2 * K) * ρ := by
          apply mul_le_mul_of_nonneg_right _ hρ; exact_mod_cast hWT

/-- Borne des coefficients λ des bandes, indépendante de z. -/
theorem lamG_bound (hθ0 : ∀ j, 0 ≤ C.θ j) (hθ1 : ∀ j, C.θ j ≤ 1) (ha0 : ∀ j, 0 ≤ C.a j)
    (hN : 0 < C.N) (ha1 : ∀ j, C.a j ≤ C.N / 2) (P : Pol K) (T' : Finset ι) :
    |C.lamG P T'| ≤ C.cN * (∑ u ∈ P.support, |P u|) * ∏ x : Fin K × Fin C.N, (1 + C.a x.1 / C.N) := by
  have hq1 : ∀ t, 0 ≤ C.q1 t := fun t => by
    cases t with
    | inl p => exact C.thp_nonneg hθ0 p
    | inr x => exact C.aN_nonneg ha0 x.1
  have hFm : ∀ w, |(if bon C.tau w then P (prof C.tau w) else 0)| ≤ ∑ u ∈ P.support, |P u| := by
    intro w; split_ifs
    · by_cases hs : prof C.tau w ∈ P.support
      · exact single_le_sum (f := fun u => |P u|) (fun _ _ => abs_nonneg _) hs
      · rw [Finsupp.notMem_support_iff.1 hs]; simp only [abs_zero]
        exact sum_nonneg fun _ _ => abs_nonneg _
    · simp only [abs_zero]; exact sum_nonneg fun _ _ => abs_nonneg _
  have hcN := (C.cN_pos hN ha1).le
  have hfib : ∑ T ∈ univ.filter (fun T : Finset C.Bt => T.toLeft = T'), ∏ t ∈ T, C.q1 t ≤
      ∏ x : Fin K × Fin C.N, (1 + C.a x.1 / C.N) := by
    have e : ∑ T ∈ univ.filter (fun T : Finset C.Bt => T.toLeft = T'), ∏ t ∈ T, C.q1 t =
        ∑ V : Finset (Fin K × Fin C.N), (∏ p ∈ T', C.thp p) * ∏ x ∈ V, C.a x.1 / C.N := by
      apply sum_nbij' (fun T => T.toRight) (fun V => T'.disjSum V)
      · intro _ _; exact mem_univ _
      · intro V _; simp [toLeft_disjSum]
      · intro T hT; simp only [mem_filter] at hT; rw [← hT.2, toLeft_disjSum_toRight]
      · intro V _; exact toRight_disjSum
      · intro T hT; simp only [mem_filter] at hT
        conv_lhs => rw [← toLeft_disjSum_toRight (u := T)]
        rw [prod_disjSum, hT.2]; rfl
    rw [e, ← mul_sum]
    have h2 : ∑ V : Finset (Fin K × Fin C.N), ∏ x ∈ V, C.a x.1 / C.N =
        ∏ x : Fin K × Fin C.N, (1 + C.a x.1 / C.N) := by
      rw [show (∏ x : Fin K × Fin C.N, (1 + C.a x.1 / C.N)) =
        ∏ x : Fin K × Fin C.N, (C.a x.1 / C.N + 1) from prod_congr rfl (fun _ _ => add_comm _ _)]
      rw [Fintype.prod_add]; simp
    rw [h2]
    have h3 : ∏ p ∈ T', C.thp p ≤ 1 :=
      prod_le_one₀ (fun p _ => C.thp_nonneg hθ0 p) (fun p _ => C.thp_le_one hθ1 p)
    have h4 : 0 ≤ ∏ x : Fin K × Fin C.N, (1 + C.a x.1 / C.N) :=
      prod_nonneg fun x _ => by linarith [C.aN_nonneg ha0 x.1]
    nlinarith
  unfold lamG
  calc |∑ T ∈ univ.filter (fun T : Finset C.Bt => T.toLeft = T'), C.cT P T|
      ≤ ∑ T ∈ univ.filter (fun T : Finset C.Bt => T.toLeft = T'), |C.cT P T| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ T ∈ univ.filter (fun T : Finset C.Bt => T.toLeft = T'),
          C.cN * (∑ u ∈ P.support, |P u|) * ∏ t ∈ T, C.q1 t := by
        apply sum_le_sum; intro T _
        unfold cT
        rw [abs_mul, abs_mul, abs_of_nonneg hcN, abs_of_nonneg (prod_nonneg fun t _ => hq1 t)]
        apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun t _ => hq1 t)
        exact mul_le_mul_of_nonneg_left (hFm T) hcN
    _ = C.cN * (∑ u ∈ P.support, |P u|) *
          ∑ T ∈ univ.filter (fun T : Finset C.Bt => T.toLeft = T'), ∏ t ∈ T, C.q1 t :=
        (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hfib (mul_nonneg hcN (sum_nonneg fun _ _ => abs_nonneg _))

end Cpl

end CribleB
