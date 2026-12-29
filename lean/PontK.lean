import Occur
import Assemblage
import PenalitesK

/-!
# Pont : pénalités nulles et sélecteur positif ⇒ exclusions (7.1) sur la liste des occurrences
-/

open Finset Harmonique PolyA LienQ Occur PenalK Densite

namespace PontK

variable {K : ℕ}

open Classical

section
variable (x : Fin K → ℕ) (Ys : Finset (Fin K)) (X a α : ℝ) (m M k : ℕ) (hX : 0 < X)
  (hK : (1 - a) * X ≤ K)

/-- Lettres de Y : occurrences dont la coordonnée est dans Ys. -/
noncomputable def Yo : Finset (Occ x) := univ.filter (fun o => o.1 ∈ Ys)

noncomputable def wo (X : ℝ) : Occ x → ℝ := fun o => (len o : ℝ) / X

lemma sum_wo (S : Finset (Occ x)) : ∑ o ∈ S, wo x X o = (T (prof S) : ℝ) / X := by
  unfold wo; rw [← sum_div, T_prof]; push_cast; rfl

include hX hK in
lemma prof_mem_Pf (S : Finset (Occ x)) (hS : S ⊆ Yo x Ys) (hw : ∑ o ∈ S, wo x X o ≤ 1 - a) :
    prof S ∈ Pf Ys K := by
  rw [Densite.mem_Pf]
  refine ⟨prof_supp S (fun j => j ∈ Ys) (fun o ho => by have := hS ho; simp [Yo] at this; exact this), ?_⟩
  rw [sum_wo, div_le_iff₀ hX] at hw
  have : (T (prof S) : ℝ) ≤ K := by linarith
  exact_mod_cast this

include hX hK in
/-- R₁ < 1 ⇒ au plus M sous-listes visibles non vides. -/
lemma hM_of_R1 (hM : 0 < M) (hR1 : ev (R1 Ys X a M) x < 1) :
    (SelbergN.Vis (Yo x Ys) (wo x X) a).card ≤ M := by
  set F := (Pf Ys K).filter (vis X a)
  have hev : ev (R1 Ys X a M) x = (1 / (M : ℝ)) * ∑ u ∈ F, (A u x : ℝ) := by
    unfold R1; rw [ev_smul, ev_sum]; congr 1; apply sum_congr rfl; intro u _; rw [ev_single, one_mul]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hsum : ∑ u ∈ F, (A u x : ℝ) < M := by
    rw [hev] at hR1; rw [one_div, inv_mul_lt_iff₀ hMpos] at hR1; linarith
  -- les sous-listes visibles s'envoient dans F par le profil
  have hcard : ((SelbergN.Vis (Yo x Ys) (wo x X) a).card : ℤ) ≤
      ∑ S ∈ (univ : Finset (Occ x)).powerset, (if prof S ∈ F then (1 : ℤ) else 0) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_le_card (by
      intro S hS
      simp only [SelbergN.Vis, mem_filter, mem_powerset] at hS
      simp only [mem_filter, mem_powerset, subset_univ, true_and]
      refine mem_filter.mpr ⟨prof_mem_Pf x Ys X a hX hK S hS.1 hS.2.2, ?_⟩
      unfold vis; rw [← sum_wo]; exact hS.2.2)
  rw [sum_subsets (x := x) (fun u => if u ∈ F then (1 : ℤ) else 0)] at hcard
  have h2 : ∑ u ∈ Fintype.piFinset (fun j => range (x j + 1)), (A u x : ℤ) * (if u ∈ F then 1 else 0) ≤
      ∑ u ∈ F, (A u x : ℤ) := by
    simp_rw [mul_ite, mul_one, mul_zero]; rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro u hu; exact (mem_filter.mp hu).2
    · intro _ _ _; positivity
  have h3 : ((SelbergN.Vis (Yo x Ys) (wo x X) a).card : ℝ) < M := by
    have : ((SelbergN.Vis (Yo x Ys) (wo x X) a).card : ℤ) ≤ ∑ u ∈ F, (A u x : ℤ) := le_trans hcard h2
    have : ((SelbergN.Vis (Yo x Ys) (wo x X) a).card : ℝ) ≤ ∑ u ∈ F, (A u x : ℝ) := by exact_mod_cast this
    linarith
  exact_mod_cast h3.le

include hX hK in
/-- R₂ < 1 ⇒ bords et zone du demi évités. -/
lemma bords_of_R2 (hR2 : ev (R2 Ys X a α m k) x < 1) :
    (∀ S ∈ SelbergN.Vis (Yo x Ys) (wo x X) a, ∀ i ≤ m + 1,
      (2 * (k : ℝ) + 4) / ((m : ℝ) + 1) ^ 2 < |∑ j ∈ S, wo x X j - (a + i * (1 - 2 * a) / (m + 1))|) ∧
    (∀ S ∈ SelbergN.Vis (Yo x Ys) (wo x X) a, 2 * α < |∑ j ∈ S, wo x X j - 1 / 2|) := by
  have key : ∀ S ∈ SelbergN.Vis (Yo x Ys) (wo x X) a, ¬ c2 X a α m k (prof S) := by
    intro S hS hc
    simp only [SelbergN.Vis, mem_filter, mem_powerset] at hS
    have := R2_witness Ys X a α m k x (prof S) (prof_mem_Pf x Ys X a hX hK S hS.1 hS.2.2) hc (prof_le S)
    linarith
  constructor
  · intro S hS i hi
    by_contra h; push Not at h
    apply key S hS
    simp only [SelbergN.Vis, mem_filter, mem_powerset] at hS
    refine ⟨fun h0 => ?_, ?_, Or.inr ⟨i, hi, ?_⟩⟩
    · have := prof_eq_zero S h0; rw [this] at hS; exact not_nonempty_empty hS.2.1
    · unfold vis; rw [← sum_wo]; exact hS.2.2
    · rw [← sum_wo]; norm_num at h ⊢; exact h
  · intro S hS
    by_contra h; push Not at h
    apply key S hS
    simp only [SelbergN.Vis, mem_filter, mem_powerset] at hS
    refine ⟨fun h0 => ?_, ?_, Or.inl ?_⟩
    · have := prof_eq_zero S h0; rw [this] at hS; exact not_nonempty_empty hS.2.1
    · unfold vis; rw [← sum_wo]; exact hS.2.2
    · rw [← sum_wo]; exact h

include hX hK in
/-- R₄ < 1 ⇒ cellules suspectes vides. -/
lemma susp_of_R4 (hR4 : ev (R4 Ys X a α m M) x < 1) :
    ∀ i, SelbergN.Suspect m M α i → ∀ S ∈ SelbergN.Vis (Yo x Ys) (wo x X) a,
      ¬ (∑ j ∈ S, wo x X j ∈ Set.Ico (a + i * (1 - 2 * a) / (m + 1)) (a + (i + 1) * (1 - 2 * a) / (m + 1))) ∧
      ¬ (∑ j ∈ S, wo x X j ∈ Set.Ico (a + ((m - i : ℕ) : ℝ) * (1 - 2 * a) / (m + 1))
          (a + (((m - i : ℕ) : ℝ) + 1) * (1 - 2 * a) / (m + 1))) := by
  intro i hi S hS
  simp only [SelbergN.Vis, mem_filter, mem_powerset] at hS
  have hne : prof S ≠ 0 := fun h0 => by
    have := prof_eq_zero S h0; rw [this] at hS; exact not_nonempty_empty hS.2.1
  have hvis : vis X a (prof S) := by unfold vis; rw [← sum_wo]; exact hS.2.2
  have hP := prof_mem_Pf x Ys X a hX hK S hS.1 hS.2.2
  constructor
  · intro hc
    have := R4_witness Ys X a α m M x (prof S) hP ⟨hne, hvis, i, hi, Or.inl (by rw [← sum_wo]; exact hc)⟩ (prof_le S)
    linarith
  · intro hc
    have := R4_witness Ys X a α m M x (prof S) hP ⟨hne, hvis, i, hi, Or.inr (by rw [← sum_wo]; exact hc)⟩ (prof_le S)
    linarith

include hX hK in
/-- R₃ < 1 ⇒ séparation (Penal3). -/
lemma penal3_of_R3 (hR3 : ev (R3 Ys X a m) x < 1) :
    SelbergN.Penal3 (Yo x Ys) (wo x X) a ((m : ℝ) + 1) := by
  intro c hc hcY hne hw t ht
  by_contra hcon; push Not at hcon
  set Y := Yo x Ys
  set Sm := Y.filter (fun o => c o = -1)
  set S1 := Y.filter (fun o => c o = 1)
  set S2 := Y.filter (fun o => c o = 2)
  set D := Y.filter (fun o => c o ≠ 0)
  have hD : D = Sm ∪ S1 ∪ S2 := by
    ext o; simp only [D, Sm, S1, S2, mem_filter, mem_union]
    constructor
    · rintro ⟨h1, h2⟩; rcases hc o with h | h | h | h
      · exact Or.inl (Or.inl ⟨h1, h⟩)
      · exact absurd h h2
      · exact Or.inl (Or.inr ⟨h1, h⟩)
      · exact Or.inr ⟨h1, h⟩
    · rintro ((⟨h1, h⟩ | ⟨h1, h⟩) | ⟨h1, h⟩) <;> exact ⟨h1, by rw [h]; norm_num⟩
  have d12 : Disjoint Sm S1 := disjoint_filter.mpr (fun o _ h1 h2 => by rw [h1] at h2; norm_num at h2)
  have d3 : Disjoint (Sm ∪ S1) S2 := by
    rw [disjoint_union_left]; constructor
    · exact disjoint_filter.mpr (fun o _ h1 h2 => by rw [h1] at h2; norm_num at h2)
    · exact disjoint_filter.mpr (fun o _ h1 h2 => by rw [h1] at h2; norm_num at h2)
  have hprofD : prof D = prof Sm + prof S1 + prof S2 := by
    rw [hD, prof_union _ _ d3, prof_union _ _ d12]
  -- la somme Σ c w
  have hsum : ∑ i ∈ Y, (c i : ℝ) * wo x X i =
      ((T (prof S1) : ℝ) + 2 * T (prof S2) - T (prof Sm)) / X := by
    have e1 : ∑ i ∈ Y, (c i : ℝ) * wo x X i = ∑ i ∈ D, (c i : ℝ) * wo x X i := by
      rw [sum_filter_of_ne]; intro o _ h hc0; apply h; rw [hc0]; simp
    rw [e1, hD, sum_union d3, sum_union d12]
    rw [sum_congr rfl (g := fun i => -wo x X i) (fun o ho => by
          rw [(mem_filter.mp ho).2]; push_cast; ring)]
    rw [sum_congr rfl (s₁ := S1) (g := fun i => wo x X i) (fun o ho => by
          rw [(mem_filter.mp ho).2]; push_cast; ring)]
    rw [sum_congr rfl (s₁ := S2) (g := fun i => 2 * wo x X i) (fun o ho => by
          rw [(mem_filter.mp ho).2]; push_cast; ring)]
    rw [sum_neg_distrib, ← mul_sum, sum_wo, sum_wo, sum_wo]; ring
  have hwD : ∑ o ∈ D, wo x X o ≤ 1 - a := hw
  have hDY : D ⊆ Y := filter_subset _ _
  have hPf : ∀ S' ⊆ D, prof S' ∈ Pf Ys K := by
    intro S' hS'
    apply prof_mem_Pf x Ys X a hX hK S' (hS'.trans hDY)
    refine le_trans ?_ hwD
    apply sum_le_sum_of_subset_of_nonneg hS'
    intro o _ _; unfold wo; exact div_nonneg (by positivity) hX.le
  have y_mem : (prof Sm, prof S1, prof S2, if t = 0 then 0 else 1) ∈ I3 Ys X a m := by
    unfold I3; rw [mem_filter]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [mem_product, mem_range]
      refine ⟨hPf _ (by rw [hD]; exact subset_union_left.trans subset_union_left),
        hPf _ (by rw [hD]; exact subset_union_right.trans subset_union_left),
        hPf _ (by rw [hD]; exact subset_union_right), by split_ifs <;> norm_num⟩
    · simp only
      rw [← hprofD]; intro h0
      obtain ⟨i, hiY, hci⟩ := hne
      have : D = ∅ := prof_eq_zero D h0
      have hiD : i ∈ D := mem_filter.mpr ⟨hiY, hci⟩
      rw [this] at hiD; exact notMem_empty i hiD
    · simp only
      have : T (prof Sm) + T (prof S1) + T (prof S2) = T (prof D) := by
        rw [hprofD]; unfold T; simp only [Pi.add_apply]; rw [← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl; intro j _; ring
      rw [this, ← sum_wo]; exact hwD
    · simp only
      have htt : ((if t = 0 then 0 else 1 : ℕ) : ℝ) = t := by
        rcases ht with h | h <;> subst h <;> norm_num
      rw [htt, ← hsum]; exact hcon
  have hle : prof Sm + prof S1 + prof S2 ≤ x := by rw [← hprofD]; exact prof_le D
  have := R3_witness Ys X a m x _ y_mem hle
  linarith

end

end PontK

#print axioms PontK.hM_of_R1
#print axioms PontK.bords_of_R2
#print axioms PontK.susp_of_R4
#print axioms PontK.penal3_of_R3
