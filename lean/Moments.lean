import Selecteur
import Masque41

/-! # Moments de Poisson de f (cumulants), poids et supports du sélecteur -/

open Finset Harmonique PolyA Bonf LinA Selecteur

namespace Selecteur

variable {K : ℕ}

noncomputable def sm (κ : ℝ) (c : Fin K → ℝ) : ℝ := ∑ j, c j * lamv κ j

lemma E_prod2 (κ : ℝ) (c d : Fin K → ℝ) :
    E κ (mulL c (lin d)) = sm κ c * sm κ d + sm κ (c * d) := by
  rw [E_mulL, Dop_lin, E_lin, E_lin, E_lin]; rfl

lemma E_prod3 (κ : ℝ) (c : Fin K → ℝ) :
    E κ (mulL c (mulL c (lin c))) = sm κ c ^ 3 + 3 * sm κ c * sm κ (c * c) + sm κ (c * c * c) := by
  rw [E_mulL, Dop_mulL, E_sub, E_add, E_prod2, E_prod2, Dop_lin, E_prod2, E_lin, Dop_lin, E_lin]
  simp only [sm]
  have : c * (c * c) = c * c * c := by ring
  rw [this]; ring

/-- π(f) en cumulants. -/
lemma E_fP (κ : ℝ) (cW cZ cC cH : Fin K → ℝ) :
    E κ (fP cW cZ cC cH) =
      (sm κ cZ * sm κ cW + sm κ (cZ * cW)) - 51 / 100 * sm κ cZ
      - 2 / 100 * (sm κ cW ^ 2 + sm κ (cW * cW))
      - 2 / 100 * (sm κ cZ ^ 3 + 3 * sm κ cZ * sm κ (cZ * cZ) + sm κ (cZ * cZ * cZ))
      - 1 / 10 ^ 6 * sm κ cC - 10 ^ 6 * sm κ cH := by
  unfold fP
  simp only [E_sub, E_smul, E_prod2, E_prod3, E_lin]
  simp only [sm]; ring

lemma E_WZ (κ : ℝ) (cW cZ : Fin K → ℝ) :
    E κ (WZ cW cZ) = sm κ cZ * sm κ cW + sm κ (cZ * cW) := E_prod2 κ cZ cW

/-! Supports -/

lemma Supp_lin (c : Fin K → ℝ) (S : Set (Fin K)) (hc : ∀ j, j ∉ S → c j = 0) : Supp (lin c) S := by
  classical
  unfold lin; apply Bonf.Supp_sum; intro j _
  intro u hu i hi
  by_cases h : c j = 0
  · rw [h, Finsupp.single_zero] at hu; simp at hu
  · have := Finsupp.support_single_subset hu
    rw [Finset.mem_singleton] at this; subst this
    unfold up; by_cases hij : i = j
    · subst hij; exact absurd (hc i hi) h
    · simp [Function.update_of_ne hij]

lemma Supp_mulL (c : Fin K → ℝ) (P : Pol K) (S : Set (Fin K)) (hc : ∀ j, j ∉ S → c j = 0)
    (hP : Supp P S) : Supp (mulL c P) S := by
  classical
  rw [← Finsupp.sum_single P, map_finsuppSum]
  unfold Finsupp.sum
  apply Bonf.Supp_sum; intro u hu; show Supp (mulL c (Finsupp.single u (P u))) S
  rw [mulL_single]; apply Bonf.Supp_sum; intro j _
  apply Bonf.Supp_add
  · intro w hw i hi
    have := Finsupp.support_single_subset hw; rw [Finset.mem_singleton] at this; subst this
    exact hP w hu i hi
  · intro w hw i hi
    by_cases h : c j = 0
    · simp [h] at hw
    · have := Finsupp.support_single_subset hw; rw [Finset.mem_singleton] at this; subst this
      unfold up; by_cases hij : i = j
      · subst hij; exact absurd (hc i hi) h
      · rw [Function.update_of_ne hij]; exact hP u hu i hi

lemma Supp_sh (v : Fin K → ℕ) (P : Pol K) (S : Set (Fin K)) (hv : ∀ j, j ∉ S → v j = 0)
    (hP : Supp P S) : Supp (sh v P) S := by
  classical
  unfold sh Finsupp.sum
  apply Bonf.Supp_sum; intro u hu
  intro w hw i hi
  have h2 := Finsupp.support_single_subset hw; rw [Finset.mem_singleton] at h2; subst h2
  simp [hv i hi, hP u hu i hi]

lemma Supp_fP (cW cZ cC cH : Fin K → ℝ) (S : Set (Fin K))
    (hW : ∀ j, j ∉ S → cW j = 0) (hZ : ∀ j, j ∉ S → cZ j = 0) (hC : ∀ j, j ∉ S → cC j = 0)
    (hH : ∀ j, j ∉ S → cH j = 0) : Supp (fP cW cZ cC cH) S := by
  unfold fP
  refine Bonf.Supp_sub (Bonf.Supp_sub (Bonf.Supp_sub (Bonf.Supp_sub (Bonf.Supp_sub ?_ ?_) ?_) ?_) ?_) ?_
  · exact Supp_mulL _ _ _ hZ (Supp_lin _ _ hW)
  · exact Bonf.Supp_smul _ (Supp_lin _ _ hZ)
  · exact Bonf.Supp_smul _ (Supp_mulL _ _ _ hW (Supp_lin _ _ hW))
  · exact Bonf.Supp_smul _ (Supp_mulL _ _ _ hZ (Supp_mulL _ _ _ hZ (Supp_lin _ _ hZ)))
  · exact Bonf.Supp_smul _ (Supp_lin _ _ hC)
  · exact Bonf.Supp_smul _ (Supp_lin _ _ hH)

/-- Supports de G, G₊, G₋ : dans S dès que 𝒰 et les bandes y sont. -/
lemma Supp_G (IU : Finset (Fin K)) (r : ℕ) (cW cZ cC cH : Fin K → ℝ) (S : Set (Fin K))
    (hIU : ∀ j ∈ IU, j ∈ S)
    (hW : ∀ j, j ∉ S → cW j = 0) (hZ : ∀ j, j ∉ S → cZ j = 0) (hC : ∀ j, j ∉ S → cC j = 0)
    (hH : ∀ j, j ∉ S → cH j = 0) :
    Supp (G IU r cW cZ cC cH) S ∧ Supp (Gp IU r cW cZ) S ∧ Supp (Gm IU r cW cZ cC cH) S := by
  have hw : ∀ w ∈ piAntidiag IU r, ∀ j, j ∉ S → w j = 0 := by
    intro w hw j hj; rw [mem_piAntidiag] at hw
    by_contra h; exact hj (hIU j (hw.2 j h))
  have h1 : Supp (G IU r cW cZ cC cH) S := by
    unfold G; apply Bonf.Supp_smul; apply Bonf.Supp_sum; intro w hw'
    exact Supp_sh w _ S (hw w hw') (Supp_fP _ _ _ _ S hW hZ hC hH)
  have h2 : Supp (Gp IU r cW cZ) S := by
    unfold Gp; apply Bonf.Supp_smul; apply Bonf.Supp_sum; intro w hw'
    exact Supp_sh w _ S (hw w hw') (Supp_mulL _ _ _ hZ (Supp_lin _ _ hW))
  exact ⟨h1, h2, Bonf.Supp_sub h2 h1⟩

/-! Poids -/

lemma Wt_fP (cW cZ cC cH : Fin K → ℝ) (mW mZ mC mH Lf : ℕ)
    (hW : ∀ j, cW j ≠ 0 → (j : ℕ) + 1 ≤ mW) (hZ : ∀ j, cZ j ≠ 0 → (j : ℕ) + 1 ≤ mZ)
    (hC : ∀ j, cC j ≠ 0 → (j : ℕ) + 1 ≤ mC) (hH : ∀ j, cH j ≠ 0 → (j : ℕ) + 1 ≤ mH)
    (h1 : mW + mZ ≤ Lf) (h2 : 2 * mW ≤ Lf) (h3 : 3 * mZ ≤ Lf) (h4 : mC ≤ Lf) (h5 : mH ≤ Lf) :
    Wt (fP cW cZ cC cH) Lf ∧ Wt (WZ cW cZ) Lf := by
  have hWZ : Wt (mulL cZ (lin cW)) Lf := Wt_mono (Wt_mulL _ _ _ _ (Wt_lin _ _ hW) hZ) h1
  refine ⟨?_, hWZ⟩
  unfold fP
  refine Wt_sub (Wt_sub (Wt_sub (Wt_sub (Wt_sub hWZ ?_) ?_) ?_) ?_) ?_
  · exact Wt_smul _ (Wt_mono (Wt_lin _ _ hZ) (by omega))
  · exact Wt_smul _ (Wt_mono (Wt_mulL _ _ _ _ (Wt_lin _ _ hW) hW) (by omega))
  · exact Wt_smul _ (Wt_mono (Wt_mulL _ _ _ _ (Wt_mulL _ _ _ _ (Wt_lin _ _ hZ) hZ) hZ) (by omega))
  · exact Wt_smul _ (Wt_mono (Wt_lin _ _ hC) h4)
  · exact Wt_smul _ (Wt_mono (Wt_lin _ _ hH) h5)

/-- Lemme 4.2 (a), poids : ≤ r·mU + Lf. -/
lemma Wt_G (IU : Finset (Fin K)) (r : ℕ) (cW cZ cC cH : Fin K → ℝ) (mU Lf : ℕ)
    (hU : ∀ j ∈ IU, (j : ℕ) + 1 ≤ mU) (hf : Wt (fP cW cZ cC cH) Lf) (hwz : Wt (WZ cW cZ) Lf) :
    Wt (G IU r cW cZ cC cH) (r * mU + Lf) ∧ Wt (Gp IU r cW cZ) (r * mU + Lf) ∧
      Wt (Gm IU r cW cZ cC cH) (r * mU + Lf) := by
  have hTw : ∀ w ∈ piAntidiag IU r, T w ≤ r * mU := by
    intro w hw
    rw [mem_piAntidiag] at hw
    unfold T
    calc ∑ j : Fin K, ((j : ℕ) + 1) * w j = ∑ j ∈ IU, ((j : ℕ) + 1) * w j := by
          rw [← sum_subset (subset_univ IU)]; intro j _ hj
          have : w j = 0 := by by_contra h; exact hj (hw.2 j h)
          simp [this]
      _ ≤ ∑ j ∈ IU, mU * w j := sum_le_sum (fun j hj => Nat.mul_le_mul_right _ (hU j hj))
      _ = r * mU := by rw [← mul_sum, hw.1, mul_comm]
  have hsum : ∀ P : Pol K, Wt P Lf → Wt ((1 / Dn r) • ∑ w ∈ piAntidiag IU r, sh w P) (r * mU + Lf) := by
    intro P hP
    apply Wt_smul; apply Wt_sum; intro w hw
    exact Wt_mono (Wt_sh w hP) (by have := hTw w hw; omega)
  have h1 := hsum _ hf
  have h2 := hsum _ hwz
  exact ⟨h1, h2, Wt_sub h2 h1⟩

end Selecteur

#print axioms Selecteur.E_fP
#print axioms Selecteur.Supp_G
