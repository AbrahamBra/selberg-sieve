import Gain
import Pont2
import Penalites

/-! # Propriétés du sélecteur concret et des pénalités, pour l'assemblage -/

open Finset Real Harmonique PolyA Bonf LinA Selecteur Pont2 PhiV

namespace Sel

open Classical

variable {K : ℕ}

lemma ev_loc (P : Pol K) (S : Set (Fin K)) (hP : Supp P S) (y y' : Fin K → ℕ)
    (h : ∀ j ∈ S, y j = y' j) : ev P y = ev P y' := by
  unfold ev; apply Finsupp.sum_congr; intro u hu
  congr 2; unfold A; apply prod_congr rfl; intro j _
  by_cases hj : j ∈ S
  · rw [h j hj]
  · rw [hP u hu j hj]; simp

section
variable (J : ℕ) (X ρ : ℝ) (r : ℕ)

noncomputable def Gp' : Pol K := Gp (IU J X ρ r) r (cW J X) (cZ J X)
noncomputable def Gm' : Pol K := Gm (IU J X ρ r) r (cW J X) (cZ J X) (cC J X) (cH J X ρ)

lemma coef_hau : (∀ j, j ∉ (Hau J : Set (Fin K)) → cW J X j = 0) ∧ (∀ j, j ∉ (Hau J : Set (Fin K)) → cZ J X j = 0) ∧
    (∀ j, j ∉ (Hau J : Set (Fin K)) → cC J X j = 0) ∧ (∀ j, j ∉ (Hau J : Set (Fin K)) → cH J X ρ j = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro j hj <;> simp only [Hau, Set.mem_setOf_eq] at hj
  · unfold cW; rw [if_neg]; exact fun h => hj h.1
  · unfold cZ; rw [if_neg]; exact fun h => hj h.1
  · unfold cC; rw [if_neg]; exact fun h => hj h.1
  · unfold cH; rw [if_neg]; exact fun h => hj h.1

lemma supp_sel : Supp (Gsel (K := K) J X ρ r) (Hau J) ∧ Supp (Gp' (K := K) J X ρ r) (Hau J) ∧
    Supp (Gm' (K := K) J X ρ r) (Hau J) := by
  obtain ⟨h1, h2, h3, h4⟩ := coef_hau (K := K) J X ρ
  exact Supp_G _ r _ _ _ _ (Hau J) (fun j hj => by
    simp only [IU, mem_filter] at hj; exact hj.2.1) h1 h2 h3 h4

lemma nonneg_sel (hX : 0 < X) (y : Fin K → ℕ) :
    0 ≤ ev (Gp' (K := K) J X ρ r) y ∧ 0 ≤ ev (Gm' (K := K) J X ρ r) y := by
  have hw0 : ∀ j : Fin K, 0 ≤ wj X j := fun j => div_nonneg (by positivity) hX.le
  apply Gpm_nonneg
  · intro j; unfold cW; split_ifs; exacts [hw0 j, le_refl _]
  · intro j; unfold cZ; split_ifs; exacts [hw0 j, le_refl _]
  · intro j; unfold cC; split_ifs <;> norm_num
  · intro j; unfold cH; split_ifs <;> norm_num

lemma diff_sel (y : Fin K → ℕ) :
    ev (Gp' (K := K) J X ρ r) y - ev (Gm' (K := K) J X ρ r) y = ev (Gsel (K := K) J X ρ r) y := by
  unfold Gp' Gm' Gsel Gm; rw [ev_sub]; ring

lemma E_Gm (κ : ℝ) : E κ (Gm' (K := K) J X ρ r) = E κ (Gp' (K := K) J X ρ r) - E κ (Gsel (K := K) J X ρ r) := by
  unfold Gp' Gm' Gsel Gm; rw [E_sub]

end

end Sel

#print axioms Sel.ev_loc
#print axioms Sel.supp_sel
#print axioms Sel.nonneg_sel
