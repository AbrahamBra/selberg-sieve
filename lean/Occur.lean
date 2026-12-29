import LienQ
import Penalites

/-! # Occurrences d'une liste x et profils de sous-listes -/

open Finset Harmonique LienQ

namespace Occur

variable {K : ℕ} {x : Fin K → ℕ}

def prof (S : Finset (Occ x)) : Fin K → ℕ := fun j => (S.filter (fun o => o.1 = j)).card

lemma fiber_eq (j : Fin K) :
    (univ : Finset (Occ x)).filter (fun o => o.1 = j) =
      (univ : Finset (Fin (x j))).map ⟨Sigma.mk j, sigma_mk_injective⟩ := by
  ext ⟨i, y⟩; simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro rfl; exact ⟨y, rfl⟩
  · rintro ⟨z, h⟩; rw [Sigma.mk.inj_iff] at h; exact h.1.symm

lemma card_fiber (j : Fin K) : ((univ : Finset (Occ x)).filter (fun o => o.1 = j)).card = x j := by
  rw [fiber_eq]; simp

lemma prof_le (S : Finset (Occ x)) : prof S ≤ x := by
  intro j; unfold prof; rw [← card_fiber (x := x) j]
  exact card_le_card (filter_subset_filter _ (subset_univ S))

lemma T_prof (S : Finset (Occ x)) : T (prof S) = ∑ o ∈ S, len o := by
  unfold T prof len
  rw [← sum_fiberwise_of_maps_to (s := S) (t := univ) (g := fun o => o.1) (fun _ _ => mem_univ _)]
  apply sum_congr rfl; intro j _
  rw [sum_congr rfl (g := fun _ => (j : ℕ) + 1)]
  · rw [sum_const, smul_eq_mul, mul_comm]
  · intro o ho; rw [(mem_filter.mp ho).2]

lemma prof_union (S S' : Finset (Occ x)) (h : Disjoint S S') : prof (S ∪ S') = prof S + prof S' := by
  funext j; unfold prof; simp only [Pi.add_apply]; rw [filter_union, card_union_of_disjoint]
  exact disjoint_filter_filter h

lemma prof_supp (S : Finset (Occ x)) (P : Fin K → Prop) [DecidablePred P] (h : ∀ o ∈ S, P o.1) :
    ∀ j, ¬ P j → prof S j = 0 := by
  intro j hj; unfold prof; rw [card_eq_zero, filter_eq_empty_iff]
  intro o ho hoj; exact hj (hoj ▸ h o ho)

lemma prof_eq_zero (S : Finset (Occ x)) (h : prof S = 0) : S = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro o ho
  have := congrFun h o.1; unfold prof at this
  simp only [Pi.zero_apply] at this
  rw [card_eq_zero, filter_eq_empty_iff] at this
  exact this ho rfl

lemma sum_occ (f : Fin K → ℝ) : ∑ o : Occ x, f o.1 = ∑ j, f j * x j := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun o : Occ x => o.1) (fun _ _ => mem_univ _)]
  apply sum_congr rfl; intro j _
  rw [sum_congr rfl (g := fun _ => f j)]
  · rw [sum_const, card_fiber, nsmul_eq_mul, mul_comm]
  · intro o ho; rw [(mem_filter.mp ho).2]

lemma card_filter_occ (P : Fin K → Prop) [DecidablePred P] :
    ((univ : Finset (Occ x)).filter (fun o => P o.1)).card = ∑ j ∈ univ.filter P, x j := by
  have := sum_occ (x := x) (fun j => if P j then (1 : ℝ) else 0)
  rw [← sum_filter] at this
  have h2 : ∑ j, (if P j then (1 : ℝ) else 0) * x j = ∑ j ∈ univ.filter P, (x j : ℝ) := by
    rw [sum_filter]; apply sum_congr rfl; intro j _; split_ifs <;> simp
  rw [h2] at this
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this

/-- Comptage des sous-listes : Σ_{S ⊆ occurrences} g(prof S) = Σ_{u ≤ x} A_u(x) g(u). -/
lemma sum_subsets (g : (Fin K → ℕ) → ℤ) :
    ∑ S ∈ (univ : Finset (Occ x)).powerset, g (prof S) =
      ∑ u ∈ Fintype.piFinset (fun j => range (x j + 1)), (A u x : ℤ) * g u := by
  rw [sum_powerset_sigma x (fun S => g (prof S))]
  have : ∀ t : (j : Fin K) → Finset (Fin (x j)), prof (univ.sigma t) = fun j => (t j).card := by
    intro t; funext j; unfold prof
    have : (univ.sigma t).filter (fun o => o.1 = j) = (t j).map ⟨Sigma.mk j, sigma_mk_injective⟩ := by
      ext ⟨i, y⟩; simp only [mem_filter, mem_sigma, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hy, rfl⟩; exact ⟨y, hy, rfl⟩
      · rintro ⟨z, hz, h⟩; rw [Sigma.mk.inj_iff] at h; obtain ⟨rfl, h'⟩ := h
        rw [heq_iff_eq] at h'; subst h'; exact ⟨hz, rfl⟩
    rw [this, card_map]
  simp_rw [this]
  rw [sum_by_card]
  apply sum_congr rfl; intro u _; unfold A; push_cast; rfl

end Occur

#print axioms Occur.sum_subsets
#print axioms Occur.T_prof
