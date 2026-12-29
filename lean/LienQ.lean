import Harmonique
import SelbergN

/-!
# Lien entre le Q du modèle harmonique et sa forme « liste »
Pour un profil x, la liste des occurrences est Occ x = Σ j, Fin (x j), une occurrence de rang j
ayant la longueur j + 1. Alors Q(x) = Σ_{S ⊆ occurrences} (−1)^{|S|} h_κ(K − longueur(S)),
c'est-à-dire `SelbergMaj.Q κ K x = Del univ ℓ (h κ) K`.
-/

open Finset

namespace LienQ

variable {K : ℕ}

abbrev Occ (x : Fin K → ℕ) := (j : Fin K) × Fin (x j)

def len {x : Fin K → ℕ} (o : Occ x) : ℕ := (o.1 : ℕ) + 1

lemma sum_powerset_sigma (x : Fin K → ℕ) (G : Finset (Occ x) → ℤ) :
    ∑ S ∈ (univ : Finset (Occ x)).powerset, G S =
      ∑ t ∈ Fintype.piFinset (fun j => (univ : Finset (Fin (x j))).powerset),
        G (univ.sigma t) := by
  classical
  symm
  apply Finset.sum_nbij' (fun t => univ.sigma t)
    (fun S j => S.preimage (Sigma.mk j) (sigma_mk_injective.injOn))
  · intro t _; simp
  · intro S _; simp [Fintype.mem_piFinset]
  · intro t _; funext j; ext y; simp
  · intro S _; ext ⟨j, y⟩; simp
  · intro t _; rfl

lemma sum_by_card (x : Fin K → ℕ) (g : (Fin K → ℕ) → ℤ) :
    ∑ t ∈ Fintype.piFinset (fun j => (univ : Finset (Fin (x j))).powerset),
        g (fun j => (t j).card) =
      ∑ u ∈ Fintype.piFinset (fun j => range (x j + 1)),
        (∏ j, ((x j).choose (u j) : ℤ)) * g u := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun t => fun j => (t j).card)
    (t := Fintype.piFinset (fun j => range (x j + 1)))]
  · apply sum_congr rfl
    intro u _
    have hf : (Fintype.piFinset (fun j => (univ : Finset (Fin (x j))).powerset)).filter
        (fun t => (fun j => (t j).card) = u) =
        Fintype.piFinset (fun j => powersetCard (u j) (univ : Finset (Fin (x j)))) := by
      ext t
      simp only [mem_filter, Fintype.mem_piFinset, mem_powerset, mem_powersetCard, funext_iff]
      constructor
      · rintro ⟨h1, h2⟩ j; exact ⟨subset_univ _, h2 j⟩
      · intro h; exact ⟨fun j => subset_univ _, fun j => (h j).2⟩
    rw [sum_congr rfl (g := fun _ => g u)]
    · rw [sum_const, hf, Fintype.card_piFinset]
      simp [card_powersetCard, nsmul_eq_mul]
    · intro t ht
      rw [(mem_filter.mp ht).2]
  · intro t ht
    simp only [Fintype.mem_piFinset, mem_powerset, mem_range] at ht ⊢
    intro j
    have := card_le_card (ht j)
    simp at this; omega

/-- Forme liste de Q. -/
theorem Del_eq (x : Fin K → ℕ) (κ : ℕ) :
    SelbergN.Del (univ : Finset (Occ x)) len (SelbergN.h κ) K =
      ∑ u ∈ Fintype.piFinset (fun j => range (x j + 1)),
        (∏ j, ((x j).choose (u j) : ℤ)) *
          ((-1) ^ (∑ j, u j) * SelbergN.h κ ((K : ℤ) - (Harmonique.T u : ℤ))) := by
  classical
  unfold SelbergN.Del
  rw [sum_powerset_sigma]
  have : ∀ t ∈ Fintype.piFinset (fun j => (univ : Finset (Fin (x j))).powerset),
      (-1 : ℤ) ^ (univ.sigma t).card * SelbergN.h κ ((K : ℤ) - ∑ i ∈ univ.sigma t, (len i : ℤ)) =
      (fun u : Fin K → ℕ => (-1) ^ (∑ j, u j) * SelbergN.h κ ((K : ℤ) - (Harmonique.T u : ℤ)))
        (fun j => (t j).card) := by
    intro t _
    simp only [card_sigma, sum_sigma, len, Harmonique.T]
    congr 3
    push_cast
    apply sum_congr rfl; intro j _; simp [sum_const, mul_comm]
  rw [sum_congr rfl this]
  exact sum_by_card x (fun u => (-1) ^ (∑ j, u j) * SelbergN.h κ ((K : ℤ) - (Harmonique.T u : ℤ)))

/-- **Q harmonique = forme liste.** -/
theorem Q_eq_Del (x : Fin K → ℕ) (κ : ℕ) :
    SelbergMaj.Q κ K x = (SelbergN.Del (univ : Finset (Occ x)) len (SelbergN.h κ) K : ℝ) := by
  classical
  rw [Del_eq]
  push_cast
  unfold SelbergMaj.Q SelbergMaj.cQ
  set F : (Fin K → ℕ) → ℝ := fun u => (∏ j, ((x j).choose (u j) : ℝ)) *
      ((-1) ^ (∑ j, u j) * (SelbergN.h κ ((K : ℤ) - (Harmonique.T u : ℤ)) : ℝ)) with hF
  set I := (Fintype.piFinset (fun j => range (x j + 1))).filter (fun u => Harmonique.T u ≤ K)
  have hterm : ∀ u, (∏ j, (-1 : ℝ) ^ (u j)) * ((K - Harmonique.T u + κ).choose κ : ℝ) *
      (Harmonique.A u x : ℝ) = if Harmonique.T u ≤ K then F u else
        (∏ j, (-1 : ℝ) ^ (u j)) * ((K - Harmonique.T u + κ).choose κ : ℝ) * (Harmonique.A u x : ℝ) := by
    intro u
    split_ifs with hT
    · simp only [hF, Harmonique.A, SelbergN.h]
      rw [if_pos (by omega), prod_pow_eq_pow_sum]
      push_cast
      have : ((K : ℤ) - (Harmonique.T u : ℤ)).toNat = K - Harmonique.T u := by omega
      rw [this]; ring
    · rfl
  -- les deux sommes valent Σ_{u ∈ I} F u
  have h1 : ∑ u ∈ SelbergMaj.S K, (∏ j, (-1 : ℝ) ^ (u j)) * ((K - Harmonique.T u + κ).choose κ : ℝ) *
      (Harmonique.A u x : ℝ) = ∑ u ∈ I, F u := by
    have hsub : I ⊆ SelbergMaj.S K := by
      intro u hu
      simp only [I, mem_filter, Fintype.mem_piFinset, mem_range] at hu
      refine mem_filter.mpr ⟨?_, hu.2⟩
      rw [SelbergMaj.box, Fintype.mem_piFinset]
      intro j; rw [mem_range]
      have : (j : ℕ) * u j + u j ≤ Harmonique.T u := by
        unfold Harmonique.T
        have := single_le_sum (f := fun i : Fin K => ((i : ℕ) + 1) * u i)
          (fun i _ => Nat.zero_le _) (mem_univ j)
        nlinarith
      omega
    rw [← sum_subset hsub]
    · apply sum_congr rfl; intro u hu
      rw [hterm, if_pos (mem_filter.mp hu).2]
    · intro u hu hnI
      have hT : Harmonique.T u ≤ K := (mem_filter.mp hu).2
      have : ¬ ∀ j, u j < x j + 1 := by
        intro h; apply hnI
        simp only [I, mem_filter, Fintype.mem_piFinset, mem_range]; exact ⟨h, hT⟩
      push Not at this
      obtain ⟨j, hj⟩ := this
      have : Harmonique.A u x = 0 := by
        unfold Harmonique.A; apply prod_eq_zero (mem_univ j)
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [this]; simp
  have h2 : ∑ u ∈ Fintype.piFinset (fun j => range (x j + 1)), F u = ∑ u ∈ I, F u := by
    symm; apply sum_subset (filter_subset _ _)
    intro u hu hnI
    have hT : ¬ Harmonique.T u ≤ K := fun h => hnI (mem_filter.mpr ⟨hu, h⟩)
    simp only [hF, SelbergN.h]
    rw [if_neg (by omega)]; simp
  rw [h1, h2]

end LienQ

#print axioms LienQ.Q_eq_Del
