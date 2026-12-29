import MasquesK
import CorrK

/-!
# Instance `MaskFam` en dimension k (masques MasquesK, s = 100k)
-/

open Finset Harmonique PolyA Bonf

namespace MasqueFamK

variable {K : ℕ}

lemma masque_un_k (k L0 : ℕ) (hk : 1 ≤ k) (x : Fin K → ℕ) (hx : ∀ j : Fin K, (j : ℕ) + 1 ≤ L0 → x j = 0) :
    ev (MasquesK.MpK k K L0) x = 1 ∧ ev (MasquesK.MmK k K L0) x = 1 := by
  have hX : ∀ i, ∑ j ∈ blk K L0 i, x j = 0 := fun i =>
    sum_eq_zero (fun j hj => hx j (blk_le' L0 i j hj))
  have hu : ∀ i, ev (Uc (blk K L0) (MasquesK.sK k) i) x = 1 := by
    intro i; rw [ev_Uc, hX i, sum_eq_single 0]
    · simp
    · intro l _ hl; simp [Nat.choose_eq_zero_of_lt (show 0 < l by omega)]
    · simp
  have hd : ∀ i, ev (Dc (blk K L0) (MasquesK.sK k) i) x = 0 := by
    intro i; unfold Dc; rw [ev_cP, hX i]
    have h : 0 < MasquesK.sK k i := by simp only [MasquesK.sK]; omega
    rw [Nat.choose_eq_zero_of_lt h]; simp
  have hspec := fun F hF => (prodD_spec (K := K) (blk K L0) (blk_disj L0) F hF 0 (NB L0)).2.1 x
  have hp : ev (MasquesK.MpK k K L0) x = 1 := by
    unfold MasquesK.MpK Up; rw [hspec _ (Supp_Uc _ _)]; exact prod_eq_one (fun i _ => hu i)
  refine ⟨hp, ?_⟩
  unfold MasquesK.MmK Um; rw [ev_sub, ev_sum]
  rw [show ev (prodD (Uc (blk K L0) (MasquesK.sK k)) (NB L0)) x = 1 from hp]
  rw [sum_eq_zero]; · ring
  intro i hi
  rw [hspec _ (Supp_upd _ _ i)]
  apply prod_eq_zero hi; rw [Function.update_self]; exact hd i

/-- Les masques de dimension k forment une `MaskFam` (κ = k, zmax = 10⁻²⁰, poids (200k+4)·L0). -/
noncomputable def famK (k : ℕ) (hk : 1 ≤ k) : CorrK.MaskFam K (k : ℝ) (1 / 10 ^ 20) (200 * k + 4) where
  Mp := MasquesK.MpK k K
  Mm := MasquesK.MmK k K
  pt := fun L0 x => (MasquesK.lemme_4_1_k k K L0 hk).1 x
  un := fun L0 x hx => masque_un_k k L0 hk x hx
  wp := fun L0 => (MasquesK.lemme_4_1_k k K L0 hk).2.1
  wm := fun L0 => (MasquesK.lemme_4_1_k k K L0 hk).2.2.1
  sp := fun L0 => (MasquesK.lemme_4_1_k k K L0 hk).2.2.2.1
  sm := fun L0 => (MasquesK.lemme_4_1_k k K L0 hk).2.2.2.2.1
  zb := fun L0 => (MasquesK.lemme_4_1_k k K L0 hk).2.2.2.2.2

end MasqueFamK

#print axioms MasqueFamK.famK
