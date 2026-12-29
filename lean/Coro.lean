import Limite
open Finset Real Harmonique PolyA Filter Topology

/-! # Corollaire F₂(2) ≤ (1 − c₂)·2e^{2γ}, et témoin de non-vacuité de la définition -/

namespace CribleB

/-- Donnée triviale : a = δ₁, g = 0, X = 1. Elle vérifie (Ω) pour tout B₀ > 0. -/
noncomputable def Dtriv : Donnee where
  a := fun m => if m = 1 then 1 else 0
  supp := {1}
  a_nonneg := fun m => by split_ifs <;> norm_num
  a_supp := fun m hm => by simp at hm; simp [hm]
  zero_nmem := by simp
  g := fun _ => 0
  g_nonneg := fun _ _ => le_rfl
  g_lt_one := fun _ _ => by norm_num
  X0 := 1
  X0_pos := one_pos

lemma Dtriv_S (z : ℝ) : Dtriv.S z = 1 := by
  unfold Donnee.S
  show ∑ m ∈ ({1} : Finset ℕ) with m.Coprime (Pz z), (if m = 1 then (1 : ℝ) else 0) = 1
  rw [filter_singleton, if_pos (Nat.coprime_one_left _)]; simp

lemma Dtriv_V (z : ℝ) : Dtriv.V z = 1 := by
  unfold Donnee.V; show ∏ p ∈ premiers z, (1 - (0 : ℝ)) = 1; simp

lemma Dtriv_r (d : ℕ) (hd : d ≠ 0) : Dtriv.r d = 0 := by
  unfold Donnee.r Donnee.Ad Donnee.gd
  show ∑ m ∈ ({1} : Finset ℕ) with d ∣ m, (if m = 1 then (1 : ℝ) else 0) -
    1 * ∏ p ∈ d.primeFactors, (0 : ℝ) = 0
  rw [filter_singleton]
  by_cases h1 : d = 1
  · subst h1; simp
  · have hd1 : ¬ d ∣ 1 := fun h => h1 (Nat.dvd_one.1 h)
    have hne : d.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Nat.primeFactors_eq_empty]; omega
    rw [if_neg hd1, prod_eq_zero_iff.2 ⟨hne.choose, hne.choose_spec, rfl⟩]; simp

lemma Dtriv_Rerr (z s : ℝ) : Dtriv.Rerr z s = 0 := by
  unfold Donnee.Rerr
  apply sum_eq_zero; intro d hd
  rw [Dtriv_r d (Nat.ne_of_gt (Nat.pos_of_mem_divisors (mem_filter.1 hd).1)), abs_zero]

/-- Non-vacuité de (Ω) : la donnée triviale la vérifie pour tout B₀ > 0 et tout z. -/
lemma Dtriv_Omega {B0 : ℝ} (hB0 : 0 < B0) (z : ℝ) : Dtriv.Omega 2 B0 z := by
  intro w y hw hwy _
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hly : Real.log w ≤ Real.log y := Real.log_le_log (by linarith) hwy
  have h1 : 0 ≤ Real.log (Real.log y / Real.log w) :=
    Real.log_nonneg (by rw [le_div_iff₀ hlw]; linarith)
  have h0 : ∑ p ∈ (premiers z).filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) ≤ y), Dtriv.ell p = 0 := by
    apply sum_eq_zero; intro p _
    show - Real.log (1 - (0 : ℝ)) = 0; simp
  rw [h0]; have := div_pos hB0 hlw; linarith

/-- Toute constante admissible vaut au moins 1 : la définition de F₂(2) n'est pas vide de sens. -/
lemma CribleMaj_ge_one {κ s Dc : ℝ} (h : CribleMaj κ s Dc) (hκ : 0 ≤ κ) : 1 ≤ Dc := by
  obtain ⟨C, z0, hC⟩ := h 1 one_pos
  have hΩ : Dtriv.Omega κ 1 (max z0 2) := by
    intro w y hw hwy _
    have hlw : 0 < Real.log w := Real.log_pos (by linarith)
    have hly : Real.log w ≤ Real.log y := Real.log_le_log (by linarith) hwy
    have h1 : 0 ≤ Real.log (Real.log y / Real.log w) :=
      Real.log_nonneg (by rw [le_div_iff₀ hlw]; linarith)
    have h0 : ∑ p ∈ (premiers (max z0 2)).filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) ≤ y),
        Dtriv.ell p = 0 := by
      apply sum_eq_zero; intro p _
      show - Real.log (1 - (0 : ℝ)) = 0; simp
    rw [h0]; have := div_pos one_pos hlw; have := mul_nonneg hκ h1; linarith
  have := hC (max z0 2) (le_max_left _ _) Dtriv hΩ
  rw [Dtriv_S, Dtriv_V, Dtriv_Rerr] at this
  have hX : Dtriv.X0 = 1 := rfl
  rw [hX] at this; linarith

/-- **Corollaire** : sous l'hypothèse duale du théorème A, F₂(2) ≤ (1 − c₂)·2e^{2γ}. -/
theorem F2_le {c₂ : ℝ} (hc1 : c₂ < 1) (hA : HypDual c₂) :
    Fsieve 2 2 ≤ (1 - c₂) * 2 * Real.exp (2 * eulerMascheroniConstant) := by
  have hbdd : BddBelow {Dc | CribleMaj 2 2 Dc} :=
    ⟨1, fun Dc h => CribleMaj_ge_one h (by norm_num)⟩
  apply le_of_forall_gt_imp_ge_of_dense
  intro Dc hDc
  exact csInf_le hbdd (theoreme_B hc1 hA hDc)

end CribleB
