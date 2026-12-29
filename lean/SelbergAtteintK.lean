import PontDualK
open Finset Real Harmonique PolyA SelbergMaj CribleB

/-! # Le crible de Selberg (forme harmonique Q²/B², plus Bonferroni sur les petits premiers)
atteint κ!·e^{κγ} = e^{κγ}Γ(κ+1) dans la convention de Li, pour tout κ entier ≥ 1
(sens « ≤ » de la constante de Selberg, toute dimension entière).

On applique `CribleBK.theoreme_B` avec c = 0 et P_K = Q²/B² : c'est le majorant de Selberg du
modèle harmonique, sans correcteur. Aucun fichier existant n'est modifié. -/

namespace CribleBK

/-- Q²/B² vérifie l'hypothèse duale avec c = 0, en dimension κ. -/
theorem hypDual_selberg (κ : ℕ) (hκ : 1 ≤ κ) : HypDual κ 0 := by
  refine ⟨1, fun K hK => ?_⟩
  set Bk : ℝ := ((K + κ).choose κ : ℝ) with hBk
  have hB : 0 < Bk := by rw [hBk]; exact_mod_cast Nat.choose_pos (by omega)
  refine ⟨(1 / Bk ^ 2) • Q2 κ K, Wt_smul _ (Wt_Q2 κ), ?_, ?_, ?_⟩
  · intro x; rw [ev_smul, ev_Q2]; positivity
  · rw [ev_smul, ev_Q2, Q_zero, cQ_zero, ← hBk]; field_simp
  · rw [E_smul, E_Q2 κ hκ]
    have hBdef : (B κ K : ℝ) = Bk := by unfold B; push_cast; rfl
    rw [hBdef, ← hBk]; field_simp; norm_num

/-- Tout D > κ!·e^{κγ} convient (convention de Li, dimension κ, niveau 2). -/
theorem selberg_atteint (κ : ℕ) (hκ : 1 ≤ κ) {Dc : ℝ}
    (hD : (κ.factorial : ℝ) * Real.exp ((κ : ℝ) * eulerMascheroniConstant) < Dc) :
    CribleMaj (κ : ℝ) 2 Dc :=
  theoreme_B κ hκ (c₂ := 0) (by norm_num) (hypDual_selberg κ hκ) (by simpa using hD)

/-- F_κ(2) ≤ κ!·e^{κγ} = e^{κγ}Γ(κ+1). -/
theorem Fsieve_le_selberg (κ : ℕ) (hκ : 1 ≤ κ) :
    Fsieve (κ : ℝ) 2 ≤ Real.exp ((κ : ℝ) * eulerMascheroniConstant) * Real.Gamma ((κ : ℝ) + 1) := by
  rw [Real.Gamma_nat_eq_factorial]
  have := F_le κ hκ (c₂ := 0) (by norm_num) (hypDual_selberg κ hκ)
  linarith

end CribleBK

#print axioms CribleBK.selberg_atteint
#print axioms CribleBK.Fsieve_le_selberg
