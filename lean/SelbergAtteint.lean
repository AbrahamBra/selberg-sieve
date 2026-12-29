import PontDual
open Finset Real Harmonique PolyA SelbergMaj

/-! # Le crible de Selberg (forme harmonique Q²/B², plus Bonferroni sur les petits premiers)
atteint 2e^{2γ} dans la convention de Li (sens « ≤ » de la constante de Selberg).

On applique le théorème B (fichier Limite, inchangé) avec c₂ = 0 et P_K = Q²/B² :
c'est le majorant de Selberg du modèle harmonique, sans correcteur. Aucun fichier existant
n'est modifié. -/

namespace CribleB

/-- Q²/B² vérifie l'hypothèse duale avec c₂ = 0 : poids ≤ 2K, positif, valeur 1 en 0, B·π = 1. -/
theorem hypDual_selberg : HypDual 0 := by
  refine ⟨1, fun K hK => ?_⟩
  set Bk : ℝ := ((K + 2).choose 2 : ℝ) with hBk
  have hB : 0 < Bk := by rw [hBk]; exact_mod_cast Nat.choose_pos (by omega)
  refine ⟨(1 / Bk ^ 2) • Q2 K, Wt_smul _ Wt_Q2, ?_, ?_, ?_⟩
  · intro x; rw [ev_smul, ev_Q2]; positivity
  · rw [ev_smul, ev_Q2, Q_zero, cQ_zero, ← hBk]; field_simp
  · rw [E_smul, E_Q2]
    have hBdef : (B 2 K : ℝ) = Bk := by unfold B; push_cast; rfl
    rw [hBdef, ← hBk]; field_simp; norm_num

/-- Tout D > 2e^{2γ} convient (convention de Li, κ = 2, niveau 2) : la constante de Selberg
est atteinte par un crible admissible au sens de Li (coefficients des restes bornés). -/
theorem selberg_atteint {Dc : ℝ} (hD : 2 * Real.exp (2 * eulerMascheroniConstant) < Dc) :
    CribleMaj 2 2 Dc :=
  theoreme_B (c₂ := 0) (by norm_num) hypDual_selberg (by simpa using hD)

/-- F₂(2) ≤ 2e^{2γ}. -/
theorem Fsieve_le_selberg : Fsieve 2 2 ≤ 2 * Real.exp (2 * eulerMascheroniConstant) := by
  simpa using F2_le (c₂ := 0) (by norm_num) hypDual_selberg

end CribleB

#print axioms CribleB.selberg_atteint
#print axioms CribleB.Fsieve_le_selberg
