import PhiV

/-!
# Assemblage générique du correcteur (PREUVE_DIM2 § 9)

P = c' · Σ_{v ∈ 𝒱} Φ_v, avec 𝒱 = {v₁ + v₂ : v₁ ∈ piAntidiag I 2, v₂ ∈ piAntidiag L n}.
-/

open Finset Harmonique PolyA Bonf PhiV

namespace Corr

open Classical

variable {K : ℕ}

/-- Les profils de 𝒱, indexés par paires. -/
noncomputable def Vp (IdxI IdxL : Finset (Fin K)) (n : ℕ) : Finset ((Fin K → ℕ) × (Fin K → ℕ)) :=
  piAntidiag IdxI 2 ×ˢ piAntidiag IdxL n

noncomputable def Psum (c' : ℝ) (J J' : ℕ) (IdxI IdxL : Finset (Fin K)) (n : ℕ) (Gp Gm R : Pol K) : Pol K :=
  c' • ∑ p ∈ Vp IdxI IdxL n, Phi J J' (p.1 + p.2) Gp Gm R

lemma mem_Vp {IdxI IdxL : Finset (Fin K)} {n : ℕ} {p : (Fin K → ℕ) × (Fin K → ℕ)} :
    p ∈ Vp IdxI IdxL n ↔ (∑ j ∈ IdxI, p.1 j = 2 ∧ ∀ j, j ∉ IdxI → p.1 j = 0) ∧
      (∑ j ∈ IdxL, p.2 j = n ∧ ∀ j, j ∉ IdxL → p.2 j = 0) := by
  unfold Vp; rw [mem_product, mem_piAntidiag, mem_piAntidiag]
  have h : ∀ (S : Finset (Fin K)) (f : Fin K → ℕ) (l : ℕ),
      (S.sum f = l ∧ ∀ i, f i ≠ 0 → i ∈ S) ↔ (∑ j ∈ S, f j = l ∧ ∀ j, j ∉ S → f j = 0) := by
    intro S f l; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => by by_contra h; exact hj (h2 j h)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => by by_contra h; exact hj (h2 j h)⟩
  rw [h, h]

section
variable (J J' : ℕ) (IdxI IdxL : Finset (Fin K)) (n : ℕ) (Gp Gm G R : Pol K)
  (hJ' : J' ≤ J) (hIJ : ∀ j ∈ IdxI, (j : ℕ) + 1 ≤ J) (hLJ : ∀ j ∈ IdxL, (j : ℕ) + 1 ≤ J)
  (hIL : Disjoint IdxI IdxL)
  (hGp : Supp Gp (Hau J)) (hGm : Supp Gm (Hau J)) (hR : Supp R (Hau J))
  (hGp0 : ∀ y, 0 ≤ ev Gp y) (hGm0 : ∀ y, 0 ≤ ev Gm y) (hR0 : ∀ y, 0 ≤ ev R y)
  (hG : ∀ y, ev Gp y - ev Gm y = ev G y) (hG1 : ∀ y, ev G y ≤ 1)
  (hloc : ∀ y y' : Fin K → ℕ, (∀ j : Fin K, J < (j : ℕ) + 1 → y j = y' j) → ev G y = ev G y' ∧ ev R y = ev R y')

include hIJ hLJ in
lemma v_haut {p : (Fin K → ℕ) × (Fin K → ℕ)} (hp : p ∈ Vp IdxI IdxL n) :
    ∀ j : Fin K, J < (j : ℕ) + 1 → (p.1 + p.2) j = 0 := by
  rw [mem_Vp] at hp; intro j hj
  simp only [Pi.add_apply]
  rw [hp.1.2 j (fun h => by have := hIJ j h; omega), hp.2.2 j (fun h => by have := hLJ j h; omega)]

lemma v_ne {p : (Fin K → ℕ) × (Fin K → ℕ)} (hp : p ∈ Vp IdxI IdxL n) : p.1 + p.2 ≠ 0 := by
  rw [mem_Vp] at hp; intro h
  have : ∑ j ∈ IdxI, p.1 j = 0 := sum_eq_zero (fun j _ => by
    have := congrFun h j; simp only [Pi.add_apply, Pi.zero_apply] at this; omega)
  omega

include hIL in
lemma Vp_inj {p q : (Fin K → ℕ) × (Fin K → ℕ)} (hp : p ∈ Vp IdxI IdxL n) (hq : q ∈ Vp IdxI IdxL n)
    (h : p.1 + p.2 = q.1 + q.2) : p = q := by
  rw [mem_Vp] at hp hq
  have e1 : p.1 = q.1 := by
    funext j; have := congrFun h j; simp only [Pi.add_apply] at this
    by_cases hj : j ∈ IdxI
    · have hL : j ∉ IdxL := disjoint_left.mp hIL hj
      rw [hp.2.2 j hL, hq.2.2 j hL] at this; omega
    · rw [hp.1.2 j hj, hq.1.2 j hj]
  have e2 : p.2 = q.2 := by
    funext j; have := congrFun h j; simp only [Pi.add_apply] at this; rw [e1] at this; omega
  exact Prod.ext e1 e2

/-- Poids (lemme 4.3(a)). -/
lemma Wt_Psum (c' : ℝ) (LG LR : ℕ) (hWGp : Wt Gp LG) (hWGm : Wt Gm LG) (hWR : Wt R LR)
    (hW : ∀ p ∈ Vp IdxI IdxL n, T (p.1 + p.2) + 68 * J + LG ≤ 2 * K ∧ T (p.1 + p.2) + 68 * J' + LR ≤ 2 * K) :
    Wt (Psum c' J J' IdxI IdxL n Gp Gm R) (2 * K) := by
  unfold Psum
  apply Wt_smul; apply Wt_sum; intro p hp
  obtain ⟨h1, h2⟩ := hW p hp
  set L := 2 * K - T (p.1 + p.2)
  have hin : Wt (mulD (Mm K J) Gp - mulD (Mp K J) Gm - mulD (Mp K J') R) L := by
    have m1 := (lemme_4_1 K J).2.2.1
    have p1 := (lemme_4_1 K J).2.1
    have p2 := (lemme_4_1 K J').2.1
    apply Wt_sub
    · apply Wt_sub
      · exact Wt_mono (Wt_mulD m1 hWGp) (by omega)
      · exact Wt_mono (Wt_mulD p1 hWGm) (by omega)
    · exact Wt_mono (Wt_mulD p2 hWR) (by omega)
  have := Wt_sh (p.1 + p.2) hin
  unfold Phi; exact Wt_mono this (by omega)

include hJ' hIJ hLJ hIL hGp hGm hR hGp0 hGm0 hR0 hG hG1 hloc in
/-- Positivité : P ≤ Q² dès que c' ≥ 0 et que Q² ≥ c' aux points où le correcteur est actif. -/
lemma ev_Psum_le (c' : ℝ) (hc' : 0 ≤ c') (Qf : (Fin K → ℕ) → ℝ)
    (hQ : ∀ x : Fin K → ℕ, (∀ j : Fin K, (j : ℕ) + 1 ≤ J → j ∉ IdxI → j ∉ IdxL → x j = 0) →
      ∑ j ∈ IdxI, x j = 2 → ∑ j ∈ IdxL, x j = n → 0 < ev G x - ev R x → c' ≤ Qf x ^ 2)
    (x : Fin K → ℕ) : ev (Psum c' J J' IdxI IdxL n Gp Gm R) x ≤ Qf x ^ 2 := by
  unfold Psum; rw [ev_smul, ev_sum]
  have h43 := fun p (hp : p ∈ Vp IdxI IdxL n) => lemme_4_3 J J' (p.1 + p.2) Gp Gm G R hJ'
    (v_haut J IdxI IdxL n hIJ hLJ hp) (v_ne IdxI IdxL n hp) hGp hGm hR hGp0 hGm0 hR0 hG hG1 hloc x
  have hsq : 0 ≤ Qf x ^ 2 := sq_nonneg _
  by_cases hex : ∃ p ∈ Vp IdxI IdxL n, ∀ j : Fin K, (j : ℕ) + 1 ≤ J → x j = (p.1 + p.2) j
  · obtain ⟨p, hp, hpx⟩ := hex
    have hrest : ∀ q ∈ Vp IdxI IdxL n, q ≠ p → ev (Phi J J' (q.1 + q.2) Gp Gm R) x ≤ 0 := by
      intro q hq hqp; apply (h43 q hq).1; intro hqx; apply hqp
      apply Vp_inj IdxI IdxL n hIL hq hp
      funext j
      by_cases hj : (j : ℕ) + 1 ≤ J
      · rw [← hqx j hj, hpx j hj]
      · push Not at hj
        rw [v_haut J IdxI IdxL n hIJ hLJ hq j hj, v_haut J IdxI IdxL n hIJ hLJ hp j hj]
    have hsum : ∑ q ∈ Vp IdxI IdxL n, ev (Phi J J' (q.1 + q.2) Gp Gm R) x ≤
        ev (Phi J J' (p.1 + p.2) Gp Gm R) x := by
      rw [← add_sum_erase _ _ hp]
      have : ∑ q ∈ (Vp IdxI IdxL n).erase p, ev (Phi J J' (q.1 + q.2) Gp Gm R) x ≤ 0 :=
        sum_nonpos (fun q hq => hrest q (mem_of_mem_erase hq) (ne_of_mem_erase hq))
      linarith
    rw [(h43 p hp).2.1 hpx] at hsum
    by_cases hpos : 0 < ev G x - ev R x
    · have hpm := mem_Vp.mp hp
      have hstruct : ∀ j : Fin K, (j : ℕ) + 1 ≤ J → j ∉ IdxI → j ∉ IdxL → x j = 0 := by
        intro j hj h1 h2; rw [hpx j hj]; simp only [Pi.add_apply]; rw [hpm.1.2 j h1, hpm.2.2 j h2]
      have hxI : ∑ j ∈ IdxI, x j = 2 := by
        rw [sum_congr rfl (fun j hj => hpx j (hIJ j hj))]; simp only [Pi.add_apply]
        rw [sum_add_distrib, hpm.1.1, sum_eq_zero (fun j hj => hpm.2.2 j (disjoint_left.mp hIL hj))]
        simp
      have hxL : ∑ j ∈ IdxL, x j = n := by
        rw [sum_congr rfl (fun j hj => hpx j (hLJ j hj))]; simp only [Pi.add_apply]
        rw [sum_add_distrib, hpm.2.1, sum_eq_zero (fun j hj => hpm.1.2 j (disjoint_right.mp hIL hj))]
        simp
      have hQx := hQ x hstruct hxI hxL hpos
      have hle1 : ev G x - ev R x ≤ 1 := by linarith [hG1 x, hR0 x]
      calc c' * ∑ q ∈ Vp IdxI IdxL n, ev (Phi J J' (q.1 + q.2) Gp Gm R) x
          ≤ c' * (ev G x - ev R x) := mul_le_mul_of_nonneg_left hsum hc'
        _ ≤ c' * 1 := mul_le_mul_of_nonneg_left hle1 hc'
        _ ≤ Qf x ^ 2 := by linarith
    · push Not at hpos
      have : c' * ∑ q ∈ Vp IdxI IdxL n, ev (Phi J J' (q.1 + q.2) Gp Gm R) x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc' (by linarith)
      linarith
  · push Not at hex
    have : ∑ q ∈ Vp IdxI IdxL n, ev (Phi J J' (q.1 + q.2) Gp Gm R) x ≤ 0 :=
      sum_nonpos (fun q hq => (h43 q hq).1 (by
        intro hall; obtain ⟨j, hj, hne⟩ := hex q hq; exact hne (hall j hj)))
    have : c' * ∑ q ∈ Vp IdxI IdxL n, ev (Phi J J' (q.1 + q.2) Gp Gm R) x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc' this
    linarith

include hJ' hIJ hLJ hIL hGp hGm hR hGp0 hGm0 hR0 hG hG1 hloc in
lemma ev_Psum_zero (c' : ℝ) : ev (Psum c' J J' IdxI IdxL n Gp Gm R) 0 = 0 := by
  unfold Psum; rw [ev_smul, ev_sum]
  rw [sum_eq_zero (fun p hp => (lemme_4_3 J J' (p.1 + p.2) Gp Gm G R hJ'
    (v_haut J IdxI IdxL n hIJ hLJ hp) (v_ne IdxI IdxL n hp) hGp hGm hR hGp0 hGm0 hR0 hG hG1 hloc 0).2.2.2)]
  simp

include hJ' hIL hGp hGm hR in
/-- Moyenne (lemme 5.1 sommé) : E P = c' · [crochet] · (λ_I²/2) · (λ_L^n/n!). -/
lemma E_Psum (c' : ℝ) :
    E 2 (Psum c' J J' IdxI IdxL n Gp Gm R) =
      c' * (E 2 (Mm K J) * E 2 Gp - E 2 (Mp K J) * E 2 Gm - E 2 (Mp K J') * E 2 R) *
        ((lamS 2 IdxI) ^ 2 / (2 : ℕ).factorial * ((lamS 2 IdxL) ^ n / n.factorial)) := by
  have hb : ∀ (S : Finset (Fin K)) (l : ℕ), ∑ v ∈ piAntidiag S l, b 2 v = (lamS 2 S) ^ l / l.factorial := by
    intro S l; have := E_cP 2 S l; unfold cP at this; rw [E_sum] at this
    simp_rw [E_single, one_mul] at this; exact this
  unfold Psum; rw [E_smul, E_sum]
  simp_rw [lemme_5_1 J J' _ Gp Gm R hJ' hGp hGm hR 2]
  rw [← sum_mul, ← hb, ← hb, sum_mul_sum, ← sum_product']
  unfold Vp
  have : ∀ p ∈ piAntidiag IdxI 2 ×ˢ piAntidiag IdxL n, b 2 (p.1 + p.2) = b 2 p.1 * b 2 p.2 := by
    intro p hp
    have hp' : p ∈ Vp IdxI IdxL n := hp
    rw [mem_Vp] at hp'
    apply b_add_disj; intro j
    by_cases hj : j ∈ IdxI
    · right; exact hp'.2.2 j (disjoint_left.mp hIL hj)
    · left; exact hp'.1.2 j hj
  rw [sum_congr rfl this]; ring

end

end Corr

#print axioms Corr.Wt_Psum
#print axioms Corr.ev_Psum_le
#print axioms Corr.ev_Psum_zero
#print axioms Corr.E_Psum
