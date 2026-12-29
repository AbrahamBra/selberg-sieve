import PhiV
import Corr

/-!
# Correcteur Φ_v et assemblage, dimension k, pour une famille de masques abstraite
(les masques de PREUVE_DIM2 § 4.1 ou leur version s = 100k satisfont la structure `MaskFam`).
-/

open Finset Harmonique PolyA Bonf Real

namespace CorrK

open Classical

variable {K : ℕ}

/-- Famille de masques : encadrement du vide, valeur 1 sur préfixe vide, poids ≤ b·L0, supports,
moyennes (κ, z ≤ zmax). -/
structure MaskFam (K : ℕ) (κ zmax : ℝ) (bw : ℕ) where
  Mp : ℕ → Pol K
  Mm : ℕ → Pol K
  pt : ∀ (L0 : ℕ) (x : Fin K → ℕ),
    ev (Mm L0) x ≤ (if ∀ j : Fin K, (j : ℕ) + 1 ≤ L0 → x j = 0 then 1 else 0) ∧
    (if ∀ j : Fin K, (j : ℕ) + 1 ≤ L0 → x j = 0 then (1 : ℝ) else 0) ≤ ev (Mp L0) x ∧
    0 ≤ ev (Mp L0) x
  un : ∀ (L0 : ℕ) (x : Fin K → ℕ), (∀ j : Fin K, (j : ℕ) + 1 ≤ L0 → x j = 0) →
    ev (Mp L0) x = 1 ∧ ev (Mm L0) x = 1
  wp : ∀ L0, Wt (Mp L0) (bw * L0)
  wm : ∀ L0, Wt (Mm L0) (bw * L0)
  sp : ∀ L0, Supp (Mp L0) {j | (j : ℕ) + 1 ≤ L0}
  sm : ∀ L0, Supp (Mm L0) {j | (j : ℕ) + 1 ≤ L0}
  zb : ∀ L0, ∃ z : ℝ, 0 ≤ z ∧ z ≤ zmax ∧
    (let H := ∑ j ∈ univ.filter (fun j : Fin K => (j : ℕ) + 1 ≤ L0), κ / ((j : ℕ) + 1 : ℝ)
     1 ≤ exp H * E κ (Mp L0) ∧ exp H * E κ (Mp L0) ≤ exp z ∧ 1 - z * exp z ≤ exp H * E κ (Mm L0))

open PhiV (Pre Hau Hau_eq A_v_eq_one)

section
variable {κ zmax : ℝ} {bw : ℕ} (F : MaskFam K κ zmax bw)


noncomputable def Phi (J J' : ℕ) (v : Fin K → ℕ) (Gp Gm R : Pol K) : Pol K :=
  sh v (mulD (F.Mm J) Gp - mulD (F.Mp J) Gm - mulD (F.Mp J') R)

lemma ev_inner (J J' : ℕ) (Gp Gm R : Pol K) (hJ' : J' ≤ J)
    (hGp : Supp Gp (Hau J)) (hGm : Supp Gm (Hau J)) (hR : Supp R (Hau J)) (y : Fin K → ℕ) :
    ev (mulD (F.Mm J) Gp - mulD (F.Mp J) Gm - mulD (F.Mp J') R) y =
      ev (F.Mm J) y * ev Gp y - ev (F.Mp J) y * ev Gm y - ev (F.Mp J') y * ev R y := by
  have h1 := F.sp J
  have h2 := F.sm J
  have h3 := F.sp J'
  have hH : ∀ P : Pol K, Supp P (Hau J) → Supp P (Pre J)ᶜ := fun P hP => by rw [Hau_eq]; exact hP
  have hH' : ∀ P : Pol K, Supp P (Hau J) → Supp P (Pre J')ᶜ := fun P hP =>
    Supp_mono hP (fun j hj => by simp only [Hau, Pre, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hj ⊢; omega)
  rw [ev_sub, ev_sub, ev_mulD _ _ _ h2 (hH _ hGp), ev_mulD _ _ _ h1 (hH _ hGm),
    ev_mulD _ _ _ h3 (hH' _ hR)]

/-- LEMME 5.1 : π(Φ_v) = b_v [π(U⁻_J)π(G₊) − π(U⁺_J)π(G₋) − π(U⁺_{J'})π(R)]. -/
theorem lemme_5_1 (J J' : ℕ) (v : Fin K → ℕ) (Gp Gm R : Pol K) (hJ' : J' ≤ J)
    (hGp : Supp Gp (Hau J)) (hGm : Supp Gm (Hau J)) (hR : Supp R (Hau J)) (κ : ℝ) :
    E κ (Phi F J J' v Gp Gm R) =
      b κ v * (E κ (F.Mm J) * E κ Gp - E κ (F.Mp J) * E κ Gm - E κ (F.Mp J') * E κ R) := by
  have h1 := F.sp J
  have h2 := F.sm J
  have h3 := F.sp J'
  have hH : ∀ P : Pol K, Supp P (Hau J) → Supp P (Pre J)ᶜ := fun P hP => by rw [Hau_eq]; exact hP
  have hH' : ∀ P : Pol K, Supp P (Hau J) → Supp P (Pre J')ᶜ := fun P hP =>
    Supp_mono hP (fun j hj => by simp only [Hau, Pre, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hj ⊢; omega)
  unfold Phi
  rw [E_sh, E_sub, E_sub, E_mulD _ _ _ _ h2 (hH _ hGp), E_mulD _ _ _ _ h1 (hH _ hGm),
    E_mulD _ _ _ _ h3 (hH' _ hR)]
  all_goals rfl

/-- LEMME 4.3 (b), (c), (d). Hypothèses : G₊, G₋, R ≥ 0 et G₊ − G₋ = G ≤ 1 aux points entiers ;
G, R ne regardent que les coordonnées > J. -/
theorem lemme_4_3 (J J' : ℕ) (v : Fin K → ℕ) (Gp Gm G R : Pol K)
    (hJ' : J' ≤ J) (hv : ∀ j : Fin K, J < (j : ℕ) + 1 → v j = 0) (hv0 : v ≠ 0)
    (hGp : Supp Gp (Hau J)) (hGm : Supp Gm (Hau J)) (hR : Supp R (Hau J))
    (hGp0 : ∀ y, 0 ≤ ev Gp y) (hGm0 : ∀ y, 0 ≤ ev Gm y) (hR0 : ∀ y, 0 ≤ ev R y)
    (hG : ∀ y, ev Gp y - ev Gm y = ev G y) (hG1 : ∀ y, ev G y ≤ 1)
    (hloc : ∀ y y' : Fin K → ℕ, (∀ j : Fin K, J < (j : ℕ) + 1 → y j = y' j) → ev G y = ev G y' ∧ ev R y = ev R y')
    (x : Fin K → ℕ) :
    (¬ (∀ j : Fin K, (j : ℕ) + 1 ≤ J → x j = v j) → ev (Phi F J J' v Gp Gm R) x ≤ 0) ∧
    ((∀ j : Fin K, (j : ℕ) + 1 ≤ J → x j = v j) → ev (Phi F J J' v Gp Gm R) x = ev G x - ev R x) ∧
    ev (Phi F J J' v Gp Gm R) x ≤ (if ∀ j : Fin K, (j : ℕ) + 1 ≤ J → x j = v j then 1 else 0) ∧
    ev (Phi F J J' v Gp Gm R) 0 = 0 := by
  have hin := ev_inner F J J' Gp Gm R hJ' hGp hGm hR
  have hpt := fun y => F.pt J y
  have hpt' := fun y => F.pt J' y
  have hneg : ¬ (∀ j : Fin K, (j : ℕ) + 1 ≤ J → x j = v j) → ev (Phi F J J' v Gp Gm R) x ≤ 0 := by
    intro hne
    unfold Phi; rw [ev_sh]
    split_ifs with hvx
    · rw [hin]
      have hpre : ¬ ∀ j : Fin K, (j : ℕ) + 1 ≤ J → (x - v) j = 0 := by
        intro h; apply hne; intro j hj; have h0 := h j hj; simp only [Pi.sub_apply] at h0
        exact le_antisymm (Nat.sub_eq_zero_iff_le.mp h0) (hvx j)
      have h1 := (hpt (x - v)).1; rw [if_neg hpre] at h1
      have h2 := (hpt (x - v)).2.2
      have h3 := (hpt' (x - v)).2.2
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      nlinarith [hGp0 (x - v), hGm0 (x - v), hR0 (x - v), mul_nonneg h2 (hGm0 (x - v)),
        mul_nonneg h3 (hR0 (x - v)), mul_nonpos_of_nonpos_of_nonneg h1 (hGp0 (x - v))]
    · rfl
  have hpos : (∀ j : Fin K, (j : ℕ) + 1 ≤ J → x j = v j) → ev (Phi F J J' v Gp Gm R) x = ev G x - ev R x := by
    intro he
    have hvx : v ≤ x := by
      intro j; by_cases h : (j : ℕ) + 1 ≤ J
      · rw [he j h]
      · rw [hv j (by omega)]; exact Nat.zero_le _
    have hz : ∀ j : Fin K, (j : ℕ) + 1 ≤ J → (x - v) j = 0 := by
      intro j hj; simp only [Pi.sub_apply]; rw [he j hj]; simp
    have hz' : ∀ j : Fin K, (j : ℕ) + 1 ≤ J' → (x - v) j = 0 := fun j hj => hz j (by omega)
    unfold Phi; rw [ev_sh, if_pos hvx, hin, (F.un J _ hz).1, (F.un J _ hz).2,
      (F.un J' _ hz').1, A_v_eq_one J v hv x he]
    have hl : ∀ j : Fin K, J < (j : ℕ) + 1 → (x - v) j = x j := by
      intro j hj; simp only [Pi.sub_apply]; rw [hv j hj]; simp
    rw [(hloc (x - v) x hl).2, ← (hloc (x - v) x hl).1, ← hG]; push_cast; ring
  refine ⟨hneg, hpos, ?_, ?_⟩
  · split_ifs with h
    · rw [hpos h]; linarith [hG1 x, hR0 x]
    · exact hneg h
  · unfold Phi; rw [ev_sh]; split_ifs with h
    · exfalso; apply hv0; funext j; have := h j; simp at this; exact this
    · rfl


/-- Les profils de 𝒱, indexés par paires. -/
noncomputable def Vp (k : ℕ) (IdxI IdxL : Finset (Fin K)) (n : ℕ) : Finset ((Fin K → ℕ) × (Fin K → ℕ)) :=
  piAntidiag IdxI k ×ˢ piAntidiag IdxL n

noncomputable def Psum (k : ℕ) (c' : ℝ) (J J' : ℕ) (IdxI IdxL : Finset (Fin K)) (n : ℕ) (Gp Gm R : Pol K) : Pol K :=
  c' • ∑ p ∈ Vp k IdxI IdxL n, Phi F J J' (p.1 + p.2) Gp Gm R

lemma mem_Vp {k : ℕ} {IdxI IdxL : Finset (Fin K)} {n : ℕ} {p : (Fin K → ℕ) × (Fin K → ℕ)} :
    p ∈ Vp k IdxI IdxL n ↔ (∑ j ∈ IdxI, p.1 j = k ∧ ∀ j, j ∉ IdxI → p.1 j = 0) ∧
      (∑ j ∈ IdxL, p.2 j = n ∧ ∀ j, j ∉ IdxL → p.2 j = 0) := by
  unfold Vp; rw [mem_product, mem_piAntidiag, mem_piAntidiag]
  have h : ∀ (S : Finset (Fin K)) (f : Fin K → ℕ) (l : ℕ),
      (S.sum f = l ∧ ∀ i, f i ≠ 0 → i ∈ S) ↔ (∑ j ∈ S, f j = l ∧ ∀ j, j ∉ S → f j = 0) := by
    intro S f l; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => by by_contra h; exact hj (h2 j h)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun j hj => by by_contra h; exact hj (h2 j h)⟩
  rw [h, h]

variable (J J' k : ℕ) (IdxI IdxL : Finset (Fin K)) (n : ℕ) (Gp Gm G R : Pol K)
  (hJ' : J' ≤ J) (hIJ : ∀ j ∈ IdxI, (j : ℕ) + 1 ≤ J) (hLJ : ∀ j ∈ IdxL, (j : ℕ) + 1 ≤ J)
  (hIL : Disjoint IdxI IdxL)
  (hGp : Supp Gp (Hau J)) (hGm : Supp Gm (Hau J)) (hR : Supp R (Hau J))
  (hGp0 : ∀ y, 0 ≤ ev Gp y) (hGm0 : ∀ y, 0 ≤ ev Gm y) (hR0 : ∀ y, 0 ≤ ev R y)
  (hG : ∀ y, ev Gp y - ev Gm y = ev G y) (hG1 : ∀ y, ev G y ≤ 1)
  (hloc : ∀ y y' : Fin K → ℕ, (∀ j : Fin K, J < (j : ℕ) + 1 → y j = y' j) → ev G y = ev G y' ∧ ev R y = ev R y')

include hIJ hLJ in
lemma v_haut {p : (Fin K → ℕ) × (Fin K → ℕ)} (hp : p ∈ Vp k IdxI IdxL n) :
    ∀ j : Fin K, J < (j : ℕ) + 1 → (p.1 + p.2) j = 0 := by
  rw [mem_Vp] at hp; intro j hj
  simp only [Pi.add_apply]
  rw [hp.1.2 j (fun h => by have := hIJ j h; omega), hp.2.2 j (fun h => by have := hLJ j h; omega)]

lemma v_ne (hk1 : 1 ≤ k) {p : (Fin K → ℕ) × (Fin K → ℕ)} (hp : p ∈ Vp k IdxI IdxL n) : p.1 + p.2 ≠ 0 := by
  rw [mem_Vp] at hp; intro h
  have : ∑ j ∈ IdxI, p.1 j = 0 := sum_eq_zero (fun j _ => by
    have := congrFun h j; simp only [Pi.add_apply, Pi.zero_apply] at this; omega)
  omega

include hIL in
lemma Vp_inj {p q : (Fin K → ℕ) × (Fin K → ℕ)} (hp : p ∈ Vp k IdxI IdxL n) (hq : q ∈ Vp k IdxI IdxL n)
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
    (hW : ∀ p ∈ Vp k IdxI IdxL n, T (p.1 + p.2) + bw * J + LG ≤ 2 * K ∧ T (p.1 + p.2) + bw * J' + LR ≤ 2 * K) :
    Wt (Psum F k c' J J' IdxI IdxL n Gp Gm R) (2 * K) := by
  unfold Psum
  apply Wt_smul; apply Wt_sum; intro p hp
  obtain ⟨h1, h2⟩ := hW p hp
  set L := 2 * K - T (p.1 + p.2)
  have hin : Wt (mulD (F.Mm J) Gp - mulD (F.Mp J) Gm - mulD (F.Mp J') R) L := by
    have m1 := F.wm J
    have p1 := F.wp J
    have p2 := F.wp J'
    apply Wt_sub
    · apply Wt_sub
      · exact Wt_mono (Wt_mulD m1 hWGp) (by omega)
      · exact Wt_mono (Wt_mulD p1 hWGm) (by omega)
    · exact Wt_mono (Wt_mulD p2 hWR) (by omega)
  have := Wt_sh (p.1 + p.2) hin
  unfold Phi; exact Wt_mono this (by omega)

include hJ' hIJ hLJ hIL hGp hGm hR hGp0 hGm0 hR0 hG hG1 hloc in
/-- Positivité : P ≤ Q² dès que c' ≥ 0 et que Q² ≥ c' aux points où le correcteur est actif. -/
lemma ev_Psum_le (hk1 : 1 ≤ k) (c' : ℝ) (hc' : 0 ≤ c') (Qf : (Fin K → ℕ) → ℝ)
    (hQ : ∀ x : Fin K → ℕ, (∀ j : Fin K, (j : ℕ) + 1 ≤ J → j ∉ IdxI → j ∉ IdxL → x j = 0) →
      ∑ j ∈ IdxI, x j = k → ∑ j ∈ IdxL, x j = n → 0 < ev G x - ev R x → c' ≤ Qf x ^ 2)
    (x : Fin K → ℕ) : ev (Psum F k c' J J' IdxI IdxL n Gp Gm R) x ≤ Qf x ^ 2 := by
  unfold Psum; rw [ev_smul, ev_sum]
  have h43 := fun p (hp : p ∈ Vp k IdxI IdxL n) => lemme_4_3 F J J' (p.1 + p.2) Gp Gm G R hJ'
    (v_haut J k IdxI IdxL n hIJ hLJ hp) (v_ne k IdxI IdxL n hk1 hp) hGp hGm hR hGp0 hGm0 hR0 hG hG1 hloc x
  have hsq : 0 ≤ Qf x ^ 2 := sq_nonneg _
  by_cases hex : ∃ p ∈ Vp k IdxI IdxL n, ∀ j : Fin K, (j : ℕ) + 1 ≤ J → x j = (p.1 + p.2) j
  · obtain ⟨p, hp, hpx⟩ := hex
    have hrest : ∀ q ∈ Vp k IdxI IdxL n, q ≠ p → ev (Phi F J J' (q.1 + q.2) Gp Gm R) x ≤ 0 := by
      intro q hq hqp; apply (h43 q hq).1; intro hqx; apply hqp
      apply Vp_inj k IdxI IdxL n hIL hq hp
      funext j
      by_cases hj : (j : ℕ) + 1 ≤ J
      · rw [← hqx j hj, hpx j hj]
      · push Not at hj
        rw [v_haut J k IdxI IdxL n hIJ hLJ hq j hj, v_haut J k IdxI IdxL n hIJ hLJ hp j hj]
    have hsum : ∑ q ∈ Vp k IdxI IdxL n, ev (Phi F J J' (q.1 + q.2) Gp Gm R) x ≤
        ev (Phi F J J' (p.1 + p.2) Gp Gm R) x := by
      rw [← add_sum_erase _ _ hp]
      have : ∑ q ∈ (Vp k IdxI IdxL n).erase p, ev (Phi F J J' (q.1 + q.2) Gp Gm R) x ≤ 0 :=
        sum_nonpos (fun q hq => hrest q (mem_of_mem_erase hq) (ne_of_mem_erase hq))
      linarith
    rw [(h43 p hp).2.1 hpx] at hsum
    by_cases hpos : 0 < ev G x - ev R x
    · have hpm := mem_Vp.mp hp
      have hstruct : ∀ j : Fin K, (j : ℕ) + 1 ≤ J → j ∉ IdxI → j ∉ IdxL → x j = 0 := by
        intro j hj h1 h2; rw [hpx j hj]; simp only [Pi.add_apply]; rw [hpm.1.2 j h1, hpm.2.2 j h2]
      have hxI : ∑ j ∈ IdxI, x j = k := by
        rw [sum_congr rfl (fun j hj => hpx j (hIJ j hj))]; simp only [Pi.add_apply]
        rw [sum_add_distrib, hpm.1.1, sum_eq_zero (fun j hj => hpm.2.2 j (disjoint_left.mp hIL hj))]
        simp
      have hxL : ∑ j ∈ IdxL, x j = n := by
        rw [sum_congr rfl (fun j hj => hpx j (hLJ j hj))]; simp only [Pi.add_apply]
        rw [sum_add_distrib, hpm.2.1, sum_eq_zero (fun j hj => hpm.1.2 j (disjoint_right.mp hIL hj))]
        simp
      have hQx := hQ x hstruct hxI hxL hpos
      have hle1 : ev G x - ev R x ≤ 1 := by linarith [hG1 x, hR0 x]
      calc c' * ∑ q ∈ Vp k IdxI IdxL n, ev (Phi F J J' (q.1 + q.2) Gp Gm R) x
          ≤ c' * (ev G x - ev R x) := mul_le_mul_of_nonneg_left hsum hc'
        _ ≤ c' * 1 := mul_le_mul_of_nonneg_left hle1 hc'
        _ ≤ Qf x ^ 2 := by linarith
    · push Not at hpos
      have : c' * ∑ q ∈ Vp k IdxI IdxL n, ev (Phi F J J' (q.1 + q.2) Gp Gm R) x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc' (by linarith)
      linarith
  · push Not at hex
    have : ∑ q ∈ Vp k IdxI IdxL n, ev (Phi F J J' (q.1 + q.2) Gp Gm R) x ≤ 0 :=
      sum_nonpos (fun q hq => (h43 q hq).1 (by
        intro hall; obtain ⟨j, hj, hne⟩ := hex q hq; exact hne (hall j hj)))
    have : c' * ∑ q ∈ Vp k IdxI IdxL n, ev (Phi F J J' (q.1 + q.2) Gp Gm R) x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc' this
    linarith

include hJ' hIJ hLJ hGp hGm hR hGp0 hGm0 hR0 hG hG1 hloc in
lemma ev_Psum_zero (hk1 : 1 ≤ k) (c' : ℝ) : ev (Psum F k c' J J' IdxI IdxL n Gp Gm R) 0 = 0 := by
  unfold Psum; rw [ev_smul, ev_sum]
  rw [sum_eq_zero (fun p hp => (lemme_4_3 F J J' (p.1 + p.2) Gp Gm G R hJ'
    (v_haut J k IdxI IdxL n hIJ hLJ hp) (v_ne k IdxI IdxL n hk1 hp) hGp hGm hR hGp0 hGm0 hR0 hG hG1 hloc 0).2.2.2)]
  simp

include hJ' hIL hGp hGm hR in
/-- Moyenne (lemme 5.1 sommé) : E P = c' · [crochet] · (λ_I²/2) · (λ_L^n/n!). -/
lemma E_Psum (c' : ℝ) :
    E κ (Psum F k c' J J' IdxI IdxL n Gp Gm R) =
      c' * (E κ (F.Mm J) * E κ Gp - E κ (F.Mp J) * E κ Gm - E κ (F.Mp J') * E κ R) *
        ((lamS κ IdxI) ^ k / k.factorial * ((lamS κ IdxL) ^ n / n.factorial)) := by
  have hb : ∀ (S : Finset (Fin K)) (l : ℕ), ∑ v ∈ piAntidiag S l, b κ v = (lamS κ S) ^ l / l.factorial := by
    intro S l; have := E_cP κ S l; unfold cP at this; rw [E_sum] at this
    simp_rw [E_single, one_mul] at this; exact this
  unfold Psum; rw [E_smul, E_sum]
  simp_rw [lemme_5_1 F J J' _ Gp Gm R hJ' hGp hGm hR κ]
  rw [← sum_mul, ← hb, ← hb, sum_mul_sum, ← sum_product']
  unfold Vp
  have : ∀ p ∈ piAntidiag IdxI k ×ˢ piAntidiag IdxL n, b κ (p.1 + p.2) = b κ p.1 * b κ p.2 := by
    intro p hp
    have hp' : p ∈ Vp k IdxI IdxL n := hp
    rw [mem_Vp] at hp'
    apply b_add_disj; intro j
    by_cases hj : j ∈ IdxI
    · right; exact hp'.2.2 j (disjoint_left.mp hIL hj)
    · left; exact hp'.1.2 j hj
  rw [sum_congr rfl this]; ring

end


end CorrK

#print axioms CorrK.lemme_4_3
#print axioms CorrK.Wt_Psum
#print axioms CorrK.ev_Psum_le
#print axioms CorrK.ev_Psum_zero
#print axioms CorrK.E_Psum
