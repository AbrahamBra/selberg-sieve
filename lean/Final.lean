import Sel

/-! # Assemblage à K fixé (PREUVE_DIM2 § 9) : le correcteur P = c'·Σ_v Φ_v -/

open Finset Real Harmonique PolyA Bonf LinA Selecteur Pont2 PhiV Corr Sel

namespace Final

open Classical

variable {K : ℕ}

noncomputable def IdxI (X : ℝ) (m : ℕ) : Finset (Fin K) :=
  univ.filter (fun j : Fin K => X / ((m : ℝ) + 1) ^ 2 ≤ ((j : ℕ) : ℝ) + 1 ∧ ((j : ℕ) : ℝ) + 1 ≤ 2 * X / ((m : ℝ) + 1) ^ 2)
noncomputable def IdxL (X a : ℝ) (m : ℕ) : Finset (Fin K) :=
  univ.filter (fun j : Fin K => (1 - 2 * a) * X / ((m : ℝ) + 1) ≤ ((j : ℕ) : ℝ) + 1 ∧
    ((j : ℕ) : ℝ) + 1 ≤ (1 - 2 * a) * X / ((m : ℝ) + 1) + X / ((m : ℝ) + 1) ^ 3)

/-- Le correcteur à K fixé. -/
noncomputable def Pcorr (m M r J J' : ℕ) (a X ρ α : ℝ) : Pol K :=
  Psum ((X / ((m : ℝ) + 1) ^ 2) ^ 4) J J' (IdxI X m) (IdxL X a m) (m + 1)
    (Gp' J X ρ r) (Gm' J X ρ r) (Penal.R (Ys J) X a α m M)

lemma Ys_coe (J : ℕ) : ((Ys (K := K) J : Finset (Fin K)) : Set (Fin K)) = Hau J := by
  ext j; simp [Ys, Hau]

lemma E_R_nonneg (S : Finset (Fin K)) (X a α : ℝ) (m M : ℕ) : 0 ≤ E 2 (Penal.R S X a α m M) := by
  have hb : ∀ w : Fin K → ℕ, 0 ≤ b 2 w := fun w => by unfold b; positivity
  unfold Penal.R Penal.R1 Penal.R2 Penal.R4
  rw [E_add, E_add, E_add, E_smul, Penal.E_count, Penal.E_count, Penal.E_count, Penal.E_R3]
  have h1 := sum_nonneg (fun u (_ : u ∈ (Densite.Pf S K).filter (Penal.vis X a)) => hb u)
  have h2 := sum_nonneg (fun u (_ : u ∈ (Densite.Pf S K).filter (Penal.c2 X a α m)) => hb u)
  have h4 := sum_nonneg (fun u (_ : u ∈ (Densite.Pf S K).filter (Penal.c4 X a α m M)) => hb u)
  have h3 := sum_nonneg (fun y (_ : y ∈ Penal.I3 S X a m) => mul_nonneg (mul_nonneg (hb y.1) (hb y.2.1)) (hb y.2.2.1))
  have : 0 ≤ 1 / (M : ℝ) := by positivity
  nlinarith

lemma T_v_le (X a : ℝ) (m : ℕ) (hX : 0 < X) (p : (Fin K → ℕ) × (Fin K → ℕ))
    (hp : p ∈ Vp (IdxI (K := K) X m) (IdxL (K := K) X a m) (m + 1)) :
    (T (p.1 + p.2) : ℝ) ≤ (1 - 2 * a + 5 / ((m : ℝ) + 1) ^ 2) * X := by
  rw [mem_Vp] at hp
  obtain ⟨⟨h1s, h1z⟩, ⟨h2s, h2z⟩⟩ := hp
  set N : ℝ := (m : ℝ) + 1
  have hN : 0 < N := by positivity
  unfold T; push_cast
  simp only [Pi.add_apply, Nat.cast_add, mul_add, sum_add_distrib]
  have e1 : ∑ j : Fin K, (((j : ℕ) : ℝ) + 1) * (p.1 j : ℝ) = ∑ j ∈ IdxI (K := K) X m, (((j : ℕ) : ℝ) + 1) * (p.1 j : ℝ) := by
    rw [← sum_subset (subset_univ _)]; intro j _ hj; rw [h1z j hj]; simp
  have e2 : ∑ j : Fin K, (((j : ℕ) : ℝ) + 1) * (p.2 j : ℝ) = ∑ j ∈ IdxL (K := K) X a m, (((j : ℕ) : ℝ) + 1) * (p.2 j : ℝ) := by
    rw [← sum_subset (subset_univ _)]; intro j _ hj; rw [h2z j hj]; simp
  rw [e1, e2]
  have b1 : ∑ j ∈ IdxI (K := K) X m, (((j : ℕ) : ℝ) + 1) * (p.1 j : ℝ) ≤ ∑ j ∈ IdxI (K := K) X m, 2 * X / N ^ 2 * (p.1 j : ℝ) := by
    apply sum_le_sum; intro j hj; simp only [IdxI, mem_filter] at hj
    exact mul_le_mul_of_nonneg_right hj.2.2 (by positivity)
  have b2 : ∑ j ∈ IdxL (K := K) X a m, (((j : ℕ) : ℝ) + 1) * (p.2 j : ℝ) ≤
      ∑ j ∈ IdxL (K := K) X a m, ((1 - 2 * a) * X / N + X / N ^ 3) * (p.2 j : ℝ) := by
    apply sum_le_sum; intro j hj; simp only [IdxL, mem_filter] at hj
    exact mul_le_mul_of_nonneg_right hj.2.2 (by positivity)
  rw [← mul_sum] at b1 b2
  have s1 : ∑ j ∈ IdxI (K := K) X m, (p.1 j : ℝ) = 2 := by exact_mod_cast h1s
  have s2 : ∑ j ∈ IdxL (K := K) X a m, (p.2 j : ℝ) = N := by
    have : ((∑ j ∈ IdxL (K := K) X a m, p.2 j : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by rw [h2s]
    push_cast at this; exact this
  rw [s1] at b1; rw [s2] at b2
  have : ((1 - 2 * a) * X / N + X / N ^ 3) * N = (1 - 2 * a) * X + X / N ^ 2 := by field_simp
  have : 2 * X / N ^ 2 * 2 + ((1 - 2 * a) * X + X / N ^ 2) = (1 - 2 * a + 5 / N ^ 2) * X := by field_simp; ring
  linarith

set_option maxHeartbeats 2000000 in
/-- **Assemblage à K fixé.** Toutes les conditions de PREUVE_DIM2 (§ 3 et §§ 4–9) en hypothèses. -/
theorem corr_K (m M r J J' : ℕ) (a X ρ η α Λ0 ERb : ℝ)
    -- structure
    (hm : Even m) (hX : 0 < X) (ha0 : 0 < a) (hK : (K : ℝ) = (1 - a) * X)
    (ha : 5 / ((m : ℝ) + 1) ^ 2 ≤ a) (ha2 : 2 * a ≤ 1)
    (hIJ : 2 * X / ((m : ℝ) + 1) ^ 2 ≤ J)
    (hLJ : (1 - 2 * a) * X / ((m : ℝ) + 1) + X / ((m : ℝ) + 1) ^ 3 ≤ J)
    (hIL : 2 * X / ((m : ℝ) + 1) ^ 2 < (1 - 2 * a) * X / ((m : ℝ) + 1))
    (hM0 : 0 < M) (hα : 1 / (2 * ((m : ℝ) + 1)) ≤ α) (hη0 : 0 < η) (hJη : η * X ≤ J + 1)
    (hJη' : (J : ℝ) ≤ η * X)
    (haρ : a ≤ ρ / 5) (hnρ : 1 / ((m : ℝ) + 1) ≤ ρ / 10)
    (haη : 1 / ((m : ℝ) + 1) + a ≤ η) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 10 ^ 12)
    (hr12 : (10 : ℝ) ^ 12 ≤ r) (hr : 3 / ρ ≤ r) (hrC : 200 * ((10 : ℝ) ^ 12 + 1) ≤ 3 / 100 * r)
    -- masques
    (hJ'1 : 1 ≤ J') (hJJ' : 272 * J' ≤ J) (hJJ'2 : J ≤ 544 * J') (hJK : J ≤ K)
    -- poids
    (hWG : (1 - 2 * a + 5 / ((m : ℝ) + 1) ^ 2) * X + 68 * J + r * ((1 / 2 - 199 * ρ / 100) / r * X) +
      (1 / 2 + ρ) * X ≤ 2 * K)
    (hWR : (1 - 2 * a + 5 / ((m : ℝ) + 1) ^ 2) * X + 68 * J' ≤ K)
    -- marge
    (hX15 : 10 ^ 15 ≤ X) (hJ100 : (J : ℝ) < X / 100) (hK6 : 6 / 10 * X ≤ K)
    (hlog : 2 * log (X / (2 * J)) ≤ 102)
    -- second marquage, pénalités
    (hΛ0 : 0 < Λ0) (hΛ : Λ0 ≤ lamS 2 (IU (K := K) J X ρ r) ^ r / ((r.factorial : ℝ) * Dn r))
    (hER : E 2 (Penal.R (Ys (K := K) J) X a α m M) ≤ ERb) (hERb : 544 ^ 2 * 3 * ERb ≤ 19 / 10000 * Λ0)
    -- dénombrement final
    (hlI : 1 / 2 ≤ lamS 2 (IdxI (K := K) X m)) (hlL : 1 / ((m : ℝ) + 1) ^ 2 ≤ lamS 2 (IdxL (K := K) X a m))
    (hB : ((K + 2).choose 2 : ℝ) ≤ X ^ 2) :
    Wt (Pcorr (K := K) m M r J J' a X ρ α) (2 * K) ∧
    (∀ x, ev (Pcorr (K := K) m M r J J' a X ρ α) x ≤ SelbergMaj.Q 2 K x ^ 2) ∧
    ev (Pcorr (K := K) m M r J J' a X ρ α) 0 = 0 ∧
    Λ0 / (32000 * η ^ 2 * ((m : ℝ) + 1) ^ (2 * (m + 1) + 8) * ((m + 1).factorial : ℝ)) *
      ((K + 2).choose 2 : ℝ) ≤ E 2 (Pcorr (K := K) m M r J J' a X ρ α) := by
  set N : ℝ := (m : ℝ) + 1 with hN
  have hN1 : 1 ≤ N := by rw [hN]; have : (0 : ℝ) ≤ m := by positivity
                         linarith
  set c' := (X / N ^ 2) ^ 4 with hc'
  set I := IdxI (K := K) X m
  set L := IdxL (K := K) X a m
  set Gp := Gp' (K := K) J X ρ r
  set Gm := Gm' (K := K) J X ρ r
  set G := Gsel (K := K) J X ρ r
  set R := Penal.R (Ys (K := K) J) X a α m M
  have hKle : (1 - a) * X ≤ K := hK.ge
  have hIJ' : ∀ j ∈ I, (j : ℕ) + 1 ≤ J := by
    intro j hj; simp only [I, IdxI, mem_filter] at hj
    have : ((j : ℕ) : ℝ) + 1 ≤ J := le_trans hj.2.2 hIJ
    exact_mod_cast this
  have hLJ' : ∀ j ∈ L, (j : ℕ) + 1 ≤ J := by
    intro j hj; simp only [L, IdxL, mem_filter] at hj
    have : ((j : ℕ) : ℝ) + 1 ≤ J := le_trans hj.2.2 hLJ
    exact_mod_cast this
  have hILd : Disjoint I L := by
    rw [disjoint_left]; intro j h1 h2
    simp only [I, L, IdxI, IdxL, mem_filter] at h1 h2
    linarith [h1.2.2, h2.2.1]
  obtain ⟨hsG, hsGp, hsGm⟩ := supp_sel (K := K) J X ρ r
  have hsR : Supp R (Hau J) := by rw [← Ys_coe]; exact Penal.Supp_R _ X a α m M
  have hGp0 : ∀ y, 0 ≤ ev Gp y := fun y => (nonneg_sel J X ρ r hX y).1
  have hGm0 : ∀ y, 0 ≤ ev Gm y := fun y => (nonneg_sel J X ρ r hX y).2
  have hRi : ∀ y, 0 ≤ ev (Penal.R1 (Ys (K := K) J) X a M) y ∧ 0 ≤ ev (Penal.R2 (Ys (K := K) J) X a α m) y ∧
      0 ≤ ev (Penal.R3 (Ys (K := K) J) X a m) y ∧ 0 ≤ ev (Penal.R4 (Ys (K := K) J) X a α m M) y :=
    fun y => Penal.R_nonneg _ X a α m M y
  have hRsum : ∀ y, ev R y = ev (Penal.R1 (Ys (K := K) J) X a M) y + ev (Penal.R2 (Ys (K := K) J) X a α m) y +
      ev (Penal.R3 (Ys (K := K) J) X a m) y + ev (Penal.R4 (Ys (K := K) J) X a α m M) y := by
    intro y; simp only [R, Penal.R, ev_add]
  have hR0 : ∀ y, 0 ≤ ev R y := by
    intro y; rw [hRsum]; obtain ⟨a1, a2, a3, a4⟩ := hRi y; linarith
  have hGdiff : ∀ y, ev Gp y - ev Gm y = ev G y := fun y => diff_sel J X ρ r y
  have hG1 : ∀ y, ev G y ≤ 1 := fun y => (sel_pos (J := J) (r := r) hX hρ0.le hr12 y).1
  have hloc : ∀ y y' : Fin K → ℕ, (∀ j : Fin K, J < (j : ℕ) + 1 → y j = y' j) →
      ev G y = ev G y' ∧ ev R y = ev R y' := fun y y' h =>
    ⟨ev_loc G _ hsG y y' (fun j hj => h j hj), ev_loc R _ hsR y y' (fun j hj => h j hj)⟩
  have hJ'J : J' ≤ J := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- poids (lemme 4.3(a))
    set mU := ⌊(1 / 2 - 199 * ρ / 100) / r * X⌋₊
    set Lf := ⌊(1 / 2 + ρ) * X⌋₊
    set mW := ⌊24 / 100 * X⌋₊
    set mZ := ⌊16 / 100 * X⌋₊
    set mC := ⌊1 / 2 * X⌋₊
    have hwle : ∀ (j : Fin K) (c : ℝ), wj X j ≤ c → (j : ℕ) + 1 ≤ ⌊c * X⌋₊ := by
      intro j c h; unfold wj at h; rw [div_le_iff₀ hX] at h
      exact Nat.le_floor (by push_cast; linarith)
    have hfl : ∀ (c d : ℝ), 0 ≤ c → c ≤ d → ⌊c * X⌋₊ ≤ ⌊d * X⌋₊ := fun c d hc hcd =>
      Nat.floor_le_floor (mul_le_mul_of_nonneg_right hcd hX.le)
    have hfl2 : ∀ (k : ℕ) (c d : ℝ), 0 ≤ c → k * c ≤ d → k * ⌊c * X⌋₊ ≤ ⌊d * X⌋₊ := by
      intro k c d hc hcd; apply Nat.le_floor; push_cast
      have := Nat.floor_le (mul_nonneg hc hX.le)
      nlinarith [show (0 : ℝ) ≤ k by positivity]
    have hρ1 : ρ ≤ 1 / 10 := le_trans hρ (by norm_num)
    obtain ⟨hf, hwz⟩ := Selecteur.Wt_fP (cW (K := K) J X) (cZ J X) (cC J X) (cH J X ρ) mW mZ mC Lf Lf
      (fun j hj => by unfold cW at hj; split_ifs at hj with h; · exact hwle j _ h.2.2
                      · exact absurd rfl hj)
      (fun j hj => by unfold cZ at hj; split_ifs at hj with h; · exact hwle j _ h.2.2
                      · exact absurd rfl hj)
      (fun j hj => by unfold cC at hj; split_ifs at hj with h; · exact hwle j _ h.2.le
                      · exact absurd rfl hj)
      (fun j hj => by unfold cH at hj; split_ifs at hj with h; · exact hwle j _ h.2.2
                      · exact absurd rfl hj)
      (by apply Nat.le_floor; push_cast
          have : (mW : ℝ) ≤ 24 / 100 * X := Nat.floor_le (show 0 ≤ 24 / 100 * X by positivity)
          have : (mZ : ℝ) ≤ 16 / 100 * X := Nat.floor_le (show 0 ≤ 16 / 100 * X by positivity)
          linarith [mul_nonneg hρ0.le hX.le])
      (hfl2 2 _ _ (by norm_num) (by push_cast; linarith)) (hfl2 3 _ _ (by norm_num) (by push_cast; linarith))
      (hfl _ _ (by norm_num) (by linarith)) le_rfl
    obtain ⟨-, hWGp, hWGm⟩ := Selecteur.Wt_G (IU (K := K) J X ρ r) r (cW J X) (cZ J X) (cC J X) (cH J X ρ) mU Lf
      (fun j hj => by simp only [IU, mem_filter] at hj; exact hwle j _ hj.2.2.2) hf hwz
    have hWR' := Penal.Wt_R (Ys (K := K) J) X a α m M hX hKle
    apply Corr.Wt_Psum J J' I L (m + 1) Gp Gm R c' (r * mU + Lf) K hWGp hWGm hWR'
    intro p hp
    have hT := T_v_le X a m hX p hp
    have hmU : (mU : ℝ) ≤ (1 / 2 - 199 * ρ / 100) / r * X :=
      Nat.floor_le (mul_nonneg (div_nonneg (by linarith) (by positivity)) hX.le)
    have hLf : (Lf : ℝ) ≤ (1 / 2 + ρ) * X := Nat.floor_le (by positivity)
    have hr0 : (0 : ℝ) ≤ r := by positivity
    constructor
    · have : ((T (p.1 + p.2) + 68 * J + (r * mU + Lf) : ℕ) : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by
        push_cast
        have := mul_le_mul_of_nonneg_left hmU hr0
        linarith
      exact_mod_cast this
    · have : ((T (p.1 + p.2) + 68 * J' + K : ℕ) : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
  · intro x
    apply Corr.ev_Psum_le J J' I L (m + 1) Gp Gm G R hJ'J hIJ' hLJ' hILd hsGp hsGm hsR hGp0 hGm0 hR0
      hGdiff hG1 hloc c' (by positivity) (SelbergMaj.Q 2 K)
    intro x hpre hxI hxL hpos
    have hGx : 0 < ev G x := by linarith [hR0 x]
    obtain ⟨a1, a2, a3, a4⟩ := hRi x
    have hRx := hRsum x
    have hlt : ev R x < 1 := by linarith [hG1 x]
    exact Pont2.Q_carre x m M r J a X ρ η α I L hm hX ha0 hK ha
      (fun j hj => by simp only [I, IdxI, mem_filter] at hj; exact hj.2)
      (fun j hj => by simp only [L, IdxL, mem_filter] at hj; exact hj.2)
      hIJ' hLJ' hILd hpre hxI hxL hM0 (by linarith) (by linarith) (by linarith) (by linarith) hGx
      hα hη0 hJη haρ hnρ haη hρ0 (by linarith [show (1 : ℝ) / 10 ^ 12 ≤ 1 / 1000 by norm_num]) hr12 hr hrC
  · exact Corr.ev_Psum_zero J J' I L (m + 1) Gp Gm G R hJ'J hIJ' hLJ' hILd hsGp hsGm hsR hGp0 hGm0 hR0
      hGdiff hG1 hloc c'
  · -- gain (§§ 5.1–5.7, 9)
    have hEP := Corr.E_Psum J J' I L (m + 1) Gp Gm R hJ'J hILd hsGp hsGm hsR c'
    have hP : Pcorr (K := K) m M r J J' a X ρ α = Psum c' J J' I L (m + 1) Gp Gm R := rfl
    rw [hP, hEP]
    -- masques
    obtain ⟨-, -, -, -, -, z, hz0, hz, hMp1, hMp2, hMm⟩ := lemme_4_1 K J
    obtain ⟨-, -, -, -, -, z', hz0', hz', -, hMp2', -⟩ := lemme_4_1 K J'
    change 1 ≤ exp (Gain.Hs (K := K) J) * E 2 (Mp K J) at hMp1
    change exp (Gain.Hs (K := K) J) * E 2 (Mp K J) ≤ exp z at hMp2
    change 1 - z * exp z ≤ exp (Gain.Hs (K := K) J) * E 2 (Mm K J) at hMm
    change exp (Gain.Hs (K := K) J') * E 2 (Mp K J') ≤ exp z' at hMp2'
    -- sélecteur : lemme 5.2 et marge
    set Λ := lamS 2 (IU (K := K) J X ρ r) ^ r / ((r.factorial : ℝ) * Dn r) with hΛdef
    obtain ⟨hEG, hEGp⟩ := lemme_5_2 (IU (K := K) J X ρ r) r (cW J X) (cZ J X) (cC J X) (cH J X ρ) 2
    have hmarge := Marge.marge (K := K) J X ρ hX15 hρ0 hρ (by
      have : (1 : ℝ) ≤ J := by
        have := Nat.one_le_iff_ne_zero.mpr (by omega : J ≠ 0); exact_mod_cast this
      exact_mod_cast (by omega : 1 ≤ J)) hJ100 hK6 hlog
    obtain ⟨hf, hwz, hwzf⟩ := hmarge
    have hEGpG : E 2 Gp = Λ * E 2 (WZ (cW (K := K) J X) (cZ J X)) := hEGp
    have hEGG : E 2 G = Λ * E 2 (fP (cW (K := K) J X) (cZ J X) (cC J X) (cH J X ρ)) := hEG
    have hEGm : E 2 Gm = E 2 Gp - E 2 G := E_Gm J X ρ r 2
    have hΛpos : 0 < Λ := lt_of_lt_of_le hΛ0 hΛ
    set Ef := E 2 (fP (cW (K := K) J X) (cZ J X) (cC J X) (cH J X ρ))
    set Ew := E 2 (WZ (cW (K := K) J X) (cZ J X))
    have hEGp0 : 0 ≤ E 2 Gp := by rw [hEGpG]; exact mul_nonneg hΛpos.le (by linarith)
    have hEGm0 : 0 ≤ E 2 Gm := by
      rw [hEGm, hEGpG, hEGG]; have := mul_nonneg hΛpos.le hwzf
      linarith [show Λ * (Ew - Ef) = Λ * Ew - Λ * Ef by ring]
    have hER0 : 0 ≤ E 2 R := E_R_nonneg _ X a α m M
    have hcr := Gain.crochet (E 2 (Mm K J)) (E 2 (Mp K J)) (E 2 (Mp K J')) (E 2 Gp) (E 2 Gm) (E 2 R)
      (Gain.Hs (K := K) J) (Gain.Hs (K := K) J') z z' hMm hMp2 hMp2' hEGp0 hEGm0 hER0 hz0
    set β := E 2 (Mm K J) * E 2 Gp - E 2 (Mp K J) * E 2 Gm - E 2 (Mp K J') * E 2 R
    -- bornes des facteurs
    have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
    have hJ'1r : (1 : ℝ) ≤ J' := by exact_mod_cast hJ'1
    have hHd := Gain.Hs_diff (K := K) J J' hJ'1 hJ'J hJK
    have hratio : (J : ℝ) / J' ≤ 544 := by
      rw [div_le_iff₀ (by linarith)]; exact_mod_cast hJJ'2
    have hexpd : exp (Gain.Hs (K := K) J - Gain.Hs (K := K) J') ≤ 544 ^ 2 := by
      calc exp (Gain.Hs (K := K) J - Gain.Hs (K := K) J') ≤ exp (2 * log ((J : ℝ) / J')) := exp_le_exp.mpr hHd
        _ = ((J : ℝ) / J') ^ 2 := by
            rw [mul_comm, exp_mul, exp_log (by positivity)]; norm_cast
        _ ≤ 544 ^ 2 := pow_le_pow_left₀ (by positivity) hratio 2
    have he1 : exp (1 : ℝ) < 3 := lt_trans exp_one_lt_d9 (by norm_num)
    have hz1 : z ≤ 1 := le_trans hz (by norm_num)
    have hz'1 : z' ≤ 1 := le_trans hz' (by norm_num)
    have hexz : exp z ≤ 3 := le_trans (exp_le_exp.mpr hz1) he1.le
    have hexz' : exp z' ≤ 3 := le_trans (exp_le_exp.mpr hz'1) he1.le
    -- (5.5) : e^H β ≥ 0,002 Λ0
    have hsumG : E 2 Gp + E 2 Gm ≤ 2 / 5 * Λ := by
      rw [hEGm, hEGpG, hEGG]
      have h := mul_le_mul_of_nonneg_left (show 2 * Ew - Ef ≤ 2 / 5 by linarith) hΛpos.le
      linarith [show Λ * (2 * Ew - Ef) = Λ * Ew + (Λ * Ew - Λ * Ef) by ring]
    have hdiffG : E 2 Gp - E 2 Gm = Λ * Ef := by rw [hEGm, hEGG]; ring
    have t1 : z * exp z * (E 2 Gp + E 2 Gm) ≤ 13 / 10 ^ 26 * 3 * (2 / 5 * Λ) := by
      apply mul_le_mul (mul_le_mul hz hexz (exp_pos _).le (by norm_num)) hsumG (by linarith)
        (by norm_num)
    have t2 : exp (Gain.Hs (K := K) J - Gain.Hs (K := K) J') * exp z' * E 2 R ≤ 544 ^ 2 * 3 * ERb := by
      apply mul_le_mul (mul_le_mul hexpd hexz' (exp_pos _).le (by norm_num)) hER hER0 (by norm_num)
    have hβH : 2 / 1000 * Λ0 ≤ exp (Gain.Hs (K := K) J) * β := by
      have h1 : Λ * (3950 / 10 ^ 6) ≤ Λ * Ef := mul_le_mul_of_nonneg_left hf hΛpos.le
      rw [hdiffG] at hcr
      linarith
    have hHle := Gain.Hs_le (K := K) J (by omega) hJK
    have he2 : exp (Gain.Hs (K := K) J) ≤ 8 * (J : ℝ) ^ 2 := by
      calc exp (Gain.Hs (K := K) J) ≤ exp (2 * (1 + log J)) := exp_le_exp.mpr hHle
        _ = exp 1 ^ 2 * (J : ℝ) ^ 2 := by
            rw [show 2 * (1 + log (J : ℝ)) = 2 * 1 + 2 * log J by ring, exp_add, mul_comm 2 (1 : ℝ),
              exp_mul, mul_comm 2 (log _), exp_mul, exp_log (by linarith)]; norm_cast
        _ ≤ 8 * (J : ℝ) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            calc exp 1 ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 2
              _ ≤ 8 := by norm_num
    have hβ : 2 / 1000 * Λ0 / (8 * (J : ℝ) ^ 2) ≤ β := by
      rw [div_le_iff₀ (by positivity)]
      have hβ0 : 0 ≤ β := by
        by_contra hneg; push Not at hneg
        have : exp (Gain.Hs (K := K) J) * β < 0 := mul_neg_of_pos_of_neg (exp_pos _) hneg
        linarith
      have := mul_le_mul_of_nonneg_right he2 hβ0
      linarith
    -- dénombrement
    have hl1 : 1 / 8 ≤ lamS 2 I ^ 2 / ((2 : ℕ).factorial : ℝ) := by
      have h : (1 / 2 : ℝ) ^ 2 ≤ lamS 2 I ^ 2 := pow_le_pow_left₀ (by norm_num) hlI 2
      rw [show ((2 : ℕ).factorial : ℝ) = 2 by rfl, le_div_iff₀ (by norm_num)]
      linarith
    have hl2 : (1 / N ^ 2) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ lamS 2 L ^ (m + 1) / ((m + 1).factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlL _) (by positivity)
    have hJ2 : (J : ℝ) ^ 2 ≤ η ^ 2 * X ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hJη' 2
    have hfin : Λ0 / (32000 * η ^ 2 * N ^ (2 * (m + 1) + 8) * ((m + 1).factorial : ℝ)) * X ^ 2 ≤
        c' * (2 / 1000 * Λ0 / (8 * (J : ℝ) ^ 2)) * (1 / 8 * ((1 / N ^ 2) ^ (m + 1) / ((m + 1).factorial : ℝ))) := by
      have hlow : 2 / 1000 * Λ0 / (8 * (η ^ 2 * X ^ 2)) ≤ 2 / 1000 * Λ0 / (8 * (J : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have heq : Λ0 / (32000 * η ^ 2 * N ^ (2 * (m + 1) + 8) * ((m + 1).factorial : ℝ)) * X ^ 2 =
          c' * (2 / 1000 * Λ0 / (8 * (η ^ 2 * X ^ 2))) * (1 / 8 * ((1 / N ^ 2) ^ (m + 1) / ((m + 1).factorial : ℝ))) := by
        have hN0 : N ≠ 0 := by linarith
        rw [hc', one_div_pow, ← pow_mul]; field_simp; ring
      rw [heq]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hlow (by positivity)
    have hcB : Λ0 / (32000 * η ^ 2 * N ^ (2 * (m + 1) + 8) * ((m + 1).factorial : ℝ)) * ((K + 2).choose 2 : ℝ) ≤
        Λ0 / (32000 * η ^ 2 * N ^ (2 * (m + 1) + 8) * ((m + 1).factorial : ℝ)) * X ^ 2 :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    refine le_trans hcB (le_trans hfin ?_)
    apply mul_le_mul (mul_le_mul_of_nonneg_left hβ (by positivity)) _ (by positivity)
      (mul_nonneg (by positivity) (le_trans (by positivity) hβ))
    apply mul_le_mul hl1 hl2 (by positivity) (by positivity)


end Final

#print axioms Final.E_R_nonneg
#print axioms Final.T_v_le
#print axioms Final.corr_K
