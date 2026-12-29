import CorrK
import Pont2K
import MargeK
import Final

/-! # Assemblage à K fixé, dimension k ≥ 3 (Ordre_3_2_N § 3 + Selberg_compteur_N §§ 3–5) -/

open Finset Real Harmonique PolyA Bonf LinA Pont2 PhiV CorrK Final

namespace FinalK

open Classical

variable {K : ℕ}

section
variable (J : ℕ) (X ρ : ℝ) (r k : ℕ)

noncomputable def GpK : Pol K := SelK.Gp (IU J X ρ r) r k (cW J X)
noncomputable def GmK : Pol K := SelK.Gm (IU J X ρ r) r k (cW J X) (cC J X) (cH J X ρ)

lemma supp_sel : Supp (Pont2K.Gsel (K := K) J X ρ r k) (Hau J) ∧ Supp (GpK (K := K) J X ρ r k) (Hau J) ∧
    Supp (GmK (K := K) J X ρ r k) (Hau J) := by
  obtain ⟨h1, -, h3, h4⟩ := Sel.coef_hau (K := K) J X ρ
  exact SelK.Supp_G _ r _ _ _ _ (Hau J) (fun j hj => by
    simp only [IU, mem_filter] at hj; exact hj.2.1) h1 h3 h4

lemma nonneg_sel (hk : 1 ≤ k) (hX : 0 < X) (y : Fin K → ℕ) :
    0 ≤ ev (GpK (K := K) J X ρ r k) y ∧ 0 ≤ ev (GmK (K := K) J X ρ r k) y := by
  have hw0 : ∀ j : Fin K, 0 ≤ wj X j := fun j => div_nonneg (by positivity) hX.le
  apply SelK.Gpm_nonneg
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  · intro j; unfold cW; split_ifs; exacts [hw0 j, le_refl _]
  · intro j; unfold cC; split_ifs <;> norm_num
  · intro j; unfold cH; split_ifs <;> norm_num

lemma diff_sel (y : Fin K → ℕ) :
    ev (GpK (K := K) J X ρ r k) y - ev (GmK (K := K) J X ρ r k) y = ev (Pont2K.Gsel (K := K) J X ρ r k) y := by
  unfold GpK GmK Pont2K.Gsel SelK.Gm; rw [ev_sub]; ring

end

/-- Somme harmonique des masques en dimension k. -/
noncomputable def HsK (k : ℝ) (L : ℕ) : ℝ :=
  ∑ j ∈ (univ : Finset (Fin K)).filter (fun j : Fin K => (j : ℕ) + 1 ≤ L), k / ((j : ℕ) + 1 : ℝ)

lemma HsK_eq (k : ℝ) (L : ℕ) : HsK (K := K) k L = k / 2 * Gain.Hs (K := K) L := by
  unfold HsK Gain.Hs; rw [mul_sum]; apply sum_congr rfl; intro j _; field_simp

/-- Le correcteur à K fixé, dimension k. -/
noncomputable def Pcorr {zmax : ℝ} {bw : ℕ} (F : MaskFam K k zmax bw) (k m M r J J' : ℕ) (a X ρ α : ℝ) : Pol K :=
  Psum F k ((X / ((m : ℝ) + 1) ^ 2) ^ (2 * k)) J J' (IdxI X m) (IdxL X a m) (m + 1)
    (GpK J X ρ r k) (GmK J X ρ r k) (PenalK.R (Ys J) X a α m M k)

lemma E_R_nonneg (κ : ℝ) (hκ : 0 ≤ κ) (S : Finset (Fin K)) (X a α : ℝ) (m M k : ℕ) :
    0 ≤ E κ (PenalK.R S X a α m M k) := by
  have hb : ∀ w : Fin K → ℕ, 0 ≤ b κ w := fun w => by unfold b; positivity
  unfold PenalK.R PenalK.R1 PenalK.R2 PenalK.R4
  rw [E_add, E_add, E_add, E_smul, PenalK.E_count, PenalK.E_count, PenalK.E_count, PenalK.E_R3]
  have h1 := sum_nonneg (fun u (_ : u ∈ (Densite.Pf S K).filter (PenalK.vis X a)) => hb u)
  have h2 := sum_nonneg (fun u (_ : u ∈ (Densite.Pf S K).filter (PenalK.c2 X a α m k)) => hb u)
  have h4 := sum_nonneg (fun u (_ : u ∈ (Densite.Pf S K).filter (PenalK.c4 X a α m M)) => hb u)
  have h3 := sum_nonneg (fun y (_ : y ∈ PenalK.I3 S X a m) => mul_nonneg (mul_nonneg (hb y.1) (hb y.2.1)) (hb y.2.2.1))
  have : 0 ≤ 1 / (M : ℝ) := by positivity
  nlinarith

lemma T_v_le (k : ℕ) (X a : ℝ) (m : ℕ) (hX : 0 < X) (p : (Fin K → ℕ) × (Fin K → ℕ))
    (hp : p ∈ Vp k (IdxI (K := K) X m) (IdxL (K := K) X a m) (m + 1)) :
    (T (p.1 + p.2) : ℝ) ≤ (1 - 2 * a + (2 * k + 1) / ((m : ℝ) + 1) ^ 2) * X := by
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
  have s1 : ∑ j ∈ IdxI (K := K) X m, (p.1 j : ℝ) = k := by exact_mod_cast h1s
  have s2 : ∑ j ∈ IdxL (K := K) X a m, (p.2 j : ℝ) = N := by
    have : ((∑ j ∈ IdxL (K := K) X a m, p.2 j : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by rw [h2s]
    push_cast at this; exact this
  rw [s1] at b1; rw [s2] at b2
  have : ((1 - 2 * a) * X / N + X / N ^ 3) * N = (1 - 2 * a) * X + X / N ^ 2 := by field_simp
  have : 2 * X / N ^ 2 * k + ((1 - 2 * a) * X + X / N ^ 2) = (1 - 2 * a + (2 * k + 1) / N ^ 2) * X := by
    field_simp; ring
  linarith

set_option maxHeartbeats 4000000 in
/-- **Assemblage à K fixé, dimension k ≥ 3.** -/
theorem corr_K {zmax : ℝ} {bw : ℕ} (k : ℕ) (F : MaskFam K k zmax bw) (m M r J J' : ℕ)
    (a X ρ η α Λ0 ERb Dm : ℝ) (hk : 3 ≤ k)
    -- structure
    (hm : Even m) (hX : 0 < X) (ha0 : 0 < a) (hK : (K : ℝ) = (1 - a) * X)
    (ha : (2 * (k : ℝ) + 1) / ((m : ℝ) + 1) ^ 2 ≤ a) (ha2 : 2 * a ≤ 1)
    (hIJ : 2 * X / ((m : ℝ) + 1) ^ 2 ≤ J)
    (hLJ : (1 - 2 * a) * X / ((m : ℝ) + 1) + X / ((m : ℝ) + 1) ^ 3 ≤ J)
    (hIL : 2 * X / ((m : ℝ) + 1) ^ 2 < (1 - 2 * a) * X / ((m : ℝ) + 1))
    (hM0 : 0 < M) (hα : 1 / (2 * ((m : ℝ) + 1)) ≤ α) (hη0 : 0 < η) (hJη : η * X ≤ J + 1)
    (hJη' : (J : ℝ) ≤ η * X)
    (haρ : a ≤ ρ / 5) (hnρ : 1 / ((m : ℝ) + 1) ≤ ρ / 10)
    (haη : 1 / ((m : ℝ) + 1) + a ≤ η) (hρ0 : 0 < ρ) (hkρ : (k : ℝ) * ρ ≤ 1 / 10 ^ 6)
    (hr2 : 2 * 10 ^ 4 * (k : ℝ) ^ 2 ≤ r) (hr : 3 / ρ ≤ r)
    (hrC : 200 * (2 * 10 ^ 4 * (k : ℝ) ^ 2 + 1) ≤ 3 / 100 * r)
    -- masques
    (hz : zmax ≤ 1 / 100) (hJ'1 : 1 ≤ J') (hJJ' : J' ≤ J) (hDm : (J : ℝ) ≤ Dm * J') (hJK : J ≤ K)
    -- poids
    (hWG : (1 - 2 * a + (2 * (k : ℝ) + 1) / ((m : ℝ) + 1) ^ 2) * X + bw * J +
      r * ((1 / 2 - 199 * ρ / 100) / r * X) + (1 / 2 + ρ) * X ≤ 2 * K)
    (hWR : (1 - 2 * a + (2 * (k : ℝ) + 1) / ((m : ℝ) + 1) ^ 2) * X + bw * J' ≤ K)
    -- marge
    (hXk : 10 ^ 15 * (k : ℝ) ≤ X) (hJ100 : (J : ℝ) < X / 100) (hK6 : 6 / 10 * X ≤ K)
    (hlog : log (X / (2 * J)) ≤ 40 * k)
    -- second marquage, pénalités
    (hΛ0 : 0 < Λ0) (hΛ : Λ0 ≤ lamS k (IU (K := K) J X ρ r) ^ r / ((r.factorial : ℝ) * SelK.Dn r))
    (hER : E k (PenalK.R (Ys (K := K) J) X a α m M k) ≤ ERb) (hERb : Dm ^ k * 3 * ERb ≤ 1 / 100 * Λ0)
    -- dénombrement final
    (hlI : 1 / 2 ≤ lamS k (IdxI (K := K) X m)) (hlL : 1 / ((m : ℝ) + 1) ^ 2 ≤ lamS k (IdxL (K := K) X a m))
    (hB : ((K + k).choose k : ℝ) ≤ X ^ k) :
    Wt (Pcorr F k m M r J J' a X ρ α) (2 * K) ∧
    (∀ x, ev (Pcorr F k m M r J J' a X ρ α) x ≤ SelbergMaj.Q k K x ^ 2) ∧
    ev (Pcorr F k m M r J J' a X ρ α) 0 = 0 ∧
    Λ0 / (25 * 6 ^ k * η ^ k * (k.factorial : ℝ) * ((m : ℝ) + 1) ^ (2 * (m + 1) + 4 * k) *
      ((m + 1).factorial : ℝ)) * ((K + k).choose k : ℝ) ≤ E k (Pcorr F k m M r J J' a X ρ α) := by
  set N : ℝ := (m : ℝ) + 1 with hN
  have hN1 : 1 ≤ N := by rw [hN]; have : (0 : ℝ) ≤ m := by positivity
                         linarith
  have hk1 : 1 ≤ k := by omega
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  set c' := (X / N ^ 2) ^ (2 * k) with hc'
  set I := IdxI (K := K) X m
  set L := IdxL (K := K) X a m
  set Gp := GpK (K := K) J X ρ r k
  set Gm := GmK (K := K) J X ρ r k
  set G := Pont2K.Gsel (K := K) J X ρ r k
  set R := PenalK.R (Ys (K := K) J) X a α m M k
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
  obtain ⟨hsG, hsGp, hsGm⟩ := supp_sel (K := K) J X ρ r k
  have hsR : Supp R (Hau J) := by rw [← Ys_coe]; exact PenalK.Supp_R _ X a α m M k
  have hGp0 : ∀ y, 0 ≤ ev Gp y := fun y => (nonneg_sel J X ρ r k hk1 hX y).1
  have hGm0 : ∀ y, 0 ≤ ev Gm y := fun y => (nonneg_sel J X ρ r k hk1 hX y).2
  have hRi : ∀ y, 0 ≤ ev (PenalK.R1 (Ys (K := K) J) X a M) y ∧ 0 ≤ ev (PenalK.R2 (Ys (K := K) J) X a α m k) y ∧
      0 ≤ ev (PenalK.R3 (Ys (K := K) J) X a m) y ∧ 0 ≤ ev (PenalK.R4 (Ys (K := K) J) X a α m M) y :=
    fun y => PenalK.R_nonneg _ X a α m M k y
  have hRsum : ∀ y, ev R y = ev (PenalK.R1 (Ys (K := K) J) X a M) y + ev (PenalK.R2 (Ys (K := K) J) X a α m k) y +
      ev (PenalK.R3 (Ys (K := K) J) X a m) y + ev (PenalK.R4 (Ys (K := K) J) X a α m M) y := by
    intro y; simp only [R, PenalK.R, ev_add]
  have hR0 : ∀ y, 0 ≤ ev R y := by
    intro y; rw [hRsum]; obtain ⟨a1, a2, a3, a4⟩ := hRi y; linarith
  have hGdiff : ∀ y, ev Gp y - ev Gm y = ev G y := fun y => diff_sel J X ρ r k y
  have hG1 : ∀ y, ev G y ≤ 1 := fun y => (Pont2K.sel_pos (J := J) (X := X) (ρ := ρ) (r := r) (k := k) hX hρ0.le hk hr2 y).1
  have hloc : ∀ y y' : Fin K → ℕ, (∀ j : Fin K, J < (j : ℕ) + 1 → y j = y' j) →
      ev G y = ev G y' ∧ ev R y = ev R y' := fun y y' h =>
    ⟨Sel.ev_loc G _ hsG y y' (fun j hj => h j hj), Sel.ev_loc R _ hsR y y' (fun j hj => h j hj)⟩
  have hρ1 : ρ ≤ 1 / 10 ^ 6 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- poids
    set mU := ⌊(1 / 2 - 199 * ρ / 100) / r * X⌋₊
    set Lf := ⌊(1 / 2 + ρ) * X⌋₊
    set mW := ⌊24 / 100 * X⌋₊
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
    obtain ⟨hf, hwz⟩ := SelK.Wt_fP (k : ℝ) (cW (K := K) J X) (cC J X) (cH J X ρ) mW mC Lf Lf
      (fun j hj => by unfold cW at hj; split_ifs at hj with h; · exact hwle j _ h.2.2
                      · exact absurd rfl hj)
      (fun j hj => by unfold cC at hj; split_ifs at hj with h; · exact hwle j _ h.2.le
                      · exact absurd rfl hj)
      (fun j hj => by unfold cH at hj; split_ifs at hj with h; · exact hwle j _ h.2.2
                      · exact absurd rfl hj)
      (hfl2 2 _ _ (by norm_num) (by push_cast; linarith)) (hfl _ _ (by norm_num) (by linarith)) le_rfl
    obtain ⟨-, hWGp, hWGm⟩ := SelK.Wt_G (IU (K := K) J X ρ r) r (k : ℝ) (cW J X) (cC J X) (cH J X ρ) mU Lf
      (fun j hj => by simp only [IU, mem_filter] at hj; exact hwle j _ hj.2.2.2) hf hwz
    have hWR' := PenalK.Wt_R (Ys (K := K) J) X a α m M k hX hKle
    apply CorrK.Wt_Psum F J J' k I L (m + 1) Gp Gm R c' (r * mU + Lf) K hWGp hWGm hWR'
    intro p hp
    have hT := T_v_le k X a m hX p hp
    have hmU : (mU : ℝ) ≤ (1 / 2 - 199 * ρ / 100) / r * X :=
      Nat.floor_le (mul_nonneg (div_nonneg (by linarith) (by positivity)) hX.le)
    have hLf : (Lf : ℝ) ≤ (1 / 2 + ρ) * X := Nat.floor_le (by positivity)
    have hr0 : (0 : ℝ) ≤ r := by positivity
    constructor
    · have : ((T (p.1 + p.2) + bw * J + (r * mU + Lf) : ℕ) : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by
        push_cast
        have := mul_le_mul_of_nonneg_left hmU hr0
        linarith
      exact_mod_cast this
    · have : ((T (p.1 + p.2) + bw * J' + K : ℕ) : ℝ) ≤ ((2 * K : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
  · intro x
    apply CorrK.ev_Psum_le F J J' k I L (m + 1) Gp Gm G R hJJ' hIJ' hLJ' hILd hsGp hsGm hsR hGp0 hGm0 hR0
      hGdiff hG1 hloc hk1 c' (by positivity) (SelbergMaj.Q k K)
    intro x hpre hxI hxL hpos
    have hGx : 0 < ev G x := by linarith [hR0 x]
    obtain ⟨a1, a2, a3, a4⟩ := hRi x
    have hRx := hRsum x
    have hlt : ev R x < 1 := by linarith [hG1 x]
    exact Pont2K.Q_carre x m M r J k hk a X ρ η α I L hm hX ha0 hK ha
      (fun j hj => by simp only [I, IdxI, mem_filter] at hj; exact hj.2)
      (fun j hj => by simp only [L, IdxL, mem_filter] at hj; exact hj.2)
      hIJ' hLJ' hILd hpre hxI hxL hM0 (by linarith) (by linarith) (by linarith) (by linarith) hGx
      hα hη0 hJη haρ hnρ haη hρ0 (by linarith [show (1 : ℝ) / 10 ^ 6 ≤ 1 / 1000 by norm_num]) hr2 hr hrC
  · exact CorrK.ev_Psum_zero F J J' k I L (m + 1) Gp Gm G R hJJ' hIJ' hLJ' hsGp hsGm hsR hGp0 hGm0 hR0
      hGdiff hG1 hloc hk1 c'
  · -- gain
    have hEP := CorrK.E_Psum F J J' k I L (m + 1) Gp Gm R hJJ' hILd hsGp hsGm hsR c'
    have hP : Pcorr F k m M r J J' a X ρ α = Psum F k c' J J' I L (m + 1) Gp Gm R := rfl
    rw [hP, hEP]
    obtain ⟨z, hz0, hzle, hMp1, hMp2, hMm⟩ := F.zb J
    obtain ⟨z', hz0', hzle', -, hMp2', -⟩ := F.zb J'
    change 1 ≤ exp (HsK (K := K) k J) * E k (F.Mp J) at hMp1
    change exp (HsK (K := K) k J) * E k (F.Mp J) ≤ exp z at hMp2
    change 1 - z * exp z ≤ exp (HsK (K := K) k J) * E k (F.Mm J) at hMm
    change exp (HsK (K := K) k J') * E k (F.Mp J') ≤ exp z' at hMp2'
    set Λ := lamS k (IU (K := K) J X ρ r) ^ r / ((r.factorial : ℝ) * SelK.Dn r) with hΛdef
    obtain ⟨hEG, hEGp⟩ := SelK.lemme_5_2 (IU (K := K) J X ρ r) r (k : ℝ) (cW J X) (cC J X) (cH J X ρ) k
    have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
    have hmarge := MargeK.marge (K := K) (k : ℝ) hkR J X ρ hXk hρ0 hkρ (by omega) hJ100 hK6 hlog
    obtain ⟨hf, hwz, hwzf⟩ := hmarge
    set Ef := E k (SelK.fP (k : ℝ) (cW (K := K) J X) (cC J X) (cH J X ρ))
    set Ev := E k (SelK.VP (k : ℝ) (cW (K := K) J X))
    have hEGpG : E k Gp = Λ * Ev := hEGp
    have hEGG : E k G = Λ * Ef := hEG
    have hEGm : E k Gm = E k Gp - E k G := by
      show E k (SelK.Gm _ _ _ _ _ _) = _; unfold SelK.Gm; rw [E_sub]; rfl
    have hΛpos : 0 < Λ := lt_of_lt_of_le hΛ0 hΛ
    have hEGp0 : 0 ≤ E k Gp := by rw [hEGpG]; exact mul_nonneg hΛpos.le (by linarith)
    have hEGm0 : 0 ≤ E k Gm := by
      rw [hEGm, hEGpG, hEGG]; have := mul_nonneg hΛpos.le hwzf
      linarith [show Λ * (Ev - Ef) = Λ * Ev - Λ * Ef by ring]
    have hER0 : 0 ≤ E k R := E_R_nonneg (k : ℝ) (by positivity) _ X a α m M k
    have hcr := Gain.crochet (E k (F.Mm J)) (E k (F.Mp J)) (E k (F.Mp J')) (E k Gp) (E k Gm) (E k R)
      (HsK (K := K) k J) (HsK (K := K) k J') z z' hMm hMp2 hMp2' hEGp0 hEGm0 hER0 hz0
    set β := E k (F.Mm J) * E k Gp - E k (F.Mp J) * E k Gm - E k (F.Mp J') * E k R
    have hJ'1r : (1 : ℝ) ≤ J' := by exact_mod_cast hJ'1
    have hHd : HsK (K := K) k J - HsK (K := K) k J' ≤ k * log ((J : ℝ) / J') := by
      rw [HsK_eq, HsK_eq]
      have := Gain.Hs_diff (K := K) J J' hJ'1 hJJ' hJK
      have hk0 : (0 : ℝ) ≤ k / 2 := by positivity
      nlinarith
    have hDm0 : 0 ≤ Dm := by
      by_contra h; push Not at h; nlinarith
    have hratio : (J : ℝ) / J' ≤ Dm := by rw [div_le_iff₀ (by linarith)]; exact hDm
    have hexpd : exp (HsK (K := K) k J - HsK (K := K) k J') ≤ Dm ^ k := by
      calc exp (HsK (K := K) k J - HsK (K := K) k J') ≤ exp (k * log ((J : ℝ) / J')) := exp_le_exp.mpr hHd
        _ = ((J : ℝ) / J') ^ k := by
            rw [← log_pow, exp_log (by positivity)]
        _ ≤ Dm ^ k := pow_le_pow_left₀ (by positivity) hratio k
    have he1 : exp (1 : ℝ) < 3 := lt_trans exp_one_lt_d9 (by norm_num)
    have hz1 : z ≤ 1 / 100 := le_trans hzle hz
    have hz'1 : z' ≤ 1 := le_trans hzle' (by linarith)
    have hexz : exp z ≤ 3 := le_trans (exp_le_exp.mpr (by linarith)) he1.le
    have hexz' : exp z' ≤ 3 := le_trans (exp_le_exp.mpr hz'1) he1.le
    have hsumG : E k Gp + E k Gm ≤ 2 * Λ := by
      rw [hEGm, hEGpG, hEGG]
      have h := mul_le_mul_of_nonneg_left (show 2 * Ev - Ef ≤ 2 by linarith) hΛpos.le
      linarith [show Λ * (2 * Ev - Ef) = Λ * Ev + (Λ * Ev - Λ * Ef) by ring]
    have hdiffG : E k Gp - E k Gm = Λ * Ef := by rw [hEGm, hEGG]; ring
    have t1 : z * exp z * (E k Gp + E k Gm) ≤ 1 / 100 * 3 * (2 * Λ) := by
      apply mul_le_mul (mul_le_mul hz1 hexz (exp_pos _).le (by norm_num)) hsumG (by linarith)
        (by norm_num)
    have t2 : exp (HsK (K := K) k J - HsK (K := K) k J') * exp z' * E k R ≤ Dm ^ k * 3 * ERb := by
      apply mul_le_mul (mul_le_mul hexpd hexz' (exp_pos _).le (by positivity)) hER hER0 (by positivity)
    have hβH : 4 / 100 * Λ0 ≤ exp (HsK (K := K) k J) * β := by
      have h1 : Λ * (11 / 100) ≤ Λ * Ef := mul_le_mul_of_nonneg_left hf hΛpos.le
      rw [hdiffG] at hcr
      linarith
    have hHle : HsK (K := K) k J ≤ k * (1 + log J) := by
      rw [HsK_eq]; have := Gain.Hs_le (K := K) J (by omega) hJK
      have hk0 : (0 : ℝ) ≤ k / 2 := by positivity
      nlinarith
    have he2 : exp (HsK (K := K) k J) ≤ 3 ^ k * (J : ℝ) ^ k := by
      calc exp (HsK (K := K) k J) ≤ exp (k * (1 + log J)) := exp_le_exp.mpr hHle
        _ = exp 1 ^ k * (J : ℝ) ^ k := by
            rw [mul_add, mul_one, exp_add, ← log_pow, exp_log (by positivity), ← exp_nat_mul, mul_one]
        _ ≤ 3 ^ k * (J : ℝ) ^ k := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact pow_le_pow_left₀ (exp_pos 1).le he1.le k
    have hβ0 : 0 ≤ β := by
      by_contra hneg; push Not at hneg
      have : exp (HsK (K := K) k J) * β < 0 := mul_neg_of_pos_of_neg (exp_pos _) hneg
      linarith
    have hβ : 4 / 100 * Λ0 / (3 ^ k * (J : ℝ) ^ k) ≤ β := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right he2 hβ0
      linarith
    have hl1 : (1 / 2 : ℝ) ^ k / (k.factorial : ℝ) ≤ lamS k I ^ k / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hlI k) (by positivity)
    have hl2 : (1 / N ^ 2) ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ lamS k L ^ (m + 1) / ((m + 1).factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlL _) (by positivity)
    have hJk : (J : ℝ) ^ k ≤ η ^ k * X ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hJη' k
    set cc := Λ0 / (25 * 6 ^ k * η ^ k * (k.factorial : ℝ) * N ^ (2 * (m + 1) + 4 * k) * ((m + 1).factorial : ℝ))
    have hfin : cc * X ^ k ≤
        c' * (4 / 100 * Λ0 / (3 ^ k * (J : ℝ) ^ k)) * ((1 / 2 : ℝ) ^ k / (k.factorial : ℝ) *
          ((1 / N ^ 2) ^ (m + 1) / ((m + 1).factorial : ℝ))) := by
      have hlow : 4 / 100 * Λ0 / (3 ^ k * (η ^ k * X ^ k)) ≤ 4 / 100 * Λ0 / (3 ^ k * (J : ℝ) ^ k) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hJk (by positivity))
      have heq : cc * X ^ k =
          c' * (4 / 100 * Λ0 / (3 ^ k * (η ^ k * X ^ k))) * ((1 / 2 : ℝ) ^ k / (k.factorial : ℝ) *
            ((1 / N ^ 2) ^ (m + 1) / ((m + 1).factorial : ℝ))) := by
        have hN0 : N ≠ 0 := by linarith
        have hX0 : X ≠ 0 := hX.ne'
        simp only [cc]
        rw [hc', show (6 : ℝ) ^ k = 2 ^ k * 3 ^ k by rw [← mul_pow]; norm_num, one_div_pow, one_div_pow,
          ← pow_mul, div_pow, ← pow_mul]
        field_simp
        ring
      rw [heq]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hlow (by positivity)
    have hcB : cc * ((K + k).choose k : ℝ) ≤ cc * X ^ k := mul_le_mul_of_nonneg_left hB (by positivity)
    refine le_trans hcB (le_trans hfin ?_)
    apply mul_le_mul (mul_le_mul_of_nonneg_left hβ (by positivity)) _ (by positivity)
      (mul_nonneg (by positivity) (le_trans (by positivity) hβ))
    apply mul_le_mul hl1 hl2 (by positivity) (by positivity)

end FinalK

#print axioms FinalK.corr_K
