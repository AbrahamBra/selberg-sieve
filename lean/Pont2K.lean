import PontK
import SelecteurK
import Pont2

/-!
# Pont (dimension k ≥ 3) : sélecteur f_k positif et pénalités < 1 ⇒ Q(x)² ≥ (X/n²)^{2k}
-/

open Finset Harmonique PolyA LienQ Occur PenalK Densite LinA SelK PontK Pont2

namespace Pont2K

open Classical

variable {K : ℕ}

section
variable (J : ℕ) (X ρ : ℝ) (r k : ℕ)

/-- Le sélecteur concret de dimension k. -/
noncomputable def Gsel : Pol K := SelK.G (IU J X ρ r) r k (cW J X) (cC J X) (cH J X ρ)

variable {J X ρ r}


/-- Conclusions du lemme 4.2 (dimension k) pour le sélecteur concret. -/
lemma sel_pos (hX : 0 < X) (hρ : 0 ≤ ρ) (hk : 3 ≤ k) (hr : 2 * 10 ^ 4 * (k : ℝ) ^ 2 ≤ r) (x : Fin K → ℕ) :
    ev (Gsel J X ρ r k) x ≤ 1 ∧
    (0 < ev (Gsel J X ρ r k) x → r ≤ ∑ j ∈ IU J X ρ r, x j ∧ 51 / 100 < Lv (cW J X) x ∧
      Lv (cH J X ρ) x = 0 ∧ Lv (cC J X) x - r < 2 * 10 ^ 4 * (k : ℝ) ^ 2) := by
  have hr100 : 100 ≤ r := by
    have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have : (100 : ℝ) ≤ r := le_trans (by nlinarith) hr
    exact_mod_cast this
  have hw0 : ∀ j : Fin K, 0 ≤ wj X j := fun j => div_nonneg (by positivity) hX.le
  apply SelK.lemme_4_2
  · exact_mod_cast hk
  · intro j hj; have := IU_small hX hρ hr100 j hj; unfold cW; rw [if_neg]; intro h; linarith [h.2.1, this.2]
  · intro j hj; have := IU_small hX hρ hr100 j hj; unfold cH; rw [if_neg]; intro h; linarith [h.2.1, this.2]
  · intro j hj; have := IU_small hX hρ hr100 j hj; unfold cC; rw [if_pos]; exact ⟨this.1, by linarith [this.2]⟩
  · intro j; unfold cW; split_ifs; exacts [hw0 j, le_refl _]
  · intro j; unfold cC; split_ifs <;> simp
  · intro j; unfold cH; split_ifs <;> simp
  · exact hr

end

lemma len_cast {x : Fin K → ℕ} (o : Occ x) : ((len o : ℕ) : ℝ) = ((o.1 : ℕ) : ℝ) + 1 := by
  unfold len; push_cast; ring

lemma Lv_occ (c : Fin K → ℝ) (x : Fin K → ℕ) : Lv c x = ∑ o : Occ x, c o.1 := by
  unfold Lv; rw [sum_occ]

/-- **Pont (§§ 7–8).** Si x a le préfixe d'un profil de 𝒱, si le sélecteur est > 0 et si les
pénalités sont < 1, alors Q(x)² ≥ (X/n²)⁴ (n = m+1). -/
theorem Q_carre (x : Fin K → ℕ) (m M r J k : ℕ) (hk3 : 3 ≤ k) (a X ρ η α : ℝ) (IdxI IdxL : Finset (Fin K))
    (hm : Even m) (hX : 0 < X) (ha0 : 0 < a) (hK : (K : ℝ) = (1 - a) * X)
    (ha : (2 * (k : ℝ) + 1) / ((m : ℝ) + 1) ^ 2 ≤ a)
    (hI : ∀ j ∈ IdxI, X / ((m : ℝ) + 1) ^ 2 ≤ ((j : ℕ) : ℝ) + 1 ∧ ((j : ℕ) : ℝ) + 1 ≤ 2 * X / ((m : ℝ) + 1) ^ 2)
    (hL : ∀ j ∈ IdxL, (1 - 2 * a) * X / ((m : ℝ) + 1) ≤ ((j : ℕ) : ℝ) + 1 ∧
      ((j : ℕ) : ℝ) + 1 ≤ (1 - 2 * a) * X / ((m : ℝ) + 1) + X / ((m : ℝ) + 1) ^ 3)
    (hIJ : ∀ j ∈ IdxI, (j : ℕ) + 1 ≤ J) (hLJ : ∀ j ∈ IdxL, (j : ℕ) + 1 ≤ J) (hIL : Disjoint IdxI IdxL)
    (hpre : ∀ j : Fin K, (j : ℕ) + 1 ≤ J → j ∉ IdxI → j ∉ IdxL → x j = 0)
    (hxI : ∑ j ∈ IdxI, x j = k) (hxL : ∑ j ∈ IdxL, x j = m + 1)
    (hM0 : 0 < M)
    (hR1 : ev (R1 (Ys J) X a M) x < 1) (hR2 : ev (R2 (Ys J) X a α m k) x < 1)
    (hR3 : ev (R3 (Ys J) X a m) x < 1) (hR4 : ev (R4 (Ys J) X a α m M) x < 1)
    (hG : 0 < ev (Gsel J X ρ r k) x)
    (hα : 1 / (2 * ((m : ℝ) + 1)) ≤ α) (hη0 : 0 < η) (hJη : η * X ≤ J + 1)
    (haρ : a ≤ ρ / 5) (hnρ : 1 / ((m : ℝ) + 1) ≤ ρ / 10)
    (haη : 1 / ((m : ℝ) + 1) + a ≤ η) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 1000)
    (hr2 : 2 * 10 ^ 4 * (k : ℝ) ^ 2 ≤ r) (hr : 3 / ρ ≤ r)
    (hrC : 200 * (2 * 10 ^ 4 * (k : ℝ) ^ 2 + 1) ≤ 3 / 100 * r) :
    (X / ((m : ℝ) + 1) ^ 2) ^ (2 * k) ≤ (SelbergMaj.Q k K x) ^ 2 := by
  have hKle : (1 - a) * X ≤ K := hK.ge
  set Y : Finset (Occ x) := Yo x (Ys J) with hYdef
  set Pk : Finset (Occ x) := univ.filter (fun o => o.1 ∈ IdxI)
  set Pn : Finset (Occ x) := univ.filter (fun o => o.1 ∈ IdxL)
  have memY : ∀ o : Occ x, o ∈ Y ↔ J < (o.1 : ℕ) + 1 := by
    intro o; simp [Y, Yo, Ys]
  have hYn : Disjoint Y Pn := by
    rw [disjoint_left]; intro o h1 h2
    have := hLJ _ (mem_filter.mp h2).2; rw [memY] at h1; omega
  have hYk : Disjoint Y Pk := by
    rw [disjoint_left]; intro o h1 h2
    have := hIJ _ (mem_filter.mp h2).2; rw [memY] at h1; omega
  have hnk : Disjoint Pn Pk := by
    rw [disjoint_left]; intro o h1 h2
    exact disjoint_left.mp hIL (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hk : Pk.card = k := by
    rw [card_filter_occ (fun j => j ∈ IdxI)]; rw [← hxI]; congr 1; ext j; simp
  have hn : Pn.card = m + 1 := by
    rw [card_filter_occ (fun j => j ∈ IdxL)]; rw [← hxL]; congr 1; ext j; simp
  have hpk : ∀ i ∈ Pk, X / ((m : ℝ) + 1) ^ 2 ≤ (len i : ℝ) ∧ (len i : ℝ) ≤ 2 * X / ((m : ℝ) + 1) ^ 2 := by
    intro i hi; rw [len_cast]; exact hI _ (mem_filter.mp hi).2
  have hpn : ∀ i ∈ Pn, (1 - 2 * a) * X / ((m : ℝ) + 1) ≤ (len i : ℝ) ∧
      (len i : ℝ) ≤ (1 - 2 * a) * X / ((m : ℝ) + 1) + X / ((m : ℝ) + 1) ^ 3 := by
    intro i hi; rw [len_cast]; exact hL _ (mem_filter.mp hi).2
  -- exclusions (7.1)
  have hMv := hM_of_R1 x (Ys J) X a M hX hKle hM0 hR1
  have hb := bords_of_R2 x (Ys J) X a α m k hX hKle hR2
  have hs := susp_of_R4 x (Ys J) X a α m M hX hKle hR4
  have hP := penal3_of_R3 x (Ys J) X a m hX hKle hR3
  -- sélecteur
  obtain ⟨-, hsel⟩ := sel_pos (J := J) (r := r) (k := k) hX hρ0.le hk3 hr2 x
  obtain ⟨hNU, hW, hH0, hC0⟩ := hsel hG
  have hr100 : 100 ≤ r := by
    have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have : (100 : ℝ) ≤ r := le_trans (by nlinarith) hr2
    exact_mod_cast this
  set OU : Finset (Occ x) := univ.filter (fun o => o.1 ∈ IU J X ρ r)
  have hOU : OU.card = ∑ j ∈ IU J X ρ r, x j := by
    rw [card_filter_occ (fun j => j ∈ IU J X ρ r)]; congr 1; ext j; simp
  obtain ⟨U, hUOU, hUc⟩ := exists_subset_card_eq (s := OU) (n := r) (by rw [hOU]; exact hNU)
  have hUmem : ∀ u ∈ U, J < (u.1 : ℕ) + 1 ∧ (1 / 2 - 2 * ρ) / r ≤ wj X u.1 ∧
      wj X u.1 ≤ (1 / 2 - 199 * ρ / 100) / r := by
    intro u hu; have := (mem_filter.mp (hUOU hu)).2; simpa [IU] using this
  have hwo : ∀ o : Occ x, wj X o.1 = (len o : ℝ) / X := by intro o; unfold wj; rw [len_cast]
  have hUY : U ⊆ Y := fun u hu => (memY u).mpr (hUmem u hu).1
  have hUw : ∀ u ∈ U, (1 / 2 - 2 * ρ) / r ≤ (len u : ℝ) / X ∧ (len u : ℝ) / X ≤ (1 / 2 - 199 * ρ / 100) / r := by
    intro u hu; rw [← hwo]; exact (hUmem u hu).2
  have hUsmall : ∀ u ∈ U, wj X u.1 < 1 / 100 := fun u hu =>
    (IU_small hX hρ0.le hr100 u.1 (mem_filter.mp (hUOU hu)).2).2
  -- la liste W
  set Wl : Finset (Occ x) := univ.filter (fun o => J < (o.1 : ℕ) + 1 ∧ 1 / 100 ≤ wj X o.1 ∧ wj X o.1 ≤ 24 / 100)
  have hWY : Wl ⊆ Y \ U := by
    intro o ho; have ho' := (mem_filter.mp ho).2
    rw [mem_sdiff]; refine ⟨(memY o).mpr ho'.1, fun hu => ?_⟩
    have := hUsmall o hu; linarith [ho'.2.1]
  have hWw : ∀ o ∈ Wl, 1 / 100 ≤ (len o : ℝ) / X ∧ (len o : ℝ) / X ≤ 24 / 100 := by
    intro o ho; rw [← hwo]; exact ((mem_filter.mp ho).2).2
  have hWs : 51 / 100 < ∑ o ∈ Wl, (len o : ℝ) / X := by
    rw [Lv_occ] at hW
    have : ∑ o : Occ x, cW J X o.1 = ∑ o ∈ Wl, (len o : ℝ) / X := by
      rw [sum_filter]; apply sum_congr rfl; intro o _; unfold cW; rw [hwo]
    linarith
  -- H = 0
  have hH : ∀ i ∈ Y, ¬ (1 / 2 ≤ (len i : ℝ) / X ∧ (len i : ℝ) / X ≤ 1 / 2 + ρ) := by
    intro i hi hb'
    rw [Lv_occ] at hH0
    have hnn : ∀ o ∈ (univ : Finset (Occ x)), 0 ≤ cH J X ρ o.1 := by
      intro o _; unfold cH; split_ifs <;> norm_num
    have := (sum_eq_zero_iff_of_nonneg hnn).mp hH0 i (mem_univ _)
    unfold cH at this; rw [if_pos ⟨(memY i).mp hi, by rw [hwo]; exact hb'.1, by rw [hwo]; exact hb'.2⟩] at this
    norm_num at this
  -- compte C
  set Cs : Finset (Occ x) := univ.filter (fun o => J < (o.1 : ℕ) + 1 ∧ wj X o.1 < 1 / 2)
  have hCs : Lv (cC J X) x = Cs.card := by
    rw [Lv_occ, card_eq_sum_ones, Nat.cast_sum, sum_filter]
    apply sum_congr rfl; intro o _; unfold cC; split_ifs <;> simp
  have hUCs : U ⊆ Cs := by
    intro u hu; rw [mem_filter]; exact ⟨mem_univ _, (hUmem u hu).1, by linarith [hUsmall u hu]⟩
  have hCeq : (Y \ U).filter (fun i => (len i : ℝ) / X < 1 / 2) = Cs \ U := by
    ext o; simp only [mem_filter, mem_sdiff, mem_univ, true_and, Cs, memY, hwo]; tauto
  obtain ⟨Cm, hCm⟩ : ∃ Cm : ℕ, Cm = 2 * 10 ^ 4 * k ^ 2 := ⟨_, rfl⟩
  have hC : ((Y \ U).filter (fun i => (len i : ℝ) / X < 1 / 2)).card ≤ Cm := by
    rw [hCeq, card_sdiff_of_subset hUCs, hUc]
    rw [hCs] at hC0
    have : (Cs.card : ℝ) < 2 * 10 ^ 4 * (k : ℝ) ^ 2 + r := by linarith
    have : Cs.card < 2 * 10 ^ 4 * k ^ 2 + r := by exact_mod_cast this
    rw [hCm]; omega
  have hcount := hcount_of Cm r (by rw [hCm]; push_cast; linarith)
  have hwη : ∀ i ∈ Y, η ≤ (len i : ℝ) / X := by
    intro i hi; rw [le_div_iff₀ hX, len_cast]
    have h1 := (memY i).mp hi
    have : (J : ℝ) + 1 ≤ ((i.1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : J + 1 ≤ (i.1 : ℕ) + 1)
    linarith
  have hA := SelbergN.Q_ge_A k m K M r Cm a X ρ η α Y Pk Pn U Wl len hm hYn hYk hnk hk hn hX ha0 hK
    ha hpk hpn hMv
    hb.1 hb.2 hs hα hP hη0 hwη haρ hnρ haη hρ0 hρ hH hUY hUc hUw hr
    hWY hWw hWs hC hcount
  -- Y ∪ Pn ∪ Pk = tout
  have huniv : Y ∪ Pn ∪ Pk = univ := by
    rw [eq_univ_iff_forall]; intro o
    simp only [mem_union, mem_filter, mem_univ, true_and, Pn, Pk, memY]
    by_contra hcon; push Not at hcon
    have h0 := hpre o.1 (by omega) hcon.2 hcon.1.2
    have := o.2.isLt; omega
  rw [huniv] at hA
  rw [LienQ.Q_eq_Del x k]
  set D := SelbergN.Del (univ : Finset (Occ x)) len (SelbergN.h k) K
  have hc0 : 0 ≤ X / ((m : ℝ) + 1) ^ 2 := by positivity
  have hprod : (X / ((m : ℝ) + 1) ^ 2) ^ k ≤ ∏ i ∈ Pk, (len i : ℝ) := by
    have e : (X / ((m : ℝ) + 1) ^ 2) ^ k = ∏ _i ∈ Pk, X / ((m : ℝ) + 1) ^ 2 := by rw [prod_const, hk]
    rw [e]
    exact Finset.prod_le_prod₀ (fun _ _ => hc0) (fun i hi => (hpk i hi).1)
  have hA' : ∏ i ∈ Pk, (len i : ℝ) ≤ |(D : ℝ)| := by exact_mod_cast hA
  have h2 : ((X / ((m : ℝ) + 1) ^ 2) ^ k) ^ 2 ≤ |(D : ℝ)| ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hprod.trans hA') 2
  rw [sq_abs] at h2
  calc (X / ((m : ℝ) + 1) ^ 2) ^ (2 * k) = ((X / ((m : ℝ) + 1) ^ 2) ^ k) ^ 2 := by ring
    _ ≤ (D : ℝ) ^ 2 := h2

end Pont2K

#print axioms Pont2K.sel_pos
#print axioms Pont2K.Q_carre
