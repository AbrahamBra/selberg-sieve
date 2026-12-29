import SelbergN

/-!
# Assemblage : exclusions réalisées ⇒ Q ≠ 0 (PREUVE_DIM2 §§ 7–8)
Les exclusions (7.1) sont écrites comme des propriétés de la liste haute Y (poids réels w).
-/

namespace SelbergN
open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Sous-listes de la cellule i (comme dans `PcW`). -/
noncomputable def Fcell (Y : Finset ι) (w : ι → ℝ) (a : ℝ) (m i : ℕ) : Finset (Finset ι) :=
  Y.powerset.filter (fun S => S.Nonempty ∧
      a + i * (1 - 2 * a) / (m + 1) ≤ ∑ j ∈ S, w j ∧
      ∑ j ∈ S, w j < a + (i + 1) * (1 - 2 * a) / (m + 1))

lemma PcW_eq (Y : Finset ι) (w : ι → ℝ) (a : ℝ) (m i : ℕ) :
    PcW Y w a m i = ∑ S ∈ Fcell Y w a m i, (-1 : ℤ) ^ S.card := rfl

lemma abs_PcW_le (Y : Finset ι) (w : ι → ℝ) (a : ℝ) (m i : ℕ) :
    |PcW Y w a m i| ≤ (Fcell Y w a m i).card := by
  rw [PcW_eq]
  calc |∑ S ∈ Fcell Y w a m i, (-1 : ℤ) ^ S.card|
      ≤ ∑ S ∈ Fcell Y w a m i, |(-1 : ℤ) ^ S.card| := abs_sum_le_sum_abs _ _
    _ = (Fcell Y w a m i).card := by simp

lemma PcW_zero_of_empty (Y : Finset ι) (w : ι → ℝ) (a : ℝ) (m i : ℕ)
    (h : ∀ S ∈ Fcell Y w a m i, False) : PcW Y w a m i = 0 := by
  rw [PcW_eq, Finset.sum_eq_zero]; intro S hS; exact (h S hS).elim

/-- Les cellules sont deux à deux disjointes (d = 1 − 2a ≥ 0). -/
lemma Fcell_disj (Y : Finset ι) (w : ι → ℝ) (a : ℝ) (m : ℕ) (ha : a ≤ 1 / 2) (i j : ℕ)
    (hij : i ≠ j) : Disjoint (Fcell Y w a m i) (Fcell Y w a m j) := by
  rw [Finset.disjoint_left]
  intro S hi hj
  simp only [Fcell, mem_filter] at hi hj
  have hn : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hd : 0 ≤ 1 - 2 * a := by linarith
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have : ((i : ℝ) + 1) ≤ j := by exact_mod_cast h
    have : ((i : ℝ) + 1) * (1 - 2 * a) / (m + 1) ≤ (j : ℝ) * (1 - 2 * a) / (m + 1) := by
      apply div_le_div_of_nonneg_right _ hn.le; nlinarith
    linarith [hi.2.2.2, hj.2.2.1]
  · have : ((j : ℝ) + 1) ≤ i := by exact_mod_cast h
    have : ((j : ℝ) + 1) * (1 - 2 * a) / (m + 1) ≤ (i : ℝ) * (1 - 2 * a) / (m + 1) := by
      apply div_le_div_of_nonneg_right _ hn.le; nlinarith
    linarith [hj.2.2.2, hi.2.2.1]

/-- Sous-listes visibles non vides. -/
noncomputable def Vis (Y : Finset ι) (w : ι → ℝ) (a : ℝ) : Finset (Finset ι) :=
  Y.powerset.filter (fun S => S.Nonempty ∧ ∑ j ∈ S, w j ≤ 1 - a)

lemma Fcell_sub_Vis (Y : Finset ι) (w : ι → ℝ) (a : ℝ) (m i : ℕ) (ha : a ≤ 1 / 2) (hi : i ≤ m) :
    Fcell Y w a m i ⊆ Vis Y w a := by
  intro S hS
  simp only [Fcell, Vis, mem_filter] at hS ⊢
  refine ⟨hS.1, hS.2.1, ?_⟩
  have hn : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have : ((i : ℝ) + 1) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hi
  have : ((i : ℝ) + 1) * (1 - 2 * a) / (m + 1) ≤ 1 - 2 * a := by
    rw [div_le_iff₀ hn]; nlinarith
  linarith [hS.2.2.2]

/-- Pénalité 1 ⇒ hypothèse `hnorm` de `reflexion`. -/
lemma somme_abs_PcW (Y : Finset ι) (w : ι → ℝ) (a : ℝ) (m : ℕ) (ha : a ≤ 1 / 2) :
    ∑ i ∈ range (m + 1), |PcW Y w a m i| ≤ (Vis Y w a).card := by
  calc ∑ i ∈ range (m + 1), |PcW Y w a m i|
      ≤ ∑ i ∈ range (m + 1), ((Fcell Y w a m i).card : ℤ) :=
        sum_le_sum (fun i _ => abs_PcW_le Y w a m i)
    _ = ((range (m + 1)).biUnion (fun i => Fcell Y w a m i)).card := by
        rw [card_biUnion]; · push_cast; rfl
        intro i _ j _ hij; exact Fcell_disj Y w a m ha i j hij
    _ ≤ (Vis Y w a).card := by
        exact_mod_cast card_le_card (biUnion_subset.mpr
          (fun i hi => Fcell_sub_Vis Y w a m i ha (Nat.lt_succ_iff.mp (mem_range.mp hi))))

/-- **Exclusions réalisées ⇒ Q ≠ 0** (PREUVE_DIM2 lemmes 7.3, 7.5 et proposition 8.1),
sous la forme : la somme Σ (−1)^{m−i} C(m,i) P_i n'est pas nulle.
Exclusions (7.1) : `hM` (pénalité 1 : moins de M sous-listes visibles non vides),
`hdemi` (pénalité 2, zone du demi), `hsusp` (pénalité 4), `hP` (pénalité 3) ; plus le sélecteur
(U, W, H = 0, C ≤ Cmax). -/
theorem somme_ne_zero (Y U Wl : Finset ι) (w : ι → ℝ) (a ρ η α : ℝ) (m M r Cmax : ℕ)
    (hm : Even m)
    (hM : (Vis Y w a).card ≤ M)
    (hdemi : ∀ S ∈ Vis Y w a, 2 * α < |∑ j ∈ S, w j - 1 / 2|)
    (hsusp : ∀ i, Suspect m M α i → ∀ S ∈ Vis Y w a,
      ¬ (∑ j ∈ S, w j ∈ Set.Ico (a + i * (1 - 2 * a) / (m + 1)) (a + (i + 1) * (1 - 2 * a) / (m + 1))) ∧
      ¬ (∑ j ∈ S, w j ∈ Set.Ico (a + ((m - i : ℕ) : ℝ) * (1 - 2 * a) / (m + 1))
          (a + (((m - i : ℕ) : ℝ) + 1) * (1 - 2 * a) / (m + 1))))
    (hα : 1 / (2 * ((m : ℝ) + 1)) ≤ α)
    (hP : Penal3 Y w a ((m : ℝ) + 1))
    (hη0 : 0 < η) (hwη : ∀ i ∈ Y, η ≤ w i)
    (ha0 : 0 < a) (haρ : a ≤ ρ / 5) (hnρ : 1 / ((m : ℝ) + 1) ≤ ρ / 10)
    (haη : 1 / ((m : ℝ) + 1) + a ≤ η) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 1000)
    (hH : ∀ i ∈ Y, ¬ (1 / 2 ≤ w i ∧ w i ≤ 1 / 2 + ρ))
    (hUY : U ⊆ Y) (hUc : U.card = r)
    (hUw : ∀ u ∈ U, (1 / 2 - 2 * ρ) / r ≤ w u ∧ w u ≤ (1 / 2 - 199 * ρ / 100) / r)
    (hr : 3 / ρ ≤ r)
    (hWY : Wl ⊆ Y \ U) (hWw : ∀ x ∈ Wl, 1 / 100 ≤ w x ∧ w x ≤ 24 / 100)
    (hWs : 51 / 100 < ∑ x ∈ Wl, w x)
    (hC : ((Y \ U).filter (fun i => w i < 1 / 2)).card ≤ Cmax)
    (hcount : ∀ l : ℕ, 3 / 100 * (r : ℝ) < l → (2 : ℝ) ^ Cmax * (995 / 1000) ^ l < 1) :
    ∑ i ∈ range (m + 1), (-1) ^ (m - i) * (m.choose i : ℤ) * PcW Y w a m i ≠ 0 := by
  intro hQ
  have ha2 : a ≤ 1 / 2 := by linarith
  have hα0 : 0 ≤ α := le_trans (by positivity) hα
  have hrefl := reflexion m M hm α hα0 (PcW Y w a m) hQ ?_ ?_ ?_
  · exact recouvrement Y U Wl w a ρ η m r Cmax hP hη0 hwη hrefl ha0 haρ hnρ haη hρ0 hρ hH
      hUY hUc hUw hr hWY hWw hWs hC hcount
  · -- milieu vide
    intro i hi hlo hhi
    apply PcW_zero_of_empty
    intro S hS
    have hV := Fcell_sub_Vis Y w a m i ha2 hi hS
    simp only [Fcell, mem_filter] at hS
    have := cellule_pres_du_demi m i a α _ ha0.le (by linarith) hα hlo hhi hS.2.2.1 hS.2.2.2
    linarith [hdemi S hV]
  · -- Σ|P_i| ≤ M
    exact le_trans (somme_abs_PcW Y w a m ha2) (by exact_mod_cast hM)
  · -- cellules suspectes vides
    intro i hs
    have him : i ≤ m := by
      have h1 := hs.1
      have hm0 : (0:ℝ) ≤ m := m.cast_nonneg
      have : (1 / 2 - α) * (m : ℝ) ≤ m := by
        have : (1 / 2 - α) ≤ 1 := by linarith
        calc (1 / 2 - α) * (m : ℝ) ≤ 1 * m := mul_le_mul_of_nonneg_right this hm0
          _ = m := one_mul _
      have : (i : ℝ) ≤ m := le_trans h1 this
      exact_mod_cast this
    constructor
    · apply PcW_zero_of_empty
      intro S hS
      have hV := Fcell_sub_Vis Y w a m i ha2 him hS
      simp only [Fcell, mem_filter] at hS
      exact (hsusp i hs S hV).1 ⟨hS.2.2.1, hS.2.2.2⟩
    · apply PcW_zero_of_empty
      intro S hS
      have hV := Fcell_sub_Vis Y w a m (m - i) ha2 (Nat.sub_le m i) hS
      simp only [Fcell, mem_filter] at hS
      exact (hsusp i hs S hV).2 ⟨hS.2.2.1, hS.2.2.2⟩

/-- Exclusion des bords (pénalité 2) ⇒ hypothèse `hY` de `plateau`. -/
lemma hY_de_bords (Y : Finset ι) (ℓ : ι → ℕ) (X a η : ℝ) (k m : ℕ) (hX : 0 < X)
    (_ha0 : 0 < a) (ha1 : a < 1 / 2) (hη : a ≤ η) (hwη : ∀ j ∈ Y, η ≤ (ℓ j : ℝ) / X)
    (hbord : ∀ S ∈ Vis Y (fun j => (ℓ j : ℝ) / X) a, ∀ i ≤ m + 1,
      (2 * k + 4) / ((m : ℝ) + 1) ^ 2 <
        |∑ j ∈ S, (ℓ j : ℝ) / X - (a + i * (1 - 2 * a) / (m + 1))|) :
    ∀ S ⊆ Y, S.Nonempty → 1 - a < (∑ j ∈ S, (ℓ j : ℝ)) / X ∨
      ∃ i < m + 1, a + i * (1 - 2 * a) / (m + 1) + (2 * k + 4) / ((m : ℝ) + 1) ^ 2
          ≤ (∑ j ∈ S, (ℓ j : ℝ)) / X ∧
        (∑ j ∈ S, (ℓ j : ℝ)) / X ≤ a + (i + 1) * (1 - 2 * a) / (m + 1) - (2 * k + 4) / ((m : ℝ) + 1) ^ 2 := by
  intro S hS hne
  rw [sum_div]
  set σ := ∑ j ∈ S, (ℓ j : ℝ) / X with hσ
  by_cases hv : 1 - a < σ
  · exact Or.inl hv
  right
  push Not at hv
  have hV : S ∈ Vis Y (fun j => (ℓ j : ℝ) / X) a := by
    simp only [Vis, mem_filter, mem_powerset]; exact ⟨hS, hne, hv⟩
  have hn : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set d := 1 - 2 * a with hd
  have hd0 : 0 < d := by simp only [d]; linarith
  -- σ ≥ η ≥ a
  obtain ⟨j0, hj0⟩ := hne
  have hσa : a ≤ σ := by
    have h1 : (ℓ j0 : ℝ) / X ≤ σ := by
      rw [hσ]; exact single_le_sum (f := fun j => (ℓ j : ℝ) / X)
        (fun j _ => by positivity) hj0
    linarith [hwη j0 (hS hj0)]
  set q := (σ - a) * ((m : ℝ) + 1) / d with hq
  have hq0 : 0 ≤ q := by
    apply div_nonneg _ hd0.le; apply mul_nonneg (by linarith) hn.le
  set i := ⌊q⌋₊ with hi
  have hfl := Nat.floor_le hq0
  have hfl2 := Nat.lt_floor_add_one q
  rw [← hi] at hfl hfl2
  have hlo : a + i * d / (m + 1) ≤ σ := by
    have : (i : ℝ) * d / (m + 1) ≤ σ - a := by
      rw [div_le_iff₀ hn]; rw [hq, le_div_iff₀ hd0] at hfl; nlinarith
    linarith
  have hhi : σ < a + (i + 1) * d / (m + 1) := by
    have : σ - a < ((i : ℝ) + 1) * d / (m + 1) := by
      rw [lt_div_iff₀ hn]; rw [hq, div_lt_iff₀ hd0] at hfl2; nlinarith
    linarith
  have him : i ≤ m + 1 := by
    have : q ≤ (m : ℝ) + 1 := by
      rw [hq, div_le_iff₀ hd0]; nlinarith
    have : (i : ℝ) ≤ (m : ℝ) + 1 := le_trans hfl this
    exact_mod_cast this
  have hb1 := hbord S hV i him
  -- i ≠ m+1 : sinon σ = 1 − a exactement, à distance 0 du bord
  have him2 : i < m + 1 := by
    rcases Nat.lt_or_eq_of_le him with h | h
    · exact h
    · exfalso
      have : (i : ℝ) = (m : ℝ) + 1 := by rw [h]; push_cast; ring
      have e : a + (i : ℝ) * d / (m + 1) = 1 - a := by
        rw [this, mul_div_cancel_left₀ _ hn.ne']; simp only [d]; ring
      have : σ = 1 - a := by linarith
      rw [← hσ, show σ - (a + (i : ℝ) * d / (m + 1)) = 0 by linarith] at hb1
      simp at hb1
      linarith [show (0:ℝ) < (2 * k + 4) / ((m : ℝ) + 1) ^ 2 by positivity]
  have hb2 := hbord S hV (i + 1) (by omega)
  refine ⟨i, him2, ?_, ?_⟩
  · have : 0 ≤ σ - (a + i * d / (m + 1)) := by linarith
    rw [abs_of_nonneg this] at hb1
    linarith
  · push_cast at hb2
    have : σ - (a + ((i : ℝ) + 1) * d / (m + 1)) < 0 := by linarith
    rw [abs_of_neg this] at hb2
    linarith

/-- **Proposition 8.1 de PREUVE_DIM2 (forme liste)** : si les exclusions sont réalisées,
|Q| ≥ A = ∏ (lettres du préfixe). -/
theorem Q_ge_A (k m K M r Cmax : ℕ) (a X ρ η α : ℝ) (Y Pk Pn U Wl : Finset ι) (ℓ : ι → ℕ)
    (hm : Even m)
    (hYn : Disjoint Y Pn) (hYk : Disjoint Y Pk) (hnk : Disjoint Pn Pk)
    (hk : Pk.card = k) (hn : Pn.card = m + 1)
    (hX : 0 < X) (ha0 : 0 < a) (hK : (K : ℝ) = (1 - a) * X)
    (ha : (2 * k + 1) / ((m : ℝ) + 1) ^ 2 ≤ a)
    (hpre : ∀ i ∈ Pk, X / ((m : ℝ) + 1) ^ 2 ≤ ℓ i ∧ (ℓ i : ℝ) ≤ 2 * X / ((m : ℝ) + 1) ^ 2)
    (hpaq : ∀ i ∈ Pn, (1 - 2 * a) * X / ((m : ℝ) + 1) ≤ ℓ i ∧
      (ℓ i : ℝ) ≤ (1 - 2 * a) * X / ((m : ℝ) + 1) + X / ((m : ℝ) + 1) ^ 3)
    -- exclusions (7.1), poids w = ℓ / X
    (hM : (Vis Y (fun j => (ℓ j : ℝ) / X) a).card ≤ M)
    (hbord : ∀ S ∈ Vis Y (fun j => (ℓ j : ℝ) / X) a, ∀ i ≤ m + 1,
      (2 * k + 4) / ((m : ℝ) + 1) ^ 2 <
        |∑ j ∈ S, (ℓ j : ℝ) / X - (a + i * (1 - 2 * a) / (m + 1))|)
    (hdemi : ∀ S ∈ Vis Y (fun j => (ℓ j : ℝ) / X) a, 2 * α < |∑ j ∈ S, (ℓ j : ℝ) / X - 1 / 2|)
    (hsusp : ∀ i, Suspect m M α i → ∀ S ∈ Vis Y (fun j => (ℓ j : ℝ) / X) a,
      ¬ (∑ j ∈ S, (ℓ j : ℝ) / X ∈ Set.Ico (a + i * (1 - 2 * a) / (m + 1)) (a + (i + 1) * (1 - 2 * a) / (m + 1))) ∧
      ¬ (∑ j ∈ S, (ℓ j : ℝ) / X ∈ Set.Ico (a + ((m - i : ℕ) : ℝ) * (1 - 2 * a) / (m + 1))
          (a + (((m - i : ℕ) : ℝ) + 1) * (1 - 2 * a) / (m + 1))))
    (hα : 1 / (2 * ((m : ℝ) + 1)) ≤ α)
    (hP : Penal3 Y (fun j => (ℓ j : ℝ) / X) a ((m : ℝ) + 1))
    (hη0 : 0 < η) (hwη : ∀ i ∈ Y, η ≤ (ℓ i : ℝ) / X)
    (haρ : a ≤ ρ / 5) (hnρ : 1 / ((m : ℝ) + 1) ≤ ρ / 10)
    (haη : 1 / ((m : ℝ) + 1) + a ≤ η) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 1000)
    (hH : ∀ i ∈ Y, ¬ (1 / 2 ≤ (ℓ i : ℝ) / X ∧ (ℓ i : ℝ) / X ≤ 1 / 2 + ρ))
    (hUY : U ⊆ Y) (hUc : U.card = r)
    (hUw : ∀ u ∈ U, (1 / 2 - 2 * ρ) / r ≤ (ℓ u : ℝ) / X ∧ (ℓ u : ℝ) / X ≤ (1 / 2 - 199 * ρ / 100) / r)
    (hr : 3 / ρ ≤ r)
    (hWY : Wl ⊆ Y \ U) (hWw : ∀ x ∈ Wl, 1 / 100 ≤ (ℓ x : ℝ) / X ∧ (ℓ x : ℝ) / X ≤ 24 / 100)
    (hWs : 51 / 100 < ∑ x ∈ Wl, (ℓ x : ℝ) / X)
    (hC : ((Y \ U).filter (fun i => (ℓ i : ℝ) / X < 1 / 2)).card ≤ Cmax)
    (hcount : ∀ l : ℕ, 3 / 100 * (r : ℝ) < l → (2 : ℝ) ^ Cmax * (995 / 1000) ^ l < 1) :
    (∏ i ∈ Pk, (ℓ i : ℤ)) ≤ |Del (Y ∪ Pn ∪ Pk) ℓ (h k) K| := by
  have ha1 : a < 1 / 2 := by linarith
  have hηa : a ≤ η := by
    have : (0:ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    linarith
  have hY := hY_de_bords Y ℓ X a η k m hX ha0 ha1 hηa hwη hbord
  rw [plateau k m K a X Y Pk Pn ℓ hYn hYk hnk hk hn hX ha0 ha1 hK ha hpre hpaq hY]
  simp_rw [Pcell_eq_PcW]
  have hs := somme_ne_zero Y U Wl (fun j => (ℓ j : ℝ) / X) a ρ η α m M r Cmax hm hM hdemi hsusp hα hP
    hη0 hwη ha0 haρ hnρ haη hρ0 hρ hH hUY hUc hUw hr hWY hWw hWs hC hcount
  rw [abs_mul]
  have hA : 0 ≤ ∏ i ∈ Pk, (ℓ i : ℤ) := prod_nonneg (fun i _ => by positivity)
  rw [abs_of_nonneg hA]
  have : 1 ≤ |∑ i ∈ range (m + 1), (-1) ^ (m - i) * (m.choose i : ℤ) *
      PcW Y (fun j => (ℓ j : ℝ) / X) a m i| := Int.one_le_abs hs
  nlinarith

end SelbergN

#print axioms SelbergN.somme_ne_zero
#print axioms SelbergN.Q_ge_A
