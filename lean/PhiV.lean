import Moments

/-!
# Le correcteur Φ_v (§ 4.5 de PREUVE_DIM2) : lemme 4.3 et lemme 5.1, forme générique
Φ_v = A_v ⋆ [U⁻_J G₊ − U⁺_J G₋ − U⁺_{J'} R].
-/

open Finset Harmonique PolyA Bonf LinA Selecteur

namespace PhiV

variable {K : ℕ}

/-- Sur un point à préfixe vide, les masques valent exactement 1. -/
lemma masque_un (L0 : ℕ) (x : Fin K → ℕ) (hx : ∀ j : Fin K, (j : ℕ) + 1 ≤ L0 → x j = 0) :
    ev (Mp K L0) x = 1 ∧ ev (Mm K L0) x = 1 := by
  have hX : ∀ i, ∑ j ∈ blk K L0 i, x j = 0 := fun i =>
    sum_eq_zero (fun j hj => hx j (blk_le' L0 i j hj))
  have hu : ∀ i, ev (Uc (blk K L0) sB i) x = 1 := by
    intro i; rw [ev_Uc, hX i, sum_eq_single 0]
    · simp
    · intro l _ hl; simp [Nat.choose_eq_zero_of_lt (show 0 < l by omega)]
    · simp
  have hd : ∀ i, ev (Dc (blk K L0) sB i) x = 0 := by
    intro i; unfold Dc; rw [ev_cP, hX i, Nat.choose_eq_zero_of_lt (show 0 < sB i by simp [sB])]; simp
  have hspec := fun F hF => (prodD_spec (K := K) (blk K L0) (blk_disj L0) F hF 0 (NB L0)).2.1 x
  have hp : ev (Mp K L0) x = 1 := by
    unfold Mp Up; rw [hspec _ (Supp_Uc _ _)]; exact prod_eq_one (fun i _ => hu i)
  refine ⟨hp, ?_⟩
  unfold Mm Um; rw [ev_sub, ev_sum]
  rw [show ev (prodD (Uc (blk K L0) sB) (NB L0)) x = 1 from hp]
  rw [sum_eq_zero]; · ring
  intro i hi
  rw [hspec _ (Supp_upd _ _ i)]
  apply prod_eq_zero hi; rw [Function.update_self]; exact hd i

def Pre (J : ℕ) : Set (Fin K) := {j | (j : ℕ) + 1 ≤ J}
def Hau (J : ℕ) : Set (Fin K) := {j | J < (j : ℕ) + 1}

lemma Hau_eq (J : ℕ) : (Pre J : Set (Fin K))ᶜ = Hau J := by
  ext j; simp [Pre, Hau]

noncomputable def Phi (J J' : ℕ) (v : Fin K → ℕ) (Gp Gm R : Pol K) : Pol K :=
  sh v (mulD (Mm K J) Gp - mulD (Mp K J) Gm - mulD (Mp K J') R)

lemma ev_inner (J J' : ℕ) (Gp Gm R : Pol K) (hJ' : J' ≤ J)
    (hGp : Supp Gp (Hau J)) (hGm : Supp Gm (Hau J)) (hR : Supp R (Hau J)) (y : Fin K → ℕ) :
    ev (mulD (Mm K J) Gp - mulD (Mp K J) Gm - mulD (Mp K J') R) y =
      ev (Mm K J) y * ev Gp y - ev (Mp K J) y * ev Gm y - ev (Mp K J') y * ev R y := by
  have h1 := (lemme_4_1 K J).2.2.2.1
  have h2 := (lemme_4_1 K J).2.2.2.2.1
  have h3 := (lemme_4_1 K J').2.2.2.1
  have hH : ∀ P : Pol K, Supp P (Hau J) → Supp P (Pre J)ᶜ := fun P hP => by rw [Hau_eq]; exact hP
  have hH' : ∀ P : Pol K, Supp P (Hau J) → Supp P (Pre J')ᶜ := fun P hP =>
    Supp_mono hP (fun j hj => by simp only [Hau, Pre, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hj ⊢; omega)
  rw [ev_sub, ev_sub, ev_mulD _ _ _ h2 (hH _ hGp), ev_mulD _ _ _ h1 (hH _ hGm),
    ev_mulD _ _ _ h3 (hH' _ hR)]

/-- LEMME 5.1 : π(Φ_v) = b_v [π(U⁻_J)π(G₊) − π(U⁺_J)π(G₋) − π(U⁺_{J'})π(R)]. -/
theorem lemme_5_1 (J J' : ℕ) (v : Fin K → ℕ) (Gp Gm R : Pol K) (hJ' : J' ≤ J)
    (hGp : Supp Gp (Hau J)) (hGm : Supp Gm (Hau J)) (hR : Supp R (Hau J)) (κ : ℝ) :
    E κ (Phi J J' v Gp Gm R) =
      b κ v * (E κ (Mm K J) * E κ Gp - E κ (Mp K J) * E κ Gm - E κ (Mp K J') * E κ R) := by
  have h1 := (lemme_4_1 K J).2.2.2.1
  have h2 := (lemme_4_1 K J).2.2.2.2.1
  have h3 := (lemme_4_1 K J').2.2.2.1
  have hH : ∀ P : Pol K, Supp P (Hau J) → Supp P (Pre J)ᶜ := fun P hP => by rw [Hau_eq]; exact hP
  have hH' : ∀ P : Pol K, Supp P (Hau J) → Supp P (Pre J')ᶜ := fun P hP =>
    Supp_mono hP (fun j hj => by simp only [Hau, Pre, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hj ⊢; omega)
  unfold Phi
  rw [E_sh, E_sub, E_sub, E_mulD _ _ _ _ h2 (hH _ hGp), E_mulD _ _ _ _ h1 (hH _ hGm),
    E_mulD _ _ _ _ h3 (hH' _ hR)]
  all_goals rfl

lemma A_v_eq_one (J : ℕ) (v : Fin K → ℕ) (hv : ∀ j : Fin K, J < (j : ℕ) + 1 → v j = 0)
    (x : Fin K → ℕ) (hx : ∀ j : Fin K, (j : ℕ) + 1 ≤ J → x j = v j) : A v x = 1 := by
  unfold A; apply prod_eq_one; intro j _
  by_cases h : (j : ℕ) + 1 ≤ J
  · rw [hx j h]; simp
  · rw [hv j (by omega)]; simp

/-- LEMME 4.3 (b), (c), (d). Hypothèses : G₊, G₋, R ≥ 0 et G₊ − G₋ = G ≤ 1 aux points entiers ;
G, R ne regardent que les coordonnées > J. -/
theorem lemme_4_3 (J J' : ℕ) (v : Fin K → ℕ) (Gp Gm G R : Pol K)
    (hJ' : J' ≤ J) (hv : ∀ j : Fin K, J < (j : ℕ) + 1 → v j = 0) (hv0 : v ≠ 0)
    (hGp : Supp Gp (Hau J)) (hGm : Supp Gm (Hau J)) (hR : Supp R (Hau J))
    (hGp0 : ∀ y, 0 ≤ ev Gp y) (hGm0 : ∀ y, 0 ≤ ev Gm y) (hR0 : ∀ y, 0 ≤ ev R y)
    (hG : ∀ y, ev Gp y - ev Gm y = ev G y) (hG1 : ∀ y, ev G y ≤ 1)
    (hloc : ∀ y y' : Fin K → ℕ, (∀ j : Fin K, J < (j : ℕ) + 1 → y j = y' j) → ev G y = ev G y' ∧ ev R y = ev R y')
    (x : Fin K → ℕ) :
    (¬ (∀ j : Fin K, (j : ℕ) + 1 ≤ J → x j = v j) → ev (Phi J J' v Gp Gm R) x ≤ 0) ∧
    ((∀ j : Fin K, (j : ℕ) + 1 ≤ J → x j = v j) → ev (Phi J J' v Gp Gm R) x = ev G x - ev R x) ∧
    ev (Phi J J' v Gp Gm R) x ≤ (if ∀ j : Fin K, (j : ℕ) + 1 ≤ J → x j = v j then 1 else 0) ∧
    ev (Phi J J' v Gp Gm R) 0 = 0 := by
  have hin := ev_inner J J' Gp Gm R hJ' hGp hGm hR
  have hpt := fun y => (lemme_4_1 K J).1 y
  have hpt' := fun y => (lemme_4_1 K J').1 y
  have hneg : ¬ (∀ j : Fin K, (j : ℕ) + 1 ≤ J → x j = v j) → ev (Phi J J' v Gp Gm R) x ≤ 0 := by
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
  have hpos : (∀ j : Fin K, (j : ℕ) + 1 ≤ J → x j = v j) → ev (Phi J J' v Gp Gm R) x = ev G x - ev R x := by
    intro he
    have hvx : v ≤ x := by
      intro j; by_cases h : (j : ℕ) + 1 ≤ J
      · rw [he j h]
      · rw [hv j (by omega)]; exact Nat.zero_le _
    have hz : ∀ j : Fin K, (j : ℕ) + 1 ≤ J → (x - v) j = 0 := by
      intro j hj; simp only [Pi.sub_apply]; rw [he j hj]; simp
    have hz' : ∀ j : Fin K, (j : ℕ) + 1 ≤ J' → (x - v) j = 0 := fun j hj => hz j (by omega)
    unfold Phi; rw [ev_sh, if_pos hvx, hin, (masque_un J _ hz).1, (masque_un J _ hz).2,
      (masque_un J' _ hz').1, A_v_eq_one J v hv x he]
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


end PhiV

#print axioms PhiV.lemme_4_3
#print axioms PhiV.lemme_5_1
