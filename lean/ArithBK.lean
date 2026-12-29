import Couplage
import Petits
open Finset Real Harmonique PolyA CribleB

/-!
# Théorème B : instanciation arithmétique (§ 10.1–10.3)
Découpage des premiers p ≤ z par t_p = log p / log z :
bandes (rang ⌈t_p D₀⌉ ∈ (j₀, K]), petits premiers (rang ≤ j₀) en blocs dyadiques
t_p ∈ (h 2^{−i−1}, h 2^{−i}] (h = j₀/D₀), grands premiers (rang > K) ignorés.
Le crible : Θ(S) = G₁(S) · ∏_i U_{bloc i, s₀+2i}(S).
-/

namespace CribleBK

lemma sum_dyadic (s0 : ℕ) (I : Finset ℕ) :
    ∑ i ∈ I, ((s0 : ℝ) + 2 * i) / 2 ^ i ≤ 2 * s0 + 4 := by
  have key : ∀ n : ℕ, ∑ i ∈ range n, ((s0 : ℝ) + 2 * i) / 2 ^ i =
      2 * s0 + 4 - (2 * s0 + 4 * n + 4) / 2 ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; field_simp; ring
  obtain ⟨M, hM⟩ : ∃ M, I ⊆ range M := ⟨I.sup id + 1, fun i hi => mem_range.2
    (Nat.lt_succ_of_le (le_sup (f := id) hi))⟩
  calc ∑ i ∈ I, ((s0 : ℝ) + 2 * i) / 2 ^ i ≤ ∑ i ∈ range M, ((s0 : ℝ) + 2 * i) / 2 ^ i :=
        sum_le_sum_of_subset_of_nonneg hM (fun i _ _ => by positivity)
    _ = 2 * s0 + 4 - (2 * s0 + 4 * M + 4) / 2 ^ M := key M
    _ ≤ 2 * s0 + 4 := by have : 0 ≤ (2 * (s0 : ℝ) + 4 * M + 4) / 2 ^ M := by positivity
                         linarith


/-- Configuration : z, K, j₀, s₀, N et la donnée. -/
structure Cfg where
  z : ℝ
  K : ℕ
  j0 : ℕ
  s0 : ℕ
  N : ℕ
  Dn : Donnee
  κ : ℕ

namespace Cfg
variable (c : Cfg)

def D0 : ℕ := c.K + (c.s0 + 3) * c.j0
noncomputable def lz : ℝ := Real.log c.z
noncomputable def tp (p : Pr c.z) : ℝ := Real.log ((p : ℕ) : ℝ) / c.lz
noncomputable def rkp (p : Pr c.z) : ℕ := ⌈c.tp p * c.D0⌉₊
def isBand (p : Pr c.z) : Prop := c.j0 < c.rkp p ∧ c.rkp p ≤ c.K
def isSmall (p : Pr c.z) : Prop := c.rkp p ≤ c.j0
def isLarge (p : Pr c.z) : Prop := c.K < c.rkp p
noncomputable instance (p : Pr c.z) : Decidable (c.isBand p) := by unfold isBand; infer_instance
noncomputable instance (p : Pr c.z) : Decidable (c.isSmall p) := by unfold isSmall; infer_instance
noncomputable instance (p : Pr c.z) : Decidable (c.isLarge p) := by unfold isLarge; infer_instance

noncomputable def band (p : Pr c.z) : Option (Fin c.K) :=
  if h : c.isBand p then some ⟨c.rkp p - 1, by unfold isBand at h; omega⟩ else none

noncomputable def hh : ℝ := (c.j0 : ℝ) / c.D0
/-- Indice de bloc d'un petit premier : 2^i ≤ h/t_p < 2^{i+1}. -/
noncomputable def bi (p : Pr c.z) : ℕ := Nat.log 2 ⌊c.hh / c.tp p⌋₊
noncomputable def blk (i : ℕ) : Finset (Pr c.z) := univ.filter (fun p => c.isSmall p ∧ c.bi p = i)
noncomputable def Iblk : Finset ℕ := (univ.filter c.isSmall).image c.bi
noncomputable def bandset : Finset (Pr c.z) := univ.filter (fun p => c.band p ≠ none)
noncomputable def largeset : Finset (Pr c.z) := univ.filter c.isLarge

noncomputable def g (p : Pr c.z) : ℝ := c.Dn.g p
noncomputable def ell (p : Pr c.z) : ℝ := c.Dn.ell p
noncomputable def Gj (j : Fin c.K) : ℝ := ∑ p ∈ univ.filter (fun p => c.band p = some j), c.g p
noncomputable def lj (j : Fin c.K) : ℝ := ∑ p ∈ univ.filter (fun p => c.band p = some j), c.ell p
noncomputable def lam (j : Fin c.K) : ℝ := (c.κ : ℝ) / ((j : ℕ) + 1 : ℝ)
noncomputable def θ (j : Fin c.K) : ℝ := if c.Gj j ≤ c.lam j then 1 else c.lam j / c.Gj j
noncomputable def aj (j : Fin c.K) : ℝ := c.lam j - c.θ j * c.Gj j

noncomputable def C : Cpl (Pr c.z) c.K := ⟨c.band, c.θ, c.aj, c.N⟩

/-- Le crible Θ (§ 10.3). -/
noncomputable def Θ (P : Pol c.K) (S : Finset (Pr c.z)) : ℝ :=
  c.C.G1 P S * ∏ i ∈ c.Iblk, U (c.blk i) (c.s0 + 2 * i) S

/-! ### Propriétés élémentaires du découpage -/

lemma band_eq_some {p : Pr c.z} {j : Fin c.K} (h : c.band p = some j) :
    c.isBand p ∧ c.rkp p = (j : ℕ) + 1 := by
  unfold band at h
  split_ifs at h with hb
  · cases h; refine ⟨hb, ?_⟩; simp only; unfold isBand at hb; omega

lemma band_ne_none_iff (p : Pr c.z) : c.band p ≠ none ↔ c.isBand p := by
  unfold band; split_ifs with h <;> simp [h]

lemma D0_pos (hj0 : 1 ≤ c.j0) : (0 : ℝ) < c.D0 := by
  unfold D0; have : 1 ≤ c.K + (c.s0 + 3) * c.j0 := by nlinarith
  exact_mod_cast this

lemma hh_pos (hj0 : 1 ≤ c.j0) : 0 < c.hh := div_pos (by exact_mod_cast hj0) (c.D0_pos hj0)

lemma hh_le_one (hj0 : 1 ≤ c.j0) : c.hh ≤ 1 := by
  unfold hh; rw [div_le_one (c.D0_pos hj0)]; unfold D0; push_cast; nlinarith

variable (hz : 1 < c.z) (hj0 : 1 ≤ c.j0)
include hz

lemma lz_pos : 0 < c.lz := Real.log_pos hz

lemma logp_pos (p : Pr c.z) : 0 < Real.log ((p : ℕ) : ℝ) :=
  Real.log_pos (by exact_mod_cast (prime_of_Pr p).one_lt)

lemma tp_pos (p : Pr c.z) : 0 < c.tp p := div_pos (c.logp_pos hz p) (c.lz_pos hz)

lemma logp_eq (p : Pr c.z) : Real.log ((p : ℕ) : ℝ) = c.tp p * c.lz := by
  unfold tp; field_simp [(c.lz_pos hz).ne']

include hj0

lemma tp_le_rk (p : Pr c.z) : c.tp p ≤ c.rkp p / c.D0 := by
  rw [le_div_iff₀ (c.D0_pos hj0)]; exact Nat.le_ceil _

lemma rk_sub_lt (p : Pr c.z) (n : ℕ) (h : n < c.rkp p) : (n : ℝ) / c.D0 < c.tp p := by
  rw [div_lt_iff₀ (c.D0_pos hj0)]; exact Nat.lt_ceil.1 h

/-- Niveau d'un premier de bande. -/
lemma log_band {p : Pr c.z} {j : Fin c.K} (h : c.band p = some j) :
    Real.log ((p : ℕ) : ℝ) ≤ ((j : ℕ) + 1) * (c.lz / c.D0) := by
  rw [c.logp_eq hz p]
  have h1 := c.tp_le_rk hz hj0 p
  rw [(c.band_eq_some h).2] at h1; push_cast at h1
  calc c.tp p * c.lz ≤ ((j : ℕ) + 1) / c.D0 * c.lz :=
        mul_le_mul_of_nonneg_right h1 (c.lz_pos hz).le
    _ = _ := by ring

lemma small_tp {p : Pr c.z} (h : c.isSmall p) : c.tp p ≤ c.hh := by
  have := c.tp_le_rk hz hj0 p
  unfold hh; refine le_trans this ?_
  apply div_le_div_of_nonneg_right _ (c.D0_pos hj0).le; exact_mod_cast h

/-- Encadrement dyadique d'un petit premier du bloc i. -/
lemma small_bi {p : Pr c.z} (h : c.isSmall p) :
    (2 : ℝ) ^ c.bi p ≤ c.hh / c.tp p ∧ c.hh / c.tp p < (2 : ℝ) ^ (c.bi p + 1) := by
  have htp := c.tp_pos hz p
  have hr : 1 ≤ c.hh / c.tp p := by rw [le_div_iff₀ htp, one_mul]; exact c.small_tp hz hj0 h
  have hfl : 1 ≤ ⌊c.hh / c.tp p⌋₊ := Nat.le_floor (by exact_mod_cast hr)
  constructor
  · calc (2 : ℝ) ^ c.bi p = ((2 ^ c.bi p : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊c.hh / c.tp p⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      _ ≤ c.hh / c.tp p := Nat.floor_le (by linarith)
  · calc c.hh / c.tp p < (⌊c.hh / c.tp p⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ ((2 ^ (c.bi p + 1) : ℕ) : ℝ) := by
          have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊c.hh / c.tp p⌋₊
          exact_mod_cast this
      _ = (2 : ℝ) ^ (c.bi p + 1) := by push_cast; rfl

lemma log_small {p : Pr c.z} (h : c.isSmall p) :
    Real.log ((p : ℕ) : ℝ) ≤ c.hh / 2 ^ c.bi p * c.lz := by
  rw [c.logp_eq hz p]
  apply mul_le_mul_of_nonneg_right _ (c.lz_pos hz).le
  have := (c.small_bi hz hj0 h).1
  have htp := c.tp_pos hz p
  rw [le_div_iff₀ htp] at this
  rw [le_div_iff₀ (by positivity)]; linarith

end Cfg

/-! ### Le crible Θ : propriétés (support, niveau < 2, bornes, positivité) -/
namespace Cfg
variable (c : Cfg)

lemma g_nonneg (p : Pr c.z) : 0 ≤ c.g p := c.Dn.g_nonneg _ (prime_of_Pr p)
lemma g_lt_one (p : Pr c.z) : c.g p < 1 := c.Dn.g_lt_one _ (prime_of_Pr p)

lemma Gj_nonneg (j : Fin c.K) : 0 ≤ c.Gj j := sum_nonneg fun p _ => c.g_nonneg p
lemma lam_nonneg (j : Fin c.K) : 0 ≤ c.lam j := by unfold lam; positivity
lemma lam_le_k (j : Fin c.K) : c.lam j ≤ c.κ := by
  unfold lam; apply div_le_self (Nat.cast_nonneg _)
  have : (0:ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  linarith

lemma θ_nonneg (j : Fin c.K) : 0 ≤ c.θ j := by
  unfold θ; split_ifs; norm_num; exact div_nonneg (c.lam_nonneg j) (c.Gj_nonneg j)
lemma θ_le_one (j : Fin c.K) : c.θ j ≤ 1 := by
  unfold θ; split_ifs with h; norm_num
  push_neg at h; rw [div_le_one (lt_of_le_of_lt (c.lam_nonneg j) h)]; exact h.le
lemma θG_le (j : Fin c.K) : c.θ j * c.Gj j ≤ c.lam j := by
  unfold θ; split_ifs with h; linarith
  push_neg at h; rw [div_mul_cancel₀ _ (lt_of_le_of_lt (c.lam_nonneg j) h).ne']
lemma aj_nonneg (j : Fin c.K) : 0 ≤ c.aj j := by unfold aj; linarith [c.θG_le j]
lemma aj_le_lam (j : Fin c.K) : c.aj j ≤ c.lam j := by
  unfold aj; nlinarith [c.θ_nonneg j, c.Gj_nonneg j]
lemma aj_le (hN : 4 * c.κ + 4 ≤ c.N) (j : Fin c.K) : c.aj j ≤ c.N / 2 := by
  have : (4 * c.κ + 4 : ℝ) ≤ c.N := by exact_mod_cast hN
  have : (0 : ℝ) ≤ c.κ := Nat.cast_nonneg _
  linarith [c.aj_le_lam j, c.lam_le_k j]

lemma C_hyp (hN : 4 * c.κ + 4 ≤ c.N) :
    (∀ j, 0 ≤ c.C.θ j) ∧ (∀ j, c.C.θ j ≤ 1) ∧ (∀ j, 0 ≤ c.C.a j) ∧ 0 < c.C.N ∧
      (∀ j, c.C.a j ≤ c.C.N / 2) :=
  ⟨c.θ_nonneg, c.θ_le_one, c.aj_nonneg, by show 0 < c.N; omega, c.aj_le hN⟩

/-- Moyenne de G₁ (couplage complet). -/
noncomputable def EG (P : Pol c.K) : ℝ := c.C.cN * ∑ R, wt (c.C.q2 c.g) R * ev P (prof c.C.tau R)
/-- Moyenne du masque du bloc i. -/
noncomputable def EB (i : ℕ) : ℝ := ∑ T, cU (c.blk i) (c.s0 + 2 * i) T * ∏ p ∈ T, c.g p
/-- Borne des coefficients du crible. -/
noncomputable def MG (P : Pol c.K) : ℝ :=
  c.C.cN * (∑ u ∈ P.support, |P u|) * ∏ x : Fin c.K × Fin c.C.N, (1 + c.C.a x.1 / c.C.N)

variable (hz : 1 < c.z) (hj0 : 1 ≤ c.j0) (hs0 : Even c.s0) (hN : 4 * c.κ + 4 ≤ c.N)
  (P : Pol c.K) (hW : Wt P (2 * c.K)) (hP : ∀ x, 0 ≤ ev P x) (hP0 : ev P 0 = 1)

include hz hj0 hN hW in
theorem ML_Theta :
    ML (fun p : Pr c.z => Real.log ((p : ℕ) : ℝ)) c.g (c.Θ P)
      (c.bandset ∪ c.Iblk.biUnion c.blk) (c.MG P * 1)
      (2 * c.K * (c.lz / c.D0) + ∑ i ∈ c.Iblk, (c.s0 + 2 * i : ℕ) * (c.hh / 2 ^ i * c.lz))
      (c.EG P * ∏ i ∈ c.Iblk, c.EB i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := c.C_hyp hN
  have hG : ML (fun p : Pr c.z => Real.log ((p : ℕ) : ℝ)) c.g (c.C.G1 P) c.bandset (c.MG P)
      (2 * c.K * (c.lz / c.D0)) (c.EG P) := by
    refine ⟨c.C.lamG P, fun S => c.C.G1_eq P S, ?_, fun T => c.C.lamG_bound h1 h2 h3 h4 h5 P T, ?_⟩
    · intro T hT
      have := c.C.lamG_supp P hW (fun p : Pr c.z => Real.log ((p : ℕ) : ℝ)) (c.lz / c.D0)
        (div_nonneg (c.lz_pos hz).le (c.D0_pos hj0).le)
        (fun p j hpj => c.log_band hz hj0 hpj) T hT
      exact ⟨this.1, by rw [mul_assoc] at this ⊢; exact this.2⟩
    · exact c.C.lamG_moy P c.g
  have hB : ML (fun p : Pr c.z => Real.log ((p : ℕ) : ℝ)) c.g
      (fun S => ∏ i ∈ c.Iblk, U (c.blk i) (c.s0 + 2 * i) S) (c.Iblk.biUnion c.blk) 1
      (∑ i ∈ c.Iblk, (c.s0 + 2 * i : ℕ) * (c.hh / 2 ^ i * c.lz)) (∏ i ∈ c.Iblk, c.EB i) := by
    apply ML_prod
    · intro i _ j _ hij
      rw [disjoint_left]; intro p hi hj
      simp only [blk, mem_filter] at hi hj; exact hij (hi.2.2.symm.trans hj.2.2)
    · intro i _
      apply ML_U
      · exact mul_nonneg (div_nonneg (c.hh_pos hj0).le (by positivity)) (c.lz_pos hz).le
      · intro p hp
        simp only [blk, mem_filter, mem_univ, true_and] at hp
        have := c.log_small hz hj0 hp.1; rw [hp.2] at this; exact this
  have hd : Disjoint c.bandset (c.Iblk.biUnion c.blk) := by
    rw [disjoint_left]; intro p hb hs
    simp only [bandset, mem_filter, mem_univ, true_and] at hb
    obtain ⟨i, _, hi⟩ := mem_biUnion.1 hs
    simp only [blk, mem_filter, mem_univ, true_and] at hi
    have := (c.band_ne_none_iff p).1 hb
    unfold isBand at this; unfold isSmall at hi; omega
  exact ML_mul hd hG hB

include hz hj0 hN hW in
lemma level_le :
    2 * c.K * (c.lz / c.D0) + ∑ i ∈ c.Iblk, (c.s0 + 2 * i : ℕ) * (c.hh / 2 ^ i * c.lz) ≤
      2 * c.lz := by
  have hl := c.lz_pos hz
  have hD := c.D0_pos hj0
  have e : ∑ i ∈ c.Iblk, ((c.s0 + 2 * i : ℕ) : ℝ) * (c.hh / 2 ^ i * c.lz) =
      c.hh * c.lz * ∑ i ∈ c.Iblk, ((c.s0 : ℝ) + 2 * i) / 2 ^ i := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; push_cast; ring
  rw [e]
  have hs := sum_dyadic c.s0 c.Iblk
  have hhl : 0 ≤ c.hh * c.lz := mul_nonneg (c.hh_pos hj0).le hl.le
  calc 2 * c.K * (c.lz / c.D0) + c.hh * c.lz * ∑ i ∈ c.Iblk, ((c.s0 : ℝ) + 2 * i) / 2 ^ i
      ≤ 2 * c.K * (c.lz / c.D0) + c.hh * c.lz * (2 * c.s0 + 4) :=
        by linarith [mul_le_mul_of_nonneg_left hs hhl]
    _ = (2 * c.K + (2 * c.s0 + 4) * c.j0) / c.D0 * c.lz := by unfold hh; field_simp
    _ ≤ 2 * c.lz := by
        apply mul_le_mul_of_nonneg_right _ hl.le
        rw [div_le_iff₀ hD]; unfold D0; push_cast
        have : (0:ℝ) ≤ c.j0 := Nat.cast_nonneg _
        linarith

include hz hj0 hs0 hN hW hP hP0 in
/-- **Le crible linéaire du § 10.3** : S(z) ≤ X₀ E_gΘ + M Σ_{d | P(z), d ≤ z²} |r_d|. -/
theorem crible_Theta :
    c.Dn.S c.z ≤ c.Dn.X0 * (c.EG P * ∏ i ∈ c.Iblk, c.EB i) + (c.MG P * 1) * c.Dn.Rerr c.z 2 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := c.C_hyp hN
  apply crible_lineaire c.Dn c.z 2 (by linarith) (c.Θ P) _ _ _ _ (c.ML_Theta hz hj0 hN P hW)
  · intro S
    exact mul_nonneg (c.C.G1_nonneg h1 h2 h3 h4 h5 P hP S)
      (prod_nonneg fun i _ => U_nonneg _ _ (by
        rcases hs0 with ⟨k, hk⟩; exact ⟨k + i, by omega⟩) S)
  · unfold Θ
    rw [prod_eq_one (fun i _ => U_zero _ _ _ (empty_inter _)), mul_one]
    exact c.C.G1_empty h1 h2 h3 h4 h5 P hP hP0
  · exact c.level_le hz hj0 hN P hW

end Cfg

/-! ### Estimations tirées de (Ω) -/
namespace Cfg
variable (c : Cfg)

lemma ell_nonneg (p : Pr c.z) : 0 ≤ c.ell p := by
  unfold ell Donnee.ell
  have h0 : 0 ≤ c.Dn.g p := c.Dn.g_nonneg _ (prime_of_Pr p)
  have h1 : c.Dn.g p < 1 := c.Dn.g_lt_one _ (prime_of_Pr p)
  have : Real.log (1 - c.Dn.g p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  linarith

lemma one_sub_g_eq (p : Pr c.z) : 1 - c.g p = Real.exp (- c.ell p) := by
  have h1 : c.Dn.g p < 1 := c.Dn.g_lt_one _ (prime_of_Pr p)
  unfold ell Donnee.ell; rw [neg_neg, Real.exp_log (by linarith)]; rfl

lemma g_le_ell (p : Pr c.z) : c.g p ≤ c.ell p := by
  have := Real.add_one_le_exp (- c.ell p)
  rw [← c.one_sub_g_eq] at this; linarith

/-- ℓ − g ≤ ℓ g (équivaut à 1 + ℓ ≤ e^ℓ). -/
lemma ell_sub_g (p : Pr c.z) : c.ell p - c.g p ≤ c.ell p * c.g p := by
  have h1 := Real.add_one_le_exp (c.ell p)
  have h2 : Real.exp (c.ell p) * (1 - c.g p) = 1 := by
    rw [c.one_sub_g_eq, ← Real.exp_add]; simp
  have h3 : 0 ≤ 1 - c.g p := by linarith [c.g_lt_one p]
  have h4 := c.ell_nonneg p
  nlinarith [mul_le_mul_of_nonneg_right h1 h3]

lemma prod_one_sub_g (A : Finset (Pr c.z)) :
    ∏ p ∈ A, (1 - c.g p) = Real.exp (- ∑ p ∈ A, c.ell p) := by
  rw [← sum_neg_distrib, Real.exp_sum]; exact prod_congr rfl fun p _ => c.one_sub_g_eq p

/-- (Ω) appliquée à une partie des premiers contenue dans [w, y]. -/
lemma Omega_sub {B0 : ℝ} (hΩ : c.Dn.Omega c.κ B0 c.z) (A : Finset (Pr c.z)) (w y : ℝ)
    (hw : 2 ≤ w) (hwy : w ≤ y) (hy : y ≤ c.z) (hA : ∀ p ∈ A, w ≤ ((p : ℕ) : ℝ) ∧ ((p : ℕ) : ℝ) ≤ y) :
    ∑ p ∈ A, c.ell p ≤ (c.κ : ℝ) * Real.log (Real.log y / Real.log w) + B0 / Real.log w := by
  refine le_trans ?_ (hΩ w y hw hwy hy)
  rw [show ∑ p ∈ A, c.ell p = ∑ n ∈ A.map (Function.Embedding.subtype _), c.Dn.ell n by
    rw [sum_map]; rfl]
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_map.1 hn
    simp only [mem_filter]; exact ⟨p.2, hA p hp⟩
  · intro n hn _
    simp only [mem_filter] at hn
    have h0 := c.Dn.g_nonneg n (mem_premiers.1 hn.1).1
    have h1 := c.Dn.g_lt_one n (mem_premiers.1 hn.1).1
    unfold Donnee.ell
    have : Real.log (1 - c.Dn.g n) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    linarith

/-- (Ω) au singleton : ℓ_p ≤ B₀ / log p. -/
lemma ell_le_single {B0 : ℝ} (hΩ : c.Dn.Omega c.κ B0 c.z) (p : Pr c.z) :
    c.ell p ≤ B0 / Real.log ((p : ℕ) : ℝ) := by
  have h2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (prime_of_Pr p).two_le
  have hz : ((p : ℕ) : ℝ) ≤ c.z := (mem_premiers.1 p.2).2
  have := c.Omega_sub hΩ {p} _ _ h2 le_rfl hz (fun q hq => by rw [mem_singleton.1 hq]; simp)
  rw [sum_singleton] at this
  have hl : Real.log ((p : ℕ) : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [div_self hl, Real.log_one, mul_zero, zero_add] at this; exact this

lemma le_of_log_le {x : ℝ} (hx : 0 < x) {t : ℝ} (h : t ≤ Real.log x) : Real.exp t ≤ x := by
  rw [← Real.exp_log hx]; exact Real.exp_le_exp.2 h

variable (hz : 1 < c.z) (hj0 : 1 ≤ c.j0) (hjK : c.j0 ≤ c.K)
  {B0 : ℝ} (hB0 : 0 < B0) (hΩ : c.Dn.Omega c.κ B0 c.z)
  (hzbig : Real.log 2 ≤ c.j0 / c.D0 * c.lz)

include hz in
lemma exp_lz : Real.exp c.lz = c.z := Real.exp_log (by linarith)

include hz hj0 hjK hzbig in
lemma two_le_exp (x : ℝ) (hx : (c.j0 : ℝ) / c.D0 ≤ x) : 2 ≤ Real.exp (x * c.lz) := by
  have hl := c.lz_pos hz
  calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    _ ≤ Real.exp (x * c.lz) := Real.exp_le_exp.2 (le_trans hzbig
        (mul_le_mul_of_nonneg_right hx hl.le))

include hz hj0 hjK hB0 hΩ hzbig in
/-- Grands premiers : Σ ℓ ≤ 2 log(D₀/K) + B₀D₀/(K log z). -/
lemma large_sum :
    ∑ p ∈ c.largeset, c.ell p ≤ (c.κ : ℝ) * Real.log ((c.D0 : ℝ) / c.K) + B0 * c.D0 / (c.K * c.lz) := by
  have hl := c.lz_pos hz
  have hD := c.D0_pos hj0
  have hK : (0 : ℝ) < c.K := by exact_mod_cast (show 0 < c.K by omega)
  have hw := c.two_le_exp hz hj0 hjK hzbig (c.K / c.D0)
    (div_le_div_of_nonneg_right (by exact_mod_cast hjK) hD.le)
  have hwz : Real.exp (c.K / c.D0 * c.lz) ≤ c.z := by
    rw [← c.exp_lz hz]; apply Real.exp_le_exp.2
    have : (c.K : ℝ) / c.D0 ≤ 1 := by rw [div_le_one hD]; unfold D0; push_cast; nlinarith
    nlinarith
  have := c.Omega_sub hΩ c.largeset _ _ hw hwz le_rfl (fun p hp => by
    simp only [largeset, mem_filter, mem_univ, true_and, isLarge] at hp
    refine ⟨le_of_log_le (by exact_mod_cast (prime_of_Pr p).pos) ?_, (mem_premiers.1 p.2).2⟩
    rw [c.logp_eq hz p]
    exact mul_le_mul_of_nonneg_right (c.rk_sub_lt hz hj0 p c.K hp).le hl.le)
  have hlz : Real.log c.z = c.lz := rfl
  rw [Real.log_exp, hlz] at this
  convert this using 2
  · congr 1; field_simp
  · field_simp

include hz hj0 hjK hB0 hΩ hzbig in
/-- Tous les premiers de bande : Σ ℓ ≤ 2 log(K/j₀) + B₀D₀/(j₀ log z). -/
lemma band_sum :
    ∑ p ∈ c.bandset, c.ell p ≤ (c.κ : ℝ) * Real.log ((c.K : ℝ) / c.j0) + B0 * c.D0 / (c.j0 * c.lz) := by
  have hl := c.lz_pos hz
  have hD := c.D0_pos hj0
  have hj : (0 : ℝ) < c.j0 := by exact_mod_cast hj0
  have hw := c.two_le_exp hz hj0 hjK hzbig (c.j0 / c.D0) le_rfl
  have hwy : Real.exp (c.j0 / c.D0 * c.lz) ≤ Real.exp (c.K / c.D0 * c.lz) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast hjK) hD.le) hl.le)
  have hyz : Real.exp (c.K / c.D0 * c.lz) ≤ c.z := by
    rw [← c.exp_lz hz]; apply Real.exp_le_exp.2
    have : (c.K : ℝ) / c.D0 ≤ 1 := by rw [div_le_one hD]; unfold D0; push_cast; nlinarith
    nlinarith
  have := c.Omega_sub hΩ c.bandset _ _ hw hwy hyz (fun p hp => by
    simp only [bandset, mem_filter, mem_univ, true_and] at hp
    have hb := (c.band_ne_none_iff p).1 hp
    have hpos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast (prime_of_Pr p).pos
    constructor
    · apply le_of_log_le hpos; rw [c.logp_eq hz p]
      exact mul_le_mul_of_nonneg_right (c.rk_sub_lt hz hj0 p c.j0 hb.1).le hl.le
    · rw [← Real.exp_log hpos]; apply Real.exp_le_exp.2; rw [c.logp_eq hz p]
      apply mul_le_mul_of_nonneg_right _ hl.le
      refine le_trans (c.tp_le_rk hz hj0 p) ?_
      exact div_le_div_of_nonneg_right (by exact_mod_cast hb.2) hD.le)
  rw [Real.log_exp, Real.log_exp] at this
  convert this using 2
  · congr 1; field_simp
  · field_simp

include hz hj0 hjK hB0 hΩ hzbig in
/-- Bande de rang j+1 > j₀ : l_j ≤ 2 log((j+1)/j) + B₀D₀/(j log z). -/
lemma lj_le (j : Fin c.K) (hj : c.j0 ≤ (j : ℕ)) :
    c.lj j ≤ (c.κ : ℝ) * Real.log (((j : ℕ) + 1 : ℝ) / (j : ℕ)) + B0 * c.D0 / ((j : ℕ) * c.lz) := by
  have hl := c.lz_pos hz
  have hD := c.D0_pos hj0
  have hjp : (0 : ℝ) < (j : ℕ) := by exact_mod_cast (show 0 < (j : ℕ) by omega)
  have hw := c.two_le_exp hz hj0 hjK hzbig ((j : ℕ) / c.D0)
    (div_le_div_of_nonneg_right (by exact_mod_cast hj) hD.le)
  have hwy : Real.exp ((j : ℕ) / c.D0 * c.lz) ≤ Real.exp (((j : ℕ) + 1) / c.D0 * c.lz) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) hD.le) hl.le)
  have hyz : Real.exp (((j : ℕ) + 1) / c.D0 * c.lz) ≤ c.z := by
    rw [← c.exp_lz hz]; apply Real.exp_le_exp.2
    have : ((j : ℕ) + 1 : ℝ) / c.D0 ≤ 1 := by
      rw [div_le_one hD]; unfold D0; push_cast
      have : ((j : ℕ) : ℝ) + 1 ≤ c.K := by exact_mod_cast j.2
      nlinarith
    nlinarith
  have := c.Omega_sub hΩ (univ.filter (fun p => c.band p = some j)) _ _ hw hwy hyz (fun p hp => by
    simp only [mem_filter, mem_univ, true_and] at hp
    have hb := c.band_eq_some hp
    have hpos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast (prime_of_Pr p).pos
    constructor
    · apply le_of_log_le hpos; rw [c.logp_eq hz p]
      exact mul_le_mul_of_nonneg_right (c.rk_sub_lt hz hj0 p (j : ℕ) (by omega)).le hl.le
    · rw [← Real.exp_log hpos]; apply Real.exp_le_exp.2; rw [c.logp_eq hz p]
      apply mul_le_mul_of_nonneg_right _ hl.le
      have := c.tp_le_rk hz hj0 p; rw [hb.2] at this; push_cast at this; exact this)
  rw [Real.log_exp, Real.log_exp] at this
  unfold lj
  convert this using 2
  · congr 1; field_simp
  · field_simp

include hz hj0 hjK hB0 hΩ hzbig in
/-- Premier de bande : g_p ≤ ℓ_p ≤ B₀D₀/(j₀ log z). -/
lemma g_band_le (p : Pr c.z) (hp : c.band p ≠ none) : c.g p ≤ B0 * c.D0 / (c.j0 * c.lz) := by
  have hl := c.lz_pos hz
  have hD := c.D0_pos hj0
  have hj : (0 : ℝ) < c.j0 := by exact_mod_cast hj0
  have hb := (c.band_ne_none_iff p).1 hp
  have h1 := c.ell_le_single hΩ p
  have hlog : (c.j0 : ℝ) / c.D0 * c.lz ≤ Real.log ((p : ℕ) : ℝ) := by
    rw [c.logp_eq hz p]
    exact mul_le_mul_of_nonneg_right (c.rk_sub_lt hz hj0 p c.j0 hb.1).le hl.le
  have hpos : 0 < (c.j0 : ℝ) / c.D0 * c.lz := by positivity
  calc c.g p ≤ c.ell p := c.g_le_ell p
    _ ≤ B0 / Real.log ((p : ℕ) : ℝ) := h1
    _ ≤ B0 / ((c.j0 : ℝ) / c.D0 * c.lz) := div_le_div_of_nonneg_left hB0.le hpos hlog
    _ = B0 * c.D0 / (c.j0 * c.lz) := by field_simp

include hz hj0 hjK hB0 hΩ hzbig in
/-- Bloc dyadique : charge ≤ c := 2 log 2 + B₀/log 2. -/
lemma blk_sum (i : ℕ) :
    ∑ p ∈ c.blk i, c.ell p ≤ (c.κ : ℝ) * Real.log 2 + B0 / Real.log 2 := by
  have hl := c.lz_pos hz
  have hh := c.hh_pos hj0
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hne : (c.blk i).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne, sum_empty]; positivity
  obtain ⟨p0, hp0⟩ := hne
  set y := Real.exp (c.hh / 2 ^ i * c.lz) with hy
  set w := max 2 (Real.exp (c.hh / 2 ^ (i + 1) * c.lz)) with hw
  have hin : ∀ p ∈ c.blk i, w ≤ ((p : ℕ) : ℝ) ∧ ((p : ℕ) : ℝ) ≤ y := by
    intro p hp
    simp only [blk, mem_filter, mem_univ, true_and] at hp
    have hpos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast (prime_of_Pr p).pos
    have hbi := c.small_bi hz hj0 hp.1
    rw [hp.2] at hbi
    have htp := c.tp_pos hz p
    constructor
    · apply max_le (by exact_mod_cast (prime_of_Pr p).two_le)
      apply le_of_log_le hpos; rw [c.logp_eq hz p]
      apply mul_le_mul_of_nonneg_right _ hl.le
      have := hbi.2; rw [div_lt_iff₀ htp] at this
      rw [div_le_iff₀ (by positivity)]; linarith
    · rw [← Real.exp_log hpos]; apply Real.exp_le_exp.2
      exact c.log_small hz hj0 hp.1 |>.trans (by rw [hp.2])
  have hwy : w ≤ y := (hin p0 hp0).1.trans (hin p0 hp0).2
  have hyz : y ≤ c.z := by
    rw [← c.exp_lz hz, hy]; apply Real.exp_le_exp.2
    have : c.hh / 2 ^ i ≤ 1 := div_le_one_of_le₀ ((c.hh_le_one hj0).trans (one_le_pow₀ (by norm_num)))
      (by positivity)
    nlinarith
  have h := c.Omega_sub hΩ (c.blk i) w y (le_max_left _ _) hwy hyz hin
  refine le_trans h (add_le_add ?_ ?_)
  · -- log y / log w ≤ 2
    have hlw : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) (le_max_left _ _)
    have hlwpos : 0 < Real.log w := lt_of_lt_of_le hl2 hlw
    have hly : Real.log y = c.hh / 2 ^ i * c.lz := by rw [hy, Real.log_exp]
    have e2 : c.hh / 2 ^ i * c.lz = 2 * (c.hh / 2 ^ (i + 1) * c.lz) := by
      rw [pow_succ]; field_simp
    have hratio : Real.log y / Real.log w ≤ 2 := by
      rw [div_le_iff₀ hlwpos, hly]
      rcases le_total 2 (Real.exp (c.hh / 2 ^ (i + 1) * c.lz)) with h2 | h2
      · have : Real.log w = c.hh / 2 ^ (i + 1) * c.lz := by rw [hw, max_eq_right h2, Real.log_exp]
        rw [this, e2]
      · have : c.hh / 2 ^ (i + 1) * c.lz ≤ Real.log 2 := by
          rw [← Real.log_exp (c.hh / 2 ^ (i + 1) * c.lz)]; exact Real.log_le_log (by positivity) h2
        linarith
    have hpos : 0 < Real.log y / Real.log w := by
      apply div_pos _ hlwpos
      have := (hin p0 hp0).1.trans (hin p0 hp0).2
      exact lt_of_lt_of_le hl2 (Real.log_le_log (by norm_num) ((le_max_left _ _).trans this))
    have := Real.log_le_log hpos hratio
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
  · have hlw : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) (le_max_left _ _)
    exact div_le_div_of_nonneg_left hB0.le hl2 hlw

end Cfg
end CribleBK
