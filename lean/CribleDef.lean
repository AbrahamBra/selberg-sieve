import Prof
open Finset Real

/-!
# Théorème B : le cadre exact du § 1.1 de PREUVE_DIM2 (convention de H. Li, cadre (Ω) de Ford)
et le lemme du crible linéaire (§ 10.3, dernière inégalité).

Suite finie (a_m)_{m ≥ 1} de réels ≥ 0, z ≥ 2, P(z) = ∏_{p ≤ z} p,
S(z) = Σ_{(m, P(z)) = 1} a_m, A_d = Σ_{d | m} a_m = X₀ g(d) + r_d,
g multiplicative (ici : g(d) = ∏_{p | d} g(p), ce qui est la même chose pour d | P(z)),
0 ≤ g(p) < 1, ℓ_p = −log(1 − g(p)), V(z) = ∏_{p ≤ z} (1 − g(p)).
Condition (Ω) : Σ_{w ≤ p ≤ y} ℓ_p ≤ κ log(log y / log w) + B₀ / log w pour 2 ≤ w ≤ y ≤ z.
F_κ(s) = inf des D tels que : ∀ B₀ > 0, ∃ C, z₀, ∀ z ≥ z₀, ∀ donnée vérifiant (Ω),
S(z) ≤ D X₀ V(z) + C Σ_{d | P(z), d ≤ z^s} |r_d|.
-/

namespace CribleB

/-- Les premiers p ≤ z. -/
noncomputable def premiers (z : ℝ) : Finset ℕ := (range (⌊z⌋₊ + 1)).filter Nat.Prime

lemma mem_premiers {z : ℝ} {p : ℕ} : p ∈ premiers z ↔ p.Prime ∧ (p : ℝ) ≤ z := by
  unfold premiers
  rw [mem_filter, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, (Nat.le_floor_iff' h2.ne_zero).1 h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨(Nat.le_floor_iff' h1.ne_zero).2 h2, h1⟩

/-- P(z) = ∏_{p ≤ z} p. -/
noncomputable def Pz (z : ℝ) : ℕ := ∏ p ∈ premiers z, p

/-- Une donnée de crible (a, g, X₀) au sens du § 1.1. -/
structure Donnee where
  a : ℕ → ℝ
  supp : Finset ℕ
  a_nonneg : ∀ m, 0 ≤ a m
  a_supp : ∀ m, m ∉ supp → a m = 0
  zero_nmem : 0 ∉ supp
  g : ℕ → ℝ
  g_nonneg : ∀ p, p.Prime → 0 ≤ g p
  g_lt_one : ∀ p, p.Prime → g p < 1
  X0 : ℝ
  X0_pos : 0 < X0

namespace Donnee
variable (D : Donnee)

/-- S(z) = Σ_{(m, P(z)) = 1} a_m. -/
noncomputable def S (z : ℝ) : ℝ := ∑ m ∈ D.supp with Nat.Coprime m (Pz z), D.a m
/-- A_d = Σ_{d | m} a_m. -/
noncomputable def Ad (d : ℕ) : ℝ := ∑ m ∈ D.supp with d ∣ m, D.a m
/-- g(d) = ∏_{p | d} g(p) (multiplicativité sur les d sans facteur carré). -/
noncomputable def gd (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, D.g p
/-- r_d = A_d − X₀ g(d). -/
noncomputable def r (d : ℕ) : ℝ := D.Ad d - D.X0 * D.gd d
/-- ℓ_p = −log(1 − g(p)). -/
noncomputable def ell (p : ℕ) : ℝ := - Real.log (1 - D.g p)
/-- V(z) = ∏_{p ≤ z} (1 − g(p)). -/
noncomputable def V (z : ℝ) : ℝ := ∏ p ∈ premiers z, (1 - D.g p)
/-- Condition de dimension κ unilatérale (Ω). -/
def Omega (κ B0 z : ℝ) : Prop :=
  ∀ w y : ℝ, 2 ≤ w → w ≤ y → y ≤ z →
    ∑ p ∈ (premiers z).filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) ≤ y), D.ell p ≤
      κ * Real.log (Real.log y / Real.log w) + B0 / Real.log w
/-- Σ_{d | P(z), d ≤ z^s} |r_d|. -/
noncomputable def Rerr (z s : ℝ) : ℝ :=
  ∑ d ∈ (Pz z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ z ^ s), |D.r d|

end Donnee

/-- « D convient » dans la définition de F_κ(s) (H. Li, p. 1–2 ; Ford, cadre (Ω)). -/
def CribleMaj (κ s Dc : ℝ) : Prop :=
  ∀ B0 > 0, ∃ C z0 : ℝ, ∀ z ≥ z0, ∀ Dn : Donnee, Dn.Omega κ B0 z →
    Dn.S z ≤ Dc * Dn.X0 * Dn.V z + C * Dn.Rerr z s

/-- F_κ(s) = inf des D qui conviennent. -/
noncomputable def Fsieve (κ s : ℝ) : ℝ := sInf {Dc | CribleMaj κ s Dc}

/-! ## Le lemme du crible linéaire -/

/-- Les premiers p ≤ z, comme type fini. -/
abbrev Pr (z : ℝ) := {p : ℕ // p ∈ premiers z}

/-- d_T = ∏_{p ∈ T} p. -/
def dT {z : ℝ} (T : Finset (Pr z)) : ℕ := ∏ p ∈ T, (p : ℕ)

lemma dT_map {z : ℝ} (T : Finset (Pr z)) :
    dT T = ∏ a ∈ T.map (Function.Embedding.subtype _), a := by
  rw [prod_map]; rfl

/-- ξ(m) = ensemble des p ≤ z qui divisent m. -/
noncomputable def xi (z : ℝ) (m : ℕ) : Finset (Pr z) := univ.filter (fun p => (p : ℕ) ∣ m)

lemma prime_of_Pr {z : ℝ} (p : Pr z) : (p : ℕ).Prime := (mem_premiers.1 p.2).1

lemma dT_dvd_iff {z : ℝ} (T : Finset (Pr z)) (m : ℕ) : dT T ∣ m ↔ T ⊆ xi z m := by
  constructor
  · intro h p hp
    simp only [xi, mem_filter, mem_univ, true_and]
    exact dvd_trans (dvd_prod_of_mem _ hp) h
  · intro h
    rw [dT_map]
    apply prod_primes_dvd
    · intro a ha; obtain ⟨p, _, rfl⟩ := mem_map.1 ha; exact (prime_of_Pr p).prime
    · intro a ha; obtain ⟨p, hp, rfl⟩ := mem_map.1 ha
      have := h hp; simp only [xi, mem_filter] at this; exact this.2

lemma primeFactors_dT {z : ℝ} (T : Finset (Pr z)) :
    (dT T).primeFactors = T.map (Function.Embedding.subtype _) := by
  rw [dT_map]
  exact Nat.primeFactors_prod (fun a ha => by
    obtain ⟨p, _, rfl⟩ := mem_map.1 ha; exact prime_of_Pr p)

lemma dT_injective {z : ℝ} : Function.Injective (dT (z := z)) := by
  intro T₁ T₂ h
  have := congrArg Nat.primeFactors h
  rw [primeFactors_dT, primeFactors_dT] at this
  exact map_injective _ this

lemma dT_dvd_Pz {z : ℝ} (T : Finset (Pr z)) : dT T ∣ Pz z := by
  rw [dT_map]; unfold Pz
  apply prod_dvd_prod_of_subset
  intro a ha; obtain ⟨p, _, rfl⟩ := mem_map.1 ha; exact p.2

lemma coprime_iff_xi {z : ℝ} (m : ℕ) : Nat.Coprime m (Pz z) ↔ xi z m = ∅ := by
  unfold Pz
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h; ext p
    simp only [xi, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hd
    have := h p p.2
    exact (prime_of_Pr p).one_lt.ne' (Nat.Coprime.eq_one_of_dvd this.symm hd)
  · intro h p hp
    have : ¬ p ∣ m := by
      intro hd
      have : (⟨p, hp⟩ : Pr z) ∈ xi z m := by simp [xi, hd]
      rw [h] at this; simp at this
    exact ((mem_premiers.1 hp).1.coprime_iff_not_dvd.2 this).symm

/-- **Lemme du crible linéaire.** Si Θ(S) = Σ_{T ⊆ S} λ_T (coefficients bornés par M, de niveau
Σ_{p ∈ T} log p ≤ L ≤ s log z), Θ ≥ 0 partout et Θ(∅) ≥ 1, alors
S(z) ≤ X₀ Σ_T λ_T g(T) + M Σ_{d | P(z), d ≤ z^s} |r_d|. -/
theorem crible_lineaire (Dn : Donnee) (z s : ℝ) (hz : 0 < z) (Θ : Finset (Pr z) → ℝ)
    (P : Finset (Pr z)) (M L E : ℝ)
    (hML : ML (fun p : Pr z => Real.log ((p : ℕ) : ℝ)) (fun p : Pr z => Dn.g p) Θ P M L E)
    (hpos : ∀ S, 0 ≤ Θ S) (h1 : 1 ≤ Θ ∅) (hL : L ≤ s * Real.log z) :
    Dn.S z ≤ Dn.X0 * E + M * Dn.Rerr z s := by
  obtain ⟨c, hF, hsupp, hb, hE⟩ := hML
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hb ∅)
  -- étape 1
  have step1 : Dn.S z ≤ ∑ m ∈ Dn.supp, Dn.a m * Θ (xi z m) := by
    unfold Donnee.S
    rw [sum_filter]
    apply sum_le_sum; intro m _
    split_ifs with hc
    · rw [(coprime_iff_xi m).1 hc]; nlinarith [Dn.a_nonneg m]
    · exact mul_nonneg (Dn.a_nonneg m) (hpos _)
  -- étape 2
  have step2 : ∑ m ∈ Dn.supp, Dn.a m * Θ (xi z m) = ∑ T, c T * Dn.Ad (dT T) := by
    calc ∑ m ∈ Dn.supp, Dn.a m * Θ (xi z m)
        = ∑ m ∈ Dn.supp, ∑ T, (if T ⊆ xi z m then Dn.a m * c T else 0) := by
          apply sum_congr rfl; intro m _
          rw [hF, sum_powerset_eq_ite, mul_sum]; apply sum_congr rfl; intro T _
          split_ifs <;> simp
      _ = ∑ T, ∑ m ∈ Dn.supp, (if T ⊆ xi z m then Dn.a m * c T else 0) := sum_comm
      _ = ∑ T, c T * Dn.Ad (dT T) := by
          apply sum_congr rfl; intro T _
          unfold Donnee.Ad; rw [sum_filter, mul_sum]; apply sum_congr rfl; intro m _
          by_cases h : T ⊆ xi z m
          · rw [if_pos h, if_pos ((dT_dvd_iff T m).2 h)]; ring
          · rw [if_neg h, if_neg (fun h' => h ((dT_dvd_iff T m).1 h'))]; ring
  -- étape 3
  have hgd : ∀ T : Finset (Pr z), Dn.gd (dT T) = ∏ p ∈ T, Dn.g p := by
    intro T; unfold Donnee.gd; rw [primeFactors_dT, prod_map]; rfl
  have step3 : ∑ T, c T * Dn.Ad (dT T) = Dn.X0 * E + ∑ T, c T * Dn.r (dT T) := by
    rw [← hE, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro T _
    unfold Donnee.r; rw [hgd]; ring
  -- étape 4
  have hlev : ∀ T, c T ≠ 0 → ((dT T : ℕ) : ℝ) ≤ z ^ s := by
    intro T hT
    have h := (hsupp T hT).2
    have hpos' : ∀ p ∈ T, (0 : ℝ) < ((p : ℕ) : ℝ) := fun p _ => by
      exact_mod_cast (prime_of_Pr p).pos
    have hd : (0 : ℝ) < ((dT T : ℕ) : ℝ) := by
      unfold dT; push_cast; exact prod_pos hpos'
    have hlog : Real.log ((dT T : ℕ) : ℝ) = ∑ p ∈ T, Real.log ((p : ℕ) : ℝ) := by
      unfold dT; push_cast; exact Real.log_prod (fun p hp => (hpos' p hp).ne')
    rw [← Real.exp_log hd, Real.rpow_def_of_pos hz, hlog]
    apply Real.exp_le_exp.2; linarith [mul_comm (Real.log z) s]
  have step4 : ∑ T, c T * Dn.r (dT T) ≤ M * Dn.Rerr z s := by
    calc ∑ T, c T * Dn.r (dT T) ≤ ∑ T ∈ univ.filter (fun T => c T ≠ 0), M * |Dn.r (dT T)| := by
          rw [sum_filter]; apply sum_le_sum; intro T _
          split_ifs with h
          · calc c T * Dn.r (dT T) ≤ |c T * Dn.r (dT T)| := le_abs_self _
              _ = |c T| * |Dn.r (dT T)| := abs_mul _ _
              _ ≤ M * |Dn.r (dT T)| := mul_le_mul_of_nonneg_right (hb T) (abs_nonneg _)
          · push_neg at h; simp [h]
      _ = M * ∑ d ∈ (univ.filter (fun T => c T ≠ 0)).image dT, |Dn.r d| := by
          rw [mul_sum, sum_image (fun T₁ _ T₂ _ h => dT_injective h)]
      _ ≤ M * Dn.Rerr z s := by
          apply mul_le_mul_of_nonneg_left _ hM
          unfold Donnee.Rerr
          apply sum_le_sum_of_subset_of_nonneg
          · intro d hd
            obtain ⟨T, hT, rfl⟩ := mem_image.1 hd
            simp only [mem_filter, mem_univ, true_and] at hT
            simp only [mem_filter, Nat.mem_divisors]
            refine ⟨⟨dT_dvd_Pz T, ?_⟩, hlev T hT⟩
            unfold Pz; exact prod_ne_zero_iff.2 (fun p hp => (mem_premiers.1 hp).1.ne_zero)
          · intro _ _ _; exact abs_nonneg _
  linarith

end CribleB
