import Final

/-!
# Lemme 4.1 en dimension quelconque : masques de Bonferroni pour κ = k ≥ 1

Généralise `Bonf.lemme_4_1` (κ = 2, s = 32, b = 68) à tout entier k ≥ 1 :
taux k/(j+1), blocs dyadiques (L0/2^{i+1}, L0/2^i], ordres s_i = 100k + 2i (pairs),
poids ≤ (2s+4)·L0 = (200k+4)·L0, et z ≤ 10⁻²⁰ (en fait z ≤ (100/99)·(3^101/100^100)^k).

Nouveauté technique : la série alternée de e^{−x} est encadrée à l'ordre s pair pour tout
0 ≤ x ≤ s + 2 (au lieu de 0 ≤ x ≤ 3 dans `Bonf.exp_alt`), en coupant la série à l'ordre s+1.
-/

open Finset Harmonique PolyA Bonf Real

namespace MasquesK

variable {K : ℕ}

/-- Série alternée de exp(−x) coupée à un ordre pair s, valable pour 0 ≤ x ≤ s + 2 :
e^{−x} ≤ Σ_{l ≤ s} (−x)^l/l! ≤ e^{−x} + x^{s+1}/(s+1)!. -/
lemma exp_alt_gen (x : ℝ) (hx0 : 0 ≤ x) (s : ℕ) (hs : Even s) (hx : x ≤ s + 2) :
    exp (-x) ≤ ∑ l ∈ range (s + 1), (-x) ^ l / (l.factorial : ℝ) ∧
    ∑ l ∈ range (s + 1), (-x) ^ l / (l.factorial : ℝ) ≤
      exp (-x) + x ^ (s + 1) / ((s + 1).factorial : ℝ) := by
  set g : ℕ → ℝ := fun i => x ^ (i + (s + 1)) / ((i + (s + 1)).factorial : ℝ) with hg
  set T := ∑ l ∈ range (s + 1), (-x) ^ l / (l.factorial : ℝ) with hT
  have hsum : HasSum (fun n => (-x) ^ n / (n.factorial : ℝ)) (exp (-x)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-x)
  have hs1 : HasSum (fun i => (-1) ^ i * g i) (T - exp (-x)) := by
    have := ((hasSum_nat_add_iff' (s + 1)).mpr hsum).neg
    convert this using 1
    · funext i; simp only [hg]
      rw [neg_pow x (i + (s + 1)), pow_add (-1 : ℝ) i (s + 1), (hs.add_one).neg_one_pow]; ring
    · rw [hT]; ring
  have anti : Antitone g := by
    refine antitone_nat_of_succ_le fun i => ?_
    simp only [hg]
    rw [show i + 1 + (s + 1) = (i + (s + 1)) + 1 by ring, Nat.factorial_succ, pow_succ]
    push_cast
    have hf : (0 : ℝ) < ((i + (s + 1)).factorial : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) hf]
    have hp : 0 ≤ x ^ (i + (s + 1)) := by positivity
    have : x ≤ ((i + (s + 1) : ℕ) : ℝ) + 1 := by
      push_cast; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
    calc x ^ (i + (s + 1)) * x * ((i + (s + 1)).factorial : ℝ)
        ≤ x ^ (i + (s + 1)) * (((i + (s + 1) : ℕ) : ℝ) + 1) * ((i + (s + 1)).factorial : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hf.le; exact mul_le_mul_of_nonneg_left this hp
      _ = _ := by push_cast; ring
  have h0 := Antitone.alternating_series_le_tendsto hs1.tendsto_sum_nat anti 0
  have h1 := Antitone.tendsto_le_alternating_series hs1.tendsto_sum_nat anti 0
  simp only [mul_zero, range_zero, sum_empty, zero_add, range_one, sum_singleton, pow_zero,
    one_mul] at h0 h1
  have hg0 : g 0 = x ^ (s + 1) / ((s + 1).factorial : ℝ) := by simp only [hg, zero_add]
  rw [hg0] at h1
  constructor <;> linarith

/-- Bornes sur un bloc : e^{-λ} ≤ π(U_i) ≤ e^{-λ} + λ^{s+1}/(s+1)!, pour 0 ≤ λ ≤ s + 2. -/
lemma E_Uc_bounds_gen (κ : ℝ) (B : ℕ → Finset (Fin K)) (s : ℕ → ℕ) (i : ℕ) (hs : Even (s i))
    (hl0 : 0 ≤ lamS κ (B i)) (hl : lamS κ (B i) ≤ s i + 2) :
    exp (-lamS κ (B i)) ≤ E κ (Uc B s i) ∧
    E κ (Uc B s i) ≤ exp (-lamS κ (B i)) + lamS κ (B i) ^ (s i + 1) / ((s i + 1).factorial : ℝ) := by
  have hE : E κ (Uc B s i) = ∑ l ∈ range (s i + 1), (-lamS κ (B i)) ^ l / (l.factorial : ℝ) := by
    rw [E_Uc]; apply sum_congr rfl; intro l _; rw [neg_pow]; ring
  rw [hE]
  exact exp_alt_gen _ hl0 (s i) hs hl

/-- Lemme 4.1 (c), forme abstraite, pour des blocs de masse λ_i ≤ c avec c ≤ s_i + 1 :
z = Σ_i e^c c^{s_i}/s_i!. -/
theorem masque_E_gen (κ c : ℝ) (B : ℕ → Finset (Fin K)) (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (s : ℕ → ℕ) (hs : ∀ i, Even (s i)) (hcs : ∀ i, c ≤ s i + 1) (N : ℕ)
    (hl0 : ∀ i, 0 ≤ lamS κ (B i)) (hl : ∀ i, lamS κ (B i) ≤ c) :
    let Λ := ∑ i ∈ range N, lamS κ (B i)
    let Z := ∑ i ∈ range N, exp c * c ^ (s i) / ((s i).factorial : ℝ)
    1 ≤ exp Λ * E κ (Up B s N) ∧ exp Λ * E κ (Up B s N) ≤ exp Z ∧
      1 - Z * exp Z ≤ exp Λ * E κ (Um B s N) := by
  intro Λ Z
  set lm : ℕ → ℝ := fun i => lamS κ (B i)
  set z : ℕ → ℝ := fun i => exp c * c ^ (s i) / ((s i).factorial : ℝ)
  set a : ℕ → ℝ := fun i => exp (lm i) * E κ (Uc B s i)
  set c' : ℕ → ℝ := fun i => exp (lm i) * E κ (Dc B s i)
  have hc0 : 0 ≤ c := le_trans (hl0 0) (hl 0)
  have hz0 : ∀ i, 0 ≤ z i := fun i => by positivity
  have ha : ∀ i, 1 ≤ a i ∧ a i ≤ 1 + z i := by
    intro i
    obtain ⟨h1, h2⟩ := E_Uc_bounds_gen κ B s i (hs i) (hl0 i) (by linarith [hl i, hcs i])
    have hel : 0 < exp (lm i) := exp_pos _
    constructor
    · have := mul_le_mul_of_nonneg_left h1 hel.le
      rw [← exp_add, add_neg_cancel, exp_zero] at this; exact this
    · have := mul_le_mul_of_nonneg_left h2 hel.le
      rw [mul_add, ← exp_add, add_neg_cancel, exp_zero] at this
      refine le_trans this (add_le_add_right ?_ 1)
      have hf : ((s i + 1).factorial : ℝ) = ((s i) + 1 : ℝ) * (s i).factorial := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hsf : (0 : ℝ) < (s i).factorial := by positivity
      rw [hf]; simp only [z, lm]
      set L := lamS κ (B i)
      have hL0 := hl0 i; have hLc := hl i
      have key : exp L * (L ^ s i * L) ≤ exp c * c ^ s i * ((s i : ℝ) + 1) := by
        have h1 : L ^ s i * L ≤ c ^ s i * ((s i : ℝ) + 1) :=
          mul_le_mul (pow_le_pow_left₀ hL0 hLc _) (by linarith [hcs i]) hL0 (by positivity)
        calc exp L * (L ^ s i * L) ≤ exp c * (c ^ s i * ((s i : ℝ) + 1)) :=
              mul_le_mul (exp_le_exp.mpr hLc) h1 (by positivity) (exp_pos c).le
          _ = _ := by ring
      have hpos : (0:ℝ) < ((s i : ℝ) + 1) * (s i).factorial := by positivity
      rw [show exp L * (L ^ (s i + 1) / (((s i : ℝ) + 1) * (s i).factorial)) =
          exp L * (L ^ s i * L) / (((s i : ℝ) + 1) * (s i).factorial) by rw [pow_succ]; ring,
        div_le_div_iff₀ hpos hsf]
      calc exp L * (L ^ s i * L) * ((s i).factorial : ℝ)
          ≤ exp c * c ^ s i * ((s i : ℝ) + 1) * ((s i).factorial : ℝ) :=
            mul_le_mul_of_nonneg_right key hsf.le
        _ = _ := by ring
  have hc : ∀ i, 0 ≤ c' i ∧ c' i ≤ z i := by
    intro i
    simp only [c', z, Dc, E_cP]
    have hel := exp_pos (lm i)
    refine ⟨by have := hl0 i; positivity, ?_⟩
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul (exp_le_exp.mpr (hl i)) (pow_le_pow_left₀ (hl0 i) (hl i) _)
      (by have := hl0 i; positivity) (exp_pos c).le
  have hspec := fun F hF => (prodD_spec (K := K) B hdisj F hF κ N).2.2
  have hExpΛ : exp Λ = ∏ i ∈ range N, exp (lm i) := by simp only [Λ, lm]; rw [exp_sum]
  have hUp : exp Λ * E κ (Up B s N) = ∏ i ∈ range N, a i := by
    unfold Up; rw [hspec _ (Supp_Uc B s), hExpΛ, ← prod_mul_distrib]
  have hupd : ∀ i, exp Λ * E κ (prodD (Function.update (Uc B s) i (Dc B s i)) N) =
      ∏ h ∈ range N, Function.update a i (c' i) h := by
    intro i; rw [hspec _ (Supp_upd B s i), hExpΛ, ← prod_mul_distrib]
    apply prod_congr rfl; intro h _
    by_cases hh : h = i
    · subst hh; simp [c']
    · simp [Function.update_of_ne hh, a]
  have hZ : ∏ i ∈ range N, (1 + z i) ≤ exp Z := by
    simp only [Z]; rw [exp_sum]
    apply prod_le_prod₀ (fun i _ => by linarith [hz0 i]); intro i _
    have := add_one_le_exp (z i); simp only [z] at this ⊢; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hUp]; exact one_le_prod₀ (fun i _ => (ha i).1)
  · rw [hUp]; exact le_trans (prod_le_prod₀ (fun i _ => by linarith [(ha i).1]) (fun i _ => (ha i).2)) hZ
  · unfold Um; rw [E_sub, mul_sub, E_sum, mul_sum]; simp_rw [hupd]
    rw [show exp Λ * E κ (prodD (Uc B s) N) = ∏ i ∈ range N, a i from hUp]
    have h2 : ∀ i ∈ range N, ∏ h ∈ range N, Function.update a i (c' i) h ≤ z i * exp Z := by
      intro i hi
      calc ∏ h ∈ range N, Function.update a i (c' i) h
          ≤ ∏ h ∈ range N, Function.update (fun h => 1 + z h) i (z i) h := by
            apply prod_le_prod₀
            · intro h _; by_cases hh : h = i
              · subst hh; rw [Function.update_self]; exact (hc h).1
              · rw [Function.update_of_ne hh]; linarith [(ha h).1]
            · intro h _; by_cases hh : h = i
              · subst hh; rw [Function.update_self, Function.update_self]; exact (hc h).2
              · rw [Function.update_of_ne hh, Function.update_of_ne hh]; exact (ha h).2
        _ ≤ z i * ∏ h ∈ range N, (1 + z h) := by
            rw [prod_update_of_mem hi, ← mul_prod_erase _ _ hi]
            apply mul_le_mul_of_nonneg_left _ (hz0 i)
            calc ∏ h ∈ range N \ {i}, (1 + z h) = ∏ h ∈ (range N).erase i, (1 + z h) := by
                  rw [sdiff_singleton_eq_erase]
              _ ≤ (1 + z i) * ∏ h ∈ (range N).erase i, (1 + z h) := by
                  have : 0 ≤ ∏ h ∈ (range N).erase i, (1 + z h) := prod_nonneg (fun h _ => by linarith [hz0 h])
                  nlinarith [hz0 i]
        _ ≤ z i * exp Z := mul_le_mul_of_nonneg_left hZ (hz0 i)
    have h1 : 1 ≤ ∏ i ∈ range N, a i := one_le_prod₀ (fun i _ => (ha i).1)
    have := sum_le_sum h2
    rw [← sum_mul] at this
    simp only [Z, z] at this ⊢
    linarith

/-! ### Les masques dyadiques pour κ = k -/

/-- Ordres s_i = 100k + 2i (pairs). -/
def sK (k : ℕ) (i : ℕ) : ℕ := 100 * k + 2 * i

noncomputable def MpK (k K L0 : ℕ) : Pol K := Up (blk K L0) (sK k) (NB L0)
noncomputable def MmK (k K L0 : ℕ) : Pol K := Um (blk K L0) (sK k) (NB L0)

/-- λ_i = Σ_{j ∈ bloc} k/(j+1) ≤ k. -/
lemma lam_blk_k (k : ℝ) (hk : 0 ≤ k) (L0 i : ℕ) :
    0 ≤ lamS k (blk K L0 i) ∧ lamS k (blk K L0 i) ≤ k := by
  have h2 := lam_blk (K := K) L0 i
  have e : lamS k (blk K L0 i) = k / 2 * lamS 2 (blk K L0 i) := by
    unfold lamS; rw [mul_sum]; apply sum_congr rfl; intro j _; ring
  rw [e]
  constructor
  · exact mul_nonneg (by positivity) h2.1
  · calc k / 2 * lamS 2 (blk K L0 i) ≤ k / 2 * 2 := mul_le_mul_of_nonneg_left h2.2 (by positivity)
      _ = k := by ring

/-- Σ_i λ_i = Σ_{ℓ ≤ L0} k/ℓ (restreint aux longueurs ≤ K). -/
lemma sum_lam_blk_k (k : ℝ) (L0 : ℕ) :
    ∑ i ∈ range (NB L0), lamS k (blk K L0 i) =
      ∑ j ∈ univ.filter (fun j : Fin K => (j : ℕ) + 1 ≤ L0), k / ((j : ℕ) + 1 : ℝ) := by
  unfold lamS
  rw [← Finset.sum_biUnion]
  · apply sum_congr _ (fun _ _ => rfl)
    ext j; simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, _, hj⟩; exact blk_le' L0 i j hj
    · intro hj; obtain ⟨i, hi, h⟩ := blk_cover L0 j hj; exact ⟨i, hi, h⟩
  · intro i _ i' _ h; exact blk_disj L0 i i' h

/-- Σ_{i<N} (s+2i)·⌊L0/2^i⌋ ≤ (2s+4) L0, avec s = 100k. -/
lemma poids_blk_k (k L0 N : ℕ) : ∑ i ∈ range N, sK k i * (L0 / 2 ^ i) ≤ (200 * k + 4) * L0 := by
  have key : ∀ N, ∑ i ∈ range N, ((sK k i : ℝ) / 2 ^ i) + (200 * k + 4 + 4 * N) / 2 ^ N
      = 200 * k + 4 := by
    intro N; induction N with
    | zero => norm_num
    | succ N ih =>
      rw [sum_range_succ]; simp only [sK] at ih ⊢; push_cast at ih ⊢
      rw [pow_succ]; field_simp at ih ⊢; linarith
  have hr : ((∑ i ∈ range N, sK k i * (L0 / 2 ^ i) : ℕ) : ℝ) ≤ (((200 * k + 4) * L0 : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    calc (∑ i ∈ range N, ((sK k i * (L0 / 2 ^ i) : ℕ) : ℝ))
        ≤ ∑ i ∈ range N, (sK k i : ℝ) / 2 ^ i * L0 := by
          apply sum_le_sum; intro i _; push_cast
          have : ((L0 / 2 ^ i : ℕ) : ℝ) ≤ (L0 : ℝ) / 2 ^ i := by
            rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self L0 (2 ^ i)
          calc (sK k i : ℝ) * ((L0 / 2 ^ i : ℕ) : ℝ) ≤ (sK k i : ℝ) * ((L0 : ℝ) / 2 ^ i) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := by ring
      _ = (∑ i ∈ range N, (sK k i : ℝ) / 2 ^ i) * L0 := by rw [sum_mul]
      _ ≤ (((200 * k + 4) * L0 : ℕ) : ℝ) := by
          push_cast
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := key N; have : (0:ℝ) ≤ (200 * k + 4 + 4 * N) / 2 ^ N := by positivity
          linarith
  exact_mod_cast hr

/-- Premier terme : e^k k^{100k}/(100k)! ≤ (3^101/100^100)^k (via n^n/n! ≤ e^n et e < 3). -/
lemma terme0 (k : ℕ) :
    exp (k : ℝ) * (k : ℝ) ^ (100 * k) / ((100 * k).factorial : ℝ) ≤ ((3 : ℝ) ^ 101 / 100 ^ 100) ^ k := by
  set n := 100 * k
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  -- n^n/n! ≤ e^n
  have hnn : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ exp (n : ℝ) := by
    have := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
    refine le_trans ?_ this
    exact single_le_sum (f := fun i => (n : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (mem_range.mpr (Nat.lt_succ_self n))
  have hkn : (k : ℝ) ^ n = (n : ℝ) ^ n / (100 : ℝ) ^ n := by
    simp only [n]; push_cast; rw [mul_pow]; field_simp
  have he3 : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  calc exp (k : ℝ) * (k : ℝ) ^ n / (n.factorial : ℝ)
      = exp (k : ℝ) * ((n : ℝ) ^ n / (n.factorial : ℝ)) / (100 : ℝ) ^ n := by rw [hkn]; ring
    _ ≤ exp (k : ℝ) * exp (n : ℝ) / (100 : ℝ) ^ n := by gcongr
    _ = exp 1 ^ (101 * k) / (100 : ℝ) ^ (100 * k) := by
        rw [← exp_add, Real.exp_one_pow]; simp only [n]; push_cast; ring_nf
    _ ≤ (3 : ℝ) ^ (101 * k) / (100 : ℝ) ^ (100 * k) := by gcongr
    _ = ((3 : ℝ) ^ 101 / 100 ^ 100) ^ k := by rw [div_pow, ← pow_mul, ← pow_mul]

/-- z = Σ_i e^k k^{s_i}/s_i! ≤ 10⁻²⁰ pour tout k ≥ 1 (s_i = 100k + 2i). -/
lemma z_le_k (k : ℕ) (hk : 1 ≤ k) (N : ℕ) :
    ∑ i ∈ range N, exp (k : ℝ) * (k : ℝ) ^ (sK k i) / ((sK k i).factorial : ℝ) ≤ 1 / 10 ^ 20 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set t0 : ℝ := exp (k : ℝ) * (k : ℝ) ^ (100 * k) / ((100 * k).factorial : ℝ)
  have hterm : ∀ i, exp (k : ℝ) * (k : ℝ) ^ (sK k i) / ((sK k i).factorial : ℝ) ≤ t0 * (1 / 100) ^ i := by
    intro i; induction i with
    | zero => simp [sK, t0]
    | succ i ih =>
      have hs : sK k (i + 1) = sK k i + 2 := by simp [sK]; ring
      rw [hs, Nat.factorial_succ, Nat.factorial_succ, pow_add, pow_succ (1/100 : ℝ)]
      push_cast
      have hsi : (100 : ℝ) * k ≤ sK k i := by simp [sK]
      have hf : (0:ℝ) < (sK k i).factorial := by positivity
      have hratio : (k : ℝ) ^ 2 / (((sK k i : ℝ) + 1 + 1) * ((sK k i : ℝ) + 1)) ≤ 1 / 100 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 : (100 : ℝ) * k ≤ (sK k i : ℝ) + 1 := by linarith
        have h2 : (100 : ℝ) * k ≤ (sK k i : ℝ) + 1 + 1 := by linarith
        have : (100 * k : ℝ) * (100 * k) ≤ ((sK k i : ℝ) + 1 + 1) * ((sK k i : ℝ) + 1) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
        nlinarith
      calc exp (k : ℝ) * ((k : ℝ) ^ sK k i * (k : ℝ) ^ 2) /
            (((sK k i : ℝ) + 1 + 1) * (((sK k i : ℝ) + 1) * (sK k i).factorial))
          = (exp (k : ℝ) * (k : ℝ) ^ sK k i / (sK k i).factorial) *
              ((k : ℝ) ^ 2 / (((sK k i : ℝ) + 1 + 1) * ((sK k i : ℝ) + 1))) := by
            field_simp
        _ ≤ (t0 * (1 / 100) ^ i) * (1 / 100) :=
            mul_le_mul ih hratio (by positivity) (by positivity)
        _ = _ := by ring
  have hgeo : ∑ i ∈ range N, ((1:ℝ) / 100) ^ i ≤ 100 / 99 := by
    rw [geom_sum_eq (by norm_num)]
    have : (0:ℝ) ≤ (1/100) ^ N := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    nlinarith
  have ht0 : t0 ≤ (3 : ℝ) ^ 101 / 100 ^ 100 := by
    refine (terme0 k).trans ?_
    calc ((3 : ℝ) ^ 101 / 100 ^ 100) ^ k ≤ ((3 : ℝ) ^ 101 / 100 ^ 100) ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hk
      _ = _ := pow_one _
  calc ∑ i ∈ range N, exp (k : ℝ) * (k : ℝ) ^ (sK k i) / ((sK k i).factorial : ℝ)
      ≤ ∑ i ∈ range N, t0 * (1 / 100) ^ i := sum_le_sum (fun i _ => hterm i)
    _ = t0 * ∑ i ∈ range N, ((1:ℝ) / 100) ^ i := by rw [mul_sum]
    _ ≤ (3 : ℝ) ^ 101 / 100 ^ 100 * (100 / 99) :=
        mul_le_mul ht0 hgeo (sum_nonneg (fun i _ => by positivity)) (by positivity)
    _ ≤ 1 / 10 ^ 20 := by norm_num

/-- **LEMME 4.1, dimension k ≥ 1 quelconque** (taux k/(j+1), s = 100k, s_i = s + 2i pairs).
Avec H = Σ_{ℓ ≤ L0, ℓ ≤ K} k/ℓ :
(a) U⁻ ≤ 1_{x_{≤L0} = 0} ≤ U⁺ et U⁺ ≥ 0 ; (b) poids ≤ (2s+4)·L0 = (200k+4)·L0, supports dans
les longueurs ≤ L0 ; (c) 1 ≤ e^H π(U⁺) ≤ e^z, 1 − z e^z ≤ e^H π(U⁻), avec z ≤ 10⁻²⁰. -/
theorem lemme_4_1_k (k K L0 : ℕ) (hk : 1 ≤ k) :
    (∀ x : Fin K → ℕ,
      ev (MmK k K L0) x ≤ (if ∀ j : Fin K, (j : ℕ) + 1 ≤ L0 → x j = 0 then 1 else 0) ∧
      (if ∀ j : Fin K, (j : ℕ) + 1 ≤ L0 → x j = 0 then (1:ℝ) else 0) ≤ ev (MpK k K L0) x ∧
      0 ≤ ev (MpK k K L0) x) ∧
    Wt (MpK k K L0) ((200 * k + 4) * L0) ∧ Wt (MmK k K L0) ((200 * k + 4) * L0) ∧
    Supp (MpK k K L0) {j | (j : ℕ) + 1 ≤ L0} ∧ Supp (MmK k K L0) {j | (j : ℕ) + 1 ≤ L0} ∧
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 / 10 ^ 20 ∧
      (let H := ∑ j ∈ univ.filter (fun j : Fin K => (j : ℕ) + 1 ≤ L0), (k : ℝ) / ((j : ℕ) + 1 : ℝ)
       1 ≤ exp H * E k (MpK k K L0) ∧ exp H * E k (MpK k K L0) ≤ exp z ∧
       1 - z * exp z ≤ exp H * E k (MmK k K L0)) := by
  have hcov : ∀ x : Fin K → ℕ, (∀ i < NB L0, ∀ j ∈ blk K L0 i, x j = 0) ↔
      (∀ j : Fin K, (j : ℕ) + 1 ≤ L0 → x j = 0) := by
    intro x; constructor
    · intro h j hj; obtain ⟨i, hi, hji⟩ := blk_cover L0 j hj; exact h i hi j hji
    · intro h i _ j hj; exact h j (blk_le' L0 i j hj)
  have hsE : ∀ i, Even (sK k i) := fun i => by simp only [sK]; exact ⟨50 * k + i, by ring⟩
  have hS : SetU (blk K L0) (NB L0) ⊆ {j | (j : ℕ) + 1 ≤ L0} := by
    rintro j ⟨i, _, hj⟩; exact blk_le' L0 i j hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have := masque_point (blk K L0) (blk_disj L0) (sK k) hsE (fun i => by simp only [sK]; omega) (NB L0) x
    simp only [hcov] at this; exact this
  · have := (Wt_Up_Um (blk K L0) (sK k) (fun i => L0 / 2 ^ i) (fun i j hj => blk_le L0 i j hj) (NB L0)).1
    exact Wt_mono this (poids_blk_k k L0 _)
  · have := (Wt_Up_Um (blk K L0) (sK k) (fun i => L0 / 2 ^ i) (fun i j hj => blk_le L0 i j hj) (NB L0)).2
    exact Wt_mono this (poids_blk_k k L0 _)
  · exact Supp_mono (prodD_spec (blk K L0) (blk_disj L0) (Uc (blk K L0) (sK k)) (Supp_Uc _ _) k (NB L0)).1 hS
  · unfold MmK Um
    apply Supp_sub
    · exact Supp_mono (prodD_spec (blk K L0) (blk_disj L0) (Uc (blk K L0) (sK k)) (Supp_Uc _ _) k (NB L0)).1 hS
    · apply Supp_sum; intro i _
      exact Supp_mono (prodD_spec (blk K L0) (blk_disj L0) _ (Supp_upd _ _ i) k (NB L0)).1 hS
  · refine ⟨_, sum_nonneg (fun i _ => by positivity), z_le_k k hk (NB L0), ?_⟩
    intro H
    have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have := masque_E_gen (k : ℝ) (k : ℝ) (blk K L0) (blk_disj L0) (sK k) hsE
      (fun i => by simp only [sK]; push_cast; have : (0:ℝ) ≤ i := Nat.cast_nonneg i; linarith) (NB L0)
      (fun i => (lam_blk_k (k : ℝ) hkR L0 i).1) (fun i => (lam_blk_k (k : ℝ) hkR L0 i).2)
    simp only [sum_lam_blk_k] at this
    exact this

end MasquesK

#print axioms MasquesK.lemme_4_1_k
#print axioms MasquesK.exp_alt_gen
