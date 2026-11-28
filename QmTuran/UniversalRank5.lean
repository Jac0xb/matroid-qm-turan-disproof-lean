module

public import QmTuran.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Universal Rank-5 Flag `f`-Vector Formulas for `mu`, `klPoly`, and `invKLPoly`

Proves directly from the recursive definitions in `QmTuran.Defs` (identical to `Challenge.lean`)
that for any finite matroid `M` and any interval `[F, G]` of rank 5, the coefficients
`q_0, q_1, q_2` of `M.invKLPoly F G` are given by the exact universal linear functionals of the
16 flag `f`-vector chain counts of `[F, G]`.
-/

@[expose] public section

open scoped Polynomial BigOperators

namespace QmTuran.FinMatroid

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### Basic Lattice-of-Flats Lemmas -/

lemma rk_empty (M : FinMatroid α) : M.rk ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using M.rk_le_card ∅)

lemma rk_lt_of_ssubset (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hFG : F ⊂ G) : M.rk F < M.rk G := by
  obtain ⟨x, hxG, hxF⟩ := Finset.exists_of_ssubset hFG
  exact lt_of_lt_of_le (hF x hxF) (M.rk_mono (Finset.insert_subset hxG hFG.subset))

lemma eq_of_subset_of_rk_eq (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hFG : F ⊆ G) (hrk : M.rk F = M.rk G) : F = G := by
  by_contra hne
  have hlt := M.rk_lt_of_ssubset hF (Finset.ssubset_iff_subset_ne.mpr ⟨hFG, hne⟩)
  omega

lemma isFlat_univ (M : FinMatroid α) : M.IsFlat Finset.univ :=
  fun x hx => (hx (Finset.mem_univ x)).elim

lemma botFlat_eq_empty_of_isSimple (M : FinMatroid α) (hS : M.IsSimple) :
    M.botFlat = ∅ := by
  classical
  ext x
  simp only [botFlat, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  have h1 : M.rk {x} = 1 := by
    have := hS {x} (by simp)
    simpa using this
  omega

lemma isFlat_empty_of_isSimple (M : FinMatroid α) (hS : M.IsSimple) :
    M.IsFlat ∅ := by
  intro x _
  rw [M.rk_empty]
  have h1 : M.rk {x} = 1 := by simp [hS {x} (by simp)]
  simp [h1]

lemma mem_flats_iff (M : FinMatroid α) {H : Finset α} :
    H ∈ M.flats ↔ M.IsFlat H := by
  classical
  simp [flats]

lemma mem_interval_iff (M : FinMatroid α) {F G H : Finset α} :
    H ∈ M.interval F G ↔ M.IsFlat H ∧ F ⊆ H ∧ H ⊆ G := by
  simp [interval, mem_flats_iff]

/-! ### Clean Unfolding Lemmas for `mu`, `charPoly`, `lowTrunc`, `klPoly`, `invKLPoly` -/

lemma mu_self (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    M.mu F F = 1 := by
  rw [mu]
  simp [hF]

lemma mu_of_lt (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊂ G) :
    M.mu F G = - ∑ H ∈ (M.interval F G).erase G, M.mu F H := by
  rw [mu]
  have hne : F ≠ G := hFG.ne
  simp only [hF, hG, hFG.subset, and_self, ↓reduceIte, hne]
  congr 1
  refine Finset.sum_congr rfl fun H hH => ?_
  rw [Finset.mem_erase, mem_interval_iff] at hH
  have hHG : H ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hH.2.2.2, hH.1⟩
  have h1 : M.rk F ≤ M.rk H := M.rk_mono hH.2.2.1
  have h2 : M.rk H < M.rk G := M.rk_lt_of_ssubset hH.2.1 hHG
  have hlt : M.rk H - M.rk F < M.rk G - M.rk F := by omega
  simp [hlt]

lemma coeff_lowTrunc (n : ℕ) (p : ℤ[X]) (k : ℕ) :
    (lowTrunc n p).coeff k = if k < n then p.coeff k else 0 := by
  unfold lowTrunc
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < n
  · simp [hk]
  · rw [ite_eq_right_iff.mpr (fun h => (hk h).elim)]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbn : b < n := Finset.mem_range.mp hb
    have hkb : k ≠ b := by omega
    simp [hkb]

lemma klPoly_self (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    M.klPoly F F = 1 := by
  rw [klPoly]
  simp [hF]

lemma klPoly_of_lt (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊂ G) :
    M.klPoly F G =
      - lowTrunc ((M.rk G - M.rk F + 1) / 2)
          (∑ H ∈ (M.interval F G).erase F, M.charPoly F H * M.klPoly H G) := by
  rw [klPoly]
  have hne : F ≠ G := hFG.ne
  simp only [hF, hG, hFG.subset, and_self, ↓reduceIte, hne]
  congr 2
  refine Finset.sum_congr rfl fun H hH => ?_
  rw [Finset.mem_erase, mem_interval_iff] at hH
  have hFH : F ⊂ H := Finset.ssubset_iff_subset_ne.mpr ⟨hH.2.2.1, Ne.symm hH.1⟩
  have h1 : M.rk F < M.rk H := M.rk_lt_of_ssubset hF hFH
  have h2 : M.rk H ≤ M.rk G := M.rk_mono hH.2.2.2
  have hlt : M.rk G - M.rk H < M.rk G - M.rk F := by omega
  simp [hlt]

lemma invKLPoly_self (M : FinMatroid α) {F : Finset α} (hF : M.IsFlat F) :
    M.invKLPoly F F = 1 := by
  rw [invKLPoly]
  simp [hF]

lemma invKLPoly_of_lt (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊂ G) :
    M.invKLPoly F G =
      Polynomial.C ((-1 : ℤ) ^ (M.rk G - M.rk F - 1)) *
        ∑ H ∈ (M.interval F G).erase G,
          Polynomial.C ((-1 : ℤ) ^ (M.rk H - M.rk F)) * M.invKLPoly F H * M.klPoly H G := by
  rw [invKLPoly]
  have hne : F ≠ G := hFG.ne
  simp only [hF, hG, hFG.subset, and_self, ↓reduceIte, hne]
  congr 1
  refine Finset.sum_congr rfl fun H hH => ?_
  rw [Finset.mem_erase, mem_interval_iff] at hH
  have hHG : H ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hH.2.2.2, hH.1⟩
  have h1 : M.rk F ≤ M.rk H := M.rk_mono hH.2.2.1
  have h2 : M.rk H < M.rk G := M.rk_lt_of_ssubset hH.2.1 hHG
  have hlt : M.rk H - M.rk F < M.rk G - M.rk F := by omega
  simp [hlt]

lemma charPoly_coeff (M : FinMatroid α) (F G : Finset α) (k : ℕ) :
    (M.charPoly F G).coeff k =
      ∑ H ∈ M.interval F G, if M.rk G - M.rk H = k then M.mu F H else 0 := by
  unfold charPoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : M.rk G - M.rk H = k
  · simp [hk]
  · simp [hk, Ne.symm hk]

/-! ### Rank Slices & Flag `f`-Vector Counts on Intervals `[F, G]` -/

/-- Flats in `[F, G]` of relative rank `k` (i.e. `rk(H) = rk(F) + k`). -/
noncomputable def slice (M : FinMatroid α) (F G : Finset α) (k : ℕ) : Finset (Finset α) :=
  (M.interval F G).filter (fun H => M.rk H = M.rk F + k)

lemma mem_slice_iff (M : FinMatroid α) {F G H : Finset α} {k : ℕ} :
    H ∈ M.slice F G k ↔ M.IsFlat H ∧ F ⊆ H ∧ H ⊆ G ∧ M.rk H = M.rk F + k := by
  simp [slice, mem_interval_iff, and_assoc]

lemma slice_zero (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hFG : F ⊆ G) :
    M.slice F G 0 = {F} := by
  ext H
  simp only [mem_slice_iff, add_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hFH, _, hrk⟩
    exact (M.eq_of_subset_of_rk_eq hF hFH hrk.symm).symm
  · rintro rfl
    exact ⟨hF, Finset.Subset.rfl, hFG, rfl⟩

lemma slice_top (M : FinMatroid α) {F G : Finset α}
    (hG : M.IsFlat G) (hFG : F ⊆ G) :
    M.slice F G (M.rk G - M.rk F) = {G} := by
  ext H
  simp only [mem_slice_iff, Finset.mem_singleton]
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  constructor
  · rintro ⟨hH, _, hHG, hrk⟩
    exact M.eq_of_subset_of_rk_eq hH hHG (by omega)
  · rintro rfl
    exact ⟨hG, hFG, Finset.Subset.rfl, by omega⟩

lemma slice_top_of_eq (M : FinMatroid α) {F G : Finset α} {d : ℕ}
    (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = d) :
    M.slice F G d = {G} :=
  hd ▸ M.slice_top hG hFG

/-- Partition a sum over `M.interval F G` by relative rank `k ∈ {0, ..., d}`. -/
lemma sum_interval_eq_sum_slices {β : Type*} [AddCommMonoid β]
    (M : FinMatroid α) {F G : Finset α} {d : ℕ}
    (hFG : F ⊆ G) (hd : M.rk G - M.rk F = d) (g : Finset α → β) :
    ∑ H ∈ M.interval F G, g H =
      ∑ k ∈ Finset.range (d + 1), ∑ H ∈ M.slice F G k, g H := by
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  rw [← Finset.sum_fiberwise_of_maps_to (s := M.interval F G) (t := Finset.range (d + 1))
      (g := fun H => M.rk H - M.rk F)]
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext H
    simp only [Finset.mem_filter, mem_slice_iff, mem_interval_iff, and_assoc]
    constructor
    · rintro ⟨hH, hFH, hHG, hk⟩
      have := M.rk_mono hFH
      exact ⟨hH, hFH, hHG, by omega⟩
    · rintro ⟨hH, hFH, hHG, hk⟩
      exact ⟨hH, hFH, hHG, by omega⟩
  · intro H hH
    rw [mem_interval_iff] at hH
    have h1 := M.rk_mono hH.2.1
    have h2 := M.rk_mono hH.2.2
    rw [Finset.mem_range]
    omega

/-- Partition a sum over `(M.interval F G).erase G` by relative rank `k ∈ {0, ..., d - 1}`. -/
lemma sum_interval_erase_top {β : Type*} [AddCommMonoid β]
    (M : FinMatroid α) {F G : Finset α} {d : ℕ}
    (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = d) (g : Finset α → β) :
    ∑ H ∈ (M.interval F G).erase G, g H =
      ∑ k ∈ Finset.range d, ∑ H ∈ M.slice F G k, g H := by
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  rw [← Finset.sum_fiberwise_of_maps_to (s := (M.interval F G).erase G) (t := Finset.range d)
      (g := fun H => M.rk H - M.rk F)]
  · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr ?_ fun _ _ => rfl
    have hkd : k < d := Finset.mem_range.mp hk
    ext H
    simp only [Finset.mem_filter, Finset.mem_erase, mem_slice_iff, mem_interval_iff, and_assoc]
    constructor
    · rintro ⟨_, hH, hFH, hHG, hsub⟩
      have := M.rk_mono hFH
      exact ⟨hH, hFH, hHG, by omega⟩
    · rintro ⟨hH, hFH, hHG, hrk⟩
      have hne : H ≠ G := by intro heq; subst heq; omega
      exact ⟨hne, hH, hFH, hHG, by omega⟩
  · intro H hH
    rw [Finset.mem_erase, mem_interval_iff] at hH
    have h1 := M.rk_mono hH.2.2.1
    have h2 := M.rk_lt_of_ssubset hH.2.1 (Finset.ssubset_iff_subset_ne.mpr ⟨hH.2.2.2, hH.1⟩)
    rw [Finset.mem_range]
    omega

/-- Partition a sum over `(M.interval F G).erase F` by relative rank `k ∈ {1, ..., d}`. -/
lemma sum_interval_erase_bot {β : Type*} [AddCommMonoid β]
    (M : FinMatroid α) {F G : Finset α} {d : ℕ}
    (hF : M.IsFlat F) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = d) (g : Finset α → β) :
    ∑ H ∈ (M.interval F G).erase F, g H =
      ∑ k ∈ Finset.Ico 1 (d + 1), ∑ H ∈ M.slice F G k, g H := by
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  rw [← Finset.sum_fiberwise_of_maps_to (s := (M.interval F G).erase F) (t := Finset.Ico 1 (d + 1))
      (g := fun H => M.rk H - M.rk F)]
  · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr ?_ fun _ _ => rfl
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    ext H
    simp only [Finset.mem_filter, Finset.mem_erase, mem_slice_iff, mem_interval_iff, and_assoc]
    constructor
    · rintro ⟨_, hH, hFH, hHG, hsub⟩
      have := M.rk_mono hFH
      exact ⟨hH, hFH, hHG, by omega⟩
    · rintro ⟨hH, hFH, hHG, hrk⟩
      have hne : H ≠ F := by intro heq; subst heq; omega
      exact ⟨hne, hH, hFH, hHG, by omega⟩
  · intro H hH
    rw [Finset.mem_erase, mem_interval_iff] at hH
    have h1 := M.rk_lt_of_ssubset hF (Finset.ssubset_iff_subset_ne.mpr ⟨hH.2.2.1, Ne.symm hH.1⟩)
    have h2 := M.rk_mono hH.2.2.2
    rw [Finset.mem_Ico]
    omega

/-- Double-counting swap of two nested relative-rank slices `a < b` inside `[F, G]`. -/
lemma sum_slice_swap {β : Type*} [AddCommMonoid β]
    (M : FinMatroid α) (F G : Finset α) (a b : ℕ) (hab : a ≤ b)
    (g : Finset α → Finset α → β) :
    ∑ H₂ ∈ M.slice F G b, ∑ H₁ ∈ M.slice F H₂ a, g H₁ H₂ =
      ∑ H₁ ∈ M.slice F G a, ∑ H₂ ∈ M.slice H₁ G (b - a), g H₁ H₂ := by
  classical
  have hL : ∑ H₂ ∈ M.slice F G b, ∑ H₁ ∈ M.slice F H₂ a, g H₁ H₂ =
      ∑ H₂ ∈ M.slice F G b, ∑ H₁ ∈ M.slice F G a, if H₁ ⊆ H₂ then g H₁ H₂ else 0 := by
    refine Finset.sum_congr rfl fun H₂ hH₂ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    rw [mem_slice_iff] at hH₂
    ext H₁
    simp only [Finset.mem_filter, mem_slice_iff]
    exact ⟨fun ⟨h1, hF1, h12, hr1⟩ => ⟨⟨h1, hF1, h12.trans hH₂.2.2.1, hr1⟩, h12⟩,
      fun ⟨⟨h1, hF1, _, hr1⟩, h12⟩ => ⟨h1, hF1, h12, hr1⟩⟩
  have hR : ∑ H₁ ∈ M.slice F G a, ∑ H₂ ∈ M.slice H₁ G (b - a), g H₁ H₂ =
      ∑ H₁ ∈ M.slice F G a, ∑ H₂ ∈ M.slice F G b, if H₁ ⊆ H₂ then g H₁ H₂ else 0 := by
    refine Finset.sum_congr rfl fun H₁ hH₁ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    rw [mem_slice_iff] at hH₁
    ext H₂
    simp only [Finset.mem_filter, mem_slice_iff]
    constructor
    · rintro ⟨h2, h12, h2G, hr2⟩
      exact ⟨⟨h2, hH₁.2.1.trans h12, h2G, by omega⟩, h12⟩
    · rintro ⟨⟨h2, _, h2G, hr2⟩, h12⟩
      exact ⟨h2, h12, h2G, by omega⟩
  rw [hL, hR, Finset.sum_comm]

/-! ### Flag `f`-Vector Chain Counts (as `ℤ`) on `[F, G]` -/

noncomputable def c1 (M : FinMatroid α) (F G : Finset α) : ℤ :=
  (M.slice F G 1).card

noncomputable def c2 (M : FinMatroid α) (F G : Finset α) : ℤ :=
  (M.slice F G 2).card

noncomputable def c12 (M : FinMatroid α) (F G : Finset α) : ℤ :=
  ∑ H₂ ∈ M.slice F G 2, M.c1 F H₂

noncomputable def c3 (M : FinMatroid α) (F G : Finset α) : ℤ :=
  (M.slice F G 3).card

noncomputable def c13 (M : FinMatroid α) (F G : Finset α) : ℤ :=
  ∑ H₃ ∈ M.slice F G 3, M.c1 F H₃

noncomputable def c23 (M : FinMatroid α) (F G : Finset α) : ℤ :=
  ∑ H₃ ∈ M.slice F G 3, M.c2 F H₃

noncomputable def c123 (M : FinMatroid α) (F G : Finset α) : ℤ :=
  ∑ H₃ ∈ M.slice F G 3, M.c12 F H₃

noncomputable def c4 (M : FinMatroid α) (F G : Finset α) : ℤ :=
  (M.slice F G 4).card

noncomputable def c14 (M : FinMatroid α) (F G : Finset α) : ℤ :=
  ∑ H₄ ∈ M.slice F G 4, M.c1 F H₄

noncomputable def c24 (M : FinMatroid α) (F G : Finset α) : ℤ :=
  ∑ H₄ ∈ M.slice F G 4, M.c2 F H₄

noncomputable def c124 (M : FinMatroid α) (F G : Finset α) : ℤ :=
  ∑ H₄ ∈ M.slice F G 4, M.c12 F H₄

noncomputable def c34 (M : FinMatroid α) (F G : Finset α) : ℤ :=
  ∑ H₄ ∈ M.slice F G 4, M.c3 F H₄

noncomputable def c134 (M : FinMatroid α) (F G : Finset α) : ℤ :=
  ∑ H₄ ∈ M.slice F G 4, M.c13 F H₄

noncomputable def c234 (M : FinMatroid α) (F G : Finset α) : ℤ :=
  ∑ H₄ ∈ M.slice F G 4, M.c23 F H₄

noncomputable def c1234 (M : FinMatroid α) (F G : Finset α) : ℤ :=
  ∑ H₄ ∈ M.slice F G 4, M.c123 F H₄

/-! ### Double-Counting Identities Expressing Upper-Interval Sums in Terms of Flag Counts -/

lemma sum_c1_slice1 (M : FinMatroid α) (F G : Finset α) :
    ∑ H ∈ M.slice F G 1, M.c1 H G = M.c12 F G := by
  simp only [c12, c1, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact (M.sum_slice_swap F G 1 2 (by omega) (fun _ _ => (1 : ℤ))).symm

lemma sum_c1_slice2 (M : FinMatroid α) (F G : Finset α) :
    ∑ H ∈ M.slice F G 2, M.c1 H G = M.c23 F G := by
  simp only [c23, c2, c1, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact (M.sum_slice_swap F G 2 3 (by omega) (fun _ _ => (1 : ℤ))).symm

lemma sum_c2_slice1 (M : FinMatroid α) (F G : Finset α) :
    ∑ H ∈ M.slice F G 1, M.c2 H G = M.c13 F G := by
  simp only [c13, c1, c2, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact (M.sum_slice_swap F G 1 3 (by omega) (fun _ _ => (1 : ℤ))).symm

lemma sum_c3_slice1 (M : FinMatroid α) (F G : Finset α) :
    ∑ H ∈ M.slice F G 1, M.c3 H G = M.c14 F G := by
  simp only [c14, c1, c3, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact (M.sum_slice_swap F G 1 4 (by omega) (fun _ _ => (1 : ℤ))).symm

lemma sum_c2_slice2 (M : FinMatroid α) (F G : Finset α) :
    ∑ H ∈ M.slice F G 2, M.c2 H G = M.c24 F G := by
  simp only [c24, c2, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact (M.sum_slice_swap F G 2 4 (by omega) (fun _ _ => (1 : ℤ))).symm

lemma sum_c1_slice3 (M : FinMatroid α) (F G : Finset α) :
    ∑ H ∈ M.slice F G 3, M.c1 H G = M.c34 F G := by
  simp only [c34, c3, c1, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  exact (M.sum_slice_swap F G 3 4 (by omega) (fun _ _ => (1 : ℤ))).symm

lemma sum_c1_mul_c1_slice2 (M : FinMatroid α) (F G : Finset α) :
    ∑ H₂ ∈ M.slice F G 2, M.c1 F H₂ * M.c1 H₂ G = M.c123 F G := by
  simp only [c123, c12, c1, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  trans ∑ H₂ ∈ M.slice F G 2, ∑ H₃ ∈ M.slice H₂ G 1, ∑ _H₁ ∈ M.slice F H₂ 1, (1 : ℤ)
  · refine Finset.sum_congr rfl fun H₂ _ => ?_
    rw [Finset.mul_sum]; simp [mul_one]
  · rw [← M.sum_slice_swap F G 2 3 (by omega) (fun H₂ _ => ∑ _H₁ ∈ M.slice F H₂ 1, (1 : ℤ))]

lemma sum_c1_mul_c2_slice2 (M : FinMatroid α) (F G : Finset α) :
    ∑ H₂ ∈ M.slice F G 2, M.c1 F H₂ * M.c2 H₂ G = M.c124 F G := by
  calc
    ∑ H₂ ∈ M.slice F G 2, M.c1 F H₂ * M.c2 H₂ G
        = ∑ H₂ ∈ M.slice F G 2, ∑ _H₄ ∈ M.slice H₂ G 2, M.c1 F H₂ := by
          refine Finset.sum_congr rfl fun H₂ _ => ?_
          simp [c2, Finset.sum_const, mul_comm]
    _ = ∑ H₄ ∈ M.slice F G 4, ∑ H₂ ∈ M.slice F H₄ 2, M.c1 F H₂ :=
          (M.sum_slice_swap F G 2 4 (by omega) (fun H₂ _ => M.c1 F H₂)).symm
    _ = M.c124 F G := rfl

lemma sum_c1_mul_c1_slice3 (M : FinMatroid α) (F G : Finset α) :
    ∑ H₃ ∈ M.slice F G 3, M.c1 F H₃ * M.c1 H₃ G = M.c134 F G := by
  calc
    ∑ H₃ ∈ M.slice F G 3, M.c1 F H₃ * M.c1 H₃ G
        = ∑ H₃ ∈ M.slice F G 3, ∑ _H₄ ∈ M.slice H₃ G 1, M.c1 F H₃ := by
          refine Finset.sum_congr rfl fun H₃ _ => ?_
          simp [c1, Finset.sum_const, mul_comm]
    _ = ∑ H₄ ∈ M.slice F G 4, ∑ H₃ ∈ M.slice F H₄ 3, M.c1 F H₃ :=
          (M.sum_slice_swap F G 3 4 (by omega) (fun H₃ _ => M.c1 F H₃)).symm
    _ = M.c134 F G := rfl

lemma sum_c2_mul_c1_slice3 (M : FinMatroid α) (F G : Finset α) :
    ∑ H₃ ∈ M.slice F G 3, M.c2 F H₃ * M.c1 H₃ G = M.c234 F G := by
  calc
    ∑ H₃ ∈ M.slice F G 3, M.c2 F H₃ * M.c1 H₃ G
        = ∑ H₃ ∈ M.slice F G 3, ∑ _H₄ ∈ M.slice H₃ G 1, M.c2 F H₃ := by
          refine Finset.sum_congr rfl fun H₃ _ => ?_
          simp [c1, Finset.sum_const, mul_comm]
    _ = ∑ H₄ ∈ M.slice F G 4, ∑ H₃ ∈ M.slice F H₄ 3, M.c2 F H₃ :=
          (M.sum_slice_swap F G 3 4 (by omega) (fun H₃ _ => M.c2 F H₃)).symm
    _ = M.c234 F G := rfl

lemma sum_c12_mul_c1_slice3 (M : FinMatroid α) (F G : Finset α) :
    ∑ H₃ ∈ M.slice F G 3, M.c12 F H₃ * M.c1 H₃ G = M.c1234 F G := by
  calc
    ∑ H₃ ∈ M.slice F G 3, M.c12 F H₃ * M.c1 H₃ G
        = ∑ H₃ ∈ M.slice F G 3, ∑ _H₄ ∈ M.slice H₃ G 1, M.c12 F H₃ := by
          refine Finset.sum_congr rfl fun H₃ _ => ?_
          simp [c1, Finset.sum_const, mul_comm]
    _ = ∑ H₄ ∈ M.slice F G 4, ∑ H₃ ∈ M.slice F H₄ 3, M.c12 F H₃ :=
          (M.sum_slice_swap F G 3 4 (by omega) (fun H₃ _ => M.c12 F H₃)).symm
    _ = M.c1234 F G := rfl

lemma sum_c12_slice1 (M : FinMatroid α) (F G : Finset α) :
    ∑ H₁ ∈ M.slice F G 1, M.c12 H₁ G = M.c123 F G := by
  simp only [c123, c12]
  have h1 : ∀ H₁, M.c12 H₁ G = ∑ H₂ ∈ M.slice H₁ G 1, M.c1 H₂ G := fun H₁ =>
    (M.sum_c1_slice1 H₁ G).symm
  -- Direct swap via rank 3:
  calc
    ∑ H₁ ∈ M.slice F G 1, ∑ H₃ ∈ M.slice H₁ G 2, M.c1 H₁ H₃
      = ∑ H₃ ∈ M.slice F G 3, ∑ H₁ ∈ M.slice F H₃ 1, M.c1 H₁ H₃ :=
        (M.sum_slice_swap F G 1 3 (by omega) (fun H₁ H₃ => M.c1 H₁ H₃)).symm
    _ = ∑ H₃ ∈ M.slice F G 3, M.c12 F H₃ := by
        refine Finset.sum_congr rfl fun H₃ _ => M.sum_c1_slice1 F H₃

lemma sum_c13_slice1 (M : FinMatroid α) (F G : Finset α) :
    ∑ H₁ ∈ M.slice F G 1, M.c13 H₁ G = M.c124 F G := by
  calc
    ∑ H₁ ∈ M.slice F G 1, ∑ H₄ ∈ M.slice H₁ G 3, M.c1 H₁ H₄
      = ∑ H₄ ∈ M.slice F G 4, ∑ H₁ ∈ M.slice F H₄ 1, M.c1 H₁ H₄ :=
        (M.sum_slice_swap F G 1 4 (by omega) (fun H₁ H₄ => M.c1 H₁ H₄)).symm
    _ = ∑ H₄ ∈ M.slice F G 4, M.c12 F H₄ :=
        Finset.sum_congr rfl fun H₄ _ => M.sum_c1_slice1 F H₄

lemma sum_c23_slice1 (M : FinMatroid α) (F G : Finset α) :
    ∑ H₁ ∈ M.slice F G 1, M.c23 H₁ G = M.c134 F G := by
  calc
    ∑ H₁ ∈ M.slice F G 1, ∑ H₄ ∈ M.slice H₁ G 3, M.c2 H₁ H₄
      = ∑ H₄ ∈ M.slice F G 4, ∑ H₁ ∈ M.slice F H₄ 1, M.c2 H₁ H₄ :=
        (M.sum_slice_swap F G 1 4 (by omega) (fun H₁ H₄ => M.c2 H₁ H₄)).symm
    _ = ∑ H₄ ∈ M.slice F G 4, M.c13 F H₄ :=
        Finset.sum_congr rfl fun H₄ _ => M.sum_c2_slice1 F H₄

/-! ### Exact Closed Forms for Ranks `d = 1, 2, 3, 4, 5` -/

private lemma coeff_lin_add (a b : ℤ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).coeff 0 = a ∧
    (Polynomial.C a + Polynomial.C b * Polynomial.X).coeff 1 = b ∧
    (Polynomial.C a + Polynomial.C b * Polynomial.X).coeff 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
      split_ifs <;> first | contradiction | omega | (ring; done) | simp_all

private lemma coeff_lin_add_ext (a b : ℤ) (k : ℕ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).coeff k =
      if k = 0 then a else if k = 1 then b else 0 := by
  rcases k with _ | _ | k
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    split_ifs <;> first | contradiction | omega | (ring; done) | simp_all
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    split_ifs <;> first | contradiction | omega | (ring; done) | simp_all
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
    split_ifs <;> first | contradiction | omega | (ring; done) | simp_all

private lemma coeff_quad_add_ext (a b c : ℤ) (k : ℕ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2).coeff k =
      if k = 0 then a else if k = 1 then b else if k = 2 then c else 0 := by
  rcases k with _ | _ | _ | k
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
    split_ifs <;> first | contradiction | omega | (ring; done) | simp_all
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
    split_ifs <;> first | contradiction | omega | (ring; done) | simp_all
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
    split_ifs <;> first | contradiction | omega | (ring; done) | simp_all
  · simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]
    split_ifs <;> first | contradiction | omega | (ring; done) | simp_all

-- Rank 1
lemma mu_rk1 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 1) :
    M.mu F G = -1 := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.mu_of_lt hF hG hlt, M.sum_interval_erase_top hG hFG hd]
  simp [M.slice_zero hF hFG, M.mu_self hF]

lemma charPoly_rk1 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 1) :
    M.charPoly F G = Polynomial.X - 1 := by
  unfold charPoly
  rw [M.sum_interval_eq_sum_slices hFG hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [M.slice_zero hF hFG, M.slice_top_of_eq hG hFG hd]
  simp [M.mu_self hF, M.mu_rk1 hF hG hFG hd, hd, sub_eq_add_neg]

lemma klPoly_rk1 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 1) :
    M.klPoly F G = 1 := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.klPoly_of_lt hF hG hlt, M.sum_interval_erase_bot hF hFG hd, hd]
  have hIco : Finset.Ico 1 (1 + 1) = {1} := by decide
  rw [hIco, Finset.sum_singleton, M.slice_top_of_eq hG hFG hd]
  rw [Finset.sum_singleton, M.charPoly_rk1 hF hG hFG hd, M.klPoly_self hG, mul_one]
  ext k
  rw [Polynomial.coeff_neg, coeff_lowTrunc, Polynomial.coeff_one]
  cases k with
  | zero => simp
  | succ k => simp

lemma invKLPoly_rk1 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 1) :
    M.invKLPoly F G = 1 := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.invKLPoly_of_lt hF hG hlt, M.sum_interval_erase_top hG hFG hd, hd]
  simp [M.slice_zero hF hFG, M.invKLPoly_self hF, M.klPoly_rk1 hF hG hFG hd]

-- Rank 2
lemma mu_rk2 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 2) :
    M.mu F G = M.c1 F G - 1 := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.mu_of_lt hF hG hlt, M.sum_interval_erase_top hG hFG hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [M.slice_zero hF hFG, Finset.sum_singleton, M.mu_self hF]
  have hsum1 : ∑ H ∈ M.slice F G 1, M.mu F H = - M.c1 F G := by
    calc
      ∑ H ∈ M.slice F G 1, M.mu F H = ∑ _H ∈ M.slice F G 1, (-1 : ℤ) := by
        refine Finset.sum_congr rfl fun H hH => ?_
        rw [mem_slice_iff] at hH
        exact M.mu_rk1 hF hH.1 hH.2.1 (by omega)
      _ = - M.c1 F G := by simp [c1]
  rw [hsum1]; ring

lemma charPoly_rk2 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 2) :
    M.charPoly F G = Polynomial.X ^ 2 - Polynomial.C (M.c1 F G) * Polynomial.X + Polynomial.C (M.c1 F G - 1) := by
  unfold charPoly
  rw [M.sum_interval_eq_sum_slices hFG hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [M.slice_zero hF hFG, M.slice_top_of_eq hG hFG hd]
  rw [Finset.sum_singleton, Finset.sum_singleton, M.mu_self hF, M.mu_rk2 hF hG hFG hd, hd]
  have hsum1 : ∑ H ∈ M.slice F G 1, Polynomial.C (M.mu F H) * Polynomial.X ^ (M.rk G - M.rk H) =
      - Polynomial.C (M.c1 F G) * Polynomial.X := by
    calc
      ∑ H ∈ M.slice F G 1, Polynomial.C (M.mu F H) * Polynomial.X ^ (M.rk G - M.rk H)
          = ∑ _H ∈ M.slice F G 1, (- Polynomial.X : ℤ[X]) := by
        refine Finset.sum_congr rfl fun H hH => ?_
        rw [mem_slice_iff] at hH
        have h1 : M.rk G - M.rk H = 1 := by omega
        rw [M.mu_rk1 hF hH.1 hH.2.1 (by omega), h1]; simp
      _ = - Polynomial.C (M.c1 F G) * Polynomial.X := by
        simp [c1, Finset.sum_const, nsmul_eq_mul]
  rw [hsum1]
  simp only [Nat.sub_self, pow_zero, mul_one, map_one, one_mul]
  ring

lemma klPoly_rk2 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 2) :
    M.klPoly F G = 1 := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.klPoly_of_lt hF hG hlt, M.sum_interval_erase_bot hF hFG hd, hd]
  have hIco : Finset.Ico 1 (2 + 1) = {1, 2} := by decide
  rw [hIco, Finset.sum_pair (by decide), M.slice_top_of_eq hG hFG hd, Finset.sum_singleton]
  rw [M.charPoly_rk2 hF hG hFG hd, M.klPoly_self hG, mul_one]
  have hsum1 : ∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G =
      Polynomial.C (M.c1 F G) * (Polynomial.X - 1) := by
    calc
      ∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G
          = ∑ _H ∈ M.slice F G 1, (Polynomial.X - 1 : ℤ[X]) := by
        refine Finset.sum_congr rfl fun H hH => ?_
        rw [mem_slice_iff] at hH
        rw [M.charPoly_rk1 hF hH.1 hH.2.1 (by omega), M.klPoly_rk1 hH.1 hG hH.2.2.1 (by omega), mul_one]
      _ = Polynomial.C (M.c1 F G) * (Polynomial.X - 1) := by
        simp [c1, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum1]
  ext k
  rw [Polynomial.coeff_neg, coeff_lowTrunc, Polynomial.coeff_one]
  cases k with
  | zero => simp
  | succ k => simp

lemma invKLPoly_rk2 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 2) :
    M.invKLPoly F G = Polynomial.C (M.c1 F G - 1) := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.invKLPoly_of_lt hF hG hlt, M.sum_interval_erase_top hG hFG hd, hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [M.slice_zero hF hFG, Finset.sum_singleton, M.invKLPoly_self hF, M.klPoly_rk2 hF hG hFG hd]
  have hsum1 : ∑ H ∈ M.slice F G 1,
      Polynomial.C ((-1 : ℤ) ^ (M.rk H - M.rk F)) * M.invKLPoly F H * M.klPoly H G =
      - Polynomial.C (M.c1 F G) := by
    calc
      ∑ H ∈ M.slice F G 1, Polynomial.C ((-1 : ℤ) ^ (M.rk H - M.rk F)) * M.invKLPoly F H * M.klPoly H G
          = ∑ _H ∈ M.slice F G 1, (-1 : ℤ[X]) := by
        refine Finset.sum_congr rfl fun H hH => ?_
        rw [mem_slice_iff] at hH
        have h1 : M.rk H - M.rk F = 1 := by omega
        rw [h1, M.invKLPoly_rk1 hF hH.1 hH.2.1 h1, M.klPoly_rk1 hH.1 hG hH.2.2.1 (by omega)]
        simp
      _ = - Polynomial.C (M.c1 F G) := by simp [c1, Finset.sum_const, nsmul_eq_mul]
  rw [hsum1]
  simp [map_sub]
  ring

-- Rank 3
lemma mu_rk3 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 3) :
    M.mu F G = -1 + M.c1 F G + M.c2 F G - M.c12 F G := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.mu_of_lt hF hG hlt, M.sum_interval_erase_top hG hFG hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [M.slice_zero hF hFG, Finset.sum_singleton, M.mu_self hF]
  have h1 : ∑ H ∈ M.slice F G 1, M.mu F H = - M.c1 F G := by
    calc ∑ H ∈ M.slice F G 1, M.mu F H = ∑ _H ∈ M.slice F G 1, (-1 : ℤ) :=
          Finset.sum_congr rfl fun H hH => M.mu_rk1 hF ((M.mem_slice_iff).mp hH).1 ((M.mem_slice_iff).mp hH).2.1 (by have := ((M.mem_slice_iff).mp hH).2.2.2; omega)
      _ = - M.c1 F G := by simp [c1]
  have h2 : ∑ H ∈ M.slice F G 2, M.mu F H = M.c12 F G - M.c2 F G := by
    calc ∑ H ∈ M.slice F G 2, M.mu F H = ∑ H ∈ M.slice F G 2, (M.c1 F H - 1) :=
          Finset.sum_congr rfl fun H hH => M.mu_rk2 hF ((M.mem_slice_iff).mp hH).1 ((M.mem_slice_iff).mp hH).2.1 (by have := ((M.mem_slice_iff).mp hH).2.2.2; omega)
      _ = M.c12 F G - M.c2 F G := by simp [c12, c2, Finset.sum_sub_distrib]
  rw [h1, h2]; ring

lemma charPoly_rk3_coeff (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 3) :
    (M.charPoly F G).coeff 0 = -1 + M.c1 F G + M.c2 F G - M.c12 F G ∧
    (M.charPoly F G).coeff 1 = M.c12 F G - M.c2 F G ∧
    (M.charPoly F G).coeff 2 = - M.c1 F G := by
  have hcoeff : ∀ k, (M.charPoly F G).coeff k =
      ∑ r ∈ Finset.range 4, ∑ H ∈ M.slice F G r, if M.rk G - M.rk H = k then M.mu F H else 0 := fun k => by
    rw [M.charPoly_coeff F G k, M.sum_interval_eq_sum_slices hFG hd]
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoeff 0]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 : ∑ H ∈ M.slice F G 0, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = 0 := by
      rw [M.slice_zero hF hFG, Finset.sum_singleton]; simp [show M.rk G - M.rk F ≠ 0 by omega]
    have h1 : ∑ H ∈ M.slice F G 1, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 0 by omega]
    have h2 : ∑ H ∈ M.slice F G 2, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 0 by omega]
    have h3 : ∑ H ∈ M.slice F G 3, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = M.mu F G := by
      rw [M.slice_top_of_eq hG hFG hd, Finset.sum_singleton]; simp
    rw [h0, h1, h2, h3, M.mu_rk3 hF hG hFG hd]; ring
  · rw [hcoeff 1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 : ∑ H ∈ M.slice F G 0, (if M.rk G - M.rk H = 1 then M.mu F H else 0) = 0 := by
      rw [M.slice_zero hF hFG, Finset.sum_singleton]; simp [show M.rk G - M.rk F ≠ 1 by omega]
    have h1 : ∑ H ∈ M.slice F G 1, (if M.rk G - M.rk H = 1 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 1 by omega]
    have h2 : ∑ H ∈ M.slice F G 2, (if M.rk G - M.rk H = 1 then M.mu F H else 0) = M.c12 F G - M.c2 F G := by
      calc ∑ H ∈ M.slice F G 2, (if M.rk G - M.rk H = 1 then M.mu F H else 0)
            = ∑ H ∈ M.slice F G 2, (M.c1 F H - 1) := by {
          refine Finset.sum_congr rfl fun H hH => ?_
          have hh := (M.mem_slice_iff).mp hH
          simp [show M.rk G - M.rk H = 1 by omega, M.mu_rk2 hF hh.1 hh.2.1 (by omega)] }
        _ = M.c12 F G - M.c2 F G := by simp [c12, c2, Finset.sum_sub_distrib]
    have h3 : ∑ H ∈ M.slice F G 3, (if M.rk G - M.rk H = 1 then M.mu F H else 0) = 0 := by
      rw [M.slice_top_of_eq hG hFG hd, Finset.sum_singleton]; simp
    rw [h0, h1, h2, h3]; ring
  · rw [hcoeff 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 : ∑ H ∈ M.slice F G 0, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = 0 := by
      rw [M.slice_zero hF hFG, Finset.sum_singleton]; simp [show M.rk G - M.rk F ≠ 2 by omega]
    have h1 : ∑ H ∈ M.slice F G 1, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = - M.c1 F G := by
      calc ∑ H ∈ M.slice F G 1, (if M.rk G - M.rk H = 2 then M.mu F H else 0)
            = ∑ _H ∈ M.slice F G 1, (-1 : ℤ) := by {
          refine Finset.sum_congr rfl fun H hH => ?_
          have hh := (M.mem_slice_iff).mp hH
          simp [show M.rk G - M.rk H = 2 by omega, M.mu_rk1 hF hh.1 hh.2.1 (by omega)] }
        _ = - M.c1 F G := by simp [c1]
    have h2 : ∑ H ∈ M.slice F G 2, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 2 by omega]
    have h3 : ∑ H ∈ M.slice F G 3, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = 0 := by
      rw [M.slice_top_of_eq hG hFG hd, Finset.sum_singleton]; simp
    rw [h0, h1, h2, h3]; ring

lemma klPoly_rk3 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 3) :
    M.klPoly F G = 1 + Polynomial.C (M.c2 F G - M.c1 F G) * Polynomial.X := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.klPoly_of_lt hF hG hlt, M.sum_interval_erase_bot hF hFG hd, hd]
  have hIco : Finset.Ico 1 (3 + 1) = {1, 2, 3} := by decide
  rw [hIco]
  have hsum : ∑ k ∈ ({1, 2, 3} : Finset ℕ), ∑ H ∈ M.slice F G k, M.charPoly F H * M.klPoly H G =
      (∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G) +
      (∑ H ∈ M.slice F G 2, M.charPoly F H * M.klPoly H G) +
      M.charPoly F G := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [M.slice_top_of_eq hG hFG hd, Finset.sum_singleton, M.klPoly_self hG, mul_one]
    ring
  rw [hsum]
  have hs1 : ∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G =
      Polynomial.C (- M.c1 F G) + Polynomial.C (M.c1 F G) * Polynomial.X := by
    calc ∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G
          = ∑ _H ∈ M.slice F G 1, (Polynomial.X - 1 : ℤ[X]) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        rw [M.charPoly_rk1 hF hh.1 hh.2.1 (by omega), M.klPoly_rk2 hh.1 hG hh.2.2.1 (by omega), mul_one] }
      _ = Polynomial.C (- M.c1 F G) + Polynomial.C (M.c1 F G) * Polynomial.X := by
        simp [c1, Finset.sum_const, nsmul_eq_mul, map_neg]; ring
  have hs2 : ∑ H ∈ M.slice F G 2, M.charPoly F H * M.klPoly H G =
      Polynomial.C (M.c12 F G - M.c2 F G) + Polynomial.C (- M.c12 F G) * Polynomial.X +
        Polynomial.C (M.c2 F G) * Polynomial.X ^ 2 := by
    calc ∑ H ∈ M.slice F G 2, M.charPoly F H * M.klPoly H G
          = ∑ H ∈ M.slice F G 2, (Polynomial.X ^ 2 - Polynomial.C (M.c1 F H) * Polynomial.X + Polynomial.C (M.c1 F H - 1)) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        rw [M.charPoly_rk2 hF hh.1 hh.2.1 (by omega), M.klPoly_rk1 hh.1 hG hh.2.2.1 (by omega), mul_one] }
      _ = Polynomial.C (M.c12 F G - M.c2 F G) + Polynomial.C (- M.c12 F G) * Polynomial.X +
          Polynomial.C (M.c2 F G) * Polynomial.X ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← map_sum,
          Finset.sum_const, nsmul_eq_mul, mul_one, c2, c12, map_sub, map_neg, map_natCast]
        ring
  have hc3 := M.charPoly_rk3_coeff hF hG hFG hd
  ext k
  rw [Polynomial.coeff_neg, coeff_lowTrunc]
  rw [show (1 + Polynomial.C (M.c2 F G - M.c1 F G) * Polynomial.X) =
      (Polynomial.C 1 + Polynomial.C (M.c2 F G - M.c1 F G) * Polynomial.X) by simp]
  rw [coeff_lin_add_ext]
  match k with
  | 0 =>
    simp only [show (0 : ℕ) < (3 + 1) / 2 by decide, ↓reduceIte, Polynomial.coeff_add]
    rw [hs1, hs2, (coeff_lin_add (-M.c1 F G) (M.c1 F G)).1, coeff_quad_add_ext, hc3.1]
    simp only [↓reduceIte]; ring
  | 1 =>
    simp only [show (1 : ℕ) < (3 + 1) / 2 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
      Polynomial.coeff_add]
    rw [hs1, hs2, (coeff_lin_add (-M.c1 F G) (M.c1 F G)).2.1, coeff_quad_add_ext, hc3.2.1]
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; ring
  | k + 2 =>
    have h0 : k + 2 ≠ 0 := by omega
    have h1 : k + 2 ≠ 1 := by omega
    simp only [show ¬(k + 2 < (3 + 1) / 2) by omega, h0, h1, ↓reduceIte, neg_zero]

lemma invKLPoly_rk3 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 3) :
    M.invKLPoly F G =
      Polynomial.C (1 - M.c1 F G - M.c2 F G + M.c12 F G) +
        Polynomial.C (M.c2 F G - M.c1 F G) * Polynomial.X := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.invKLPoly_of_lt hF hG hlt, M.sum_interval_erase_top hG hFG hd, hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [M.slice_zero hF hFG, Finset.sum_singleton, M.invKLPoly_self hF, M.klPoly_rk3 hF hG hFG hd]
  have hs1 : ∑ H ∈ M.slice F G 1,
      Polynomial.C ((-1 : ℤ) ^ (M.rk H - M.rk F)) * M.invKLPoly F H * M.klPoly H G =
      Polynomial.C (- M.c1 F G) := by
    calc ∑ H ∈ M.slice F G 1, Polynomial.C ((-1 : ℤ) ^ (M.rk H - M.rk F)) * M.invKLPoly F H * M.klPoly H G
          = ∑ _H ∈ M.slice F G 1, (-1 : ℤ[X]) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        have h1 : M.rk H - M.rk F = 1 := by omega
        rw [h1, M.invKLPoly_rk1 hF hh.1 hh.2.1 h1, M.klPoly_rk2 hh.1 hG hh.2.2.1 (by omega)]; simp }
      _ = Polynomial.C (- M.c1 F G) := by simp [c1, Finset.sum_const, nsmul_eq_mul, map_neg]
  have hs2 : ∑ H ∈ M.slice F G 2,
      Polynomial.C ((-1 : ℤ) ^ (M.rk H - M.rk F)) * M.invKLPoly F H * M.klPoly H G =
      Polynomial.C (M.c12 F G - M.c2 F G) := by
    calc ∑ H ∈ M.slice F G 2, Polynomial.C ((-1 : ℤ) ^ (M.rk H - M.rk F)) * M.invKLPoly F H * M.klPoly H G
          = ∑ H ∈ M.slice F G 2, Polynomial.C (M.c1 F H - 1) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        have h2 : M.rk H - M.rk F = 2 := by omega
        rw [h2, M.invKLPoly_rk2 hF hh.1 hh.2.1 h2, M.klPoly_rk1 hh.1 hG hh.2.2.1 (by omega)]; simp }
      _ = Polynomial.C (M.c12 F G - M.c2 F G) := by
        rw [← map_sum]; congr 1; simp [c12, c2, Finset.sum_sub_distrib]
  rw [hs1, hs2]
  simp only [Nat.sub_self, pow_zero, map_one, one_mul, show (-1 : ℤ) ^ (3 - 1) = 1 by decide,
    map_add, map_sub, map_neg]
  ring

-- Rank 4
lemma mu_rk4 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 4) :
    M.mu F G = -1 + M.c1 F G + M.c2 F G - M.c12 F G + M.c3 F G - M.c13 F G - M.c23 F G + M.c123 F G := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.mu_of_lt hF hG hlt, M.sum_interval_erase_top hG hFG hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [M.slice_zero hF hFG, Finset.sum_singleton, M.mu_self hF]
  have h1 : ∑ H ∈ M.slice F G 1, M.mu F H = - M.c1 F G := by
    calc ∑ H ∈ M.slice F G 1, M.mu F H = ∑ _H ∈ M.slice F G 1, (-1 : ℤ) :=
          Finset.sum_congr rfl fun H hH => M.mu_rk1 hF ((M.mem_slice_iff).mp hH).1 ((M.mem_slice_iff).mp hH).2.1 (by have := ((M.mem_slice_iff).mp hH).2.2.2; omega)
      _ = - M.c1 F G := by simp [c1]
  have h2 : ∑ H ∈ M.slice F G 2, M.mu F H = M.c12 F G - M.c2 F G := by
    calc ∑ H ∈ M.slice F G 2, M.mu F H = ∑ H ∈ M.slice F G 2, (M.c1 F H - 1) :=
          Finset.sum_congr rfl fun H hH => M.mu_rk2 hF ((M.mem_slice_iff).mp hH).1 ((M.mem_slice_iff).mp hH).2.1 (by have := ((M.mem_slice_iff).mp hH).2.2.2; omega)
      _ = M.c12 F G - M.c2 F G := by simp [c12, c2, Finset.sum_sub_distrib]
  have h3 : ∑ H ∈ M.slice F G 3, M.mu F H = - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G := by
    calc ∑ H ∈ M.slice F G 3, M.mu F H = ∑ H ∈ M.slice F G 3, (-1 + M.c1 F H + M.c2 F H - M.c12 F H) :=
          Finset.sum_congr rfl fun H hH => M.mu_rk3 hF ((M.mem_slice_iff).mp hH).1 ((M.mem_slice_iff).mp hH).2.1 (by have := ((M.mem_slice_iff).mp hH).2.2.2; omega)
      _ = - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G := by
          simp [c3, c13, c23, c123, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3]; ring

lemma charPoly_rk4_coeff (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 4) :
    (M.charPoly F G).coeff 0 = M.mu F G ∧
    (M.charPoly F G).coeff 1 = - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G ∧
    (M.charPoly F G).coeff 2 = M.c12 F G - M.c2 F G := by
  have hcoeff : ∀ k, (M.charPoly F G).coeff k =
      ∑ r ∈ Finset.range 5, ∑ H ∈ M.slice F G r, if M.rk G - M.rk H = k then M.mu F H else 0 := fun k => by
    rw [M.charPoly_coeff F G k, M.sum_interval_eq_sum_slices hFG hd]
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoeff 0]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have z0 : ∑ H ∈ M.slice F G 0, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = 0 := by
      rw [M.slice_zero hF hFG, Finset.sum_singleton]; simp [show M.rk G - M.rk F ≠ 0 by omega]
    have z1 : ∑ H ∈ M.slice F G 1, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 0 by omega]
    have z2 : ∑ H ∈ M.slice F G 2, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 0 by omega]
    have z3 : ∑ H ∈ M.slice F G 3, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 0 by omega]
    have z4 : ∑ H ∈ M.slice F G 4, (if M.rk G - M.rk H = 0 then M.mu F H else 0) = M.mu F G := by
      rw [M.slice_top_of_eq hG hFG hd, Finset.sum_singleton]; simp
    rw [z0, z1, z2, z3, z4]; ring
  · rw [hcoeff 1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have z0 : ∑ H ∈ M.slice F G 0, (if M.rk G - M.rk H = 1 then M.mu F H else 0) = 0 := by
      rw [M.slice_zero hF hFG, Finset.sum_singleton]; simp [show M.rk G - M.rk F ≠ 1 by omega]
    have z1 : ∑ H ∈ M.slice F G 1, (if M.rk G - M.rk H = 1 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 1 by omega]
    have z2 : ∑ H ∈ M.slice F G 2, (if M.rk G - M.rk H = 1 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 1 by omega]
    have z3 : ∑ H ∈ M.slice F G 3, (if M.rk G - M.rk H = 1 then M.mu F H else 0) =
        - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G := by
      calc ∑ H ∈ M.slice F G 3, (if M.rk G - M.rk H = 1 then M.mu F H else 0)
            = ∑ H ∈ M.slice F G 3, (-1 + M.c1 F H + M.c2 F H - M.c12 F H) := by {
          refine Finset.sum_congr rfl fun H hH => ?_
          have hh := (M.mem_slice_iff).mp hH
          simp [show M.rk G - M.rk H = 1 by omega, M.mu_rk3 hF hh.1 hh.2.1 (by omega)] }
        _ = - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G := by
          simp [c3, c13, c23, c123, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have z4 : ∑ H ∈ M.slice F G 4, (if M.rk G - M.rk H = 1 then M.mu F H else 0) = 0 := by
      rw [M.slice_top_of_eq hG hFG hd, Finset.sum_singleton]; simp
    rw [z0, z1, z2, z3, z4]; ring
  · rw [hcoeff 2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have z0 : ∑ H ∈ M.slice F G 0, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = 0 := by
      rw [M.slice_zero hF hFG, Finset.sum_singleton]; simp [show M.rk G - M.rk F ≠ 2 by omega]
    have z1 : ∑ H ∈ M.slice F G 1, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 2 by omega]
    have z2 : ∑ H ∈ M.slice F G 2, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = M.c12 F G - M.c2 F G := by
      calc ∑ H ∈ M.slice F G 2, (if M.rk G - M.rk H = 2 then M.mu F H else 0)
            = ∑ H ∈ M.slice F G 2, (M.c1 F H - 1) := by {
          refine Finset.sum_congr rfl fun H hH => ?_
          have hh := (M.mem_slice_iff).mp hH
          simp [show M.rk G - M.rk H = 2 by omega, M.mu_rk2 hF hh.1 hh.2.1 (by omega)] }
        _ = M.c12 F G - M.c2 F G := by simp [c12, c2, Finset.sum_sub_distrib]
    have z3 : ∑ H ∈ M.slice F G 3, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = 0 :=
      Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ 2 by omega]
    have z4 : ∑ H ∈ M.slice F G 4, (if M.rk G - M.rk H = 2 then M.mu F H else 0) = 0 := by
      rw [M.slice_top_of_eq hG hFG hd, Finset.sum_singleton]; simp
    rw [z0, z1, z2, z3, z4]; ring

lemma klPoly_rk4 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 4) :
    M.klPoly F G = 1 + Polynomial.C (M.c3 F G - M.c1 F G) * Polynomial.X := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.klPoly_of_lt hF hG hlt, M.sum_interval_erase_bot hF hFG hd, hd]
  have hIco : Finset.Ico 1 (4 + 1) = {1, 2, 3, 4} := by decide
  rw [hIco]
  set rhs := ∑ k ∈ ({1, 2, 3, 4} : Finset ℕ), ∑ H ∈ M.slice F G k, M.charPoly F H * M.klPoly H G
  have hrhs_split : rhs =
      (∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G) +
      (∑ H ∈ M.slice F G 2, M.charPoly F H * M.klPoly H G) +
      (∑ H ∈ M.slice F G 3, M.charPoly F H * M.klPoly H G) +
      M.charPoly F G := by
    change ∑ k ∈ ({1, 2, 3, 4} : Finset ℕ), ∑ H ∈ M.slice F G k, M.charPoly F H * M.klPoly H G = _
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, M.slice_top_of_eq hG hFG hd, Finset.sum_singleton, M.klPoly_self hG, mul_one]
    ring
  have hc4 := M.charPoly_rk4_coeff hF hG hFG hd
  have hmu4 := M.mu_rk4 hF hG hFG hd
  have hS1 : (∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G) =
      Polynomial.C (- M.c1 F G) + Polynomial.C (M.c1 F G - M.c13 F G + M.c12 F G) * Polynomial.X +
        Polynomial.C (M.c13 F G - M.c12 F G) * Polynomial.X ^ 2 := by
    calc ∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G
          = ∑ H ∈ M.slice F G 1, (Polynomial.C (-1 : ℤ) + Polynomial.C (1 - (M.c2 H G - M.c1 H G)) * Polynomial.X +
              Polynomial.C (M.c2 H G - M.c1 H G) * Polynomial.X ^ 2) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        rw [M.charPoly_rk1 hF hh.1 hh.2.1 (by omega), M.klPoly_rk3 hh.1 hG hh.2.2.1 (by omega)]
        simp only [map_neg, map_one, map_sub]
        ring }
      _ = Polynomial.C (- M.c1 F G) + Polynomial.C (M.c1 F G - M.c13 F G + M.c12 F G) * Polynomial.X +
          Polynomial.C (M.c13 F G - M.c12 F G) * Polynomial.X ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
          ← Finset.sum_mul, ← map_sum, M.sum_c2_slice1 F G, M.sum_c1_slice1 F G]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, c1,
          map_neg, map_add, map_sub, map_natCast]
        ring
  have hS2 : (∑ H ∈ M.slice F G 2, M.charPoly F H * M.klPoly H G) =
      Polynomial.C (M.c12 F G - M.c2 F G) + Polynomial.C (- M.c12 F G) * Polynomial.X +
        Polynomial.C (M.c2 F G) * Polynomial.X ^ 2 := by
    calc ∑ H ∈ M.slice F G 2, M.charPoly F H * M.klPoly H G
          = ∑ H ∈ M.slice F G 2, (Polynomial.C (M.c1 F H - 1) + Polynomial.C (- M.c1 F H) * Polynomial.X +
              Polynomial.C (1 : ℤ) * Polynomial.X ^ 2) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        rw [M.charPoly_rk2 hF hh.1 hh.2.1 (by omega), M.klPoly_rk2 hh.1 hG hh.2.2.1 (by omega)]
        simp only [map_sub, map_neg, map_one]
        ring }
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
          ← Finset.sum_mul, ← map_sum, Finset.sum_const, nsmul_eq_mul, mul_one,
          c12, c2, map_neg, map_sub, map_one, map_natCast]
  have h0_3 : (∑ H ∈ M.slice F G 3, M.charPoly F H * M.klPoly H G).coeff 0 =
      - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G := by
    rw [Polynomial.finsetSum_coeff]
    calc ∑ H ∈ M.slice F G 3, (M.charPoly F H * M.klPoly H G).coeff 0
          = ∑ H ∈ M.slice F G 3, (-1 + M.c1 F H + M.c2 F H - M.c12 F H) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        rw [M.klPoly_rk1 hh.1 hG hh.2.2.1 (by omega), mul_one]
        exact (M.charPoly_rk3_coeff hF hh.1 hh.2.1 (by omega)).1 }
      _ = - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G := by
        simp [c3, c13, c23, c123, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1_3 : (∑ H ∈ M.slice F G 3, M.charPoly F H * M.klPoly H G).coeff 1 = M.c123 F G - M.c23 F G := by
    rw [Polynomial.finsetSum_coeff]
    calc ∑ H ∈ M.slice F G 3, (M.charPoly F H * M.klPoly H G).coeff 1
          = ∑ H ∈ M.slice F G 3, (M.c12 F H - M.c2 F H) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        rw [M.klPoly_rk1 hh.1 hG hh.2.2.1 (by omega), mul_one]
        exact (M.charPoly_rk3_coeff hF hh.1 hh.2.1 (by omega)).2.1 }
      _ = M.c123 F G - M.c23 F G := by simp [c123, c23, Finset.sum_sub_distrib]
  ext k
  rw [Polynomial.coeff_neg, coeff_lowTrunc]
  rw [show (1 + Polynomial.C (M.c3 F G - M.c1 F G) * Polynomial.X) =
      (Polynomial.C 1 + Polynomial.C (M.c3 F G - M.c1 F G) * Polynomial.X) by simp]
  rw [coeff_lin_add_ext]
  match k with
  | 0 =>
    simp only [show (0 : ℕ) < (4 + 1) / 2 by decide, ↓reduceIte, hrhs_split, Polynomial.coeff_add]
    rw [hS1, hS2, coeff_quad_add_ext, coeff_quad_add_ext, h0_3, hc4.1, hmu4]
    simp only [↓reduceIte]
    ring
  | 1 =>
    simp only [show (1 : ℕ) < (4 + 1) / 2 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
      hrhs_split, Polynomial.coeff_add]
    rw [hS1, hS2, coeff_quad_add_ext, coeff_quad_add_ext, h1_3, hc4.2.1]
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    ring
  | k + 2 =>
    have h0 : k + 2 ≠ 0 := by omega
    have h1 : k + 2 ≠ 1 := by omega
    simp only [show ¬(k + 2 < (4 + 1) / 2) by omega, h0, h1, ↓reduceIte, neg_zero]

lemma invKLPoly_rk4 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 4) :
    M.invKLPoly F G =
      Polynomial.C (M.mu F G) + Polynomial.C (M.c1 F G - M.c12 F G - M.c3 F G + M.c23 F G) * Polynomial.X := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.invKLPoly_of_lt hF hG hlt, M.sum_interval_erase_top hG hFG hd, hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [M.slice_zero hF hFG, Finset.sum_singleton, M.invKLPoly_self hF, M.klPoly_rk4 hF hG hFG hd]
  have hs1 : ∑ H ∈ M.slice F G 1,
      Polynomial.C ((-1 : ℤ) ^ (M.rk H - M.rk F)) * M.invKLPoly F H * M.klPoly H G =
      Polynomial.C (- M.c1 F G) + Polynomial.C (- (M.c13 F G - M.c12 F G)) * Polynomial.X := by
    calc ∑ H ∈ M.slice F G 1, Polynomial.C ((-1 : ℤ) ^ (M.rk H - M.rk F)) * M.invKLPoly F H * M.klPoly H G
          = ∑ H ∈ M.slice F G 1, (Polynomial.C (-1 : ℤ) + Polynomial.C (- (M.c2 H G - M.c1 H G)) * Polynomial.X) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        have h1 : M.rk H - M.rk F = 1 := by omega
        rw [h1, M.invKLPoly_rk1 hF hh.1 hh.2.1 h1, M.klPoly_rk3 hh.1 hG hh.2.2.1 (by omega)]
        simp only [pow_one, mul_one, map_neg, map_one, map_sub]
        ring }
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
          ← Finset.sum_mul, ← map_sum, M.sum_c2_slice1 F G, M.sum_c1_slice1 F G]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, c1,
          map_neg, map_sub, map_natCast]
  have hs2 : ∑ H ∈ M.slice F G 2,
      Polynomial.C ((-1 : ℤ) ^ (M.rk H - M.rk F)) * M.invKLPoly F H * M.klPoly H G =
      Polynomial.C (M.c12 F G - M.c2 F G) := by
    calc ∑ H ∈ M.slice F G 2, Polynomial.C ((-1 : ℤ) ^ (M.rk H - M.rk F)) * M.invKLPoly F H * M.klPoly H G
          = ∑ H ∈ M.slice F G 2, Polynomial.C (M.c1 F H - 1) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        have h2 : M.rk H - M.rk F = 2 := by omega
        rw [h2, M.invKLPoly_rk2 hF hh.1 hh.2.1 h2, M.klPoly_rk2 hh.1 hG hh.2.2.1 (by omega)]; simp }
      _ = Polynomial.C (M.c12 F G - M.c2 F G) := by
        rw [← map_sum]; congr 1; simp [c12, c2, Finset.sum_sub_distrib]
  have hs3 : ∑ H ∈ M.slice F G 3,
      Polynomial.C ((-1 : ℤ) ^ (M.rk H - M.rk F)) * M.invKLPoly F H * M.klPoly H G =
      Polynomial.C (- M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G) +
        Polynomial.C (- (M.c23 F G - M.c13 F G)) * Polynomial.X := by
    calc ∑ H ∈ M.slice F G 3, Polynomial.C ((-1 : ℤ) ^ (M.rk H - M.rk F)) * M.invKLPoly F H * M.klPoly H G
          = ∑ H ∈ M.slice F G 3, (Polynomial.C (-1 + M.c1 F H + M.c2 F H - M.c12 F H) +
              Polynomial.C (- (M.c2 F H - M.c1 F H)) * Polynomial.X) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        have h3 : M.rk H - M.rk F = 3 := by omega
        rw [h3, M.invKLPoly_rk3 hF hh.1 hh.2.1 h3, M.klPoly_rk1 hh.1 hG hh.2.2.1 (by omega)]
        simp only [show (-1 : ℤ) ^ 3 = -1 by decide, map_neg, map_one, map_add, map_sub]
        ring }
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_neg_distrib, Finset.sum_sub_distrib, c3, c13, c23, c123,
          map_neg, map_add, map_sub, map_one, map_natCast]
        ring
  rw [hs1, hs2, hs3, M.mu_rk4 hF hG hFG hd]
  simp only [Nat.sub_self, pow_zero, map_one, one_mul, show (-1 : ℤ) ^ (4 - 1) = -1 by decide,
    map_neg, map_add, map_sub]
  ring

/-! ### Rank 5: Exact Universal Flag `f`-Vector Formulas for `mu`, `klPoly`, and `invKLPoly` -/

lemma mu_rk5 (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 5) :
    M.mu F G =
      -1 + M.c1 F G + M.c2 F G - M.c12 F G + M.c3 F G - M.c13 F G - M.c23 F G + M.c123 F G
      + M.c4 F G - M.c14 F G - M.c24 F G + M.c124 F G - M.c34 F G + M.c134 F G + M.c234 F G - M.c1234 F G := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  rw [M.mu_of_lt hF hG hlt, M.sum_interval_erase_top hG hFG hd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [M.slice_zero hF hFG, Finset.sum_singleton, M.mu_self hF]
  have h1 : ∑ H ∈ M.slice F G 1, M.mu F H = - M.c1 F G := by
    calc ∑ H ∈ M.slice F G 1, M.mu F H = ∑ _H ∈ M.slice F G 1, (-1 : ℤ) :=
          Finset.sum_congr rfl fun H hH => M.mu_rk1 hF ((M.mem_slice_iff).mp hH).1 ((M.mem_slice_iff).mp hH).2.1 (by have := ((M.mem_slice_iff).mp hH).2.2.2; omega)
      _ = - M.c1 F G := by simp [c1]
  have h2 : ∑ H ∈ M.slice F G 2, M.mu F H = M.c12 F G - M.c2 F G := by
    calc ∑ H ∈ M.slice F G 2, M.mu F H = ∑ H ∈ M.slice F G 2, (M.c1 F H - 1) :=
          Finset.sum_congr rfl fun H hH => M.mu_rk2 hF ((M.mem_slice_iff).mp hH).1 ((M.mem_slice_iff).mp hH).2.1 (by have := ((M.mem_slice_iff).mp hH).2.2.2; omega)
      _ = M.c12 F G - M.c2 F G := by simp [c12, c2, Finset.sum_sub_distrib]
  have h3 : ∑ H ∈ M.slice F G 3, M.mu F H = - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G := by
    calc ∑ H ∈ M.slice F G 3, M.mu F H = ∑ H ∈ M.slice F G 3, (-1 + M.c1 F H + M.c2 F H - M.c12 F H) :=
          Finset.sum_congr rfl fun H hH => M.mu_rk3 hF ((M.mem_slice_iff).mp hH).1 ((M.mem_slice_iff).mp hH).2.1 (by have := ((M.mem_slice_iff).mp hH).2.2.2; omega)
      _ = - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G := by
          simp [c3, c13, c23, c123, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h4 : ∑ H ∈ M.slice F G 4, M.mu F H =
      - M.c4 F G + M.c14 F G + M.c24 F G - M.c124 F G + M.c34 F G - M.c134 F G - M.c234 F G + M.c1234 F G := by
    calc ∑ H ∈ M.slice F G 4, M.mu F H = ∑ H ∈ M.slice F G 4,
          (-1 + M.c1 F H + M.c2 F H - M.c12 F H + M.c3 F H - M.c13 F H - M.c23 F H + M.c123 F H) :=
          Finset.sum_congr rfl fun H hH => M.mu_rk4 hF ((M.mem_slice_iff).mp hH).1 ((M.mem_slice_iff).mp hH).2.1 (by have := ((M.mem_slice_iff).mp hH).2.2.2; omega)
      _ = - M.c4 F G + M.c14 F G + M.c24 F G - M.c124 F G + M.c34 F G - M.c134 F G - M.c234 F G + M.c1234 F G := by
          simp [c4, c14, c24, c124, c34, c134, c234, c1234, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3, h4]; ring

lemma charPoly_rk5_coeff (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 5) :
    (M.charPoly F G).coeff 0 = M.mu F G ∧
    (M.charPoly F G).coeff 1 =
      - M.c4 F G + M.c14 F G + M.c24 F G - M.c124 F G + M.c34 F G - M.c134 F G - M.c234 F G + M.c1234 F G ∧
    (M.charPoly F G).coeff 2 = - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G := by
  have hcoeff : ∀ k, (M.charPoly F G).coeff k =
      ∑ r ∈ Finset.range 6, ∑ H ∈ M.slice F G r, if M.rk G - M.rk H = k then M.mu F H else 0 := fun k => by
    rw [M.charPoly_coeff F G k, M.sum_interval_eq_sum_slices hFG hd]
  have hle : M.rk F ≤ M.rk G := M.rk_mono hFG
  have z_skip : ∀ (r k : ℕ), r ≤ 5 → 5 - r ≠ k →
      ∑ H ∈ M.slice F G r, (if M.rk G - M.rk H = k then M.mu F H else 0) = 0 := fun r k _ hne =>
    Finset.sum_eq_zero fun H hH => by have := ((M.mem_slice_iff).mp hH).2.2.2; simp [show M.rk G - M.rk H ≠ k by omega]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcoeff 0]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [z_skip 0 0 (by omega) (by omega), z_skip 1 0 (by omega) (by omega),
        z_skip 2 0 (by omega) (by omega), z_skip 3 0 (by omega) (by omega),
        z_skip 4 0 (by omega) (by omega)]
    rw [M.slice_top_of_eq hG hFG hd, Finset.sum_singleton]; simp
  · rw [hcoeff 1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [z_skip 0 1 (by omega) (by omega), z_skip 1 1 (by omega) (by omega),
        z_skip 2 1 (by omega) (by omega), z_skip 3 1 (by omega) (by omega),
        z_skip 5 1 (by omega) (by omega)]
    have z4 : ∑ H ∈ M.slice F G 4, (if M.rk G - M.rk H = 1 then M.mu F H else 0) =
        - M.c4 F G + M.c14 F G + M.c24 F G - M.c124 F G + M.c34 F G - M.c134 F G - M.c234 F G + M.c1234 F G := by
      calc ∑ H ∈ M.slice F G 4, (if M.rk G - M.rk H = 1 then M.mu F H else 0)
            = ∑ H ∈ M.slice F G 4, (-1 + M.c1 F H + M.c2 F H - M.c12 F H + M.c3 F H - M.c13 F H - M.c23 F H + M.c123 F H) := by {
          refine Finset.sum_congr rfl fun H hH => ?_
          have hh := (M.mem_slice_iff).mp hH
          simp [show M.rk G - M.rk H = 1 by omega, M.mu_rk4 hF hh.1 hh.2.1 (by omega)] }
        _ = _ := by simp [c4, c14, c24, c124, c34, c134, c234, c1234, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [z4]; ring
  · rw [hcoeff 2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [z_skip 0 2 (by omega) (by omega), z_skip 1 2 (by omega) (by omega),
        z_skip 2 2 (by omega) (by omega), z_skip 4 2 (by omega) (by omega),
        z_skip 5 2 (by omega) (by omega)]
    have z3 : ∑ H ∈ M.slice F G 3, (if M.rk G - M.rk H = 2 then M.mu F H else 0) =
        - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G := by
      calc ∑ H ∈ M.slice F G 3, (if M.rk G - M.rk H = 2 then M.mu F H else 0)
            = ∑ H ∈ M.slice F G 3, (-1 + M.c1 F H + M.c2 F H - M.c12 F H) := by {
          refine Finset.sum_congr rfl fun H hH => ?_
          have hh := (M.mem_slice_iff).mp hH
          simp [show M.rk G - M.rk H = 2 by omega, M.mu_rk3 hF hh.1 hh.2.1 (by omega)] }
        _ = _ := by simp [c3, c13, c23, c123, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [z3]; ring

lemma klPoly_rk5_coeffs (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 5) :
    (M.klPoly F G).coeff 0 = 1 ∧
    (M.klPoly F G).coeff 1 = M.c4 F G - M.c1 F G ∧
    (M.klPoly F G).coeff 2 = - M.c2 F G + M.c12 F G + M.c3 F G - M.c23 F G - M.c14 F G + M.c24 F G := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  have hkl := M.klPoly_of_lt hF hG hlt
  rw [M.sum_interval_erase_bot hF hFG hd, hd] at hkl
  have hIco : Finset.Ico 1 (5 + 1) = {1, 2, 3, 4, 5} := by decide
  rw [hIco] at hkl
  set S1 := ∑ H ∈ M.slice F G 1, M.charPoly F H * M.klPoly H G
  set S2 := ∑ H ∈ M.slice F G 2, M.charPoly F H * M.klPoly H G
  set S3 := ∑ H ∈ M.slice F G 3, M.charPoly F H * M.klPoly H G
  set S4 := ∑ H ∈ M.slice F G 4, M.charPoly F H * M.klPoly H G
  have hrhs : (∑ k ∈ ({1, 2, 3, 4, 5} : Finset ℕ), ∑ H ∈ M.slice F G k, M.charPoly F H * M.klPoly H G) =
      S1 + S2 + S3 + S4 + M.charPoly F G := by
    change ∑ k ∈ ({1, 2, 3, 4, 5} : Finset ℕ), ∑ H ∈ M.slice F G k, M.charPoly F H * M.klPoly H G = _
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      M.slice_top_of_eq hG hFG hd, Finset.sum_singleton, M.klPoly_self hG, mul_one]
    ring
  rw [hrhs] at hkl
  have hS1 : S1 = Polynomial.C (- M.c1 F G) + Polynomial.C (M.c1 F G - M.c14 F G + M.c12 F G) * Polynomial.X +
      Polynomial.C (M.c14 F G - M.c12 F G) * Polynomial.X ^ 2 := by
    calc S1 = ∑ H ∈ M.slice F G 1, (Polynomial.C (-1 : ℤ) + Polynomial.C (1 - (M.c3 H G - M.c1 H G)) * Polynomial.X +
              Polynomial.C (M.c3 H G - M.c1 H G) * Polynomial.X ^ 2) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        rw [M.charPoly_rk1 hF hh.1 hh.2.1 (by omega), M.klPoly_rk4 hh.1 hG hh.2.2.1 (by omega)]
        simp only [map_neg, map_one, map_sub]
        ring }
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
          ← Finset.sum_mul, ← map_sum, M.sum_c3_slice1 F G, M.sum_c1_slice1 F G]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, c1,
          map_neg, map_add, map_sub, map_natCast]
        ring
  have hS2_mul : ∀ a b : ℤ,
      (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C (a - 1)) *
        (1 + Polynomial.C b * Polynomial.X) =
      Polynomial.C (a - 1) + Polynomial.C (-a + (a - 1) * b) * Polynomial.X +
        Polynomial.C (1 - a * b) * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X ^ 3 := fun a b => by
    simp only [map_neg, map_sub, map_add, map_mul, map_one]; ring
  have hS2_0 : S2.coeff 0 = M.c12 F G - M.c2 F G := by
    rw [Polynomial.finsetSum_coeff]
    calc ∑ H ∈ M.slice F G 2, (M.charPoly F H * M.klPoly H G).coeff 0
          = ∑ H ∈ M.slice F G 2, (M.c1 F H - 1) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        rw [M.charPoly_rk2 hF hh.1 hh.2.1 (by omega), M.klPoly_rk3 hh.1 hG hh.2.2.1 (by omega), hS2_mul]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]
        split_ifs <;> first | contradiction | omega | (ring; done) | simp_all }
      _ = M.c12 F G - M.c2 F G := by simp [c12, c2, Finset.sum_sub_distrib]
  have hS2_1 : S2.coeff 1 = - M.c12 F G + M.c124 F G - M.c24 F G - M.c123 F G + M.c23 F G := by
    rw [Polynomial.finsetSum_coeff]
    calc ∑ H ∈ M.slice F G 2, (M.charPoly F H * M.klPoly H G).coeff 1
          = ∑ H ∈ M.slice F G 2, (- M.c1 F H + M.c1 F H * M.c2 H G - M.c2 H G - M.c1 F H * M.c1 H G + M.c1 H G) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        rw [M.charPoly_rk2 hF hh.1 hh.2.1 (by omega), M.klPoly_rk3 hh.1 hG hh.2.2.1 (by omega), hS2_mul]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]
        split_ifs <;> first | contradiction | omega | (ring; done) | simp_all }
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
          c12, M.sum_c1_mul_c2_slice2 F G, M.sum_c2_slice2 F G,
          M.sum_c1_mul_c1_slice2 F G, M.sum_c1_slice2 F G]
  have hS2_2 : S2.coeff 2 = M.c2 F G - M.c124 F G + M.c123 F G := by
    rw [Polynomial.finsetSum_coeff]
    calc ∑ H ∈ M.slice F G 2, (M.charPoly F H * M.klPoly H G).coeff 2
          = ∑ H ∈ M.slice F G 2, (1 - M.c1 F H * M.c2 H G + M.c1 F H * M.c1 H G) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        rw [M.charPoly_rk2 hF hh.1 hh.2.1 (by omega), M.klPoly_rk3 hh.1 hG hh.2.2.1 (by omega), hS2_mul]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]
        split_ifs <;> first | contradiction | omega | (ring; done) | simp_all }
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          M.sum_c1_mul_c2_slice2 F G, M.sum_c1_mul_c1_slice2 F G]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, c2]
  have hS3_0 : S3.coeff 0 = - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G := by
    rw [Polynomial.finsetSum_coeff]
    calc ∑ H ∈ M.slice F G 3, (M.charPoly F H * M.klPoly H G).coeff 0
          = ∑ H ∈ M.slice F G 3, (-1 + M.c1 F H + M.c2 F H - M.c12 F H) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        rw [M.klPoly_rk2 hh.1 hG hh.2.2.1 (by omega), mul_one]
        exact (M.charPoly_rk3_coeff hF hh.1 hh.2.1 (by omega)).1 }
      _ = _ := by simp [c3, c13, c23, c123, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hS3_1 : S3.coeff 1 = M.c123 F G - M.c23 F G := by
    rw [Polynomial.finsetSum_coeff]
    calc ∑ H ∈ M.slice F G 3, (M.charPoly F H * M.klPoly H G).coeff 1
          = ∑ H ∈ M.slice F G 3, (M.c12 F H - M.c2 F H) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        rw [M.klPoly_rk2 hh.1 hG hh.2.2.1 (by omega), mul_one]
        exact (M.charPoly_rk3_coeff hF hh.1 hh.2.1 (by omega)).2.1 }
      _ = _ := by simp [c123, c23, Finset.sum_sub_distrib]
  have hS3_2 : S3.coeff 2 = - M.c13 F G := by
    rw [Polynomial.finsetSum_coeff]
    calc ∑ H ∈ M.slice F G 3, (M.charPoly F H * M.klPoly H G).coeff 2
          = ∑ H ∈ M.slice F G 3, (- M.c1 F H) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        rw [M.klPoly_rk2 hh.1 hG hh.2.2.1 (by omega), mul_one]
        exact (M.charPoly_rk3_coeff hF hh.1 hh.2.1 (by omega)).2.2 }
      _ = _ := by simp [c13]
  have hS4_0 : S4.coeff 0 =
      - M.c4 F G + M.c14 F G + M.c24 F G - M.c124 F G + M.c34 F G - M.c134 F G - M.c234 F G + M.c1234 F G := by
    rw [Polynomial.finsetSum_coeff]
    calc ∑ H ∈ M.slice F G 4, (M.charPoly F H * M.klPoly H G).coeff 0
          = ∑ H ∈ M.slice F G 4, (-1 + M.c1 F H + M.c2 F H - M.c12 F H + M.c3 F H - M.c13 F H - M.c23 F H + M.c123 F H) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        rw [M.klPoly_rk1 hh.1 hG hh.2.2.1 (by omega), mul_one,
            (M.charPoly_rk4_coeff hF hh.1 hh.2.1 (by omega)).1, M.mu_rk4 hF hh.1 hh.2.1 (by omega)] }
      _ = _ := by simp [c4, c14, c24, c124, c34, c134, c234, c1234, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hS4_1 : S4.coeff 1 = - M.c34 F G + M.c134 F G + M.c234 F G - M.c1234 F G := by
    rw [Polynomial.finsetSum_coeff]
    calc ∑ H ∈ M.slice F G 4, (M.charPoly F H * M.klPoly H G).coeff 1
          = ∑ H ∈ M.slice F G 4, (- M.c3 F H + M.c13 F H + M.c23 F H - M.c123 F H) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        rw [M.klPoly_rk1 hh.1 hG hh.2.2.1 (by omega), mul_one]
        exact (M.charPoly_rk4_coeff hF hh.1 hh.2.1 (by omega)).2.1 }
      _ = _ := by simp [c34, c134, c234, c1234, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hS4_2 : S4.coeff 2 = M.c124 F G - M.c24 F G := by
    rw [Polynomial.finsetSum_coeff]
    calc ∑ H ∈ M.slice F G 4, (M.charPoly F H * M.klPoly H G).coeff 2
          = ∑ H ∈ M.slice F G 4, (M.c12 F H - M.c2 F H) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        rw [M.klPoly_rk1 hh.1 hG hh.2.2.1 (by omega), mul_one]
        exact (M.charPoly_rk4_coeff hF hh.1 hh.2.1 (by omega)).2.2 }
      _ = _ := by simp [c124, c24, Finset.sum_sub_distrib]
  have hc5 := M.charPoly_rk5_coeff hF hG hFG hd
  have hmu5 := M.mu_rk5 hF hG hFG hd
  refine ⟨?_, ?_, ?_⟩
  · rw [hkl, Polynomial.coeff_neg, coeff_lowTrunc]
    simp only [show (0 : ℕ) < (5 + 1) / 2 by decide, ↓reduceIte, Polynomial.coeff_add]
    rw [hS1, coeff_quad_add_ext, hS2_0, hS3_0, hS4_0, hc5.1, hmu5]
    simp only [↓reduceIte]; ring
  · rw [hkl, Polynomial.coeff_neg, coeff_lowTrunc]
    simp only [show (1 : ℕ) < (5 + 1) / 2 by decide, ↓reduceIte, Polynomial.coeff_add]
    rw [hS1, coeff_quad_add_ext, hS2_1, hS3_1, hS4_1, hc5.2.1]
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; ring
  · rw [hkl, Polynomial.coeff_neg, coeff_lowTrunc]
    simp only [show (2 : ℕ) < (5 + 1) / 2 by decide, ↓reduceIte, Polynomial.coeff_add]
    rw [hS1, coeff_quad_add_ext, hS2_2, hS3_2, hS4_2, hc5.2.2]
    simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; ring

/-- **Main Universal Theorem (Rank 5):** For ANY finite matroid `M` and any interval `[F, G]` of
rank 5, the coefficients `q_0, q_1, q_2` of `M.invKLPoly F G` equal the exact universal flag
`f`-vector linear functionals. -/
theorem invKLPoly_rk5_coeffs (M : FinMatroid α) {F G : Finset α}
    (hF : M.IsFlat F) (hG : M.IsFlat G) (hFG : F ⊆ G) (hd : M.rk G - M.rk F = 5) :
    (M.invKLPoly F G).coeff 0 =
      1 - M.c1 F G - M.c2 F G + M.c12 F G - M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G
      - M.c4 F G + M.c14 F G + M.c24 F G - M.c124 F G + M.c34 F G - M.c134 F G - M.c234 F G + M.c1234 F G ∧
    (M.invKLPoly F G).coeff 1 =
      - M.c1 F G + M.c12 F G + M.c13 F G - M.c123 F G + M.c4 F G - M.c24 F G - M.c34 F G + M.c234 F G ∧
    (M.invKLPoly F G).coeff 2 =
      - M.c2 F G + M.c12 F G + M.c3 F G - M.c23 F G - M.c14 F G + M.c24 F G := by
  have hlt : F ⊂ G := Finset.ssubset_iff_subset_ne.mpr ⟨hFG, fun h => by subst h; omega⟩
  have hQ := M.invKLPoly_of_lt hF hG hlt
  rw [M.sum_interval_erase_top hG hFG hd, hd] at hQ
  simp only [show (-1 : ℤ) ^ (5 - 1) = 1 by decide, map_one, one_mul,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hQ
  rw [M.slice_zero hF hFG, Finset.sum_singleton, M.invKLPoly_self hF, Nat.sub_self, pow_zero, map_one, one_mul, one_mul] at hQ
  set T1 := ∑ H ∈ M.slice F G 1, Polynomial.C ((-1 : ℤ) ^ (M.rk H - M.rk F)) * M.invKLPoly F H * M.klPoly H G
  set T2 := ∑ H ∈ M.slice F G 2, Polynomial.C ((-1 : ℤ) ^ (M.rk H - M.rk F)) * M.invKLPoly F H * M.klPoly H G
  set T3 := ∑ H ∈ M.slice F G 3, Polynomial.C ((-1 : ℤ) ^ (M.rk H - M.rk F)) * M.invKLPoly F H * M.klPoly H G
  set T4 := ∑ H ∈ M.slice F G 4, Polynomial.C ((-1 : ℤ) ^ (M.rk H - M.rk F)) * M.invKLPoly F H * M.klPoly H G
  have hP5 := M.klPoly_rk5_coeffs hF hG hFG hd
  have hT1_eq : T1 = Polynomial.C (- M.c1 F G) + Polynomial.C (- M.c14 F G + M.c12 F G) * Polynomial.X := by
    calc T1 = ∑ H ∈ M.slice F G 1, (Polynomial.C (-1 : ℤ) + Polynomial.C (- (M.c3 H G - M.c1 H G)) * Polynomial.X) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        have h1 : M.rk H - M.rk F = 1 := by omega
        rw [h1, M.invKLPoly_rk1 hF hh.1 hh.2.1 h1, M.klPoly_rk4 hh.1 hG hh.2.2.1 (by omega)]
        simp only [pow_one, mul_one, map_neg, map_one, map_sub]
        ring }
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
          ← Finset.sum_mul, ← map_sum, M.sum_c3_slice1 F G, M.sum_c1_slice1 F G]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, c1,
          map_neg, map_add, map_sub, map_natCast]
        ring
  have hT2_eq : T2 = Polynomial.C (M.c12 F G - M.c2 F G) +
      Polynomial.C (M.c124 F G - M.c24 F G - M.c123 F G + M.c23 F G) * Polynomial.X := by
    calc T2 = ∑ H ∈ M.slice F G 2, (Polynomial.C (M.c1 F H - 1) +
              Polynomial.C ((M.c1 F H - 1) * (M.c2 H G - M.c1 H G)) * Polynomial.X) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        have h2 : M.rk H - M.rk F = 2 := by omega
        rw [h2, M.invKLPoly_rk2 hF hh.1 hh.2.1 h2, M.klPoly_rk3 hh.1 hG hh.2.2.1 (by omega)]
        simp only [show (-1 : ℤ) ^ 2 = 1 by decide, map_one, one_mul, map_mul, map_sub]
        ring }
      _ = _ := by
        have hstep : ∀ H, (M.c1 F H - 1) * (M.c2 H G - M.c1 H G) =
            M.c1 F H * M.c2 H G - M.c2 H G - M.c1 F H * M.c1 H G + M.c1 H G := fun H => by ring
        simp_rw [hstep]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← map_sum, M.sum_c1_mul_c2_slice2 F G, M.sum_c2_slice2 F G,
          M.sum_c1_mul_c1_slice2 F G, M.sum_c1_slice2 F G]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, c12, c2,
          map_add, map_sub, map_natCast]
  have hT3_eq : T3 = Polynomial.C (- M.c3 F G + M.c13 F G + M.c23 F G - M.c123 F G) +
      Polynomial.C (M.c13 F G - M.c23 F G) * Polynomial.X := by
    calc T3 = ∑ H ∈ M.slice F G 3, (Polynomial.C (-1 + M.c1 F H + M.c2 F H - M.c12 F H) +
              Polynomial.C (- (M.c2 F H - M.c1 F H)) * Polynomial.X) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        have h3 : M.rk H - M.rk F = 3 := by omega
        rw [h3, M.invKLPoly_rk3 hF hh.1 hh.2.1 h3, M.klPoly_rk2 hh.1 hG hh.2.2.1 (by omega)]
        simp only [show (-1 : ℤ) ^ 3 = -1 by decide, map_neg, map_one, map_add, map_sub]
        ring }
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, Finset.sum_const, nsmul_eq_mul,
          Finset.sum_neg_distrib, Finset.sum_sub_distrib, c3, c13, c23, c123,
          map_neg, map_add, map_sub, map_one, map_natCast]
        ring
  have hT4_eq : T4 =
      Polynomial.C (- M.c4 F G + M.c14 F G + M.c24 F G - M.c124 F G + M.c34 F G - M.c134 F G - M.c234 F G + M.c1234 F G) +
      Polynomial.C (M.c14 F G - M.c124 F G - M.c34 F G + M.c234 F G) * Polynomial.X := by
    calc T4 = ∑ H ∈ M.slice F G 4, (Polynomial.C (-1 + M.c1 F H + M.c2 F H - M.c12 F H + M.c3 F H - M.c13 F H - M.c23 F H + M.c123 F H) +
              Polynomial.C (M.c1 F H - M.c12 F H - M.c3 F H + M.c23 F H) * Polynomial.X) := by {
        refine Finset.sum_congr rfl fun H hH => ?_
        have hh := (M.mem_slice_iff).mp hH
        have h4 : M.rk H - M.rk F = 4 := by omega
        rw [h4, M.invKLPoly_rk4 hF hh.1 hh.2.1 h4, M.klPoly_rk1 hh.1 hG hh.2.2.1 (by omega),
          M.mu_rk4 hF hh.1 hh.2.1 (by omega)]
        simp only [show (-1 : ℤ) ^ 4 = 1 by decide, map_one, one_mul, mul_one] }
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, ← map_sum, Finset.sum_const, nsmul_eq_mul, mul_one,
          c4, c14, c24, c124, c34, c134, c234, c1234,
          map_neg, map_add, map_sub, map_one, map_natCast]
  refine ⟨?_, ?_, ?_⟩
  · rw [hQ]
    simp only [Polynomial.coeff_add]
    rw [hT1_eq, hT2_eq, hT3_eq, hT4_eq, hP5.1]
    simp only [coeff_lin_add_ext, ↓reduceIte]; ring
  · rw [hQ]
    simp only [Polynomial.coeff_add]
    rw [hT1_eq, hT2_eq, hT3_eq, hT4_eq, hP5.2.1]
    simp only [coeff_lin_add_ext, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; ring
  · rw [hQ]
    simp only [Polynomial.coeff_add]
    rw [hT1_eq, hT2_eq, hT3_eq, hT4_eq, hP5.2.2]
    simp only [coeff_lin_add_ext, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; ring

end QmTuran.FinMatroid
