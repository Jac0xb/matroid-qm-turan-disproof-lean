module

public import QmTuran.Defs
public import QmTuran.ConstructionG5
public import QmTuran.ExactPolyBound
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Disproof of the Universal First-Index Turán Inequality at Rank 5

Instantiates the Gabidulin MRD-coalescence matroid family `G5 F 2` over `F = GaloisField 2 k`
to prove both headline theorems of `QmTuran`:
1. `QmTuran.exists_simple_threeConnected_rank5_invKL_not_logConcave_deg1` (witnessed by `G_{5, 8, 16}`),
2. `QmTuran.invKL_first_turan_ratio_arbitrarily_small` (witnessed by `G_{5, 8, 2^k}` with `2^k ≥ max 16 (32 * C + 1)`).
-/

@[expose] public section

namespace QmTuran

open QmTuran.G5 QmTuran.ExactPoly

private lemma lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

private lemma exists_galois2_ge (N : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (_ : CharP F 2),
      N ≤ Fintype.card F := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 (N + 1)) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 (N + 1)) := Classical.decEq _
  refine ⟨GaloisField 2 (N + 1), inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 (N + 1) (Nat.succ_ne_zero N)]
  have h1 := lt_two_pow (N + 1)
  omega

private lemma g5_witness_of_bounds (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {C : ℤ} (hq16 : 16 ≤ Fintype.card F)
    (hp0 : 0 < Q0_24 (Fintype.card F)) (hp1 : 0 < Q1_24 (Fintype.card F))
    (hp2 : 0 < Q2_24 (Fintype.card F))
    (htur : C * Q1_24 (Fintype.card F) ^ 2 < Q0_24 (Fintype.card F) * Q2_24 (Fintype.card F)) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (M : FinMatroid α),
      M.IsSimple ∧ M.IsThreeConnected ∧ M.rank = 5 ∧
      0 < M.QPoly.coeff 0 ∧ 0 < M.QPoly.coeff 1 ∧ 0 < M.QPoly.coeff 2 ∧
      C * (M.QPoly.coeff 1) ^ 2 < M.QPoly.coeff 0 * M.QPoly.coeff 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨Ground F 2, inferInstance, inferInstance, G5 F 2,
    G5_isSimple F 2, G5_isThreeConnected F 2 hq16, G5_rank_eq_five F 2 hq16, ?_⟩
  obtain ⟨hq0, hq1, hq2⟩ := G5_Q_coeffs F 2 hq16
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have h576 : (576 : ℤ) * (C * ((G5 F 2).QPoly.coeff 1) ^ 2) <
      (576 : ℤ) * ((G5 F 2).QPoly.coeff 0 * (G5 F 2).QPoly.coeff 2) := by
    calc (576 : ℤ) * (C * ((G5 F 2).QPoly.coeff 1) ^ 2)
        = C * (24 * (G5 F 2).QPoly.coeff 1) ^ 2 := by ring
      _ = C * Q1_24 (Fintype.card F) ^ 2 := by rw [hq1]
      _ < Q0_24 (Fintype.card F) * Q2_24 (Fintype.card F) := htur
      _ = (24 * (G5 F 2).QPoly.coeff 0) * (24 * (G5 F 2).QPoly.coeff 2) := by rw [← hq0, ← hq2]
      _ = (576 : ℤ) * ((G5 F 2).QPoly.coeff 0 * (G5 F 2).QPoly.coeff 2) := by ring
  linarith

theorem exists_simple_threeConnected_rank5_invKL_not_logConcave_deg1 :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (M : FinMatroid α),
      M.IsSimple ∧ M.IsThreeConnected ∧ M.rank = 5 ∧
      0 < M.QPoly.coeff 0 ∧ 0 < M.QPoly.coeff 1 ∧ 0 < M.QPoly.coeff 2 ∧
      (M.QPoly.coeff 1) ^ 2 < M.QPoly.coeff 0 * M.QPoly.coeff 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite _
  let _ : DecidableEq (GaloisField 2 4) := Classical.decEq _
  have hcard16 : Fintype.card (GaloisField 2 4) = 16 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 4 (by decide)]
    decide
  have hq16 : 16 ≤ Fintype.card (GaloisField 2 4) := by omega
  obtain ⟨hp0, hp1, hp2, _⟩ :=
    turan_ratio_small 0 (Fintype.card (GaloisField 2 4)) (by simp [hcard16]) (by simp [hcard16])
  have htur := turan_neg_of_ge_16 (Fintype.card (GaloisField 2 4)) (by simp [hcard16])
  obtain ⟨α, instF, instD, M, hs, hc, hr, q0p, q1p, q2p, hq⟩ :=
    g5_witness_of_bounds (GaloisField 2 4) (C := 1) hq16 hp0 hp1 hp2 (by simpa using htur)
  exact ⟨α, instF, instD, M, hs, hc, hr, q0p, q1p, q2p, by simpa using hq⟩

theorem invKL_first_turan_ratio_arbitrarily_small (C : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (M : FinMatroid α),
      M.IsSimple ∧ M.IsThreeConnected ∧ M.rank = 5 ∧
      0 < M.QPoly.coeff 0 ∧ 0 < M.QPoly.coeff 1 ∧ 0 < M.QPoly.coeff 2 ∧
      (C : ℤ) * (M.QPoly.coeff 1) ^ 2 < M.QPoly.coeff 0 * M.QPoly.coeff 2 := by
  obtain ⟨F, _, _, _, _, hN⟩ := exists_galois2_ge (max 16 (32 * C + 1))
  have hq16 : 16 ≤ Fintype.card F := le_trans (le_max_left _ _) hN
  have hqC_nat : 32 * C + 1 ≤ Fintype.card F := le_trans (le_max_right _ _) hN
  obtain ⟨hp0, hp1, hp2, htur⟩ :=
    turan_ratio_small C (Fintype.card F) (by exact_mod_cast hq16) (by exact_mod_cast hqC_nat)
  exact g5_witness_of_bounds F hq16 hp0 hp1 hp2 htur

end QmTuran
