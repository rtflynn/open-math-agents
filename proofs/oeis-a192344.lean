import OMAStatements.S_oeis_a192344
import Mathlib

namespace A192344

open Polynomial

/-- `cd n = (c, d)`: the reduction of `p n` modulo `x^2 - x - 1` is `c + d x`. -/
def cd : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | n + 2 => (2 * (cd (n + 1)).2 + 3 * (cd (n)).1, 2 * ((cd (n + 1)).1 + (cd (n + 1)).2) + 3 * (cd (n)).2)

theorem red (n : ℕ) : (∃ q : ℤ[X], OMA.S_oeis_a192344.p n = (X ^ 2 - X - 1) * q + (C (cd n).1 + C (cd n).2 * X)) ∧
    ∃ q : ℤ[X], OMA.S_oeis_a192344.p (n + 1) = (X ^ 2 - X - 1) * q + (C (cd (n + 1)).1 + C (cd (n + 1)).2 * X) := by
  have k2 : (C (2 : ℤ) : ℤ[X]) = 2 := map_ofNat C 2
  have k3 : (C (3 : ℤ) : ℤ[X]) = 3 := map_ofNat C 3
  induction n with
  | zero =>
    refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩
    · rw [OMA.S_oeis_a192344.p]
      simp [cd]
    · rw [OMA.S_oeis_a192344.p]
      simp [cd]
  | succ n ih =>
    obtain ⟨⟨q0, e0⟩, ⟨q1, e1⟩⟩ := ih
    refine ⟨⟨q1, e1⟩, ⟨2 * X * q1 - (X ^ 2 - X - 4) * q0 + 2 * C (cd (n + 1)).2 - (C (cd n).1 + C (cd n).2 * X), ?_⟩⟩
    have hc : cd (n + 1 + 1) = (2 * (cd (n + 1)).2 + 3 * (cd (n)).1, 2 * ((cd (n + 1)).1 + (cd (n + 1)).2) + 3 * (cd (n)).2) := rfl
    rw [OMA.S_oeis_a192344.p, e0, e1, hc]
    simp only [C_add, C_mul, k2, k3]
    ring

theorem modeq (n : ℕ) : OMA.S_oeis_a192344.reduce (OMA.S_oeis_a192344.p n) = C (cd n).1 + C (cd n).2 * X := by
  obtain ⟨q, e⟩ := (red n).1
  have nd : (X ^ 2 - X - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  have hm : (X ^ 2 - X - 1 : ℤ[X]).Monic := by
    rw [Monic, leadingCoeff, nd]
    simp [coeff_X, coeff_one]
  have d2 : (X ^ 2 - X - 1 : ℤ[X]).degree = 2 := by compute_degree!
  have d1 : (C (cd n).1 + C (cd n).2 * X : ℤ[X]).degree ≤ 1 := by compute_degree
  have dl : (C (cd n).1 + C (cd n).2 * X : ℤ[X]).degree < (X ^ 2 - X - 1 : ℤ[X]).degree := by
    rw [d2]
    exact lt_of_le_of_lt d1 (by norm_num)
  have h := (div_modByMonic_unique (f := OMA.S_oeis_a192344.p n) q (C (cd n).1 + C (cd n).2 * X) hm ⟨by rw [e]; ring, dl⟩).2
  unfold OMA.S_oeis_a192344.reduce
  exact h

theorem aeq (n : ℕ) : OMA.S_oeis_a192344.a n = (cd (n - 1)).1 := by
  unfold OMA.S_oeis_a192344.a
  rw [modeq]
  simp

theorem rec4 (n : ℕ) : (cd (n + 1 + 1 + 1 + 1)).1 = 2 * (cd (n + 1 + 1 + 1)).1 + 10 * (cd (n + 1 + 1)).1 - 6 * (cd (n + 1)).1 - 9 * (cd (n)).1 := by
  have h4 : cd (n + 1 + 1 + 1 + 1) = (2 * (cd (n + 1 + 1 + 1)).2 + 3 * (cd (n + 1 + 1)).1, 2 * ((cd (n + 1 + 1 + 1)).1 + (cd (n + 1 + 1 + 1)).2) + 3 * (cd (n + 1 + 1)).2) := rfl
  have h3 : cd (n + 1 + 1 + 1) = (2 * (cd (n + 1 + 1)).2 + 3 * (cd (n + 1)).1, 2 * ((cd (n + 1 + 1)).1 + (cd (n + 1 + 1)).2) + 3 * (cd (n + 1)).2) := rfl
  have h2 : cd (n + 1 + 1) = (2 * (cd (n + 1)).2 + 3 * (cd (n)).1, 2 * ((cd (n + 1)).1 + (cd (n + 1)).2) + 3 * (cd (n)).2) := rfl
  rw [h4, h3, h2]
  dsimp only
  ring

end A192344

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a192344.main := by
  have recq : ∀ n : ℕ, (((A192344.cd (n + 1 + 1 + 1 + 1)).1 : ℤ) : ℚ) = 2 * (((A192344.cd (n + 1 + 1 + 1)).1 : ℤ) : ℚ) + 10 * (((A192344.cd (n + 1 + 1)).1 : ℤ) : ℚ) - 6 * (((A192344.cd (n + 1)).1 : ℤ) : ℚ) - 9 * (((A192344.cd (n)).1 : ℤ) : ℚ) := by
    intro n
    exact_mod_cast A192344.rec4 n
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 + 1 + 1 + 1 := ⟨n - 5, by omega⟩
    have s2 : j + 1 + 1 + 1 + 1 + 1 - 2 = j + 1 + 1 + 1 := rfl
    have s3 : j + 1 + 1 + 1 + 1 + 1 - 3 = j + 1 + 1 := rfl
    have s4 : j + 1 + 1 + 1 + 1 + 1 - 4 = j + 1 := rfl
    simp only [A192344.aeq, s2, s3, s4, Nat.add_one_sub_one]
    exact A192344.rec4 j
  · unfold OMA.S_oeis_a192344.G
    have k2 : (C (2 : ℚ) : ℚ⟦X⟧) = 2 := map_ofNat _ 2
    have k5 : (C (5 : ℚ) : ℚ⟦X⟧) = 5 := map_ofNat _ 5
    have k6 : (C (6 : ℚ) : ℚ⟦X⟧) = 6 := map_ofNat _ 6
    have k9 : (C (9 : ℚ) : ℚ⟦X⟧) = 9 := map_ofNat _ 9
    have k10 : (C (10 : ℚ) : ℚ⟦X⟧) = 10 := map_ofNat _ 10
    have v0 : A192344.cd 0 = (1, 0) := rfl
    have v1 : A192344.cd 1 = (0, 1) := rfl
    have v2 : A192344.cd 2 = (5, 2) := rfl
    have v3 : A192344.cd 3 = (4, 17) := rfl
    have v4 : A192344.cd 4 = (49, 48) := rfl
    have v5 : A192344.cd 5 = (108, 245) := rfl
    have hf : (fun n : ℕ => ((OMA.S_oeis_a192344.a (n + 1) : ℤ) : ℚ)) = fun n : ℕ => (((A192344.cd n).1 : ℤ) : ℚ) := by
      funext n
      rw [A192344.aeq]
      rfl
    rw [hf]
    obtain ⟨F, hF⟩ : ∃ F : ℚ⟦X⟧, F = PowerSeries.mk (fun n : ℕ => (((A192344.cd n).1 : ℤ) : ℚ)) := ⟨_, rfl⟩
    rw [← hF]
    have hc : constantCoeff (9 * X ^ 4 + 6 * X ^ 3 - 10 * X ^ 2 - 2 * X + 1 : ℚ⟦X⟧) ≠ 0 := by
      simp
    rw [PowerSeries.eq_mul_inv_iff_mul_eq hc]
    have el : F * (9 * X ^ 4 + 6 * X ^ 3 - 10 * X ^ 2 - 2 * X + 1 : ℚ⟦X⟧) = C 9 * (F * X * X * X * X) + C 6 * (F * X * X * X) - C 10 * (F * X * X) - C 2 * (F * X) + F := by
      rw [k9, k6, k10, k2]
      ring
    have er : (-(5 * X ^ 2 + 2 * X - 1) : ℚ⟦X⟧) = -(C 5 * ((1 : ℚ⟦X⟧) * X * X)) - C 2 * ((1 : ℚ⟦X⟧) * X) + 1 := by
      rw [k5, k2]
      ring
    rw [el, er, hF]
    ext j
    rcases j with _ | _ | _ | _ | j
    · simp only [map_sub, map_add, map_neg, coeff_C_mul, coeff_succ_mul_X, coeff_zero_mul_X, coeff_one, coeff_mk, coeff_zero_one]
      norm_num [v0, v1, v2, v3, v4, v5]
    · simp only [map_sub, map_add, map_neg, coeff_C_mul, coeff_succ_mul_X, coeff_zero_mul_X, coeff_one, coeff_mk, coeff_zero_one]
      norm_num [v0, v1, v2, v3, v4, v5]
    · simp only [map_sub, map_add, map_neg, coeff_C_mul, coeff_succ_mul_X, coeff_zero_mul_X, coeff_one, coeff_mk, coeff_zero_one]
      norm_num [v0, v1, v2, v3, v4, v5]
    · simp only [map_sub, map_add, map_neg, coeff_C_mul, coeff_succ_mul_X, coeff_zero_mul_X, coeff_one, coeff_mk, coeff_zero_one]
      norm_num [v0, v1, v2, v3, v4, v5]
    · have h := recq j
      simp only [map_sub, map_add, map_neg, coeff_C_mul, coeff_succ_mul_X, coeff_zero_mul_X, coeff_one, coeff_mk, coeff_zero_one, if_neg (Nat.add_one_ne_zero _)]
      linear_combination h
